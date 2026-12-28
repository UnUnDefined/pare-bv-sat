//! Prove reciprocal multiplication using only existing ripple and divider wires.
//!
//! For d = 2^h + 1, split the rows of P = M*x between P and P<<h.
//! Together their addends cover each shift from h up to p once, so
//! P + (P<<h) = x + (x<<p). The proof walks the actual additions in
//! that order, carrying a four-word equality across each row. A second
//! pass relates the high columns to the restoring divider, MSB first.
//! For d = 2^h - 1, successive partial products differ by a shifted
//! copy of the same word on both sides. Seed these equalities in CDCL.
//!
//! Arithmetic selects candidate clauses only. Each window must close by
//! RUP, even for a repeated or complemented wire. A missing gate, open
//! branch or exhausted budget discards the entire speculative proof.
use super::*;
use adders::{Fact, Template};

type Row = Vec<Vec<Fact>>;
type Stage = (Vec<Wire>, Vec<Fact>);

#[derive(Default)]
struct Column {
    gates: Vec<Wire>,
    inputs: Vec<Wire>,
}

const ZERO: Wire = Wire::Const(false);
fn bit(x: &[Wire], i: usize) -> Wire {
    x.get(i).copied().unwrap_or(ZERO)
}

fn shift(x: &[Wire], k: usize, n: usize) -> Vec<Wire> {
    (0..n).map(|i| bit(x, i.wrapping_sub(k))).collect()
}

fn clause(out: &mut Vec<Vec<i32>>, lits: impl IntoIterator<Item = Wire>) {
    let mut c = vec![];
    for l in lits {
        match l {
            Wire::Const(true) => return,
            Wire::Const(false) => {}
            Wire::Lit(v) => {
                if c.contains(&-v) {
                    return;
                }
                if !c.contains(&v) {
                    c.push(v);
                }
            }
        }
    }
    out.push(c);
}

fn block(x: &[Wire], i: usize) -> impl Iterator<Item = Wire> + '_ {
    x.iter()
        .enumerate()
        .map(move |(k, &v)| if (i >> k) & 1 == 0 { v } else { v.not() })
}

struct RestoringStep {
    remainder: Vec<Wire>,
    quotient: Wire,
    gates: Vec<Wire>,
    chain: Vec<Fact>,
    upper: Vec<Fact>,
}

struct Prover<'a> {
    c: &'a CanonicalCnf,
    bb: CanonicalBitBlaster,
    proof: LratState,
    deadline: Option<Instant>,
    cache: FxMap<Vec<u128>, Template>,
}

impl Prover<'_> {
    fn original(&self, gates: &[Wire], facts: &mut Vec<Fact>) -> Option<()> {
        if self.bb.num_vars != self.c.num_vars {
            return None;
        }
        for &g in gates {
            if let Wire::Lit(v) = g {
                let v = v.abs();
                let mut id = self.c.first_cid[v as usize];
                self.c.gates[v as usize].emit(v, |cl| {
                    facts.push((cl.to_vec(), id));
                    id += 1
                });
            }
        }
        Some(())
    }

    fn local(
        &mut self,
        mut facts: Vec<Fact>,
        gates: &[Wire],
        goals: Vec<Vec<i32>>,
        inputs: &[Wire],
    ) -> Option<Vec<Fact>> {
        if self.bb.num_vars != self.c.num_vars
            || self.proof.budget_exceeded
            || self.proof.body.len() > self.proof.max_bytes
            || goals.iter().any(Vec::is_empty)
            || self.deadline.is_some_and(|d| Instant::now() >= d)
        {
            return None;
        }
        if goals.is_empty() {
            return Some(vec![]);
        }
        self.original(gates, &mut facts)?;
        let mut vars = vec![];
        for &g in inputs {
            if let Wire::Lit(v) = g
                && !vars.contains(&v.abs())
                && facts.iter().any(|f| f.0.iter().any(|x| x.abs() == v.abs()))
            {
                vars.push(v.abs())
            }
        }
        adders::local(
            &mut self.proof,
            self.deadline,
            &facts,
            &goals,
            vars,
            &mut self.cache,
        )
    }

    // The index starts with every canonical gate. Check for cache misses
    // before using any emitted ID, including intermediate full adder gates.
    fn add(&mut self, a: Wire, b: Wire, cin: Wire, gates: &mut Vec<Wire>) -> (Wire, Wire) {
        let ab = self.bb.mk_xor(a, b);
        let s = self.bb.mk_xor(ab, cin);
        let c1 = self.bb.mk_and(a, b);
        let c2 = self.bb.mk_and(ab, cin);
        let c = self.bb.mk_or(c1, c2);
        gates.extend([ab, s, c1, c2, c]);
        (s, c)
    }
}

// A + B = C + D. Complementing both subtrahends gives the
// signed digit s = popcount(column) - 2.
type Equation = [Vec<Wire>; 4];

fn column(e: &Equation, i: usize) -> [Wire; 4] {
    let [a, b, c, d] = e.each_ref().map(|x| bit(x, i));
    [a, b, c.not(), d.not()]
}

// A partial product adder often already has the XOR of one term
// from each side. Put the pair at the ends so its difference needs
// just the XOR and, when nonzero, the sign of the first term.
fn paired(e: &Equation, i: usize, bb: &CanonicalBitBlaster) -> ([Wire; 4], Option<Wire>) {
    let mut a = column(e, i);
    for l in [0, 1] {
        for r in [3, 2] {
            if let (Wire::Lit(u), Wire::Lit(v)) = (a[l], a[r].not())
                && let Some(&p) = bb
                    .xor_cache
                    .get(&(u.abs().min(v.abs()), u.abs().max(v.abs())))
            {
                let v = Wire::Lit(if (u < 0) ^ (v < 0) { -p } else { p });
                a.swap(l, 0);
                a.swap(r, 3);
                return (a, Some(v));
            }
        }
    }
    (a, None)
}

// At a cut the signed carry c is -1, 0 or 1. From 2*c' = s + c,
// the parity of s identifies a nonzero c. Its sign is the sign of
// the preceding digit (a strict majority among any three of its four
// literals). Thus three consecutive columns suffice to forbid every
// wrong parity of the next digit. No carry variable is introduced.
fn window(
    e: &Equation,
    i: usize,
    bb: &CanonicalBitBlaster,
    gates: &mut Vec<Wire>,
) -> Vec<Vec<i32>> {
    let (mut a, pa) = paired(e, i.wrapping_sub(1), bb);
    // A complemented summand represents subtraction with carry-in one.
    if i == 0 && e[1][0] == Wire::Const(true) {
        a = [Wire::Const(true); 4];
    }
    let (b, pb) = paired(e, i, bb);
    let (c, pc) = paired(e, i + 1, bb);
    gates.extend([pa, pb, pc].into_iter().flatten());
    let mut out = vec![];
    let hi = if let Some(p) = pc {
        vec![p.not(), c[1], c[2]]
    } else {
        c.to_vec()
    };
    for j in 0..16usize {
        let s = j.count_ones() as i32 - 2;
        let mut mid = block(&b, j).collect::<Vec<_>>();
        if let Some(p) = pb {
            // The last term was complemented in column().
            let diff = (j & 1) == (j >> 3);
            mid[3] = if diff { p.not() } else { p };
            if !diff {
                if j & 1 == 1 {
                    continue;
                }
                mid.remove(0);
            }
        }
        if mid.contains(&Wire::Const(true)) {
            continue;
        }
        for k in 0..1usize << hi.len() {
            let odd = k.count_ones() % 2 != 0;
            let tail = || mid.iter().copied().chain(block(&hi, k));
            if s % 2 == 0 {
                if odd != (s != 0) {
                    clause(&mut out, tail());
                }
            } else {
                let positive = odd != (s > 0);
                let sign = |x: Wire| if positive { x.not() } else { x };
                if let Some(p) = pa {
                    clause(&mut out, [p.not(), sign(a[0])].into_iter().chain(tail()));
                    clause(&mut out, [p, sign(a[1])].into_iter().chain(tail()));
                } else {
                    for u in 0..3 {
                        for v in 0..u {
                            clause(&mut out, [sign(a[u]), sign(a[v])].into_iter().chain(tail()));
                        }
                    }
                }
            }
        }
    }
    out
}

impl Prover<'_> {
    // Each updated window uses the old row at the same column and
    // the preceding column of both rows. When only low columns are
    // unchanged, keep their proved IDs for the next pass.
    fn row(
        &mut self,
        eq: &Equation,
        new: &Equation,
        old: &Row,
        columns: &[Column],
        start: usize,
        paired_add: bool,
    ) -> Option<Row> {
        let mut next = if paired_add {
            old.clone()
        } else {
            vec![vec![]; columns.len()]
        };
        for i in start - 1..columns.len() - 1 {
            let mut gs = vec![];
            let goals = window(new, i, &self.bb, &mut gs);
            let mut facts = old[i].clone();
            if i > 0 {
                facts.extend(old[i - 1].iter().cloned());
                facts.extend(next[i - 1].iter().cloned());
            }
            let mut inputs = vec![];
            for k in [i, i + 1, i.saturating_sub(1), i.saturating_sub(2)] {
                // Two simultaneous adders still fit in the 64-wire
                // window if we stop at the earlier carry boundary.
                if !paired_add || k + 2 > i {
                    gs.extend_from_slice(&columns[k].gates);
                }
                gs.extend(paired(eq, k, &self.bb).1);
                gs.extend(paired(new, k, &self.bb).1);
                inputs.extend_from_slice(&columns[k].inputs);
            }
            next[i] = self.local(facts, &gs, goals, &inputs)?;
        }
        Some(next)
    }

    // At shift j the right side is x + (x << j). Adding x << j
    // to the selected partial product doubles the shifted term.
    // Alternate runs of h rows match the two copies of M.
    fn plus(&mut self, x: &[Wire], h: usize, p: usize) -> Option<(Equation, Row)> {
        let n = x.len() + p + 2;
        let eq = [
            shift(x, 0, n),
            shift(x, h, n),
            shift(x, 0, n),
            shift(x, h, n),
        ];
        self.advance(x, eq, h..p, |j| 1 - (j / h % 2))
    }

    fn advance(
        &mut self,
        x: &[Wire],
        mut eq: Equation,
        shifts: std::ops::Range<usize>,
        side: impl Fn(usize) -> usize,
    ) -> Option<(Equation, Row)> {
        let n = eq[0].len();
        let mut old = vec![vec![]; n];
        for j in shifts {
            let side = side(j);
            let mut new = eq.clone();
            new[3] = shift(x, j + 1, n);
            let mut carry = ZERO;
            let mut columns: Vec<_> = (0..n).map(|_| Column::default()).collect();
            for (t, col) in columns.iter_mut().enumerate() {
                col.inputs
                    .extend([eq[side][t], eq[3][t], carry, eq[1 - side][t], eq[2][t]]);
                if t >= j {
                    (new[side][t], carry) = self.add(eq[side][t], eq[3][t], carry, &mut col.gates);
                }
            }
            old = self.row(&eq, &new, &old, &columns, j, false)?;
            eq = new;
        }
        Some((eq, old))
    }
}

fn equal(goals: &mut Vec<Vec<i32>>, a: Wire, b: Wire) {
    clause(goals, [a, b.not()]);
    clause(goals, [b, a.not()]);
}

impl Prover<'_> {
    // Walk x - d*q back from the least significant bit. At each cut
    // the divider remainder is the sum of the two pending fragments
    // of q, the multiplication carry, the subtraction borrow and the
    // unconsumed bits of the final remainder. Prove that sum locally.
    fn remainder(
        &mut self,
        x: &[Wire],
        q: &[Wire],
        r: &[Wire],
        stages: &[Stage],
        shifts: [usize; 2],
        result: &mut Vec<Fact>,
    ) -> Option<()> {
        let [z, top] = shifts;
        let mut mul = ZERO;
        let mut borrow = ZERO;
        let mut inv = vec![];
        let n = top + 1;
        for i in 0..x.len() {
            let mut g = vec![];
            let mut inputs = vec![
                x[i],
                mul,
                borrow,
                bit(q, i.wrapping_sub(z)),
                bit(q, i.wrapping_sub(top)),
            ];
            let (prod, mc) = self.add(
                bit(q, i.wrapping_sub(z)),
                bit(q, i.wrapping_sub(top)),
                mul,
                &mut g,
            );
            let (val, sc) = self.add(x[i], prod.not(), borrow.not(), &mut g);
            let diff = self.bb.mk_xor(val, r[i]);
            g.push(diff);
            let mut facts = inv;
            let s = x.len() - 1 - i;
            facts.extend(stages[s].1.clone());
            facts.extend(
                result
                    .iter()
                    .filter(|f| f.0.len() == 1 && r[i] == Wire::Lit(-f.0[0]))
                    .cloned(),
            );
            let mut goals = vec![];
            clause(&mut goals, [diff.not()]);
            if i + 1 < x.len() {
                let mut parts: Vec<(Wire, usize)> = vec![];
                for shift in [z, top] {
                    for k in 0..shift {
                        parts.push((bit(q, (i + 1 + k).wrapping_sub(shift)), 1 << k));
                    }
                }
                parts.extend([(mc, 1), (sc.not(), 1)]);
                if i + 1 < n {
                    for (k, &v) in r[i + 1..n].iter().enumerate() {
                        parts.push((v, 1 << k));
                    }
                }
                let a: Vec<_> = parts.iter().map(|p| p.0).collect();
                let next = &stages[s - 1].0;
                inputs.extend_from_slice(&a);
                inputs.extend_from_slice(&next[..n]);
                for row in 0..1usize << a.len() {
                    let sum: usize = parts
                        .iter()
                        .enumerate()
                        .filter(|(j, _)| row >> j & 1 != 0)
                        .map(|(_, p)| p.1)
                        .sum();
                    for (k, &bit) in next.iter().take(n).enumerate() {
                        let lit = if sum >> k & 1 != 0 { bit } else { bit.not() };
                        clause(&mut goals, block(&a, row).chain([lit]));
                    }
                    if sum >= 1 << n {
                        clause(&mut goals, block(&a, row));
                    }
                }
            }
            inputs.extend_from_slice(&stages[s].0[..n]);
            let mut fs = self.local(facts, &g, goals, &inputs)?;
            if matches!(diff, Wire::Lit(_)) {
                result.push(fs.remove(0));
            }
            inv = fs;
            mul = mc;
            borrow = sc.not();
        }
        Some(())
    }

    fn high_carries(&mut self, eq: &Equation, rows: &Row, p: usize) -> Option<Row> {
        // Above the correction x the carry is nonnegative. Prove that
        // it is one precisely when the preceding digit is positive.
        let mut high = vec![vec![]; rows.len()];
        for t in p + 1..rows.len() - 1 {
            let a = column(eq, t - 1);
            let b = column(eq, t);
            let mut goals = vec![];
            for j in 0usize..16 {
                for k in 0usize..16 {
                    if (j.count_ones() > 2) != (k.count_ones() % 2 == 1) {
                        clause(&mut goals, block(&a, j).chain(block(&b, k)));
                    }
                }
            }
            let gs: Vec<_> = (t - 3..=t)
                .filter_map(|k| paired(eq, k, &self.bb).1)
                .collect();
            let inputs = [a, b, column(eq, t - 2), column(eq, t - 3)].concat();
            let facts = rows[t - 1]
                .iter()
                .chain(&rows[t - 2])
                .chain(&high[t - 1])
                .cloned()
                .collect();
            high[t] = self.local(facts, &gs, goals, &inputs)?;
        }
        Some(high)
    }

    fn restore(
        &mut self,
        a: &[Wire],
        div: &[Wire],
        n: usize,
        units: &[Fact],
    ) -> Option<RestoringStep> {
        let w = a.len() - 1;
        let mut g = vec![];
        let mut carry = Wire::Const(true);
        let mut diff = vec![];
        for k in 0..=n {
            let (s, c) = self.add(a[k], div[k].not(), carry, &mut g);
            carry = c;
            diff.push(s);
        }
        // Pass the low no-borrow bit through the zero upper
        // slice and prove each high remainder bit false.
        let low = carry;
        let mut chain = vec![];
        let mut upper: Vec<Vec<Fact>> = vec![];
        for k in n + 1..=w {
            let mut gs = vec![];
            let (s, c) = self.add(a[k], div[k].not(), carry, &mut gs);
            let mut goals = vec![];
            equal(&mut goals, c, low);
            let prev = chain.clone();
            let mut facts = chain.clone();
            let u: Vec<_> = units
                .iter()
                .filter(|(cl, _)| a[k] == Wire::Lit(-cl[0]))
                .cloned()
                .collect();
            facts.extend(u.clone());
            chain = self.local(facts, &gs, goals, &[low, carry])?;
            let mut goals = vec![];
            equal(&mut goals, s, low.not());
            let f = self.local(
                chain.clone().into_iter().chain(u).chain(prev).collect(),
                &gs,
                goals,
                &[low, carry],
            )?;
            upper.push(f);
            carry = c;
            diff.push(s);
        }
        let q = carry;
        let r = self.bb.bv_ite(q, &diff, a);
        let mut next_units = vec![];
        for k in n + 1..=w {
            let mut goals = vec![];
            clause(&mut goals, [r[k].not()]);
            let f = self.local(
                chain
                    .iter()
                    .chain(units.iter().filter(|(cl, _)| a[k] == Wire::Lit(-cl[0])))
                    .chain(&upper[k - n - 1])
                    .cloned()
                    .collect(),
                &[r[k]],
                goals,
                &[q, low],
            )?;
            next_units.extend(f);
        }
        g.extend_from_slice(&r[..=n]);
        Some(RestoringStep {
            remainder: r,
            quotient: q,
            gates: g,
            chain,
            upper: next_units,
        })
    }

    fn divider(
        &mut self,
        x: &[Wire],
        d: usize,
        h: usize,
        eq: &Equation,
        rows: &Row,
        rem: bool,
    ) -> Option<()> {
        let p = x.len() + h;
        let w = x.len();
        let z = d.trailing_zeros() as usize;
        let n = h + z + 1;
        let div = const_bv_wires(d as u64, w + 1);
        let mut r = vec![ZERO; w + 1];
        let mut inv = vec![];
        let mut units: Vec<Fact> = vec![];
        let mut result = vec![];
        let mut stages = vec![];
        let mut quotient = vec![ZERO; w];
        let m = &eq[0];
        let high = self.high_carries(eq, rows, p)?;
        for i in (0..w).rev() {
            let a: Vec<_> = std::iter::once(x[i])
                .chain(r[..w].iter().copied())
                .collect();
            let RestoringStep {
                remainder: next,
                quotient: q,
                gates: mut g,
                chain,
                upper: mut next_units,
            } = self.restore(&a, &div, n, &units)?;
            r = next;
            if i == 0 {
                result.extend(next_units.iter().cloned());
            }
            let t = p + i + z;
            let mut stage = chain.clone();
            let mut facts = chain;
            facts.extend(inv);
            facts.extend(
                units
                    .iter()
                    .filter(|(cl, _)| a[n] == Wire::Lit(-cl[0]))
                    .cloned(),
            );
            for j in t - 1..=t {
                if let Some(fs) = high.get(j + 1) {
                    facts.extend(fs.clone())
                }
            }
            let mut inputs = a[..=n].to_vec();
            inputs.extend((t - h - 2..=t + 1).map(|k| bit(m, k)));
            inputs.push(bit(x, i + z));
            let rhs = bit(m, t);
            let mut goals = vec![];
            equal(&mut goals, q, rhs);
            clause(&mut goals, [r[n].not()]);
            if rem {
                quotient[i] = rhs;
                self.original(&g, &mut stage)?;
            } else {
                let diff = self.bb.mk_xor(q, rhs);
                g.push(diff);
                clause(&mut goals, [diff.not()]);
            }
            let proved = self.local(facts.clone(), &g, goals, &inputs)?;
            result.extend(proved.iter().filter(|f| f.0.len() == 1).cloned());
            next_units.extend(proved.iter().filter(|f| f.0.len() == 1).cloned());
            stage.extend(proved.clone());
            facts.extend(proved);
            let mut goals = vec![];
            if z == 1 {
                equal(&mut goals, r[0], x[i]);
            }
            // x>>i minus (2^h+1)*(P>>(p+i)) is the h bits
            // immediately below the cut plus its incoming carry.
            // For even d retain the extra low dividend bit as well.
            let mut state: Vec<_> = (t - h..=t).map(|k| bit(m, k)).collect();
            state.push(bit(x, i + z));
            inputs.extend(&state);
            for j in 0usize..1 << (h + 2) {
                let value = (j % (1 << h)) + (((j & 1) + (j >> h).count_ones() as usize) % 2);
                for k in 0..=h {
                    let y = if value >> k & 1 == 1 {
                        r[k + z]
                    } else {
                        r[k + z].not()
                    };
                    clause(&mut goals, block(&state, j).chain([y]));
                }
            }
            inv = self.local(facts, &g, goals, &inputs)?;
            stages.push((r.clone(), stage));
            units = next_units
                .into_iter()
                .filter(|(cl, _)| r[n..w].contains(&Wire::Lit(-cl[0])))
                .collect();
        }
        if rem {
            self.remainder(x, &quotient, &r, &stages, [z, h + z], &mut result)?;
        }
        self.finish(&result)
    }

    // The original, signed assertion has to conflict with the units.
    fn finish(&mut self, result: &[Fact]) -> Option<()> {
        let mut end = vec![];
        let &[root] = self.c.root_lits.as_slice() else {
            return None;
        };
        let mut stack = vec![-root];
        let mut seen = std::collections::BTreeSet::new();
        let mut joins = vec![];
        while let Some(v) = stack.pop() {
            if !seen.insert(v) {
                continue;
            }
            if let Some(f) = result.iter().find(|f| f.0 == [v]) {
                end.push(f.1);
            } else if v > 0
                && let GateDef::And(a, b) = self.c.gates[v as usize]
            {
                joins.push(v);
                stack.extend([a, b]);
            } else {
                return None;
            }
        }
        joins.sort_unstable();
        end.extend(joins.iter().map(|v| self.c.first_cid[*v as usize] + 2));
        end.push(self.c.num_clauses);
        self.proof.log_add(&[], &end);
        Some(())
    }
}

impl Prover<'_> {
    // M has a low one and then one bit every h columns. For
    // consecutive partial products A,B, (A<<h) - B = e*x, where
    // e = 2^h - 1 - 2^start. Each subsequent pair adds the very
    // same shifted input on both sides of this identity.
    fn periodic(&mut self, x: &[Wire], period: usize, last: usize) -> Option<(Row, Vec<Wire>)> {
        let start = last % period;
        if start == 0 {
            return None;
        }
        let n = x.len() + last + period + 2;
        let l = period - 1;
        let mut eq = [
            shift(x, period, n),
            shift(x, 0, n),
            shift(x, 0, n),
            shift(x, l, n),
        ];
        let mut old = vec![vec![]; n];

        // For e = 5, write 8*A + ~4x + 1 = B + x.
        if period == 3 && start == 1 {
            eq[1] = shift(x, 2, n).into_iter().map(Wire::not).collect();
            eq[3] = shift(x, 0, n);
        }
        for j in (start..=last).step_by(period) {
            let input = shift(x, j, n);
            let mut new = eq.clone();
            let mut carry = [ZERO; 2];
            let mut columns: Vec<_> = (0..n).map(|_| Column::default()).collect();
            for (t, col) in columns.iter_mut().enumerate() {
                col.inputs.extend([
                    input[t], carry[0], carry[1], eq[0][t], eq[2][t], eq[1][t], eq[3][t],
                ]);
                if t >= j {
                    for (a, idx) in [0, 2].into_iter().enumerate() {
                        if a == 0 && j == start {
                            continue;
                        }
                        (new[idx][t], carry[a]) =
                            self.add(eq[idx][t], input[t], carry[a], &mut col.gates);
                    }
                }
            }
            old = self.row(&eq, &new, &old, &columns, j, true)?;
            eq = new;
        }
        Some((old, eq[2].clone()))
    }

    // Attach only proved row clauses to a fresh solver with the very
    // same proof stream. A failed assumption never closes the miter.
    fn close(
        self,
        (rows, m): (Row, Vec<Wire>),
        x: &[Wire],
        div: usize,
        p: usize,
    ) -> Option<LratState> {
        let mut sat =
            SatSolver::with_capacity(self.c.num_vars as usize, self.c.num_clauses as usize);
        sat.reserve_vars(self.c.num_vars as usize);

        sat.resume_lrat(self.proof);
        if !self.c.attach_gates(&mut sat, 1..self.c.gates.len(), false) {
            return sat.take_lrat();
        }
        let mut cid = self.c.num_clauses - self.c.root_lits.len() as u64 + 1;
        for &root in &self.c.root_lits {
            if !sat.add_orig_clause_lrat(cid, &[dimacs_to_sat_lit(root)]) {
                return sat.take_lrat();
            }
            cid += 1;
        }
        for (cl, id) in rows.into_iter().flatten() {
            let lits = cl.into_iter().map(dimacs_to_sat_lit).collect::<Vec<_>>();
            if !sat.add_orig_clause_lrat(id, &lits) {
                return sat.take_lrat();
            }
        }
        let mut bb = self.bb;
        let (q, _) = bb.bv_udiv_urem(x, &const_bv_wires(div as u64, x.len()));
        if bb.num_vars != self.c.num_vars {
            return None;
        }
        for &bit in q.iter().rev() {
            if let Wire::Lit(v) = bit {
                sat.focus_vars(&[v.unsigned_abs() as usize - 1]);
            }
        }
        // Try both directions of each quotient bit, most significant first.
        let mut queue = vec![];
        for (i, &l) in q.iter().enumerate().rev() {
            equal(&mut queue, l, bit(&m, p + i));
        }

        for v in queue {
            let proof = sat.lrat_state()?;
            if sat.stats.conflicts >= 30_000
                || proof.budget_exceeded
                || proof.body.len() > proof.max_bytes
            {
                return None;
            }
            let cl: Vec<_> = v.iter().copied().map(dimacs_to_sat_lit).collect();
            match sat.prove_clause_lrat(&cl, 8_000, self.deadline) {
                ProveClauseOutcome::GlobalUnsat => return sat.take_lrat(),
                ProveClauseOutcome::AlreadyImplied | ProveClauseOutcome::Proved => {}
                _ => break,
            }
        }
        if sat.solve_with_assumptions_deadline(&[], Some(120_000), self.deadline)
            == SolveStatus::Unsat
        {
            sat.take_lrat()
        } else {
            None
        }
    }
}

pub(super) fn prove(
    d: &PureBvEvbd<'_>,
    c: &CanonicalCnf,
    budget: usize,
    deadline: Option<Instant>,
) -> Option<LratState> {
    if c.sym_wires.len() != 1
        || c.num_vars > 65_536
        || d.num_nodes > 128
        || deadline.is_some_and(|t| Instant::now() >= t)
    {
        return None;
    }
    let (a, b) = egraph_chain::miter(d)?;
    let node = [d.node(a), d.node(b)]
        .into_iter()
        .find(|n| matches!(n.op, OP_BUDIV | OP_BUREM))?;
    if node.arity_raw != 2 || d.node(node.arg0 as usize).op != OP_SYM {
        return None;
    }
    let div = d.node(node.arg1 as usize);
    let w = node.width as usize;
    if div.op != OP_BNUM || !matches!(w, 8 | 16 | 32 | 64) || div.arg1 != 0 {
        return None;
    }
    let d = div.arg0 as usize;
    if d < 3 || d.is_power_of_two() || d as u64 >= 1u64 << (w - 1) {
        return None;
    }
    let z = d.trailing_zeros() as usize;
    let odd = d >> z;
    // Bound the number of live bits in the explicit remainder table.
    let plus = (odd - 1).is_power_of_two()
        && odd <= 17
        && z <= 1
        && w.is_multiple_of(2 * odd.ilog2() as usize);
    // For the small sparse products CDCL already beats the cost of
    // proving the row equalities. Keep that path on their quotients.
    let minus = matches!(d, 7 | 15 | 255) && (w >= 32 || (d == 255 && node.op == OP_BUREM));
    if !plus && !minus {
        return None;
    }
    let SymWires::Bv(vs) = &c.sym_wires[0].1 else {
        return None;
    };
    let x: Vec<_> = vs.iter().map(|v| v.map(Wire::Lit)).collect::<Option<_>>()?;
    if x.len() != w {
        return None;
    }
    // Bound speculative memory and time even if the caller disables
    // the timeout. The ordinary solver retains its original limits.
    let budget = budget.min(64 << 20);
    let limit = Instant::now() + Duration::from_secs(5);
    let deadline = Some(deadline.map_or(limit, |dl| dl.min(limit)));
    let mut prover = Prover {
        c,
        bb: egraph_chain::index(c),
        proof: LratState::new(c.num_vars as usize, c.num_clauses, budget),
        deadline,
        cache: FxMap::default(),
    };
    let proof = if plus {
        let h = odd.ilog2() as usize;
        let (eq, rows) = prover.plus(&x, h, w + h)?;
        prover.divider(&x, d, h, &eq, &rows, node.op == OP_BUREM)?;
        prover.proof
    } else {
        let h = (d + 1).ilog2() as usize;
        let last = if w.is_multiple_of(h) { w - 1 } else { w };
        let mut rows = prover.periodic(&x, h, last)?;
        if node.op == OP_BUREM {
            // The other multiplier is a run of h ones. At row j,
            // (2^j - 1)*q + q = q << j, modulo the product width.
            let q = rows.1.get(last + h..last + h + w)?;
            let e = [q.to_vec(), q.to_vec(), vec![ZERO; w], shift(q, 1, w)];
            let (_, pred) = prover.advance(q, e, 1..h, |_| 0)?;
            rows.0.extend(pred);
        }
        prover.close(rows, &x, d, last + h)?
    };
    (proof.derived_empty
        && !proof.budget_exceeded
        && proof.body.len() <= budget
        && !deadline.is_some_and(|dl| Instant::now() >= dl))
    .then_some(proof)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bindag::EvbdBuilder;

    #[test]
    fn exact_original_ids_and_scratch_limits() {
        let mut b = EvbdBuilder::new();
        let x = b.sym_bv("x", 8);
        let d = b.bv_u64(10, 8);
        let lhs = b.binary(OP_BUDIV, SORT_BV, 8, x, d);
        let wide = b.unary(OP_ZERO_EXT, SORT_BV, 16, x, 8);
        let magic = b.bv_u64(205, 16);
        let prod = b.binary(OP_BMUL, SORT_BV, 16, wide, magic);
        let amount = b.bv_u64(11, 16);
        let shr = b.binary(OP_BLSHR, SORT_BV, 16, prod, amount);
        let rhs = b.unary(OP_EXTRACT, SORT_BV, 8, shr, 7 << 16);
        let eq = b.binary(OP_EQ, SORT_BOOL, 1, rhs, lhs);
        let root = b.unary(OP_NOT, SORT_BOOL, 1, eq, 0);
        let run = |root, cap, deadline| {
            let slab = b.finish(&[root]);
            let dag = parse_pure_bv_evbd(&slab).ok().unwrap();
            let cnf = bitblast_pure_bv_evbd(&dag, None, None).unwrap().unwrap();
            let proof = prove(&dag, &cnf, cap, deadline)?;
            assert_eq!(proof.num_vars, cnf.num_vars);
            assert_eq!(proof.num_orig_clauses, cnf.num_clauses);
            assert!(proof.derived_empty);
            Some(proof.body.len())
        };
        let size = run(root, 1 << 22, None).unwrap();
        assert_eq!(run(root, size, None), Some(size));
        assert_eq!(run(root, size - 1, None), None);
        assert_eq!(run(root, size, Some(Instant::now())), None);
        assert_eq!(run(eq, size, None), None);
    }

    #[test]
    fn no_result_on_a_missing_product_gate() {
        let mut b = EvbdBuilder::new();
        let x = b.sym_bv("x", 32);
        let ten = b.bv_u64(10, 32);
        let div = b.binary(OP_BUDIV, SORT_BV, 32, x, ten);
        let root = b.binary(OP_DISTINCT, SORT_BOOL, 1, div, x);
        let slab = b.finish(&[root]);
        let dag = parse_pure_bv_evbd(&slab).ok().unwrap();
        let c = bitblast_pure_bv_evbd(&dag, None, None).unwrap().unwrap();
        assert!(prove(&dag, &c, 1 << 24, None).is_none());
    }
}
