//! Bounded, untrusted word matching for miter proofs. Reassociation is
//! represented by a signed bag, never a permutation search. The witness
//! for a class merge is a sequence of carry-count equalities on original
//! wires. The checker accepts RUP only, so no extension gates are emitted.
use super::*;
use adders::Slice;

fn pair(d: &PureBvEvbd<'_>, i: usize) -> Option<(usize, usize)> {
    let n = d.node(i);
    (n.arity_raw == 2).then_some((n.arg0 as usize, n.arg1 as usize))
}
pub(super) fn miter(d: &PureBvEvbd<'_>) -> Option<(usize, usize)> {
    let &[mut i] = d.roots.as_slice() else {
        return None;
    };
    let op = d.node(i).op;
    if op == OP_NOT {
        i = d.node(i).arg0 as usize;
        if d.node(i).op != OP_EQ {
            return None;
        }
    } else if op != OP_DISTINCT {
        return None;
    }
    pair(d, i)
}

// Recognize a half-adder or OR/AND pair without creating new terms.
fn bridge(d: &PureBvEvbd<'_>, x: usize, y: usize) -> Option<(usize, usize)> {
    let a = d.node(x);
    let and = match a.op {
        OP_BOR => y,
        OP_BXOR if d.node(y).op == OP_BSHL => {
            let (v, k) = pair(d, y)?;
            let c = d.node(k);
            if c.op != OP_BNUM || (c.arg0, c.arg1) != (1, 0) {
                return None;
            }
            v
        }
        _ => return None,
    };
    if d.node(and).op != OP_BAND {
        return None;
    }
    let (p, q) = pair(d, x)?;
    let (u, v) = pair(d, and)?;
    ((p, q) == (u, v) || (p, q) == (v, u)).then_some((p, q))
}

fn bag(d: &PureBvEvbd<'_>, root: usize) -> Option<Vec<(usize, bool)>> {
    let mut work = vec![(root, false)];
    let mut result = vec![];
    let mut fuel = 32;
    while let Some((i, neg)) = work.pop() {
        if fuel == 0 || result.len() >= 8 {
            return None;
        }
        fuel -= 1;
        let n = d.node(i);
        match n.op {
            OP_BADD | OP_BSUB => {
                let (x, y) = pair(d, i)?;
                let (a, b) = if n.op == OP_BADD {
                    bridge(d, x, y)
                        .or_else(|| bridge(d, y, x))
                        .unwrap_or((x, y))
                } else {
                    (x, y)
                };
                work.extend([(a, neg), (b, neg ^ (n.op == OP_BSUB))]);
            }
            OP_BNEG => work.push((n.arg0 as usize, !neg)),
            OP_SYM => result.push((n.arg0 as usize, neg)),
            _ => return None,
        }
    }
    result.sort_unstable();
    Some(result)
}

// Reuse the canonical gate operations as a read-only index. A cache
// miss invalidates this candidate before any proof is attempted.
pub(super) fn index(cnf: &CanonicalCnf) -> CanonicalBitBlaster {
    let mut b = CanonicalBitBlaster::new();
    b.gates = cnf.gates.clone();
    b.num_vars = cnf.num_vars;
    for (v, &g) in cnf.gates.iter().enumerate() {
        match g {
            GateDef::And(x, y) => {
                b.and_cache.insert((x, y), v as i32);
            }
            GateDef::Xor(x, y) => {
                b.xor_cache.insert((x, y), v as i32);
            }
            GateDef::Ite(x, y, z) => {
                b.ite_cache.insert((x, y, z), v as i32);
            }
            _ => {}
        }
    }
    b
}

struct Trace<'a, 'b> {
    dag: &'a PureBvEvbd<'b>,
    cnf: &'a CanonicalCnf,
    bb: CanonicalBitBlaster,
    slices: Vec<Slice>,
    fuel: usize,
}
impl Trace<'_, '_> {
    fn carry(&mut self, k: usize, c: Wire, right: bool) -> Option<()> {
        if k + 1 == self.slices.len() {
            return Some(());
        }
        if let Wire::Lit(v) = c {
            let s = &mut self.slices[k];
            if right {
                s.right.push(v)
            } else {
                s.left.push(v)
            }
        } else if c == Wire::Const(true) {
            return None;
        }
        Some(())
    }
    fn term(&mut self, i: usize, right: bool) -> Option<Vec<Wire>> {
        self.fuel = self.fuel.checked_sub(1)?;
        let n = self.dag.node(i);
        let w = n.width as usize;
        let first = n.arg0 as usize;
        if n.op == OP_SYM {
            let name = self.dag.symbols[first];
            let (_, SymWires::Bv(xs)) = self.cnf.sym_wires.iter().find(|(s, _)| s == name)? else {
                return None;
            };
            return xs.iter().map(|x| x.map(Wire::Lit)).collect();
        }
        if n.op == OP_BSHL {
            let (a, k) = pair(self.dag, i)?;
            let c = self.dag.node(k);
            if c.op != OP_BNUM || (c.arg0, c.arg1) != (1, 0) {
                return None;
            }
            let mut v = self.term(a, right)?;
            for (k, &x) in v.iter().enumerate() {
                self.carry(k, x, right)?
            }
            v.rotate_right(1);
            v[0] = Wire::Const(false);
            return Some(v);
        }
        let (a, b) = if n.op == OP_BNEG {
            (vec![Wire::Const(false); w], self.term(first, !right)?)
        } else {
            let (x, y) = pair(self.dag, i)?;
            (
                self.term(x, right)?,
                self.term(y, right ^ (n.op == OP_BSUB))?,
            )
        };
        let mut out = Vec::with_capacity(w);
        let sub = matches!(n.op, OP_BSUB | OP_BNEG);
        let mut cin = Wire::Const(sub);
        for (k, (x, y)) in a.into_iter().zip(b).enumerate() {
            out.push(match n.op {
                OP_BAND => self.bb.mk_and(x, y),
                OP_BOR => self.bb.mk_or(x, y),
                OP_BXOR => self.bb.mk_xor(x, y),
                OP_BADD | OP_BSUB | OP_BNEG => {
                    let (v, c) = self
                        .bb
                        .add_carry(&[x], &[if sub { y.not() } else { y }], cin);
                    self.carry(k, c, right)?;
                    if let Wire::Lit(sum) = v[0] {
                        self.slices[k].sums[right as usize].push(sum.abs());
                    }
                    cin = c;
                    v[0]
                }
                _ => return None,
            });
        }
        Some(out)
    }
}

pub(super) fn prove(
    d: &PureBvEvbd<'_>,
    c: &CanonicalCnf,
    budget: usize,
    deadline: Option<Instant>,
) -> Option<LratState> {
    if d.num_nodes > 2048 || c.num_vars > 32768 || c.sym_wires.len() > 8 {
        return None;
    }
    let (x, y) = miter(d)?;
    if d.node(x).sort_kind == SORT_BOOL {
        return overflow(d, c, x, budget, deadline).or_else(|| overflow(d, c, y, budget, deadline));
    }
    let width = d.node(x).width as usize;
    if !matches!(d.node(x).op, OP_BADD | OP_BSUB | OP_BNEG) {
        return bitwise(d, c, x, y, budget, deadline);
    }
    if !(4..=256).contains(&width) || bag(d, x)? != bag(d, y)? {
        return None;
    }
    let mut t = Trace {
        dag: d,
        cnf: c,
        bb: index(c),
        slices: (0..width).map(|_| Slice::default()).collect(),
        fuel: 80,
    };
    let a = t.term(x, false)?;
    let b = t.term(y, true)?;
    for ((u, v), s) in a.into_iter().zip(b).zip(&mut t.slices) {
        match t.bb.mk_xor(u, v) {
            Wire::Const(true) => return None,
            Wire::Lit(v) => s.diff = Some(v),
            _ => {}
        }
    }
    if t.bb.num_vars != c.num_vars {
        return None;
    }
    // Treat the identical ripple stages of shared subtrees as free
    // inputs. This cancels equal weights without enumerating their bits.
    for s in &mut t.slices {
        for v in &s.sums[0] {
            if s.sums[0].len() > 4 && s.sums[1].contains(v) && !s.inputs.contains(v) {
                s.inputs.push(*v);
            }
        }
        s.left.retain(|v| {
            if let Some(i) = s.right.iter().position(|other| other == v) {
                s.shared.push(s.right.remove(i).abs());
                false
            } else {
                true
            }
        });
    }
    adders::columns(c, &t.slices, budget, deadline)
}
// For s = a+b mod 2^w, the carry of a+b and the no-borrow
// of s-a are complementary at every bit boundary. Require the
// actual root XOR to be exactly this pair, including its polarity.
fn overflow(
    d: &PureBvEvbd<'_>,
    c: &CanonicalCnf,
    x: usize,
    budget: usize,
    deadline: Option<Instant>,
) -> Option<LratState> {
    if d.node(x).op != OP_ULT {
        return None;
    }
    let (sum, a) = pair(d, x)?;
    let (p, q) = pair(d, sum)?;
    if d.node(sum).op != OP_BADD
        || !(a == p || a == q)
        || d.node(p).op != OP_SYM
        || d.node(q).op != OP_SYM
    {
        return None;
    }
    let w = d.node(sum).width as usize;
    if !(4..=256).contains(&w) {
        return None;
    }
    let mut t = Trace {
        dag: d,
        cnf: c,
        bb: index(c),
        slices: vec![],
        fuel: 2,
    };
    let aa = t.term(a, false)?;
    let bb = t.term(if p == a { q } else { p }, false)?;
    let mut add = Wire::Const(false);
    let mut sub = Wire::Const(true);
    for (l, r) in aa.into_iter().zip(bb) {
        let (s, co) = t.bb.add_carry(&[l], &[r], add);
        add = co;
        sub = t.bb.add_carry(&s, &[l.not()], sub).1;
        let (Wire::Lit(left), Wire::Lit(right)) = (add, sub.not()) else {
            return None;
        };
        t.slices.push(Slice {
            left: vec![left],
            right: vec![right],
            diff: None,
            ..Default::default()
        });
    }
    let &[root] = c.root_lits.as_slice() else {
        return None;
    };
    if t.bb.mk_xor(add, sub.not()) != Wire::Lit(root) || t.bb.num_vars != c.num_vars {
        return None;
    }
    t.slices.last_mut()?.diff = Some(root);
    adders::columns(c, &t.slices, budget, deadline)
}

// Hash-cons the normalized signatures of bitwise words. Only existing
// nodes get class ids, so AC normalization cannot grow an expression.
// Justifications are replayed against original gates, not trusted by
// the solver. Unknown ops are opaque singleton classes.
fn same_word(d: &PureBvEvbd<'_>, x: usize, y: usize) -> bool {
    let end = Instant::now() + Duration::from_millis(2);
    let mut classes = Vec::<usize>::new();
    let mut bags = Vec::<Vec<usize>>::new();
    let mut intern = HashMap::new();
    for i in 0..=x.max(y) {
        if i % 32 == 0 && Instant::now() >= end {
            return false;
        }
        let n = d.node(i);
        let mut children = vec![];
        let mut param = 0;
        match n.op {
            OP_SYM => param = n.arg0,
            OP_BXOR | OP_BAND | OP_BOR | OP_BADD | OP_BMUL if n.arity_raw == 2 => {
                for j in [n.arg0 as usize, n.arg1 as usize] {
                    if d.node(j).op == n.op && !bags[j].is_empty() {
                        children.extend_from_slice(&bags[j])
                    } else {
                        children.push(classes[j])
                    }
                }
                if children.len() > 8 {
                    return false;
                }
                children.sort_unstable();
            }
            OP_ZERO_EXT | OP_EXTRACT | OP_BNOT | OP_BNEG => {
                let arg = n.arg0 as usize;
                param = n.arg1;
                if n.op == OP_EXTRACT && d.node(arg).op == OP_CONCAT && d.node(arg).arity_raw == 2 {
                    let p = d.node(arg);
                    let low = d.node(p.arg1 as usize).width as u32;
                    let start = param & 65535;
                    if (start == 0 && n.width as u32 == low)
                        || (start == low && n.width == d.node(p.arg0 as usize).width)
                    {
                        classes.push(
                            classes[if start == 0 {
                                p.arg1 as usize
                            } else {
                                p.arg0 as usize
                            }],
                        );
                        bags.push(vec![]);
                        continue;
                    }
                }
                children.push(classes[arg]);
            }
            OP_CONCAT if n.arity_raw == 2 => {
                children.extend([classes[n.arg0 as usize], classes[n.arg1 as usize]])
            }
            _ => {
                classes.push(i);
                bags.push(vec![]);
                continue;
            }
        }
        classes.push(
            *intern
                .entry((n.op, n.width, param, children.clone()))
                .or_insert(i),
        );
        bags.push(children);
    }
    classes[x] == classes[y]
}

fn bitwise(
    d: &PureBvEvbd<'_>,
    c: &CanonicalCnf,
    x: usize,
    y: usize,
    budget: usize,
    deadline: Option<Instant>,
) -> Option<LratState> {
    if !matches!(
        d.node(x).op,
        OP_BAND | OP_BOR | OP_BXOR | OP_EXTRACT | OP_ZERO_EXT | OP_CONCAT
    ) || !same_word(d, x, y)
    {
        return None;
    }
    let &[root] = c.root_lits.as_slice() else {
        return None;
    };
    let mut pending = vec![-root];
    let mut slices = vec![];
    let mut fuel = 512;
    while let Some(v) = pending.pop() {
        if fuel == 0 {
            return None;
        }
        fuel -= 1;
        match c.gates[v.unsigned_abs() as usize] {
            GateDef::And(a, b) if v > 0 => pending.extend([a, b]),
            GateDef::Xor(..) => slices.push(Slice {
                diff: Some(-v),
                ..Default::default()
            }),
            _ => return None,
        }
    }
    adders::columns(c, &slices, budget, deadline)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bindag::EvbdBuilder;
    #[test]
    fn matched_bags_still_require_a_complete_proof() {
        let mut b = EvbdBuilder::new();
        let [a, x, y, z] = ["a", "x", "y", "z"].map(|s| b.sym_bv(s, 16));
        let ax = b.binary(OP_BADD, SORT_BV, 16, a, x);
        let axy = b.binary(OP_BADD, SORT_BV, 16, ax, y);
        let lhs = b.binary(OP_BADD, SORT_BV, 16, axy, z);
        let az = b.binary(OP_BADD, SORT_BV, 16, a, z);
        let xy = b.binary(OP_BADD, SORT_BV, 16, x, y);
        let rhs = b.binary(OP_BADD, SORT_BV, 16, az, xy);
        let bad = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, rhs);
        let wrong = b.binary(OP_BSUB, SORT_BV, 16, az, xy);
        let mutant = b.binary(OP_DISTINCT, SORT_BOOL, 1, lhs, wrong);
        let run = |root, limit, deadline| {
            let bytes = b.finish(&[root]);
            let d = parse_pure_bv_evbd(&bytes).ok().unwrap();
            let c = bitblast_pure_bv_evbd(&d, None, None).unwrap().unwrap();
            prove(&d, &c, limit, deadline)
        };
        let p = run(bad, 1 << 22, None).unwrap();
        assert!(p.derived_empty);
        assert!(run(bad, p.body.len() - 1, None).is_none());
        assert!(run(bad, p.body.len(), Some(Instant::now())).is_none());
        assert!(run(mutant, 1 << 22, None).is_none());
    }
}
