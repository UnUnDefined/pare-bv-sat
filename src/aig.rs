//! Hash-consed And-Xor-Ite Graph (AXIG) with:
//! - 2-level structural hashing on `And`, `Xor`, and `Ite`
//! - GF(2) linear XOR-cone canonicalization (automatic associative/commutative
//!   cancellation for CRC / base32 / hex / SIMD parity trees)
//! - Incremental Tseitin CNF lowering with ITE consensus clauses
//! - Built-in FRAIG / SAT-sweeping (`sweep_and_solve`) with 256-bit parallel random
//!   simulation, bottom-up short-conflict equivalence proving, and counterexample refinement.

use std::collections::HashMap;
use std::time::Instant;

use crate::sat::{Lit, SatSolver, SolveStatus};

const MAX_XOR_CONE_LEAVES: usize = 512;

/// Compact boolean signal: `node = raw >> 1`, `inv = (raw & 1) != 0`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Signal(pub u32);

impl Signal {
    pub const FALSE: Signal = Signal(0);
    pub const TRUE: Signal = Signal(1);

    #[inline]
    pub const fn from_node(node: usize, inv: bool) -> Self {
        Signal(((node as u32) << 1) | (inv as u32))
    }

    #[inline]
    pub const fn node(self) -> usize {
        (self.0 >> 1) as usize
    }

    #[inline]
    pub const fn is_inv(self) -> bool {
        (self.0 & 1) != 0
    }

    #[inline]
    pub const fn inv(self) -> Self {
        Signal(self.0 ^ 1)
    }

    #[inline]
    pub const fn apply_inv(self, flip: bool) -> Self {
        if flip { self.inv() } else { self }
    }

    #[inline]
    pub const fn is_const(self) -> bool {
        self.0 <= 1
    }

    #[inline]
    pub const fn const_bool(self) -> Option<bool> {
        match self.0 {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    #[inline]
    pub const fn from_bool(b: bool) -> Self {
        if b { Self::TRUE } else { Self::FALSE }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Gate {
    ConstFalse,
    Input(u32),
    And(Signal, Signal),
    Xor(Signal, Signal),
    Ite(Signal, Signal, Signal),
}

pub struct Circuit {
    nodes: Vec<Gate>,
    and_table: HashMap<(Signal, Signal), u32>,
    xor_table: HashMap<(Signal, Signal), u32>,
    ite_table: HashMap<(Signal, Signal, Signal), u32>,
    /// GF(2) sorted leaf sets for linear XOR cones (up to `MAX_XOR_CONE_LEAVES`).
    xor_cones: Vec<Option<Vec<u32>>>,
    xor_cone_table: HashMap<Vec<u32>, u32>,
    num_inputs: u32,
}

impl Circuit {
    pub fn new() -> Self {
        Self {
            nodes: vec![Gate::ConstFalse],
            and_table: HashMap::new(),
            xor_table: HashMap::new(),
            ite_table: HashMap::new(),
            xor_cones: vec![None],
            xor_cone_table: HashMap::new(),
            num_inputs: 0,
        }
    }

    pub fn num_nodes(&self) -> usize {
        self.nodes.len()
    }

    pub fn num_inputs(&self) -> u32 {
        self.num_inputs
    }

    fn push_gate(&mut self, g: Gate, cone: Option<Vec<u32>>) -> u32 {
        let idx = self.nodes.len() as u32;
        self.nodes.push(g);
        self.xor_cones.push(cone);
        idx
    }

    pub fn new_input(&mut self) -> Signal {
        let id = self.num_inputs;
        self.num_inputs += 1;
        let idx = self.push_gate(Gate::Input(id), None);
        Signal::from_node(idx as usize, false)
    }

    pub fn new_input_with_id(&mut self, id: u32) -> Signal {
        if id >= self.num_inputs {
            self.num_inputs = id + 1;
        }
        let idx = self.push_gate(Gate::Input(id), None);
        Signal::from_node(idx as usize, false)
    }

    #[inline]
    pub fn gate(&self, node: usize) -> Gate {
        self.nodes[node]
    }

    /// Hash-consed 2-input AND with 2-level structural simplification.
    pub fn and(&mut self, mut a: Signal, mut b: Signal) -> Signal {
        if a == Signal::FALSE || b == Signal::FALSE {
            return Signal::FALSE;
        }
        if a == Signal::TRUE {
            return b;
        }
        if b == Signal::TRUE {
            return a;
        }
        if a == b {
            return a;
        }
        if a == b.inv() {
            return Signal::FALSE;
        }
        if a.0 > b.0 {
            std::mem::swap(&mut a, &mut b);
        }

        if !a.is_inv() {
            if let Gate::And(a1, a2) = self.nodes[a.node()] {
                if a1 == b || a2 == b {
                    return a;
                }
                if a1 == b.inv() || a2 == b.inv() {
                    return Signal::FALSE;
                }
            }
        }
        if !b.is_inv() {
            if let Gate::And(b1, b2) = self.nodes[b.node()] {
                if b1 == a || b2 == a {
                    return b;
                }
                if b1 == a.inv() || b2 == a.inv() {
                    return Signal::FALSE;
                }
            }
        }

        // De Morgan MUX / ITE canonicalization:
        // `!(c & x) & !(!c & y)` == `ite(c, !x, !y)` (so `(c & x) | (!c & y)` == `ite(c, x, y)`!).
        if a.is_inv() && b.is_inv() {
            if let (Gate::And(a1, a2), Gate::And(b1, b2)) =
                (self.nodes[a.node()], self.nodes[b.node()])
            {
                if a1 == b1.inv() {
                    return self.ite(a1, a2.inv(), b2.inv());
                }
                if a1 == b2.inv() {
                    return self.ite(a1, a2.inv(), b1.inv());
                }
                if a2 == b1.inv() {
                    return self.ite(a2, a1.inv(), b2.inv());
                }
                if a2 == b2.inv() {
                    return self.ite(a2, a1.inv(), b1.inv());
                }
            }
        }

        if let Some(&idx) = self.and_table.get(&(a, b)) {
            return Signal::from_node(idx as usize, false);
        }
        let idx = self.push_gate(Gate::And(a, b), None);
        self.and_table.insert((a, b), idx);
        Signal::from_node(idx as usize, false)
    }

    #[inline]
    pub fn or(&mut self, a: Signal, b: Signal) -> Signal {
        self.and(a.inv(), b.inv()).inv()
    }

    /// Build a raw 2-input hash-consed XOR gate (assumes non-inverted `na < nb`).
    fn xor_raw(&mut self, mut na: Signal, mut nb: Signal, cone: Option<Vec<u32>>) -> Signal {
        if na.0 > nb.0 {
            std::mem::swap(&mut na, &mut nb);
        }
        if let Some(&idx) = self.xor_table.get(&(na, nb)) {
            if self.xor_cones[idx as usize].is_none() && cone.is_some() {
                self.xor_cones[idx as usize] = cone;
            }
            return Signal::from_node(idx as usize, false);
        }
        let idx = self.push_gate(Gate::Xor(na, nb), cone);
        self.xor_table.insert((na, nb), idx);
        Signal::from_node(idx as usize, false)
    }

    /// Hash-consed 2-input XOR with GF(2) linear XOR-cone canonicalization.
    /// Automatically cancels duplicate parity terms across arbitrary tree shapes in O(k)!
    pub fn xor(&mut self, a: Signal, b: Signal) -> Signal {
        if a == Signal::FALSE {
            return b;
        }
        if b == Signal::FALSE {
            return a;
        }
        if a == Signal::TRUE {
            return b.inv();
        }
        if b == Signal::TRUE {
            return a.inv();
        }
        if a == b {
            return Signal::FALSE;
        }
        if a == b.inv() {
            return Signal::TRUE;
        }

        let flip = a.is_inv() ^ b.is_inv();
        let a_node = a.node();
        let b_node = b.node();
        let na = Signal::from_node(a_node, false);
        let nb = Signal::from_node(b_node, false);

        // XOR-blend MUX canonicalization:
        // `x ^ (m & (x ^ y))` == `ite(m, y, x)` (exact bitwise blend identity).
        if let Some((m, y_eff, x_sig)) = self
            .match_xor_blend(na, nb)
            .or_else(|| self.match_xor_blend(nb, na))
        {
            return self.ite(m, y_eff, x_sig).apply_inv(flip);
        }

        // Fast GF(2) symmetric-difference merge when either operand is a tracked XOR cone
        // (or both are singletons forming a 2-leaf cone).
        let a_single = [a_node as u32];
        let b_single = [b_node as u32];
        let a_leaves: &[u32] = match &self.xor_cones[a_node] {
            Some(v) => v.as_slice(),
            None => &a_single,
        };
        let b_leaves: &[u32] = match &self.xor_cones[b_node] {
            Some(v) => v.as_slice(),
            None => &b_single,
        };

        if a_leaves.len() + b_leaves.len() <= MAX_XOR_CONE_LEAVES {
            let merged = xor_sym_diff(a_leaves, b_leaves);
            let res = match merged.len() {
                0 => Signal::FALSE,
                1 => Signal::from_node(merged[0] as usize, false),
                _ => {
                    if let Some(&idx) = self.xor_cone_table.get(&merged) {
                        Signal::from_node(idx as usize, false)
                    } else {
                        let sig = self.xor_raw(na, nb, Some(merged.clone()));
                        self.xor_cone_table.insert(merged, sig.node() as u32);
                        sig
                    }
                }
            };
            return res.apply_inv(flip);
        }

        self.xor_raw(na, nb, None).apply_inv(flip)
    }

    #[inline]
    pub fn iff(&mut self, a: Signal, b: Signal) -> Signal {
        self.xor(a, b).inv()
    }

    #[inline]
    fn match_xor_blend(&self, x_sig: Signal, rhs_sig: Signal) -> Option<(Signal, Signal, Signal)> {
        if let Gate::And(u, v) = self.nodes[rhs_sig.node()] {
            for (m, xor_s) in [(u, v), (v, u)] {
                if let Gate::Xor(p, q) = self.nodes[xor_s.node()] {
                    if p == x_sig {
                        return Some((m, q.apply_inv(xor_s.is_inv()), x_sig));
                    }
                    if q == x_sig {
                        return Some((m, p.apply_inv(xor_s.is_inv()), x_sig));
                    }
                }
            }
        }
        None
    }

    /// Hash-consed If-Then-Else: `if c { t } else { e }`.
    pub fn ite(&mut self, mut c: Signal, mut t: Signal, mut e: Signal) -> Signal {
        if c == Signal::TRUE {
            return t;
        }
        if c == Signal::FALSE {
            return e;
        }
        if t == e {
            return t;
        }
        if t == Signal::TRUE && e == Signal::FALSE {
            return c;
        }
        if t == Signal::FALSE && e == Signal::TRUE {
            return c.inv();
        }
        if t == Signal::TRUE {
            return self.or(c, e);
        }
        if t == Signal::FALSE {
            return self.and(c.inv(), e);
        }
        if e == Signal::TRUE {
            return self.or(c.inv(), t);
        }
        if e == Signal::FALSE {
            return self.and(c, t);
        }
        if t == e.inv() {
            return self.iff(c, t);
        }
        if c == t {
            return self.or(c, e);
        }
        if c == e {
            return self.and(c, t);
        }
        if c == t.inv() {
            return self.and(c.inv(), e);
        }
        if c == e.inv() {
            return self.or(c.inv(), t);
        }

        if c.is_inv() {
            c = c.inv();
            std::mem::swap(&mut t, &mut e);
        }

        // 1-level cofactor simplification for nested x86 PSHUFB / VPBLENDVB / CMOV mux trees:
        // Inside `t`, `c == TRUE`; inside `e`, `c == FALSE`.
        t = self.cofactor_under(t, c, true);
        e = self.cofactor_under(e, c, false);

        // Re-check trivial collapses after cofactoring!
        if t == e {
            return t;
        }
        if t == Signal::TRUE && e == Signal::FALSE {
            return c;
        }
        if t == Signal::FALSE && e == Signal::TRUE {
            return c.inv();
        }
        if t == Signal::TRUE {
            return self.or(c, e);
        }
        if t == Signal::FALSE {
            return self.and(c.inv(), e);
        }
        if e == Signal::TRUE {
            return self.or(c.inv(), t);
        }
        if e == Signal::FALSE {
            return self.and(c, t);
        }
        if t == e.inv() {
            return self.iff(c, t);
        }

        let flip = t.is_inv();
        if flip {
            t = t.inv();
            e = e.inv();
        }

        let res = if let Some(&idx) = self.ite_table.get(&(c, t, e)) {
            Signal::from_node(idx as usize, false)
        } else {
            let idx = self.push_gate(Gate::Ite(c, t, e), None);
            self.ite_table.insert((c, t, e), idx);
            Signal::from_node(idx as usize, false)
        };
        res.apply_inv(flip)
    }

    /// Cheap O(1) 1-level cofactoring of `s` assuming non-inverted `cond == val`.
    fn cofactor_under(&self, s: Signal, cond: Signal, val: bool) -> Signal {
        if s.is_const() {
            return s;
        }
        if s == cond {
            return Signal::from_bool(val);
        }
        if s == cond.inv() {
            return Signal::from_bool(!val);
        }
        let inv = s.is_inv();
        match self.nodes[s.node()] {
            Gate::Ite(ic, it, ie) if ic == cond => {
                let picked = if val { it } else { ie };
                picked.apply_inv(inv)
            }
            Gate::And(a, b) => {
                let true_sig = if val { cond } else { cond.inv() };
                let false_sig = true_sig.inv();
                if a == false_sig || b == false_sig {
                    Signal::from_bool(inv)
                } else if a == true_sig {
                    b.apply_inv(inv)
                } else if b == true_sig {
                    a.apply_inv(inv)
                } else {
                    s
                }
            }
            _ => s,
        }
    }

    pub fn half_adder(&mut self, a: Signal, b: Signal) -> (Signal, Signal) {
        let sum = self.xor(a, b);
        let carry = self.and(a, b);
        (sum, carry)
    }

    /// Canonical hash-consed 3-input majority (`(a & b) | (a & c) | (b & c)`).
    /// Sorting inputs by Signal ID guarantees `bv_uge`, `bv_ult`, `bv_add`, and `bv_sub`
    /// structurally share identical ripple-carry / borrow chains (e.g. Rust `saturating_sub`).
    pub fn majority3(&mut self, mut a: Signal, mut b: Signal, mut c: Signal) -> Signal {
        if a.0 > b.0 {
            std::mem::swap(&mut a, &mut b);
        }
        if b.0 > c.0 {
            std::mem::swap(&mut b, &mut c);
        }
        if a.0 > b.0 {
            std::mem::swap(&mut a, &mut b);
        }
        let ab_xor = self.xor(a, b);
        self.ite(ab_xor, c, a)
    }

    pub fn full_adder(&mut self, mut a: Signal, mut b: Signal, mut cin: Signal) -> (Signal, Signal) {
        if a.0 > b.0 {
            std::mem::swap(&mut a, &mut b);
        }
        if b.0 > cin.0 {
            std::mem::swap(&mut b, &mut cin);
        }
        if a.0 > b.0 {
            std::mem::swap(&mut a, &mut b);
        }
        let ab_xor = self.xor(a, b);
        let sum = self.xor(ab_xor, cin);
        let carry = self.ite(ab_xor, cin, a);
        (sum, carry)
    }

    pub fn and_many(&mut self, sigs: &[Signal]) -> Signal {
        let mut acc = Signal::TRUE;
        for &s in sigs {
            acc = self.and(acc, s);
            if acc == Signal::FALSE {
                return Signal::FALSE;
            }
        }
        acc
    }

    pub fn or_many(&mut self, sigs: &[Signal]) -> Signal {
        let mut acc = Signal::FALSE;
        for &s in sigs {
            acc = self.or(acc, s);
            if acc == Signal::TRUE {
                return Signal::TRUE;
            }
        }
        acc
    }

    /// Collect all nodes reachable from `roots` in topological order (children before parents).
    pub fn reachable_topo(&self, roots: &[Signal]) -> Vec<usize> {
        let mut state: Vec<u8> = vec![0; self.nodes.len()];
        let mut order: Vec<usize> = Vec::new();
        let mut stack: Vec<(usize, bool)> = Vec::new();

        for &r in roots {
            let rn = r.node();
            if state[rn] == 0 {
                stack.push((rn, false));
            }
            while let Some((n, visited)) = stack.pop() {
                if visited {
                    if state[n] != 2 {
                        state[n] = 2;
                        order.push(n);
                    }
                    continue;
                }
                if state[n] != 0 {
                    continue;
                }
                state[n] = 1;
                stack.push((n, true));
                match self.nodes[n] {
                    Gate::ConstFalse | Gate::Input(_) => {}
                    Gate::And(a, b) | Gate::Xor(a, b) => {
                        if state[a.node()] == 0 {
                            stack.push((a.node(), false));
                        }
                        if state[b.node()] == 0 {
                            stack.push((b.node(), false));
                        }
                    }
                    Gate::Ite(c, t, e) => {
                        if state[c.node()] == 0 {
                            stack.push((c.node(), false));
                        }
                        if state[t.node()] == 0 {
                            stack.push((t.node(), false));
                        }
                        if state[e.node()] == 0 {
                            stack.push((e.node(), false));
                        }
                    }
                }
            }
        }
        order
    }
}

/// Symmetric difference of two sorted `u32` slices (exact GF(2) sum cancellation).
fn xor_sym_diff(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => {
                out.push(a[i]);
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                out.push(b[j]);
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                // x ^ x == 0: cancel both!
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}

/// Result of FRAIG / SAT-sweeping + solving a set of root assertions on a `Circuit`.
pub struct FraigSolveResult {
    pub status: SolveStatus,
    pub merges: usize,
    pub const_merges: usize,
    pub sat_checks: usize,
    /// Input ID -> boolean assignment (populated only when `status == SolveStatus::Sat`).
    pub input_model: Vec<bool>,
}

const SIM_WORDS: usize = 4; // 256 random patterns per node

/// FRAIG / SAT-sweeping solver (inspired by Berkeley ABC `cec`):
/// 1. 256-bit parallel random simulation over reachable cone to detect candidate equivalent nodes.
/// 2. Bottom-up structural rebuilding + short-conflict incremental SAT equivalence proving.
/// 3. Counterexample refinement (1-bit simulation update on every SAT split) to refine buckets.
/// 4. Final solve on the collapsed swept roots reusing all proved internal equivalence lemmas!
pub fn fraig_sweep_and_solve(
    orig: &Circuit,
    roots: &[Signal],
    deadline: Option<Instant>,
    enable_fraig: bool,
) -> FraigSolveResult {
    fraig_sweep_and_solve_ex(orig, roots, deadline, enable_fraig, 0, true, false)
}

pub fn fraig_sweep_and_solve_ex(
    orig: &Circuit,
    roots: &[Signal],
    deadline: Option<Instant>,
    enable_fraig: bool,
    max_threads_opt: usize,
    allow_early_sat_probe: bool,
    high_fraig_budget: bool,
) -> FraigSolveResult {
    // Trivial constant checks on roots.
    for &r in roots {
        if r == Signal::FALSE {
            return FraigSolveResult {
                status: SolveStatus::Unsat,
                merges: 0,
                const_merges: 0,
                sat_checks: 0,
                input_model: Vec::new(),
            };
        }
    }

    let order = orig.reachable_topo(roots);
    let num_inputs = orig.num_inputs() as usize;

    // --- Stage 0: Exact 256-bit Bit-Sliced Exhaustive Evaluator for Tiny Input Domains (<= 24 bits) ---
    // Proves exact UNSAT or finds an exact SAT model with ZERO SAT conflicts for narrow-input
    // bit-vector miters (e.g. 16-bit magic division in <0.1ms, 3x8-bit YCbCr in ~5-15ms)!
    if let Some(res) = try_exhaustive_eval_256(orig, roots, &order, deadline, max_threads_opt) {
        return res;
    }

    // Small circuit fast path: skip FRAIG overhead and solve directly.
    if !enable_fraig || order.len() < 96 {
        if order.len() >= 96 {
            let sim = simulate_circuit_256(orig, &order);
            if let Some(input_model) = fast_sim_extract_model(orig, &order, roots, &sim) {
                return FraigSolveResult {
                    status: SolveStatus::Sat,
                    merges: 0,
                    const_merges: 0,
                    sat_checks: 0,
                    input_model,
                };
            }
        }
        let mut sat = SatSolver::new();
        let mut lowerer = TseitinLowerer::new(&mut sat);
        for &r in roots {
            if r == Signal::TRUE {
                continue;
            }
            let lit = lowerer.lower(orig, &mut sat, r);
            sat.add_unit(lit);
        }
        let status = sat.solve_with_assumptions_deadline(&[], None, deadline);
        let input_model = if status == SolveStatus::Sat {
            extract_input_model(orig, &order, &lowerer, &sat, num_inputs)
        } else {
            Vec::new()
        };
        return FraigSolveResult {
            status,
            merges: 0,
            const_merges: 0,
            sat_checks: 0,
            input_model,
        };
    }

    // --- Stage 1: 256-bit parallel simulation (word 0 includes x86-64 edge patterns!) ---
    let n_orig = orig.num_nodes();
    let sim = simulate_circuit_256(orig, &order);

    // Fast-SAT early exit: if ANY of the 256 simulated patterns satisfies ALL roots,
    // we already have an exact, verified SAT model in microseconds!
    if let Some(input_model) = fast_sim_extract_model(orig, &order, roots, &sim) {
        return FraigSolveResult {
            status: SolveStatus::Sat,
            merges: 0,
            const_merges: 0,
            sat_checks: 0,
            input_model,
        };
    }

    // --- Stage 1b: Early Cheap CDCL Probe (<= 300 conflicts / <= 2 ms) ---
    // Catches easy single-cone SAT counterexamples (like `yazi::decode_trees`) and easy UNSAT
    // contracts before spending hundreds of milliseconds in FRAIG sweeping!
    if allow_early_sat_probe && order.len() <= 30_000 {
        let now = Instant::now();
        let probe_dl = Some(match deadline {
            Some(dl) => dl.min(now + std::time::Duration::from_millis(2)),
            None => now + std::time::Duration::from_millis(2),
        });
        let mut probe_sat = SatSolver::new();
        let mut probe_low = TseitinLowerer::new(&mut probe_sat);
        let mut root_ok = true;
        for &r in roots {
            if r == Signal::TRUE {
                continue;
            }
            let lit = probe_low.lower(orig, &mut probe_sat, r);
            if !probe_sat.add_unit(lit) {
                root_ok = false;
                break;
            }
        }
        if !root_ok {
            return FraigSolveResult {
                status: SolveStatus::Unsat,
                merges: 0,
                const_merges: 0,
                sat_checks: 0,
                input_model: Vec::new(),
            };
        }
        match probe_sat.solve_with_assumptions_deadline(&[], Some(300), probe_dl) {
            SolveStatus::Sat => {
                let input_model =
                    extract_input_model(orig, &order, &probe_low, &probe_sat, num_inputs);
                return FraigSolveResult {
                    status: SolveStatus::Sat,
                    merges: 0,
                    const_merges: 0,
                    sat_checks: 0,
                    input_model,
                };
            }
            SolveStatus::Unsat => {
                return FraigSolveResult {
                    status: SolveStatus::Unsat,
                    merges: 0,
                    const_merges: 0,
                    sat_checks: 0,
                    input_model: Vec::new(),
                };
            }
            SolveStatus::Unknown => {}
        }
    }

    // Count bucket sizes so we only attempt SAT sweeping on signatures that actually collide
    // (or look constant)! Unique simulation signatures need ZERO SAT checks!
    let mut norm_sig_counts: HashMap<[u64; SIM_WORDS], u32> = HashMap::with_capacity(order.len());
    for &node in &order {
        if matches!(orig.gate(node), Gate::ConstFalse | Gate::Input(_)) {
            continue;
        }
        let norm = normalize_sim(sim[node]).0;
        *norm_sig_counts.entry(norm).or_insert(0) += 1;
    }

    // --- Stage 2: Bottom-up FRAIG Sweeping ---
    let mut swept = Circuit::new();
    let mut sat = SatSolver::new();
    let mut lowerer = TseitinLowerer::new(&mut sat);

    // Map original node -> proven-equivalent signal in `swept`.
    let mut repr: Vec<Signal> = vec![Signal::FALSE; n_orig];
    // Map input_id -> signal in `swept` (so we can read SAT models cleanly).
    let mut swept_input_sig: Vec<Option<Signal>> = vec![None; num_inputs];

    // Refinement bit-vector (up to 64 counterexamples discovered during sweeping).
    let mut refine_bits: Vec<u64> = vec![0u64; n_orig];
    let mut refine_count: u32 = 0;

    // Map normalized signature -> list of proven-distinct `(swept_sig, raw_sim_flip, orig_node)` reps.
    let mut buckets: HashMap<[u64; SIM_WORDS], Vec<(Signal, bool, usize)>> = HashMap::new();

    let mut merges = 0usize;
    let mut const_merges = 0usize;
    let mut sat_checks = 0usize;
    let fraig_conflict_limit: u64 = if order.len() < 400 { 24 } else { 32 };
    let max_fraig_sat_checks: usize = if high_fraig_budget && order.len() >= 2_000 {
        12_000
    } else {
        2_500
    };
    // Cap total sweeping time (lifted for large multiplier-free 128-bit `bvadd`+`ite` chains
    // so multi-stage saturating lanes finish sweeping instead of aborting halfway!).
    let sweep_deadline = {
        let now = Instant::now();
        let (max_sweep, frac) = if high_fraig_budget && order.len() >= 2_000 {
            (std::time::Duration::from_millis(1_200), 0.45f32)
        } else {
            (std::time::Duration::from_millis(350), 0.20f32)
        };
        match deadline {
            Some(dl) => {
                let rem = dl.saturating_duration_since(now);
                Some(now + rem.mul_f32(frac).min(max_sweep))
            }
            None => Some(now + max_sweep),
        }
    };
    let mut sweep_aborted = false;

    let mut focus_vars: Vec<usize> = Vec::with_capacity(32);
    let mut focus_queue: Vec<usize> = Vec::with_capacity(32);

    for (pos, &node) in order.iter().enumerate() {
        let cur_sig = match orig.gate(node) {
            Gate::ConstFalse => Signal::FALSE,
            Gate::Input(id) => {
                let s = swept.new_input_with_id(id);
                if (id as usize) < swept_input_sig.len() {
                    swept_input_sig[id as usize] = Some(s);
                }
                repr[node] = s;
                // Seed inputs into buckets so gates equivalent to an input can merge into it!
                let (ns, nf) = normalize_sim(sim[node]);
                if norm_sig_counts.get(&ns).copied().unwrap_or(0) > 0 {
                    buckets.entry(ns).or_default().push((s, nf, node));
                }
                continue;
            }
            Gate::And(a, b) => {
                let ra = repr[a.node()].apply_inv(a.is_inv());
                let rb = repr[b.node()].apply_inv(b.is_inv());
                swept.and(ra, rb)
            }
            Gate::Xor(a, b) => {
                let ra = repr[a.node()].apply_inv(a.is_inv());
                let rb = repr[b.node()].apply_inv(b.is_inv());
                swept.xor(ra, rb)
            }
            Gate::Ite(c, t, e) => {
                let rc = repr[c.node()].apply_inv(c.is_inv());
                let rt = repr[t.node()].apply_inv(t.is_inv());
                let re = repr[e.node()].apply_inv(e.is_inv());
                swept.ite(rc, rt, re)
            }
        };

        if cur_sig.is_const() {
            repr[node] = cur_sig;
            continue;
        }

        if !sweep_aborted {
            if sat_checks >= max_fraig_sat_checks {
                sweep_aborted = true;
            } else if let Some(sdl) = sweep_deadline {
                if (pos & 31) == 0 && Instant::now() >= sdl {
                    sweep_aborted = true;
                }
            }
        }

        let (norm_s, cur_flip) = normalize_sim(sim[node]);
        let count = norm_sig_counts.get(&norm_s).copied().unwrap_or(0);
        let looks_const = norm_s == [0u64; SIM_WORDS];

        if sweep_aborted || (!looks_const && count < 2 && !buckets.contains_key(&norm_s)) {
            repr[node] = cur_sig;
            continue;
        }

        let mut merged_into: Option<Signal> = None;

        // 2a. Check constant equivalence if simulation was all-0 / all-1!
        if looks_const {
            let expected_const = Signal::from_bool(cur_flip);
            let expected_ref = if cur_flip {
                mask_n_bits(refine_count)
            } else {
                0
            };
            if refine_bits[node] == expected_ref {
                let check_sig = if cur_flip { cur_sig.inv() } else { cur_sig };
                let check_lit = lowerer.lower(&swept, &mut sat, check_sig);
                collect_local_cone_vars(
                    &swept,
                    &lowerer,
                    check_sig,
                    24,
                    &mut focus_queue,
                    &mut focus_vars,
                );
                sat.focus_vars(&focus_vars);
                sat_checks += 1;
                match sat.solve_with_assumptions_deadline(
                    &[check_lit],
                    Some(fraig_conflict_limit),
                    sweep_deadline,
                ) {
                    SolveStatus::Unsat => {
                        // Proven constant!
                        sat.add_unit(check_lit.neg());
                        merged_into = Some(expected_const);
                        const_merges += 1;
                    }
                    SolveStatus::Sat => {
                        if refine_count < 64 {
                            simulate_cex_bit(
                                orig,
                                &order,
                                &swept_input_sig,
                                &lowerer,
                                &sat,
                                &mut refine_bits,
                                refine_count,
                            );
                            refine_count += 1;
                        }
                    }
                    SolveStatus::Unknown => {}
                }
            }
        }

        // 2b. Check candidate representatives in the same simulation bucket.
        if merged_into.is_none() {
            if let Some(reps) = buckets.get(&norm_s) {
                for &(rep_sig, rep_flip, rep_orig_node) in reps {
                    let rel_flip = cur_flip ^ rep_flip;
                    let target_sig = rep_sig.apply_inv(rel_flip);
                    if target_sig == cur_sig {
                        merged_into = Some(target_sig);
                        break;
                    }
                    // Fast refinement filter: skip if any prior counterexample distinguished them!
                    let ref_mask = mask_n_bits(refine_count);
                    let rep_rb = if rel_flip {
                        (!refine_bits[rep_orig_node]) & ref_mask
                    } else {
                        refine_bits[rep_orig_node] & ref_mask
                    };
                    if (refine_bits[node] & ref_mask) != rep_rb {
                        continue;
                    }

                    // Micro-SAT miter check: is `cur_sig != target_sig` satisfiable?
                    let diff_sig = swept.xor(cur_sig, target_sig);
                    if diff_sig == Signal::FALSE {
                        merged_into = Some(target_sig);
                        merges += 1;
                        break;
                    }
                    if diff_sig == Signal::TRUE {
                        continue;
                    }
                    let diff_lit = lowerer.lower(&swept, &mut sat, diff_sig);
                    collect_local_cone_vars(
                        &swept,
                        &lowerer,
                        diff_sig,
                        24,
                        &mut focus_queue,
                        &mut focus_vars,
                    );
                    sat.focus_vars(&focus_vars);
                    sat_checks += 1;
                    match sat.solve_with_assumptions_deadline(
                        &[diff_lit],
                        Some(fraig_conflict_limit),
                        sweep_deadline,
                    ) {
                        SolveStatus::Unsat => {
                            // Proven equivalent! Permanently assert `!diff_lit` as lemma.
                            sat.add_unit(diff_lit.neg());
                            merged_into = Some(target_sig);
                            merges += 1;
                            break;
                        }
                        SolveStatus::Sat => {
                            if refine_count < 64 {
                                simulate_cex_bit(
                                    orig,
                                    &order,
                                    &swept_input_sig,
                                    &lowerer,
                                    &sat,
                                    &mut refine_bits,
                                    refine_count,
                                );
                                refine_count += 1;
                            }
                        }
                        SolveStatus::Unknown => {}
                    }
                }
            }
        }

        match merged_into {
            Some(m) => {
                repr[node] = m;
            }
            None => {
                repr[node] = cur_sig;
                if count >= 2 || looks_const {
                    let entry = buckets.entry(norm_s).or_default();
                    if entry.len() < 8 {
                        entry.push((cur_sig, cur_flip, node));
                    }
                }
            }
        }
    }

    // --- Stage 3: Final Solve on Collapsed Swept Roots ---
    for &r in roots {
        let swept_r = repr[r.node()].apply_inv(r.is_inv());
        if swept_r == Signal::FALSE {
            return FraigSolveResult {
                status: SolveStatus::Unsat,
                merges,
                const_merges,
                sat_checks,
                input_model: Vec::new(),
            };
        }
        if swept_r == Signal::TRUE {
            continue;
        }
        let lit = lowerer.lower(&swept, &mut sat, swept_r);
        if !sat.add_unit(lit) {
            return FraigSolveResult {
                status: SolveStatus::Unsat,
                merges,
                const_merges,
                sat_checks,
                input_model: Vec::new(),
            };
        }
    }

    let status = sat.solve_with_assumptions_deadline(&[], None, deadline);
    let input_model = if status == SolveStatus::Sat {
        let mut model = vec![false; num_inputs];
        for (id, sig_opt) in swept_input_sig.iter().enumerate() {
            if let Some(sig) = *sig_opt {
                if let Some(lit) = lowerer.try_cached_lit(sig) {
                    model[id] = sat.lit_val(lit) == 1;
                }
            }
        }
        model
    } else {
        Vec::new()
    };

    FraigSolveResult {
        status,
        merges,
        const_merges,
        sat_checks,
        input_model,
    }
}

/// x86-64 SIMD Cone-of-Influence (COI) Parallel Miter Decomposition:
///
/// Flattens top-level conjunctions into `preconditions`, detects top-level output
/// miter disjunctions (`(distinct old_vec new_vec)` = `or(d_0, ..., d_{m-1})`),
/// runs a single 256-pattern x86-edge simulation fast-SAT check on the full miter,
/// and partitions `d_0..d_{m-1}` into disjoint input-cone lane clusters solved in
/// parallel across CPU cores!
pub fn coi_partition_and_solve(
    orig: &Circuit,
    roots: &[Signal],
    deadline: Option<Instant>,
    enable_fraig: bool,
) -> FraigSolveResult {
    coi_partition_and_solve_mt(orig, roots, deadline, enable_fraig, 0)
}

/// Same as `coi_partition_and_solve`, with explicit thread cap (`max_threads == 0` = auto up to 8;
/// `max_threads == 1` = sequential COI lane decomposition on the calling thread with zero spawns,
/// ideal when called from an outer multi-worker pool such as `UnUnDefined/pare`).
pub fn coi_partition_and_solve_mt(
    orig: &Circuit,
    roots: &[Signal],
    deadline: Option<Instant>,
    enable_fraig: bool,
    max_threads_opt: usize,
) -> FraigSolveResult {
    coi_partition_and_solve_opts(orig, roots, deadline, enable_fraig, max_threads_opt, false)
}

/// Same as `coi_partition_and_solve_mt`, with `high_fraig_budget` for large multiplier-free
/// 128-bit `bvadd`+`ite` chains.
pub fn coi_partition_and_solve_opts(
    orig: &Circuit,
    roots: &[Signal],
    deadline: Option<Instant>,
    enable_fraig: bool,
    max_threads_opt: usize,
    high_fraig_budget: bool,
) -> FraigSolveResult {
    // 1. Flatten top-level conjunctions.
    let mut conjuncts: Vec<Signal> = Vec::new();
    let mut stack: Vec<Signal> = roots.iter().rev().copied().collect();
    while let Some(s) = stack.pop() {
        if s == Signal::FALSE {
            return FraigSolveResult {
                status: SolveStatus::Unsat,
                merges: 0,
                const_merges: 0,
                sat_checks: 0,
                input_model: Vec::new(),
            };
        }
        if s == Signal::TRUE {
            continue;
        }
        if !s.is_inv() {
            if let Gate::And(a, b) = orig.gate(s.node()) {
                stack.push(b);
                stack.push(a);
                continue;
            }
        }
        conjuncts.push(s);
    }

    // 2. Find the largest top-level disjunction (`!And(a, b) == !a | !b`), typical of
    //    `(distinct old_ymm new_ymm)` or `(or (distinct r1_o r1_n) ...)`.
    let mut best_disj_idx: Option<usize> = None;
    let mut best_disj_terms: Vec<Signal> = Vec::new();
    for (idx, &c) in conjuncts.iter().enumerate() {
        let terms = flatten_or_tree(orig, c);
        if terms.len() > best_disj_terms.len() {
            best_disj_terms = terms;
            best_disj_idx = Some(idx);
        }
    }

    // Only partition when there is a meaningful multi-bit miter (>= 8 disjuncts).
    let Some(disj_idx) = best_disj_idx else {
        return fraig_sweep_and_solve_ex(
            orig,
            roots,
            deadline,
            enable_fraig,
            max_threads_opt,
            true,
            high_fraig_budget,
        );
    };
    if best_disj_terms.len() < 8 {
        return fraig_sweep_and_solve_ex(
            orig,
            roots,
            deadline,
            enable_fraig,
            max_threads_opt,
            true,
            high_fraig_budget,
        );
    }

    // If any disjunct is trivially TRUE, that disjunction is satisfied; solve remaining conjuncts.
    if best_disj_terms.contains(&Signal::TRUE) {
        let rem: Vec<Signal> = conjuncts
            .iter()
            .enumerate()
            .filter_map(|(i, &s)| if i != disj_idx { Some(s) } else { None })
            .collect();
        return fraig_sweep_and_solve_ex(
            orig,
            &rem,
            deadline,
            enable_fraig,
            max_threads_opt,
            true,
            high_fraig_budget,
        );
    }
    let diff_bits: Vec<Signal> = best_disj_terms
        .into_iter()
        .filter(|&s| s != Signal::FALSE)
        .collect();
    if diff_bits.is_empty() {
        return FraigSolveResult {
            status: SolveStatus::Unsat,
            merges: 0,
            const_merges: 0,
            sat_checks: 0,
            input_model: Vec::new(),
        };
    }

    let preconditions: Vec<Signal> = conjuncts
        .iter()
        .enumerate()
        .filter_map(|(i, &s)| if i != disj_idx { Some(s) } else { None })
        .collect();

    // 3. Fast x86-edge 256-pattern simulation check on full miter BEFORE partitioning!
    let full_order = orig.reachable_topo(roots);
    if let Some(model) = fast_sim_sat_check(orig, &full_order, roots) {
        return FraigSolveResult {
            status: SolveStatus::Sat,
            merges: 0,
            const_merges: 0,
            sat_checks: 0,
            input_model: model,
        };
    }

    // Tiny-domain exact exhaustive check on the full miter (e.g. 16b magic-div or 3x8b YCbCr)!
    if let Some(res) = try_exhaustive_eval_256(orig, roots, &full_order, deadline, max_threads_opt)
    {
        return res;
    }

    // Guard against heavy shared preconditions: if preconditions make up >20% of the full DAG,
    // duplicating & re-sweeping them across K sub-problems can cost more than solving once!
    if !preconditions.is_empty() {
        let pre_nodes = orig.reachable_topo(&preconditions).len();
        if pre_nodes * 5 > full_order.len() {
            return fraig_sweep_and_solve_ex(
                orig,
                roots,
                deadline,
                enable_fraig,
                max_threads_opt,
                true,
                high_fraig_budget,
            );
        }
    }

    // 4. Compute disjoint connected components of `diff_bits` by shared `Gate::Input` support!
    let n_bits = diff_bits.len();
    let mut parent: Vec<usize> = (0..n_bits).collect();
    fn find(p: &mut [usize], mut x: usize) -> usize {
        while p[x] != x {
            p[x] = p[p[x]];
            x = p[x];
        }
        x
    }
    fn union(p: &mut [usize], a: usize, b: usize) {
        let ra = find(p, a);
        let rb = find(p, b);
        if ra != rb {
            p[rb] = ra;
        }
    }

    let mut input_owner: HashMap<u32, usize> = HashMap::new();
    let mut visited: Vec<u32> = vec![0; orig.num_nodes()];
    let mut visit_stack: Vec<usize> = Vec::new();
    for (bi, &bit_sig) in diff_bits.iter().enumerate() {
        let stamp = (bi + 1) as u32;
        visit_stack.clear();
        visit_stack.push(bit_sig.node());
        while let Some(n) = visit_stack.pop() {
            if visited[n] == stamp {
                continue;
            }
            visited[n] = stamp;
            match orig.gate(n) {
                Gate::ConstFalse => {}
                Gate::Input(id) => {
                    if let Some(&prev) = input_owner.get(&id) {
                        union(&mut parent, prev, bi);
                    } else {
                        input_owner.insert(id, bi);
                    }
                }
                Gate::And(a, b) | Gate::Xor(a, b) => {
                    visit_stack.push(a.node());
                    visit_stack.push(b.node());
                }
                Gate::Ite(c, t, e) => {
                    visit_stack.push(c.node());
                    visit_stack.push(t.node());
                    visit_stack.push(e.node());
                }
            }
        }
    }

    let mut comp_map: HashMap<usize, Vec<Signal>> = HashMap::new();
    for (bi, &sig) in diff_bits.iter().enumerate() {
        let root_c = find(&mut parent, bi);
        comp_map.entry(root_c).or_default().push(sig);
    }

    // If all diff bits share one entangled input cone, solve directly with FRAIG.
    if comp_map.len() <= 1 {
        return fraig_sweep_and_solve_ex(
            orig,
            roots,
            deadline,
            enable_fraig,
            max_threads_opt,
            true,
            high_fraig_budget,
        );
    }

    let mut components: Vec<Vec<Signal>> = comp_map.into_values().collect();
    components.sort_by_key(Vec::len); // smallest lanes first!

    let auto_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(8);
    let max_threads = if max_threads_opt == 0 {
        auto_threads
    } else {
        max_threads_opt
    }
    .min(components.len())
    .max(1);

    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    let stop_flag = AtomicBool::new(false);

    // Zero-spawn sequential path when `max_threads == 1` (avoids thread oversubscription
    // inside multi-worker caller pools like `UnUnDefined/pare`, while keeping full COI speedup!).
    let results: Vec<FraigSolveResult> = if max_threads == 1 {
        let mut local = Vec::with_capacity(components.len());
        for comp in &components {
            let r = fraig_sweep_with_disjunction(
                orig,
                &preconditions,
                comp,
                deadline,
                enable_fraig,
                high_fraig_budget,
                &stop_flag,
            );
            let done = r.status != SolveStatus::Unsat;
            local.push(r);
            if done {
                break;
            }
        }
        local
    } else {
        let next_idx = AtomicUsize::new(0);
        std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(max_threads);
            for _ in 0..max_threads {
                let stop_ref = &stop_flag;
                let idx_ref = &next_idx;
                let comps_ref = &components;
                let pre_ref = &preconditions;
                handles.push(s.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        if stop_ref.load(Ordering::Relaxed) {
                            break;
                        }
                        let i = idx_ref.fetch_add(1, Ordering::Relaxed);
                        if i >= comps_ref.len() {
                            break;
                        }
                        let r = fraig_sweep_with_disjunction(
                            orig,
                            pre_ref,
                            &comps_ref[i],
                            deadline,
                            enable_fraig,
                            high_fraig_budget,
                            stop_ref,
                        );
                        if r.status != SolveStatus::Unsat {
                            stop_ref.store(true, Ordering::Relaxed);
                        }
                        local.push(r);
                    }
                    local
                }));
            }
            let mut all = Vec::with_capacity(components.len());
            for h in handles {
                all.extend(h.join().expect("COI lane worker panicked"));
            }
            all
        })
    };

    let mut total_merges = 0usize;
    let mut total_const = 0usize;
    let mut total_checks = 0usize;
    let mut saw_unknown = false;
    for r in results {
        total_merges += r.merges;
        total_const += r.const_merges;
        total_checks += r.sat_checks;
        if r.status == SolveStatus::Sat {
            return FraigSolveResult {
                status: SolveStatus::Sat,
                merges: total_merges,
                const_merges: total_const,
                sat_checks: total_checks,
                input_model: r.input_model,
            };
        }
        if r.status == SolveStatus::Unknown {
            saw_unknown = true;
        }
    }

    FraigSolveResult {
        status: if saw_unknown {
            SolveStatus::Unknown
        } else {
            SolveStatus::Unsat
        },
        merges: total_merges,
        const_merges: total_const,
        sat_checks: total_checks,
        input_model: Vec::new(),
    }
}

/// Flatten `!And(a, b) == !a | !b` chains into top-level disjunct signals.
fn flatten_or_tree(circuit: &Circuit, root: Signal) -> Vec<Signal> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(s) = stack.pop() {
        if s.is_inv() {
            if let Gate::And(a, b) = circuit.gate(s.node()) {
                stack.push(b.inv());
                stack.push(a.inv());
                continue;
            }
        }
        out.push(s);
    }
    out
}

/// Evaluate a signal's 256-bit simulation signature from the node simulation table.
#[inline]
pub fn eval_sig_sim(sim: &[[u64; 4]], s: Signal) -> [u64; 4] {
    let base = sim[s.node()];
    if s.is_inv() {
        [!base[0], !base[1], !base[2], !base[3]]
    } else {
        base
    }
}

/// Run 256-pattern parallel simulation (8 x86-64 boundary byte patterns + 248 random patterns)
/// over all nodes in topological order `order`.
pub fn simulate_circuit_256(orig: &Circuit, order: &[usize]) -> Vec<[u64; 4]> {
    let n_orig = orig.num_nodes();
    let mut sim: Vec<[u64; SIM_WORDS]> = vec![[0u64; SIM_WORDS]; n_orig];
    let mut rng_state: u64 = 0x243F_6A88_85A3_08D3;
    let mut next_u64 = || {
        rng_state = rng_state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = rng_state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };
    for &node in order {
        sim[node] = match orig.gate(node) {
            Gate::ConstFalse => [0u64; SIM_WORDS],
            Gate::Input(id) => {
                // Low 8 bits of word 0 hold x86-64 edge patterns:
                // 0x00, 0xFF, 0x80, 0x7F, 0x55, 0xAA, 0x0F, 0x01 per byte.
                let mut w0 = next_u64() & !0xFFu64;
                let bit_in_byte = (id & 7) as u32;
                w0 |= (1u64 << 1)
                    | (u64::from(bit_in_byte == 7) << 2)
                    | (u64::from(bit_in_byte != 7) << 3)
                    | (u64::from((bit_in_byte & 1) == 0) << 4)
                    | (u64::from((bit_in_byte & 1) == 1) << 5)
                    | (u64::from(bit_in_byte < 4) << 6)
                    | (u64::from(bit_in_byte == 0) << 7);
                [w0, next_u64(), next_u64(), next_u64()]
            }
            Gate::And(a, b) => {
                let va = eval_sig_sim(&sim, a);
                let vb = eval_sig_sim(&sim, b);
                [va[0] & vb[0], va[1] & vb[1], va[2] & vb[2], va[3] & vb[3]]
            }
            Gate::Xor(a, b) => {
                let va = eval_sig_sim(&sim, a);
                let vb = eval_sig_sim(&sim, b);
                [va[0] ^ vb[0], va[1] ^ vb[1], va[2] ^ vb[2], va[3] ^ vb[3]]
            }
            Gate::Ite(c, t, e) => {
                let vc = eval_sig_sim(&sim, c);
                let vt = eval_sig_sim(&sim, t);
                let ve = eval_sig_sim(&sim, e);
                [
                    (vc[0] & vt[0]) | (!vc[0] & ve[0]),
                    (vc[1] & vt[1]) | (!vc[1] & ve[1]),
                    (vc[2] & vt[2]) | (!vc[2] & ve[2]),
                    (vc[3] & vt[3]) | (!vc[3] & ve[3]),
                ]
            }
        };
    }
    sim
}

/// Fast `< 50 us` 256-pattern concrete random+edge simulation check on `(orig, roots)`.
/// Returns `Some(input_model)` if any of the 256 patterns satisfies ALL `roots`, else `None`.
pub fn try_fast_sim_sat(orig: &Circuit, roots: &[Signal]) -> Option<Vec<bool>> {
    if roots.is_empty() {
        return Some(vec![false; orig.num_inputs() as usize]);
    }
    if roots.iter().any(|&r| r == Signal::FALSE) {
        return None;
    }
    let order = orig.reachable_topo(roots);
    let sim = simulate_circuit_256(orig, &order);
    fast_sim_extract_model(orig, &order, roots, &sim)
}

/// Check if any of the 256 simulated patterns satisfies ALL `roots`, returning an exact input model.
fn fast_sim_extract_model(
    orig: &Circuit,
    order: &[usize],
    roots: &[Signal],
    sim: &[[u64; 4]],
) -> Option<Vec<bool>> {
    let num_inputs = orig.num_inputs() as usize;
    let mut all_sat = [!0u64; SIM_WORDS];
    for &r in roots {
        let vr = eval_sig_sim(sim, r);
        for w in 0..SIM_WORDS {
            all_sat[w] &= vr[w];
        }
    }
    for w in 0..SIM_WORDS {
        if all_sat[w] != 0 {
            let bit = all_sat[w].trailing_zeros();
            let mut input_model = vec![false; num_inputs];
            for &node in order {
                if let Gate::Input(id) = orig.gate(node) {
                    input_model[id as usize] = ((sim[node][w] >> bit) & 1) != 0;
                }
            }
            return Some(input_model);
        }
    }
    None
}

/// Run 256-pattern x86-edge simulation on `roots` and return an instant input model if SAT.
fn fast_sim_sat_check(orig: &Circuit, order: &[usize], roots: &[Signal]) -> Option<Vec<bool>> {
    let sim = simulate_circuit_256(orig, order);
    fast_sim_extract_model(orig, order, roots, &sim)
}

/// Solve `preconditions /\ (or disjuncts)` cleanly on a single thread by extracting ONLY
/// the cone of influence of `preconditions ∪ disjuncts` into a fresh mini-circuit and running FRAIG!
fn fraig_sweep_with_disjunction(
    orig: &Circuit,
    preconditions: &[Signal],
    disjuncts: &[Signal],
    deadline: Option<Instant>,
    enable_fraig: bool,
    high_fraig_budget: bool,
    stop_flag: &std::sync::atomic::AtomicBool,
) -> FraigSolveResult {
    if stop_flag.load(std::sync::atomic::Ordering::Relaxed) {
        return FraigSolveResult {
            status: SolveStatus::Unknown,
            merges: 0,
            const_merges: 0,
            sat_checks: 0,
            input_model: Vec::new(),
        };
    }
    let mut all_seeds = Vec::with_capacity(preconditions.len() + disjuncts.len());
    all_seeds.extend_from_slice(preconditions);
    all_seeds.extend_from_slice(disjuncts);
    let order = orig.reachable_topo(&all_seeds);

    let mut sub = Circuit::new();
    let mut map: HashMap<usize, Signal> = HashMap::with_capacity(order.len());
    map.insert(0, Signal::FALSE);
    for &n in &order {
        let s = match orig.gate(n) {
            Gate::ConstFalse => Signal::FALSE,
            Gate::Input(id) => sub.new_input_with_id(id),
            Gate::And(a, b) => {
                let ma = map[&a.node()].apply_inv(a.is_inv());
                let mb = map[&b.node()].apply_inv(b.is_inv());
                sub.and(ma, mb)
            }
            Gate::Xor(a, b) => {
                let ma = map[&a.node()].apply_inv(a.is_inv());
                let mb = map[&b.node()].apply_inv(b.is_inv());
                sub.xor(ma, mb)
            }
            Gate::Ite(c, t, e) => {
                let mc = map[&c.node()].apply_inv(c.is_inv());
                let mt = map[&t.node()].apply_inv(t.is_inv());
                let me = map[&e.node()].apply_inv(e.is_inv());
                sub.ite(mc, mt, me)
            }
        };
        map.insert(n, s);
    }

    let mut sub_roots: Vec<Signal> = preconditions
        .iter()
        .map(|&p| map[&p.node()].apply_inv(p.is_inv()))
        .collect();
    let sub_disj: Vec<Signal> = disjuncts
        .iter()
        .map(|&d| map[&d.node()].apply_inv(d.is_inv()))
        .collect();
    let disj_root = sub.or_many(&sub_disj);
    sub_roots.push(disj_root);

    let mut res = fraig_sweep_and_solve_ex(
        &sub,
        &sub_roots,
        deadline,
        enable_fraig,
        1,
        false,
        high_fraig_budget,
    );
    if res.status == SolveStatus::Sat && res.input_model.len() < orig.num_inputs() as usize {
        res.input_model.resize(orig.num_inputs() as usize, false);
    }
    res
}

/// Compact L1-cache-friendly gate instruction for 256-bit bit-sliced exhaustive evaluation.
/// Operands pack `(flat_idx << 1) | inv_bit` for branchless evaluation.
#[derive(Clone, Copy)]
enum FlatOp {
    And(u32, u32),
    Xor(u32, u32),
    Ite(u32, u32, u32),
}

const TT_MASKS_256: [[u64; 4]; 8] = [
    [0xAAAA_AAAA_AAAA_AAAA; 4],
    [0xCCCC_CCCC_CCCC_CCCC; 4],
    [0xF0F0_F0F0_F0F0_F0F0; 4],
    [0xFF00_FF00_FF00_FF00; 4],
    [0xFFFF_0000_FFFF_0000; 4],
    [0xFFFF_FFFF_0000_0000; 4],
    [0, u64::MAX, 0, u64::MAX],
    [0, 0, u64::MAX, u64::MAX],
];

#[inline(always)]
fn eval_flat_sig(vals: &[[u64; 4]], sig: u32) -> [u64; 4] {
    let v = vals[(sig >> 1) as usize];
    let m = 0u64.wrapping_sub((sig & 1) as u64);
    [v[0] ^ m, v[1] ^ m, v[2] ^ m, v[3] ^ m]
}

/// Exact 256-bit bit-sliced exhaustive evaluator over all `2^k` assignments of the `k` reachable
/// `Gate::Input` bits in `order` (`k <= 24`, bounded by gate-eval budget and wall-clock `deadline`).
///
/// Soundness:
/// - Evaluates every single one of the `2^k` Boolean input combinations exactly.
/// - Returns `Some(Sat)` with an exact verified input model immediately upon the first hitting lane.
/// - Returns `Some(Unsat)` ONLY if all `2^k` assignments were evaluated with zero hitting lanes.
/// - Returns `None` if `k > 24`, ops exceed budget, or `deadline` is reached (falls back to FRAIG/CDCL).
fn try_exhaustive_eval_256(
    orig: &Circuit,
    roots: &[Signal],
    order: &[usize],
    deadline: Option<Instant>,
    max_threads_opt: usize,
) -> Option<FraigSolveResult> {
    let mut input_nodes: Vec<(usize, u32)> = Vec::new();
    for &n in order {
        if let Gate::Input(id) = orig.gate(n) {
            input_nodes.push((n, id));
            if input_nodes.len() > 24 {
                return None;
            }
        }
    }
    let k = input_nodes.len();
    let hi_bits = k.saturating_sub(8);
    let n_batches: usize = 1usize << hi_bits;
    let num_gates = order.len().saturating_sub(k);
    // Always run for k <= 16 (<= 256 batches, < 0.5 ms); for 17..=24 cap total 256-bit ops
    // at 150M (~15–25 ms 1T / ~5 ms 4T) so 3×8-bit YCbCr miters run fast while giant DAGs skip.
    if k > 16 && n_batches.saturating_mul(num_gates.max(1)) > 150_000_000 {
        return None;
    }

    // Build compact flat-indexed circuit:
    //   slot 0          = ConstFalse
    //   slots 1..=k     = input_nodes[0..k]
    //   slots (k+1)..   = FlatOp gates in topological order
    let mut node_to_slot: Vec<u32> = vec![0; orig.num_nodes()];
    for (idx, &(orig_node, _)) in input_nodes.iter().enumerate() {
        node_to_slot[orig_node] = (idx + 1) as u32;
    }
    let mut ops: Vec<FlatOp> = Vec::with_capacity(num_gates);
    let pack = |s: Signal, map: &[u32]| -> u32 { (map[s.node()] << 1) | (s.is_inv() as u32) };
    for &n in order {
        match orig.gate(n) {
            Gate::ConstFalse | Gate::Input(_) => {}
            Gate::And(a, b) => {
                let slot = (k + 1 + ops.len()) as u32;
                ops.push(FlatOp::And(pack(a, &node_to_slot), pack(b, &node_to_slot)));
                node_to_slot[n] = slot;
            }
            Gate::Xor(a, b) => {
                let slot = (k + 1 + ops.len()) as u32;
                ops.push(FlatOp::Xor(pack(a, &node_to_slot), pack(b, &node_to_slot)));
                node_to_slot[n] = slot;
            }
            Gate::Ite(c, t, e) => {
                let slot = (k + 1 + ops.len()) as u32;
                ops.push(FlatOp::Ite(
                    pack(c, &node_to_slot),
                    pack(t, &node_to_slot),
                    pack(e, &node_to_slot),
                ));
                node_to_slot[n] = slot;
            }
        }
    }
    let flat_roots: Vec<u32> = roots.iter().map(|&r| pack(r, &node_to_slot)).collect();
    let total_slots = k + 1 + ops.len();
    let lo_bits = k.min(8);

    let eval_range = |start_hi: usize,
                      end_hi: usize,
                      stop_flag: Option<&std::sync::atomic::AtomicBool>|
     -> Option<Option<usize>> {
        let mut vals: Vec<[u64; 4]> = vec![[0u64; 4]; total_slots];
        for i in 0..lo_bits {
            vals[1 + i] = TT_MASKS_256[i];
        }
        for hi in start_hi..end_hi {
            if (hi & 511) == 0 {
                if let Some(sf) = stop_flag {
                    if sf.load(std::sync::atomic::Ordering::Relaxed) {
                        return None;
                    }
                }
                if let Some(dl) = deadline {
                    if Instant::now() >= dl {
                        return None;
                    }
                }
            }
            for hb in 0..hi_bits {
                let m = 0u64.wrapping_sub(((hi >> hb) & 1) as u64);
                vals[1 + 8 + hb] = [m; 4];
            }
            for (oi, &op) in ops.iter().enumerate() {
                let dst = k + 1 + oi;
                vals[dst] = match op {
                    FlatOp::And(a, b) => {
                        let va = eval_flat_sig(&vals, a);
                        let vb = eval_flat_sig(&vals, b);
                        [va[0] & vb[0], va[1] & vb[1], va[2] & vb[2], va[3] & vb[3]]
                    }
                    FlatOp::Xor(a, b) => {
                        let va = eval_flat_sig(&vals, a);
                        let vb = eval_flat_sig(&vals, b);
                        [va[0] ^ vb[0], va[1] ^ vb[1], va[2] ^ vb[2], va[3] ^ vb[3]]
                    }
                    FlatOp::Ite(c, t, e) => {
                        let vc = eval_flat_sig(&vals, c);
                        let vt = eval_flat_sig(&vals, t);
                        let ve = eval_flat_sig(&vals, e);
                        [
                            ve[0] ^ (vc[0] & (vt[0] ^ ve[0])),
                            ve[1] ^ (vc[1] & (vt[1] ^ ve[1])),
                            ve[2] ^ (vc[2] & (vt[2] ^ ve[2])),
                            ve[3] ^ (vc[3] & (vt[3] ^ ve[3])),
                        ]
                    }
                };
            }
            let mut all_sat = [u64::MAX; 4];
            for &fr in &flat_roots {
                let vr = eval_flat_sig(&vals, fr);
                all_sat[0] &= vr[0];
                all_sat[1] &= vr[1];
                all_sat[2] &= vr[2];
                all_sat[3] &= vr[3];
            }
            for w in 0..4 {
                if all_sat[w] != 0 {
                    let bit = all_sat[w].trailing_zeros() as usize;
                    let lo_state = w * 64 + bit;
                    let full_state = (hi << 8) | lo_state;
                    return Some(Some(full_state));
                }
            }
        }
        Some(None)
    };

    let auto_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(8);
    let n_threads = if max_threads_opt == 0 {
        auto_threads
    } else {
        max_threads_opt
    }
    .max(1);

    let hit_opt: Option<Option<usize>> = if n_batches >= 2048 && n_threads > 1 {
        use std::sync::atomic::{AtomicBool, Ordering};
        let stop = AtomicBool::new(false);
        let chunk = (n_batches + n_threads - 1) / n_threads;
        let parts: Vec<Option<Option<usize>>> = std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(n_threads);
            for t in 0..n_threads {
                let st = t * chunk;
                let en = ((t + 1) * chunk).min(n_batches);
                if st >= en {
                    continue;
                }
                let stop_ref = &stop;
                let eval_ref = &eval_range;
                handles.push(s.spawn(move || {
                    let r = eval_ref(st, en, Some(stop_ref));
                    if matches!(r, Some(Some(_)) | None) {
                        stop_ref.store(true, Ordering::Relaxed);
                    }
                    r
                }));
            }
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        if let Some(Some(Some(state))) = parts.iter().find(|p| matches!(p, Some(Some(_)))) {
            Some(Some(*state))
        } else if parts.iter().all(|p| matches!(p, Some(None))) {
            Some(None)
        } else {
            None
        }
    } else {
        eval_range(0, n_batches, None)
    };

    let hit = hit_opt?;
    match hit {
        Some(full_state) => {
            let mut input_model = vec![false; orig.num_inputs() as usize];
            for (idx, &(_, id)) in input_nodes.iter().enumerate() {
                input_model[id as usize] = ((full_state >> idx) & 1) != 0;
            }
            Some(FraigSolveResult {
                status: SolveStatus::Sat,
                merges: 0,
                const_merges: 0,
                sat_checks: 0,
                input_model,
            })
        }
        None => Some(FraigSolveResult {
            status: SolveStatus::Unsat,
            merges: 0,
            const_merges: 0,
            sat_checks: 0,
            input_model: Vec::new(),
        }),
    }
}

/// Collect up to `limit` lowered Tseitin variable IDs in a tiny BFS around `root`
/// so incremental FRAIG SAT checks branch on the active local miter cone first.
fn collect_local_cone_vars(
    circuit: &Circuit,
    lowerer: &TseitinLowerer,
    root: Signal,
    limit: usize,
    queue: &mut Vec<usize>,
    out_vars: &mut Vec<usize>,
) {
    queue.clear();
    out_vars.clear();
    let rnode = root.node();
    if rnode == 0 {
        return;
    }
    queue.push(rnode);
    let mut head = 0usize;
    while head < queue.len() && out_vars.len() < limit {
        let n = queue[head];
        head += 1;
        if let Some(lit) = lowerer.try_cached_lit(Signal::from_node(n, false)) {
            let v = lit.var();
            if !out_vars.contains(&v) {
                out_vars.push(v);
            }
        }
        if queue.len() >= limit * 2 {
            continue;
        }
        match circuit.gate(n) {
            Gate::ConstFalse | Gate::Input(_) => {}
            Gate::And(a, b) | Gate::Xor(a, b) => {
                let an = a.node();
                let bn = b.node();
                if an != 0 && !queue.contains(&an) {
                    queue.push(an);
                }
                if bn != 0 && !queue.contains(&bn) {
                    queue.push(bn);
                }
            }
            Gate::Ite(c, t, e) => {
                // Push condition first so shared MUX selectors get top priority!
                for cn in [c.node(), t.node(), e.node()] {
                    if cn != 0 && !queue.contains(&cn) {
                        queue.push(cn);
                    }
                }
            }
        }
    }
}

#[inline]
fn normalize_sim(s: [u64; SIM_WORDS]) -> ([u64; SIM_WORDS], bool) {
    if (s[0] & 1) != 0 {
        ([!s[0], !s[1], !s[2], !s[3]], true)
    } else {
        (s, false)
    }
}

#[inline]
fn mask_n_bits(n: u32) -> u64 {
    if n == 0 {
        0
    } else if n >= 64 {
        u64::MAX
    } else {
        (1u64 << n) - 1
    }
}

fn simulate_cex_bit(
    orig: &Circuit,
    order: &[usize],
    swept_input_sig: &[Option<Signal>],
    lowerer: &TseitinLowerer,
    sat: &SatSolver,
    refine_bits: &mut [u64],
    bit_pos: u32,
) {
    let bit = 1u64 << bit_pos;
    for &node in order {
        let val = match orig.gate(node) {
            Gate::ConstFalse => false,
            Gate::Input(id) => {
                if let Some(Some(sig)) = swept_input_sig.get(id as usize) {
                    lowerer
                        .try_cached_lit(*sig)
                        .is_some_and(|lit| sat.lit_val(lit) == 1)
                } else {
                    false
                }
            }
            Gate::And(a, b) => {
                let va = ((refine_bits[a.node()] & bit) != 0) ^ a.is_inv();
                let vb = ((refine_bits[b.node()] & bit) != 0) ^ b.is_inv();
                va && vb
            }
            Gate::Xor(a, b) => {
                let va = ((refine_bits[a.node()] & bit) != 0) ^ a.is_inv();
                let vb = ((refine_bits[b.node()] & bit) != 0) ^ b.is_inv();
                va ^ vb
            }
            Gate::Ite(c, t, e) => {
                let vc = ((refine_bits[c.node()] & bit) != 0) ^ c.is_inv();
                if vc {
                    ((refine_bits[t.node()] & bit) != 0) ^ t.is_inv()
                } else {
                    ((refine_bits[e.node()] & bit) != 0) ^ e.is_inv()
                }
            }
        };
        if val {
            refine_bits[node] |= bit;
        } else {
            refine_bits[node] &= !bit;
        }
    }
}

fn extract_input_model(
    circuit: &Circuit,
    order: &[usize],
    lowerer: &TseitinLowerer,
    sat: &SatSolver,
    num_inputs: usize,
) -> Vec<bool> {
    let mut model = vec![false; num_inputs];
    for &node in order {
        if let Gate::Input(id) = circuit.gate(node) {
            let sig = Signal::from_node(node, false);
            if let Some(lit) = lowerer.try_cached_lit(sig) {
                model[id as usize] = sat.lit_val(lit) == 1;
            }
        }
    }
    model
}

/// Incrementally lowers Circuit signals into CNF clauses inside a `SatSolver`.
pub struct TseitinLowerer {
    node_lit: Vec<Option<Lit>>,
    const_false_lit: Lit,
}

impl TseitinLowerer {
    pub fn new(sat: &mut SatSolver) -> Self {
        let v0 = sat.new_var();
        let false_lit = Lit::pos(v0);
        sat.add_unit(false_lit.neg());
        Self {
            node_lit: vec![Some(false_lit)],
            const_false_lit: false_lit,
        }
    }

    /// Start a fresh CNF partition. Reuse only primary inputs from the
    /// other partition, even when structural hashing shared an entire cone.
    pub(crate) fn partition(
        circuit: &Circuit,
        sat: &mut SatSolver,
        other: &Self,
    ) -> Self {
        let mut local = Self::new(sat);
        local.node_lit.resize(circuit.num_nodes(), None);
        for (node, &lit) in other.node_lit.iter().enumerate() {
            if matches!(circuit.gate(node), Gate::Input(_)) {
                local.node_lit[node] = lit;
            }
        }
        local
    }

    pub fn lower(&mut self, circuit: &Circuit, sat: &mut SatSolver, sig: Signal) -> Lit {
        if sig == Signal::FALSE {
            return self.const_false_lit;
        }
        if sig == Signal::TRUE {
            return self.const_false_lit.neg();
        }
        if self.node_lit.len() < circuit.num_nodes() {
            self.node_lit.resize(circuit.num_nodes(), None);
        }

        let target_node = sig.node();
        if self.node_lit[target_node].is_none() {
            let mut stack: Vec<(usize, bool)> = vec![(target_node, false)];
            while let Some((node, visited)) = stack.pop() {
                if self.node_lit[node].is_some() {
                    continue;
                }
                if !visited {
                    stack.push((node, true));
                    match circuit.gate(node) {
                        Gate::ConstFalse | Gate::Input(_) => {}
                        Gate::And(a, b) | Gate::Xor(a, b) => {
                            if self.node_lit[a.node()].is_none() {
                                stack.push((a.node(), false));
                            }
                            if self.node_lit[b.node()].is_none() {
                                stack.push((b.node(), false));
                            }
                        }
                        Gate::Ite(c, t, e) => {
                            if self.node_lit[c.node()].is_none() {
                                stack.push((c.node(), false));
                            }
                            if self.node_lit[t.node()].is_none() {
                                stack.push((t.node(), false));
                            }
                            if self.node_lit[e.node()].is_none() {
                                stack.push((e.node(), false));
                            }
                        }
                    }
                } else {
                    let v = sat.new_var();
                    let z = Lit::pos(v);
                    match circuit.gate(node) {
                        Gate::ConstFalse => {
                            self.node_lit[node] = Some(self.const_false_lit);
                            continue;
                        }
                        Gate::Input(_) => {}
                        Gate::And(a, b) => {
                            let la = self.cached_lit(a);
                            let lb = self.cached_lit(b);
                            sat.add_binary(z.neg(), la);
                            sat.add_binary(z.neg(), lb);
                            sat.add_ternary(z, la.neg(), lb.neg());
                        }
                        Gate::Xor(a, b) => {
                            let la = self.cached_lit(a);
                            let lb = self.cached_lit(b);
                            sat.add_ternary(z.neg(), la, lb);
                            sat.add_ternary(z.neg(), la.neg(), lb.neg());
                            sat.add_ternary(z, la.neg(), lb);
                            sat.add_ternary(z, la, lb.neg());
                        }
                        Gate::Ite(c, t, e) => {
                            let lc = self.cached_lit(c);
                            let lt = self.cached_lit(t);
                            let le = self.cached_lit(e);
                            sat.add_ternary(lc.neg(), lt.neg(), z);
                            sat.add_ternary(lc.neg(), lt, z.neg());
                            sat.add_ternary(lc, le.neg(), z);
                            sat.add_ternary(lc, le, z.neg());
                            sat.add_ternary(lt.neg(), le.neg(), z);
                            sat.add_ternary(lt, le, z.neg());
                        }
                    }
                    self.node_lit[node] = Some(z);
                }
            }
        }

        self.cached_lit(sig)
    }

    #[inline]
    pub fn cached_lit(&self, sig: Signal) -> Lit {
        let base = self.node_lit[sig.node()].expect("signal must be lowered");
        if sig.is_inv() { base.neg() } else { base }
    }

    #[inline]
    pub fn try_cached_lit(&self, sig: Signal) -> Option<Lit> {
        let base = (*self.node_lit.get(sig.node())?)?;
        Some(if sig.is_inv() { base.neg() } else { base })
    }
}
