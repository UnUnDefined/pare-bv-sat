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

const MAX_XOR_CONE_LEAVES: usize = 128;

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

    /// Build a balanced binary XOR tree over a sorted non-empty slice of non-inverted node IDs.
    fn build_balanced_xor(&mut self, leaves: &[u32]) -> Signal {
        debug_assert!(!leaves.is_empty());
        if leaves.len() == 1 {
            return Signal::from_node(leaves[0] as usize, false);
        }
        if let Some(&idx) = self.xor_cone_table.get(leaves) {
            return Signal::from_node(idx as usize, false);
        }
        let mid = leaves.len() / 2;
        let left = self.build_balanced_xor(&leaves[..mid]);
        let right = self.build_balanced_xor(&leaves[mid..]);
        let sig = self.xor_raw(left, right, Some(leaves.to_vec()));
        self.xor_cone_table.insert(leaves.to_vec(), sig.node() as u32);
        sig
    }

    /// Hash-consed 2-input XOR with GF(2) linear XOR-cone canonicalization.
    /// Automatically cancels duplicate parity terms across arbitrary tree shapes!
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
                        self.build_balanced_xor(&merged)
                    }
                }
            };
            return res.apply_inv(flip);
        }

        let na = Signal::from_node(a_node, false);
        let nb = Signal::from_node(b_node, false);
        self.xor_raw(na, nb, None).apply_inv(flip)
    }

    #[inline]
    pub fn iff(&mut self, a: Signal, b: Signal) -> Signal {
        self.xor(a, b).inv()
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

    pub fn half_adder(&mut self, a: Signal, b: Signal) -> (Signal, Signal) {
        let sum = self.xor(a, b);
        let carry = self.and(a, b);
        (sum, carry)
    }

    pub fn full_adder(&mut self, a: Signal, b: Signal, cin: Signal) -> (Signal, Signal) {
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

    // Small circuit fast path: skip FRAIG overhead and solve directly.
    if !enable_fraig || order.len() < 96 {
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

    // --- Stage 1: 256-bit parallel random simulation ---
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

    #[inline]
    fn eval_sig_sim(sim: &[[u64; SIM_WORDS]], s: Signal) -> [u64; SIM_WORDS] {
        let base = sim[s.node()];
        if s.is_inv() {
            [!base[0], !base[1], !base[2], !base[3]]
        } else {
            base
        }
    }

    for &node in &order {
        sim[node] = match orig.gate(node) {
            Gate::ConstFalse => [0u64; SIM_WORDS],
            Gate::Input(_) => [next_u64(), next_u64(), next_u64(), next_u64()],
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
    let fraig_conflict_limit: u64 = 48;
    // Cap total sweeping time to <= 40% of remaining budget (or 4s if no deadline) so sweeping
    // never starves the final solve!
    let sweep_deadline = match deadline {
        Some(dl) => {
            let now = Instant::now();
            let rem = dl.saturating_duration_since(now);
            Some(now + rem.mul_f32(0.45))
        }
        None => None,
    };
    let mut sweep_aborted = false;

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
            if let Some(sdl) = sweep_deadline {
                if (pos & 63) == 0 && Instant::now() >= sdl {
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
