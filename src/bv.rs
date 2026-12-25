//! Incremental QF_BV Bit-Vector Solver built on top of `Circuit` (AXIG) and `SatSolver` (CDCL).
//!
//! Supports all Pare Loop IR v2 + extended QF_BV primitives (`Extract`, `Concat`, `ZeroExt`,
//! `SignExt`, `UDiv`, `URem`, `Ashr`, `Slt`) across mixed bit-widths (1..=64), with
//! Wallace/CSA multiplication trees, zero-gate wire slicing/extension, constant-operand
//! folding, fast concrete pre-filtering, incremental assumption solving, and optional DRAT
//! proof certification.

use std::collections::{BTreeMap, HashMap};

use crate::aig::{Circuit, Signal, TseitinLowerer};
use crate::drat::{DratProof, verify_rup_proof};
use crate::ir::{Expr, Guard, Op, eval_expr, eval_op, width_mask};
use crate::sat::{Lit, SatSolver, SolveStatus};

#[derive(Debug, Clone)]
pub struct Bv {
    pub bits: Vec<Signal>, // LSB at index 0
}

impl Bv {
    pub fn constant(val: u64, width: usize) -> Self {
        let mut bits = Vec::with_capacity(width);
        for i in 0..width {
            bits.push(Signal::from_bool(((val >> i) & 1) != 0));
        }
        Self { bits }
    }

    #[inline]
    pub fn width(&self) -> usize {
        self.bits.len()
    }

    pub fn as_const(&self) -> Option<u64> {
        let mut val = 0u64;
        for (i, &s) in self.bits.iter().enumerate() {
            if s.const_bool()? {
                val |= 1u64 << i;
            }
        }
        Some(val)
    }

    /// Zero-gate bit slice `[lo..=hi]`.
    pub fn extract(&self, hi: usize, lo: usize) -> Self {
        assert!(lo <= hi && hi < self.bits.len(), "extract bounds [{lo}..={hi}] out of width {}", self.bits.len());
        Self {
            bits: self.bits[lo..=hi].to_vec(),
        }
    }

    /// Zero-gate concatenation `(hi, lo)` where `lo` occupies the lower bits.
    pub fn concat(hi: &Self, lo: &Self) -> Self {
        let mut bits = Vec::with_capacity(hi.width() + lo.width());
        bits.extend_from_slice(&lo.bits);
        bits.extend_from_slice(&hi.bits);
        Self { bits }
    }

    /// Zero-gate zero extension by `extra` bits.
    pub fn zero_ext(&self, extra: usize) -> Self {
        let mut bits = Vec::with_capacity(self.width() + extra);
        bits.extend_from_slice(&self.bits);
        bits.resize(self.width() + extra, Signal::FALSE);
        Self { bits }
    }

    /// Zero-gate sign extension by `extra` bits.
    pub fn sign_ext(&self, extra: usize) -> Self {
        let sign = *self.bits.last().expect("cannot sign-extend 0-width bv");
        let mut bits = Vec::with_capacity(self.width() + extra);
        bits.extend_from_slice(&self.bits);
        bits.resize(self.width() + extra, sign);
        Self { bits }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BvResult {
    Unsat,
    Sat(BTreeMap<String, u64>),
    Unknown,
}

pub struct BvSolver {
    pub width: usize,
    pub circuit: Circuit,
    pub sat: SatSolver,
    pub lowerer: TseitinLowerer,
    vars: BTreeMap<String, Bv>,
    expr_cache: HashMap<(Expr, usize), Bv>,
    proof_enabled: bool,
}

impl BvSolver {
    pub fn new(width: usize) -> Self {
        assert!((1..=64).contains(&width));
        let mut sat = SatSolver::new();
        let lowerer = TseitinLowerer::new(&mut sat);
        Self {
            width,
            circuit: Circuit::new(),
            sat,
            lowerer,
            vars: BTreeMap::new(),
            expr_cache: HashMap::new(),
            proof_enabled: false,
        }
    }

    pub fn enable_proof_logging(&mut self) {
        self.sat.enable_proof_logging();
        self.proof_enabled = true;
    }

    pub fn var(&mut self, name: &str) -> Bv {
        if let Some(bv) = self.vars.get(name) {
            return bv.clone();
        }
        let mut bits = Vec::with_capacity(self.width);
        for _ in 0..self.width {
            bits.push(self.circuit.new_input());
        }
        let bv = Bv { bits };
        self.vars.insert(name.to_string(), bv.clone());
        bv
    }

    pub fn lower_expr(&mut self, expr: &Expr) -> Bv {
        let w = expr.infer_width(self.width as u32) as usize;
        self.lower_expr_with_width(expr, w)
    }

    pub fn lower_expr_with_width(&mut self, expr: &Expr, target_width: usize) -> Bv {
        let key = (expr.clone(), target_width);
        if let Some(cached) = self.expr_cache.get(&key) {
            return cached.clone();
        }
        let bv = match expr {
            Expr::Var(name) => self.var(name),
            Expr::Lit(val) => Bv::constant(*val & width_mask(target_width as u32), target_width),
            Expr::Extract { hi, lo, expr } => {
                let inner = self.lower_expr(expr);
                inner.extract(*hi as usize, *lo as usize)
            }
            Expr::Concat(hi, lo) => {
                let hv = self.lower_expr(hi);
                let lv = self.lower_expr(lo);
                Bv::concat(&hv, &lv)
            }
            Expr::ZeroExt { extra, expr } => {
                let inner = self.lower_expr(expr);
                inner.zero_ext(*extra as usize)
            }
            Expr::SignExt { extra, expr } => {
                let inner = self.lower_expr(expr);
                inner.sign_ext(*extra as usize)
            }
            Expr::Bin(op, a, b) => {
                let w = target_width;
                let av = match a.as_ref() {
                    Expr::Lit(c) => Bv::constant(*c & width_mask(w as u32), w),
                    _ => self.lower_expr(a),
                };
                let bv = match b.as_ref() {
                    Expr::Lit(c) => Bv::constant(*c & width_mask(w as u32), w),
                    _ => self.lower_expr(b),
                };
                debug_assert_eq!(av.width(), bv.width());
                self.apply_op(*op, &av, &bv)
            }
        };
        self.expr_cache.insert(key, bv.clone());
        bv
    }

    pub fn apply_op(&mut self, op: Op, a: &Bv, b: &Bv) -> Bv {
        let w = a.width();
        assert_eq!(w, b.width(), "bit-vector width mismatch for {op:?}");
        if let (Some(ca), Some(cb)) = (a.as_const(), b.as_const()) {
            return Bv::constant(eval_op(op, ca, cb, w as u32), w);
        }

        match op {
            Op::And => Bv {
                bits: (0..w).map(|i| self.circuit.and(a.bits[i], b.bits[i])).collect(),
            },
            Op::Or => Bv {
                bits: (0..w).map(|i| self.circuit.or(a.bits[i], b.bits[i])).collect(),
            },
            Op::Xor => Bv {
                bits: (0..w).map(|i| self.circuit.xor(a.bits[i], b.bits[i])).collect(),
            },
            Op::Add => self.bv_add_carry(a, b, Signal::FALSE).0,
            Op::Sub => self.bv_sub_borrow(a, b).0,
            Op::Mul => self.bv_mul(a, b),
            Op::UDiv => self.bv_udiv_urem(a, b).0,
            Op::URem => self.bv_udiv_urem(a, b).1,
            Op::Shl => self.bv_shl(a, b),
            Op::Shr => self.bv_shr(a, b),
            Op::Ashr => self.bv_ashr(a, b),
            Op::Min => {
                let lt = self.bv_ult(a, b);
                self.bv_ite(lt, a, b)
            }
            Op::Max => {
                let lt = self.bv_ult(a, b);
                self.bv_ite(lt, b, a)
            }
            Op::SatAdd => {
                let (sum, carry) = self.bv_add_carry(a, b, Signal::FALSE);
                let all_ones = Bv::constant(width_mask(w as u32), w);
                self.bv_ite(carry, &all_ones, &sum)
            }
            Op::SatSub => {
                let (diff, no_borrow) = self.bv_sub_borrow(a, b);
                let zero = Bv::constant(0, w);
                self.bv_ite(no_borrow, &diff, &zero)
            }
            Op::Eq => {
                let eq = self.bv_eq(a, b);
                self.bool_to_bv(eq, w)
            }
            Op::Uge => {
                let ge = self.bv_uge(a, b);
                self.bool_to_bv(ge, w)
            }
            Op::Slt => {
                let slt = self.bv_slt(a, b);
                self.bool_to_bv(slt, w)
            }
        }
    }

    fn bool_to_bv(&self, s: Signal, width: usize) -> Bv {
        let mut bits = vec![Signal::FALSE; width];
        bits[0] = s;
        Bv { bits }
    }

    pub fn bv_ite(&mut self, cond: Signal, t: &Bv, e: &Bv) -> Bv {
        let w = t.width();
        debug_assert_eq!(w, e.width());
        let bits = (0..w)
            .map(|i| self.circuit.ite(cond, t.bits[i], e.bits[i]))
            .collect();
        Bv { bits }
    }

    /// Returns `(sum, carry_out)` for `a + b + cin`.
    pub fn bv_add_carry(&mut self, a: &Bv, b: &Bv, mut carry: Signal) -> (Bv, Signal) {
        let w = a.width();
        debug_assert_eq!(w, b.width());
        let mut bits = Vec::with_capacity(w);
        for i in 0..w {
            let (s, c) = self.circuit.full_adder(a.bits[i], b.bits[i], carry);
            bits.push(s);
            carry = c;
        }
        (Bv { bits }, carry)
    }

    /// Returns `(a - b, a >= b)`.
    pub fn bv_sub_borrow(&mut self, a: &Bv, b: &Bv) -> (Bv, Signal) {
        let w = a.width();
        debug_assert_eq!(w, b.width());
        let mut carry = Signal::TRUE;
        let mut bits = Vec::with_capacity(w);
        for i in 0..w {
            let (s, c) = self.circuit.full_adder(a.bits[i], b.bits[i].inv(), carry);
            bits.push(s);
            carry = c;
        }
        (Bv { bits }, carry)
    }

    pub fn bv_eq(&mut self, a: &Bv, b: &Bv) -> Signal {
        let w = a.width();
        debug_assert_eq!(w, b.width());
        let mut eqs = Vec::with_capacity(w);
        for i in 0..w {
            let bit_eq = self.circuit.iff(a.bits[i], b.bits[i]);
            if bit_eq == Signal::FALSE {
                return Signal::FALSE;
            }
            eqs.push(bit_eq);
        }
        self.circuit.and_many(&eqs)
    }

    pub fn bv_ne(&mut self, a: &Bv, b: &Bv) -> Signal {
        self.bv_eq(a, b).inv()
    }

    /// Unsigned `a >= b` without constructing unnecessary sum gates.
    pub fn bv_uge(&mut self, a: &Bv, b: &Bv) -> Signal {
        let w = a.width();
        debug_assert_eq!(w, b.width());
        if let (Some(ca), Some(cb)) = (a.as_const(), b.as_const()) {
            return Signal::from_bool(ca >= cb);
        }
        let mut carry = Signal::TRUE;
        for i in 0..w {
            let bi = b.bits[i].inv();
            let ab_xor = self.circuit.xor(a.bits[i], bi);
            carry = self.circuit.ite(ab_xor, carry, a.bits[i]);
        }
        carry
    }

    #[inline]
    pub fn bv_ult(&mut self, a: &Bv, b: &Bv) -> Signal {
        self.bv_uge(a, b).inv()
    }

    #[inline]
    pub fn bv_ule(&mut self, a: &Bv, b: &Bv) -> Signal {
        self.bv_uge(b, a)
    }

    /// Signed `a < b`: flip MSB of both operands and compare unsigned.
    pub fn bv_slt(&mut self, a: &Bv, b: &Bv) -> Signal {
        let w = a.width();
        debug_assert_eq!(w, b.width());
        let mut a_adj = a.clone();
        let mut b_adj = b.clone();
        a_adj.bits[w - 1] = a_adj.bits[w - 1].inv();
        b_adj.bits[w - 1] = b_adj.bits[w - 1].inv();
        self.bv_ult(&a_adj, &b_adj)
    }

    /// Wallace / Carry-Save Adder tree multiplication modulo 2^w, with constant specialization.
    fn bv_mul(&mut self, a: &Bv, b: &Bv) -> Bv {
        let w = a.width();
        if let Some(ca) = a.as_const() {
            return self.bv_mul_const(b, ca);
        }
        if let Some(cb) = b.as_const() {
            return self.bv_mul_const(a, cb);
        }

        let mut cols: Vec<Vec<Signal>> = vec![Vec::new(); w];
        for i in 0..w {
            if a.bits[i] == Signal::FALSE {
                continue;
            }
            for j in 0..(w - i) {
                if b.bits[j] == Signal::FALSE {
                    continue;
                }
                let pp = self.circuit.and(a.bits[i], b.bits[j]);
                if pp != Signal::FALSE {
                    cols[i + j].push(pp);
                }
            }
        }
        self.compress_columns(cols)
    }

    fn bv_mul_const(&mut self, x: &Bv, c: u64) -> Bv {
        let w = x.width();
        let c = c & width_mask(w as u32);
        if c == 0 {
            return Bv::constant(0, w);
        }
        if c == 1 {
            return x.clone();
        }
        if c.is_power_of_two() {
            let sh = c.trailing_zeros() as usize;
            return self.bv_shl_const_raw(x, sh);
        }

        let mut cols: Vec<Vec<Signal>> = vec![Vec::new(); w];
        for shift in 0..w {
            if ((c >> shift) & 1) != 0 {
                for j in 0..(w - shift) {
                    if x.bits[j] != Signal::FALSE {
                        cols[shift + j].push(x.bits[j]);
                    }
                }
            }
        }
        self.compress_columns(cols)
    }

    fn compress_columns(&mut self, mut cols: Vec<Vec<Signal>>) -> Bv {
        let w = cols.len();
        loop {
            let max_h = cols.iter().map(Vec::len).max().unwrap_or(0);
            if max_h <= 2 {
                break;
            }
            let mut next: Vec<Vec<Signal>> = vec![Vec::new(); w];
            for i in 0..w {
                let col = &cols[i];
                let mut idx = 0;
                while idx + 2 < col.len() {
                    let (sum, carry) = self.circuit.full_adder(col[idx], col[idx + 1], col[idx + 2]);
                    if sum != Signal::FALSE {
                        next[i].push(sum);
                    }
                    if i + 1 < w && carry != Signal::FALSE {
                        next[i + 1].push(carry);
                    }
                    idx += 3;
                }
                if idx + 1 < col.len() {
                    let (sum, carry) = self.circuit.half_adder(col[idx], col[idx + 1]);
                    if sum != Signal::FALSE {
                        next[i].push(sum);
                    }
                    if i + 1 < w && carry != Signal::FALSE {
                        next[i + 1].push(carry);
                    }
                    idx += 2;
                }
                if idx < col.len() {
                    next[i].push(col[idx]);
                }
            }
            cols = next;
        }

        let mut a_bits = Vec::with_capacity(w);
        let mut b_bits = Vec::with_capacity(w);
        for col in &cols {
            a_bits.push(col.first().copied().unwrap_or(Signal::FALSE));
            b_bits.push(col.get(1).copied().unwrap_or(Signal::FALSE));
        }
        self.bv_add_carry(&Bv { bits: a_bits }, &Bv { bits: b_bits }, Signal::FALSE).0
    }

    /// Exact unsigned restoring binary division `(q, r)` matching SMT-LIB `bvudiv` / `bvurem`:
    /// when `b == 0`, returns `(all_ones, a)`.
    fn bv_udiv_urem(&mut self, a: &Bv, b: &Bv) -> (Bv, Bv) {
        let w = a.width();
        let all_ones = Bv::constant(width_mask(w as u32), w);
        let zero = Bv::constant(0, w);

        if let Some(cb) = b.as_const() {
            let cb = cb & width_mask(w as u32);
            if cb == 0 {
                return (all_ones, a.clone());
            }
            if cb == 1 {
                return (a.clone(), zero);
            }
            if cb.is_power_of_two() {
                let sh = cb.trailing_zeros() as usize;
                let q = self.bv_shr_const_raw(a, sh);
                let mut r_bits = vec![Signal::FALSE; w];
                for i in 0..sh.min(w) {
                    r_bits[i] = a.bits[i];
                }
                return (q, Bv { bits: r_bits });
            }
        }

        let mut rem = Bv::constant(0, w + 1);
        let b_ext = b.zero_ext(1);
        let mut q_bits = vec![Signal::FALSE; w];

        for i in (0..w).rev() {
            // rem = (rem << 1) | a[i]
            let mut shifted = Vec::with_capacity(w + 1);
            shifted.push(a.bits[i]);
            for k in 0..w {
                shifted.push(rem.bits[k]);
            }
            let rem_next = Bv { bits: shifted };
            let (diff, ge) = self.bv_sub_borrow(&rem_next, &b_ext);
            q_bits[i] = ge;
            rem = self.bv_ite(ge, &diff, &rem_next);
        }

        let q_raw = Bv { bits: q_bits };
        let r_raw = rem.extract(w - 1, 0);
        let b_is_zero = self.bv_eq(b, &zero);
        let q = self.bv_ite(b_is_zero, &all_ones, &q_raw);
        let r = self.bv_ite(b_is_zero, a, &r_raw);
        (q, r)
    }

    fn bv_shl_const_raw(&self, a: &Bv, s: usize) -> Bv {
        let w = a.width();
        let mut bits = Vec::with_capacity(w);
        for i in 0..w {
            if i < s || s >= w {
                bits.push(Signal::FALSE);
            } else {
                bits.push(a.bits[i - s]);
            }
        }
        Bv { bits }
    }

    fn bv_shr_const_raw(&self, a: &Bv, s: usize) -> Bv {
        let w = a.width();
        let mut bits = Vec::with_capacity(w);
        for i in 0..w {
            if i + s >= w {
                bits.push(Signal::FALSE);
            } else {
                bits.push(a.bits[i + s]);
            }
        }
        Bv { bits }
    }

    fn bv_ashr_const_raw(&self, a: &Bv, s: usize) -> Bv {
        let w = a.width();
        let sign = a.bits[w - 1];
        let mut bits = Vec::with_capacity(w);
        for i in 0..w {
            if i + s >= w {
                bits.push(sign);
            } else {
                bits.push(a.bits[i + s]);
            }
        }
        Bv { bits }
    }

    fn bv_shl(&mut self, a: &Bv, b: &Bv) -> Bv {
        let w = a.width();
        if let Some(cb) = b.as_const() {
            let s = if w.is_power_of_two() {
                (cb as usize) & (w - 1)
            } else {
                cb as usize
            };
            return self.bv_shl_const_raw(a, s);
        }
        let shift_bits = if w.is_power_of_two() {
            (w.trailing_zeros() as usize).min(w)
        } else {
            w
        };
        let mut cur = a.clone();
        for stage in 0..shift_bits {
            let amt = 1usize << stage;
            let sel = b.bits[stage];
            if sel == Signal::FALSE {
                continue;
            }
            let shifted = self.bv_shl_const_raw(&cur, amt);
            cur = self.bv_ite(sel, &shifted, &cur);
        }
        cur
    }

    fn bv_shr(&mut self, a: &Bv, b: &Bv) -> Bv {
        let w = a.width();
        if let Some(cb) = b.as_const() {
            let s = if w.is_power_of_two() {
                (cb as usize) & (w - 1)
            } else {
                cb as usize
            };
            return self.bv_shr_const_raw(a, s);
        }
        let shift_bits = if w.is_power_of_two() {
            (w.trailing_zeros() as usize).min(w)
        } else {
            w
        };
        let mut cur = a.clone();
        for stage in 0..shift_bits {
            let amt = 1usize << stage;
            let sel = b.bits[stage];
            if sel == Signal::FALSE {
                continue;
            }
            let shifted = self.bv_shr_const_raw(&cur, amt);
            cur = self.bv_ite(sel, &shifted, &cur);
        }
        cur
    }

    fn bv_ashr(&mut self, a: &Bv, b: &Bv) -> Bv {
        let w = a.width();
        if let Some(cb) = b.as_const() {
            let s = if w.is_power_of_two() {
                (cb as usize) & (w - 1)
            } else {
                cb as usize
            };
            return self.bv_ashr_const_raw(a, s);
        }
        let shift_bits = if w.is_power_of_two() {
            (w.trailing_zeros() as usize).min(w)
        } else {
            w
        };
        let mut cur = a.clone();
        for stage in 0..shift_bits {
            let amt = 1usize << stage;
            let sel = b.bits[stage];
            if sel == Signal::FALSE {
                continue;
            }
            let shifted = self.bv_ashr_const_raw(&cur, amt);
            cur = self.bv_ite(sel, &shifted, &cur);
        }
        cur
    }

    pub fn lower_guard(&mut self, guard: &Guard) -> Signal {
        let w = self.width;
        match *guard {
            Guard::Always => Signal::TRUE,
            Guard::Eq(v) => {
                let k = self.var("k");
                let c = Bv::constant(v, w);
                self.bv_eq(&k, &c)
            }
            Guard::Ge(v) => {
                let k = self.var("k");
                let c = Bv::constant(v, w);
                self.bv_uge(&k, &c)
            }
            Guard::Le(v) => {
                let k = self.var("k");
                let c = Bv::constant(v, w);
                self.bv_ule(&k, &c)
            }
            Guard::Range(lo, hi) => {
                let k = self.var("k");
                let clo = Bv::constant(lo, w);
                let chi = Bv::constant(hi, w);
                let g1 = self.bv_uge(&k, &clo);
                let g2 = self.bv_ule(&k, &chi);
                self.circuit.and(g1, g2)
            }
            Guard::Pow2 => {
                let k = self.var("k");
                let sh = self.var("k_shift");
                let w_const = Bv::constant(w as u64, w);
                let sh_lt = self.bv_ult(&sh, &w_const);
                let one = Bv::constant(1, w);
                let pow = self.bv_shl(&one, &sh);
                let k_eq = self.bv_eq(&k, &pow);
                self.circuit.and(sh_lt, k_eq)
            }
        }
    }

    /// Assert a boolean `Signal` permanently into the SAT solver.
    pub fn assert_signal(&mut self, sig: Signal) {
        let lit = self.lowerer.lower(&self.circuit, &mut self.sat, sig);
        self.sat.add_unit(lit);
    }

    /// Assert `a != b` directly as a flat disjunction clause `(d_0 v d_1 v ... v d_{w-1})`.
    pub fn assert_bv_ne(&mut self, a: &Bv, b: &Bv) -> bool {
        let w = a.width();
        debug_assert_eq!(w, b.width());
        let mut diff_lits = Vec::with_capacity(w);
        for i in 0..w {
            let diff = self.circuit.xor(a.bits[i], b.bits[i]);
            if diff == Signal::FALSE {
                continue;
            }
            if diff == Signal::TRUE {
                return true;
            }
            diff_lits.push(self.lowerer.lower(&self.circuit, &mut self.sat, diff));
        }
        if diff_lits.is_empty() {
            self.sat.add_clause(&[]);
            return false;
        }
        self.sat.add_clause(&diff_lits);
        true
    }

    pub fn signal_to_lit(&mut self, sig: Signal) -> Lit {
        self.lowerer.lower(&self.circuit, &mut self.sat, sig)
    }

    pub fn extract_model(&self) -> BTreeMap<String, u64> {
        let mut out = BTreeMap::new();
        for (name, bv) in &self.vars {
            let mut val = 0u64;
            for (i, &sig) in bv.bits.iter().enumerate() {
                let bit = if let Some(b) = sig.const_bool() {
                    b
                } else if let Some(lit) = self.lowerer.try_cached_lit(sig) {
                    self.sat.lit_val(lit) == 1
                } else {
                    false
                };
                if bit {
                    val |= 1u64 << i;
                }
            }
            out.insert(name.clone(), val);
        }
        out
    }

    pub fn check_assumptions(
        &mut self,
        assumptions: &[Signal],
        max_conflicts: Option<u64>,
    ) -> BvResult {
        let mut lits = Vec::with_capacity(assumptions.len());
        for &sig in assumptions {
            if sig == Signal::FALSE {
                return BvResult::Unsat;
            }
            if sig == Signal::TRUE {
                continue;
            }
            lits.push(self.lowerer.lower(&self.circuit, &mut self.sat, sig));
        }
        match self.sat.solve_with_assumptions(&lits, max_conflicts) {
            SolveStatus::Unsat => BvResult::Unsat,
            SolveStatus::Sat => {
                debug_assert!(self.sat.verify_model(), "SAT solver produced invalid model");
                BvResult::Sat(self.extract_model())
            }
            SolveStatus::Unknown => BvResult::Unknown,
        }
    }

    pub fn verify_drat_if_enabled(&mut self) -> Result<Option<DratProof>, String> {
        if !self.proof_enabled {
            return Ok(None);
        }
        if let Some((orig, proof)) = self.sat.take_proof() {
            verify_rup_proof(self.sat.num_vars(), &orig, &proof)?;
            return Ok(Some(proof));
        }
        Ok(None)
    }
}

/// Fast concrete + exact ring normalization + full-width AXIG/CDCL equivalence check:
/// proves `guard => orig == cand` where free variables have bit-width `width`.
pub fn prove_equiv(
    orig: &Expr,
    cand: &Expr,
    guard: &Guard,
    width: usize,
    verify_drat: bool,
) -> Result<BvResult, String> {
    if orig == cand {
        return Ok(BvResult::Unsat);
    }

    if let Guard::Eq(val) = *guard {
        let mask = width_mask(width as u32);
        let c = Expr::Lit(val & mask);
        let o_sub = orig.substitute("k", &c);
        let c_sub = cand.substitute("k", &c);
        let res = prove_equiv(&o_sub, &c_sub, &Guard::Always, width, verify_drat)?;
        return Ok(match res {
            BvResult::Sat(mut m) => {
                m.insert("k".to_string(), val & mask);
                BvResult::Sat(m)
            }
            other => other,
        });
    }

    if matches!(guard, Guard::Pow2) {
        let mask = width_mask(width as u32);
        for sh in 0..(width as u64) {
            let kval = (1u64 << sh) & mask;
            let o_sub = orig.substitute("k", &Expr::Lit(kval));
            let c_sub = cand
                .substitute("k", &Expr::Lit(kval))
                .substitute("k_shift", &Expr::Lit(sh));
            match prove_equiv(&o_sub, &c_sub, &Guard::Always, width, verify_drat)? {
                BvResult::Unsat => continue,
                BvResult::Sat(mut m) => {
                    m.insert("k".to_string(), kval);
                    m.insert("k_shift".to_string(), sh);
                    return Ok(BvResult::Sat(m));
                }
                BvResult::Unknown => return Ok(BvResult::Unknown),
            }
        }
        return Ok(BvResult::Unsat);
    }

    let out_width = orig.infer_width(width as u32);
    if out_width == cand.infer_width(width as u32)
        && crate::ring::ring_equiv(orig, cand, out_width)
    {
        return Ok(BvResult::Unsat);
    }

    if let Some(cex) = concrete_counterexample(orig, cand, guard, width) {
        return Ok(BvResult::Sat(cex));
    }

    let (lhs, rhs) = if out_width == width as u32 {
        match crate::ring::cancel_common_terms(orig, cand, out_width) {
            Some((l, r)) => (l, r),
            None => (orig.clone(), cand.clone()),
        }
    } else {
        (orig.clone(), cand.clone())
    };
    if lhs == rhs {
        return Ok(BvResult::Unsat);
    }

    let mut solver = BvSolver::new(width);
    if verify_drat {
        solver.enable_proof_logging();
    }
    let o_bv = solver.lower_expr(&lhs);
    let c_bv = solver.lower_expr(&rhs);
    let g_sig = solver.lower_guard(guard);
    if g_sig == Signal::FALSE {
        return Ok(BvResult::Unsat);
    }
    if g_sig != Signal::TRUE {
        solver.assert_signal(g_sig);
    }
    if !solver.assert_bv_ne(&o_bv, &c_bv) {
        return Ok(BvResult::Unsat);
    }

    let res = solver.check_assumptions(&[], Some(500_000));
    match res {
        BvResult::Unsat => {
            if verify_drat {
                solver.verify_drat_if_enabled()?;
            }
            Ok(BvResult::Unsat)
        }
        BvResult::Sat(model) => {
            let ov = eval_expr(orig, &model, width as u32);
            let cv = eval_expr(cand, &model, width as u32);
            if ov == cv {
                return Err(format!("spurious SAT counterexample: {model:?}"));
            }
            Ok(BvResult::Sat(model))
        }
        BvResult::Unknown => Ok(BvResult::Unknown),
    }
}

pub fn concrete_counterexample(
    orig: &Expr,
    cand: &Expr,
    guard: &Guard,
    width: usize,
) -> Option<BTreeMap<String, u64>> {
    let mut vars = std::collections::BTreeSet::new();
    orig.vars(&mut vars);
    cand.vars(&mut vars);
    if matches!(
        guard,
        Guard::Eq(_) | Guard::Ge(_) | Guard::Le(_) | Guard::Range(_, _) | Guard::Pow2
    ) {
        vars.insert("k".to_string());
    }
    if matches!(guard, Guard::Pow2) {
        vars.insert("k_shift".to_string());
    }
    let var_list: Vec<String> = vars.into_iter().collect();
    let mask = width_mask(width as u32);
    let hi_bit = 1u64 << (width - 1);

    let edge_vals: [u64; 10] = [
        0,
        1,
        2,
        3,
        mask,
        mask.saturating_sub(1),
        hi_bit,
        hi_bit.saturating_sub(1),
        0x5555_5555_5555_5555 & mask,
        0xAAAA_AAAA_AAAA_AAAA & mask,
    ];

    let mut env = BTreeMap::new();
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next_u64 = || {
        state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };

    for trial in 0..64usize {
        env.clear();
        for (vi, name) in var_list.iter().enumerate() {
            let v = if trial < edge_vals.len() {
                edge_vals[(trial + vi * 3) % edge_vals.len()]
            } else {
                next_u64() & mask
            };
            env.insert(name.clone(), v);
        }
        match *guard {
            Guard::Always => {}
            Guard::Eq(v) => {
                env.insert("k".to_string(), v & mask);
            }
            Guard::Ge(v) => {
                let lo = v & mask;
                let cur = env.get("k").copied().unwrap_or(0);
                let span = mask.wrapping_sub(lo);
                let kv = if span == 0 || trial == 0 {
                    lo
                } else if trial == 1 {
                    mask
                } else {
                    lo.wrapping_add(cur % (span + 1))
                };
                env.insert("k".to_string(), kv);
            }
            Guard::Le(v) => {
                let hi = v & mask;
                let cur = env.get("k").copied().unwrap_or(0);
                let kv = if trial == 0 {
                    0
                } else if trial == 1 {
                    hi
                } else if hi == mask {
                    cur
                } else {
                    cur % (hi + 1)
                };
                env.insert("k".to_string(), kv);
            }
            Guard::Range(lo, hi) => {
                let lo = lo & mask;
                let hi = hi & mask;
                if lo > hi {
                    return None;
                }
                let span = hi - lo;
                let cur = env.get("k").copied().unwrap_or(0);
                let kv = if span == 0 { lo } else { lo + (cur % (span + 1)) };
                env.insert("k".to_string(), kv);
            }
            Guard::Pow2 => {
                let sh = (trial as u64) % (width as u64);
                env.insert("k_shift".to_string(), sh);
                env.insert("k".to_string(), (1u64 << sh) & mask);
            }
        }

        let ov = eval_expr(orig, &env, width as u32);
        let cv = eval_expr(cand, &env, width as u32);
        if ov != cv {
            return Some(env);
        }
    }
    None
}
