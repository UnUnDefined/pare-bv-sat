//! Arbitrary-width (`1..=4096+` bits) incremental QF_BV Bit-Vector Solver built on `Circuit`
//! (AXIG with GF(2) XOR cones + FRAIG sweeping) and `SatSolver` (CDCL with wall-clock timeouts).
//!
//! Supports:
//! - Arbitrary bit-widths (1, 8, 16, 32, 64, 128 XMM, 256 YMM, 512+ lookup vectors)
//! - Exact arbitrary-precision decimal/hex/binary constants
//! - Full SMT-LIB2 QF_BV operator set (including strict SMT-LIB2 shift overflow-to-zero/sign
//!   semantics, `bvsdiv`, `bvsrem`, `bvneg`, `bvnot`, `repeat`, `rotate_left`/`rotate_right`)
//! - Pare Loop IR v2 wrapping-shift ops (`Expr`) with backwards-compatible API
//! - Wallace/CSA multiplication trees, zero-gate wire ops, concrete pre-filtering, and DRAT checks.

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
    pub fn zero(width: usize) -> Self {
        Self {
            bits: vec![Signal::FALSE; width],
        }
    }

    pub fn all_ones(width: usize) -> Self {
        Self {
            bits: vec![Signal::TRUE; width],
        }
    }

    pub fn constant(val: u64, width: usize) -> Self {
        let mut bits = Vec::with_capacity(width);
        for i in 0..width {
            let bit = if i < 64 { ((val >> i) & 1) != 0 } else { false };
            bits.push(Signal::from_bool(bit));
        }
        Self { bits }
    }

    pub fn from_usize(val: usize, width: usize) -> Self {
        Self::constant(val as u64, width)
    }

    /// Construct an arbitrary-width constant `Bv` directly from minimal little-endian unsigned bytes
    /// (zero-extended and masked to `width` bits).
    pub fn from_le_bytes(bytes: &[u8], width: usize) -> Self {
        let mut bits = Vec::with_capacity(width);
        for i in 0..width {
            let byte_idx = i >> 3;
            let bit = if byte_idx < bytes.len() {
                ((bytes[byte_idx] >> (i & 7)) & 1) != 0
            } else {
                false
            };
            bits.push(Signal::from_bool(bit));
        }
        Self { bits }
    }

    /// Parse arbitrary-precision unsigned decimal `(_ bvN W)` into a `width`-bit constant `Bv`.
    pub fn from_decimal_str(dec: &str, width: usize) -> Result<Self, String> {
        if dec.is_empty() || !dec.bytes().all(|b| b.is_ascii_digit()) {
            return Err(format!("invalid decimal bit-vector literal '{dec}'"));
        }
        let num_words = (width + 63) / 64;
        let mut words = vec![0u64; num_words.max(1)];
        for b in dec.bytes() {
            let mut carry = (b - b'0') as u128;
            for w in &mut words {
                let prod = (*w as u128) * 10 + carry;
                *w = prod as u64;
                carry = prod >> 64;
            }
        }
        let mut bits = Vec::with_capacity(width);
        for i in 0..width {
            let bit = ((words[i / 64] >> (i % 64)) & 1) != 0;
            bits.push(Signal::from_bool(bit));
        }
        Ok(Self { bits })
    }

    /// Parse `#x...` hex literal (MSB first, width = `hex.len() * 4`).
    pub fn from_hex_str(hex: &str) -> Result<Self, String> {
        if hex.is_empty() {
            return Err("empty hex literal".to_string());
        }
        let width = hex.len() * 4;
        let mut bits = vec![Signal::FALSE; width];
        for (idx, b) in hex.bytes().rev().enumerate() {
            let nibble = match b {
                b'0'..=b'9' => b - b'0',
                b'a'..=b'f' => b - b'a' + 10,
                b'A'..=b'F' => b - b'A' + 10,
                _ => return Err(format!("invalid hex digit '{}' in #x{hex}", b as char)),
            };
            for j in 0..4 {
                bits[idx * 4 + j] = Signal::from_bool(((nibble >> j) & 1) != 0);
            }
        }
        Ok(Self { bits })
    }

    /// Parse `#b...` binary literal (MSB first, width = `bin.len()`).
    pub fn from_bin_str(bin: &str) -> Result<Self, String> {
        if bin.is_empty() {
            return Err("empty binary literal".to_string());
        }
        let mut bits = Vec::with_capacity(bin.len());
        for b in bin.bytes().rev() {
            match b {
                b'0' => bits.push(Signal::FALSE),
                b'1' => bits.push(Signal::TRUE),
                _ => return Err(format!("invalid binary digit '{}' in #b{bin}", b as char)),
            }
        }
        Ok(Self { bits })
    }

    #[inline]
    pub fn width(&self) -> usize {
        self.bits.len()
    }

    /// If constant and width <= 64 (or upper bits are all zero), return `u64`.
    pub fn as_const(&self) -> Option<u64> {
        let mut val = 0u64;
        for (i, &s) in self.bits.iter().enumerate() {
            let b = s.const_bool()?;
            if b {
                if i >= 64 {
                    return None;
                }
                val |= 1u64 << i;
            }
        }
        Some(val)
    }

    /// Return constant bit vector for arbitrary widths if all bits are constant.
    pub fn as_const_bits(&self) -> Option<Vec<bool>> {
        let mut out = Vec::with_capacity(self.bits.len());
        for &s in &self.bits {
            out.push(s.const_bool()?);
        }
        Some(out)
    }

    /// Zero-gate bit slice `[lo..=hi]`.
    pub fn extract(&self, hi: usize, lo: usize) -> Self {
        assert!(
            lo <= hi && hi < self.bits.len(),
            "extract bounds [{lo}..={hi}] out of width {}",
            self.bits.len()
        );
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

    /// Zero-gate repeat `k` times (`k >= 1`).
    pub fn repeat(&self, k: usize) -> Self {
        assert!(k >= 1, "repeat count must be >= 1");
        let mut bits = Vec::with_capacity(self.width() * k);
        for _ in 0..k {
            bits.extend_from_slice(&self.bits);
        }
        Self { bits }
    }

    /// Zero-gate bitwise NOT.
    pub fn bit_not(&self) -> Self {
        Self {
            bits: self.bits.iter().map(|&s| s.inv()).collect(),
        }
    }

    /// Zero-gate rotate left by `k` bits.
    pub fn rotate_left(&self, k: usize) -> Self {
        let w = self.width();
        let s = k % w;
        let mut bits = Vec::with_capacity(w);
        for i in 0..w {
            bits.push(self.bits[(i + w - s) % w]);
        }
        Self { bits }
    }

    /// Zero-gate rotate right by `k` bits.
    pub fn rotate_right(&self, k: usize) -> Self {
        let w = self.width();
        let s = k % w;
        let mut bits = Vec::with_capacity(w);
        for i in 0..w {
            bits.push(self.bits[(i + s) % w]);
        }
        Self { bits }
    }
}

/// Format an arbitrary-length LSB-first bit slice as a `"0x..."` hex string.
pub fn bits_to_hex_string(bits: &[bool]) -> String {
    if bits.is_empty() {
        return "0x0".to_string();
    }
    let hex_digits = (bits.len() + 3) / 4;
    let mut out = String::with_capacity(2 + hex_digits);
    out.push_str("0x");
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for d in (0..hex_digits).rev() {
        let mut nib = 0usize;
        for j in 0..4 {
            let idx = d * 4 + j;
            if idx < bits.len() && bits[idx] {
                nib |= 1 << j;
            }
        }
        out.push(HEX[nib] as char);
    }
    out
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
        assert!(width >= 1, "bit-vector width must be >= 1");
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
        self.var_with_width(name, self.width)
    }

    pub fn var_with_width(&mut self, name: &str, width: usize) -> Bv {
        if let Some(bv) = self.vars.get(name) {
            return bv.clone();
        }
        let mut bits = Vec::with_capacity(width);
        for _ in 0..width {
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
        if w <= 64 {
            if let (Some(ca), Some(cb)) = (a.as_const(), b.as_const()) {
                return Bv::constant(eval_op(op, ca, cb, w as u32), w);
            }
        }

        match op {
            Op::And => self.bv_and(a, b),
            Op::Or => self.bv_or(a, b),
            Op::Xor => self.bv_xor(a, b),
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
                let all_ones = Bv::all_ones(w);
                self.bv_ite(carry, &all_ones, &sum)
            }
            Op::SatSub => {
                let (diff, no_borrow) = self.bv_sub_borrow(a, b);
                let zero = Bv::zero(w);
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

    pub fn bv_and(&mut self, a: &Bv, b: &Bv) -> Bv {
        let w = a.width();
        debug_assert_eq!(w, b.width());
        Bv {
            bits: (0..w).map(|i| self.circuit.and(a.bits[i], b.bits[i])).collect(),
        }
    }

    pub fn bv_or(&mut self, a: &Bv, b: &Bv) -> Bv {
        let w = a.width();
        debug_assert_eq!(w, b.width());
        Bv {
            bits: (0..w).map(|i| self.circuit.or(a.bits[i], b.bits[i])).collect(),
        }
    }

    pub fn bv_xor(&mut self, a: &Bv, b: &Bv) -> Bv {
        let w = a.width();
        debug_assert_eq!(w, b.width());
        Bv {
            bits: (0..w).map(|i| self.circuit.xor(a.bits[i], b.bits[i])).collect(),
        }
    }

    pub fn bv_neg(&mut self, a: &Bv) -> Bv {
        let not_a = a.bit_not();
        let zero = Bv::zero(a.width());
        self.bv_add_carry(&not_a, &zero, Signal::TRUE).0
    }

    fn bool_to_bv(&self, s: Signal, width: usize) -> Bv {
        let mut bits = vec![Signal::FALSE; width];
        bits[0] = s;
        Bv { bits }
    }

    pub fn bv_ite(&mut self, cond: Signal, t: &Bv, e: &Bv) -> Bv {
        if cond == Signal::TRUE {
            return t.clone();
        }
        if cond == Signal::FALSE {
            return e.clone();
        }
        let w = t.width();
        debug_assert_eq!(w, e.width());
        let bits = (0..w)
            .map(|i| self.circuit.ite(cond, t.bits[i], e.bits[i]))
            .collect();
        Bv { bits }
    }

    /// Returns `(sum, carry_out)` for `a + b + cin` at any width.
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

    /// Returns `(a - b, a >= b)` at any width.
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
            if bit_eq != Signal::TRUE {
                eqs.push(bit_eq);
            }
        }
        self.circuit.and_many(&eqs)
    }

    pub fn bv_ne(&mut self, a: &Bv, b: &Bv) -> Signal {
        self.bv_eq(a, b).inv()
    }

    /// Unsigned `a >= b` at any width without constructing sum gates.
    pub fn bv_uge(&mut self, a: &Bv, b: &Bv) -> Signal {
        let w = a.width();
        debug_assert_eq!(w, b.width());
        if w <= 64 {
            if let (Some(ca), Some(cb)) = (a.as_const(), b.as_const()) {
                return Signal::from_bool(ca >= cb);
            }
        }
        let mut carry = Signal::TRUE;
        for i in 0..w {
            carry = self.circuit.majority3(a.bits[i], b.bits[i].inv(), carry);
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

    #[inline]
    pub fn bv_ugt(&mut self, a: &Bv, b: &Bv) -> Signal {
        self.bv_uge(b, a).inv()
    }

    /// Signed `a < b` at any width: flip MSB of both operands and compare unsigned.
    pub fn bv_slt(&mut self, a: &Bv, b: &Bv) -> Signal {
        let w = a.width();
        debug_assert_eq!(w, b.width());
        let mut a_adj = a.clone();
        let mut b_adj = b.clone();
        a_adj.bits[w - 1] = a_adj.bits[w - 1].inv();
        b_adj.bits[w - 1] = b_adj.bits[w - 1].inv();
        self.bv_ult(&a_adj, &b_adj)
    }

    #[inline]
    pub fn bv_sle(&mut self, a: &Bv, b: &Bv) -> Signal {
        self.bv_slt(b, a).inv()
    }

    #[inline]
    pub fn bv_sgt(&mut self, a: &Bv, b: &Bv) -> Signal {
        self.bv_slt(b, a)
    }

    #[inline]
    pub fn bv_sge(&mut self, a: &Bv, b: &Bv) -> Signal {
        self.bv_slt(a, b).inv()
    }

    /// Wallace / Carry-Save Adder tree multiplication modulo 2^w at ANY width,
    /// with arbitrary-width constant specialization AND Baugh-Wooley sign-extension
    /// compression (cuts x86 `PMADDWD`, `PMADDUBSW`, and `IMUL` gate counts 2x-4x).
    pub fn bv_mul(&mut self, a: &Bv, b: &Bv) -> Bv {
        let w = a.width();
        if let Some(ca_bits) = a.as_const_bits() {
            return self.bv_mul_const_bits(b, &ca_bits);
        }
        if let Some(cb_bits) = b.as_const_bits() {
            return self.bv_mul_const_bits(a, &cb_bits);
        }

        // Canonicalize operand order so `a * b` and `b * a` hash-cons to identical gates!
        let (a, b) = if a.bits.iter().map(|s| s.0).cmp(b.bits.iter().map(|s| s.0))
            == std::cmp::Ordering::Greater
        {
            (b, a)
        } else {
            (a, b)
        };

        // Detect zero-extended or sign-extended effective widths (`k < w`).
        let ext_a = detect_extension(a);
        let ext_b = detect_extension(b);
        if matches!(ext_a, OperandExt::Signed(ka) if ka < w)
            || matches!(ext_b, OperandExt::Signed(kb) if kb < w)
        {
            return self.bv_mul_baugh_wooley(a, ext_a, b, ext_b);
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

    /// Exact Baugh-Wooley multiplication mod 2^w for sign-extended / zero-extended operands.
    fn bv_mul_baugh_wooley(&mut self, a: &Bv, ext_a: OperandExt, b: &Bv, ext_b: OperandExt) -> Bv {
        let w = a.width();
        let mut cols: Vec<Vec<Signal>> = vec![Vec::new(); w];
        // Arbitrary-width constant offset accumulated via two's-complement bit additions mod 2^w.
        let mut const_offset: Vec<u8> = vec![0; w];

        let add_pow2 = |off: &mut [u8], pos: usize| {
            let mut carry = 1u8;
            let mut idx = pos;
            while carry != 0 && idx < off.len() {
                let sum = off[idx] + carry;
                off[idx] = sum & 1;
                carry = sum >> 1;
                idx += 1;
            }
        };
        let sub_pow2 = |off: &mut [u8], pos: usize| {
            // -2^pos mod 2^w == sum_{t=pos}^{w-1} 2^t
            for t in pos..off.len() {
                add_pow2(off, t);
            }
        };

        let (a_pos_len, a_sign) = match ext_a {
            OperandExt::Unsigned(k) => (k, None),
            OperandExt::Signed(k) => (k - 1, Some((k - 1, a.bits[k - 1]))),
        };
        let (b_pos_len, b_sign) = match ext_b {
            OperandExt::Unsigned(k) => (k, None),
            OperandExt::Signed(k) => (k - 1, Some((k - 1, b.bits[k - 1]))),
        };

        // 1. Positive body A * B
        for i in 0..a_pos_len {
            if a.bits[i] == Signal::FALSE {
                continue;
            }
            let max_j = b_pos_len.min(w - i);
            for j in 0..max_j {
                if b.bits[j] == Signal::FALSE {
                    continue;
                }
                let pp = self.circuit.and(a.bits[i], b.bits[j]);
                if pp != Signal::FALSE {
                    cols[i + j].push(pp);
                }
            }
        }

        // 2. Positive sign*sign term: (sa & sb) * 2^(pa + pb)
        if let (Some((pa, sa)), Some((pb, sb))) = (a_sign, b_sign) {
            if pa + pb < w {
                let pp = self.circuit.and(sa, sb);
                if pp != Signal::FALSE {
                    cols[pa + pb].push(pp);
                }
            }
        }

        // 3. Negative row -sa * B * 2^pa = sum_j !(sa & b[j]) * 2^(pa+j) + 2^pa - 2^(pa+len)
        if let Some((pa, sa)) = a_sign {
            let len = b_pos_len.min(w.saturating_sub(pa));
            if len > 0 {
                for j in 0..len {
                    let pp = self.circuit.and(sa, b.bits[j]).inv();
                    if pp != Signal::FALSE {
                        cols[pa + j].push(pp);
                    }
                }
                add_pow2(&mut const_offset, pa);
                if pa + len < w {
                    sub_pow2(&mut const_offset, pa + len);
                }
            }
        }

        // 4. Negative row -sb * A * 2^pb = sum_i !(a[i] & sb) * 2^(pb+i) + 2^pb - 2^(pb+len)
        if let Some((pb, sb)) = b_sign {
            let len = a_pos_len.min(w.saturating_sub(pb));
            if len > 0 {
                for i in 0..len {
                    let pp = self.circuit.and(a.bits[i], sb).inv();
                    if pp != Signal::FALSE {
                        cols[pb + i].push(pp);
                    }
                }
                add_pow2(&mut const_offset, pb);
                if pb + len < w {
                    sub_pow2(&mut const_offset, pb + len);
                }
            }
        }

        // 5. Fold constant offset bits into columns.
        for (i, &bit) in const_offset.iter().enumerate() {
            if bit != 0 {
                cols[i].push(Signal::TRUE);
            }
        }

        self.compress_columns(cols)
    }

    fn bv_mul_const_bits(&mut self, x: &Bv, c_bits: &[bool]) -> Bv {
        let w = x.width();
        let set_positions: Vec<usize> = c_bits
            .iter()
            .enumerate()
            .filter_map(|(i, &b)| if b { Some(i) } else { None })
            .collect();

        if set_positions.is_empty() {
            return Bv::zero(w);
        }
        if set_positions.len() == 1 {
            return self.bv_shl_const_raw(x, set_positions[0]);
        }

        // Sign-negation canonicalization: if `c` is signed-negative (`MSB == 1`, and != 2^(w-1)
        // since single-bit constants already returned above), canonicalize `x * c` as `-(x * (-c))`.
        // Unifies scalar/AVX2 opposite-sign constant multiplies and shrinks dense negative constants.
        if w >= 2 && c_bits[w - 1] {
            let neg_c = twos_complement_bits(c_bits);
            let pos_prod = self.bv_mul_const_bits(x, &neg_c);
            return self.bv_neg(&pos_prod);
        }

        // Narrow sign-extended operand folding:
        // For `x = sext_k(y)` (`1 <= k < w`), `x == x_lo - s * 2^(k-1) (mod 2^w)`, so
        // `x * c == x_lo * c + s * (-(c << (k - 1)) mod 2^w)` — 1 sign row instead of `(w-k+1)*popcount(c)`.
        if let OperandExt::Signed(k) = detect_extension(x) {
            if k >= 1 && k < w {
                let s = x.bits[k - 1];
                let mut cols: Vec<Vec<Signal>> = vec![Vec::new(); w];
                for &shift in &set_positions {
                    let lim = (k - 1).min(w - shift);
                    for j in 0..lim {
                        if x.bits[j] != Signal::FALSE {
                            cols[shift + j].push(x.bits[j]);
                        }
                    }
                }
                if s != Signal::FALSE {
                    let mut shifted_c = vec![false; w];
                    for &shift in &set_positions {
                        let pos = shift + (k - 1);
                        if pos < w {
                            shifted_c[pos] = true;
                        }
                    }
                    let neg_shifted = twos_complement_bits(&shifted_c);
                    for (pos, &bit) in neg_shifted.iter().enumerate() {
                        if bit {
                            cols[pos].push(s);
                        }
                    }
                }
                return self.compress_columns(cols);
            }
        }

        let mut cols: Vec<Vec<Signal>> = vec![Vec::new(); w];
        for shift in set_positions {
            for j in 0..(w - shift) {
                if x.bits[j] != Signal::FALSE {
                    cols[shift + j].push(x.bits[j]);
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
                cols[i].sort_unstable_by_key(|s| s.0);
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

    /// Exact unsigned restoring binary division `(q, r)` at ANY width matching SMT-LIB
    /// `bvudiv` / `bvurem`: when `b == 0`, returns `(all_ones, a)`.
    pub fn bv_udiv_urem(&mut self, a: &Bv, b: &Bv) -> (Bv, Bv) {
        let w = a.width();
        let all_ones = Bv::all_ones(w);
        let zero = Bv::zero(w);

        if let Some(cb_bits) = b.as_const_bits() {
            let set_positions: Vec<usize> = cb_bits
                .iter()
                .enumerate()
                .filter_map(|(i, &bit)| if bit { Some(i) } else { None })
                .collect();
            if set_positions.is_empty() {
                return (all_ones, a.clone());
            }
            if set_positions.len() == 1 {
                let sh = set_positions[0];
                let q = self.bv_shr_const_raw(a, sh);
                let mut r_bits = vec![Signal::FALSE; w];
                for i in 0..sh.min(w) {
                    r_bits[i] = a.bits[i];
                }
                return (q, Bv { bits: r_bits });
            }
            if w <= 64 {
                if let Some(d_u64) = b.as_const() {
                    return self.bv_udiv_urem_const_u64(a, d_u64);
                }
            }
        }

        let mut rem = Bv::zero(w + 1);
        let b_ext = b.zero_ext(1);
        let mut q_bits = vec![Signal::FALSE; w];

        for i in (0..w).rev() {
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

    /// Exact unsigned division and remainder `(q, r)` by a non-zero, non-power-of-two constant
    /// `d` at widths `2 <= w <= 64`, using an MSB single-comparator fast path (`d > 2^(w-1)`)
    /// and exact Granlund-Montgomery magic multiplication matching LLVM/GCC/rustc codegen
    /// (direct `w`-bit magic when `m < 2^w`, pre-shifting even divisors only when `m >= 2^w`).
    /// Avoids emitting an `O(w^2)` restoring divider circuit for constant divisors.
    fn bv_udiv_urem_const_u64(&mut self, a: &Bv, d: u64) -> (Bv, Bv) {
        let w = a.width();
        debug_assert!((2..=64).contains(&w));
        debug_assert!(d >= 3 && !d.is_power_of_two());

        let d128 = d as u128;
        if d128 > (1u128 << (w - 1)) {
            // `2 * d > 2^w`, so quotient is strictly 0 or 1.
            let d_bv = Bv::constant(d, w);
            let (diff, ge) = self.bv_sub_borrow(a, &d_bv);
            let q = self.bool_to_bv(ge, w);
            let r = self.bv_ite(ge, &diff, a);
            return (q, r);
        }

        // Exact Granlund-Montgomery search helper for `3 <= div < 2^(width - 1)`:
        // Find smallest `p` in `width .. 2*width` such that `e * nc < 2^p`
        // where `e = div - (2^p mod div)` and `nc = 2^width - 1 - (2^width mod div)`.
        // Because `div < 2^(width - 1)` and `width <= 64`, `p <= 127` and `e * nc < 2^127`
        // so all arithmetic stays strictly overflow-free inside `u128`.
        let find_magic = |width: usize, div: u128| -> (usize, u128) {
            let two_w = 1u128 << width;
            let nc = (two_w - 1) - (two_w % div);
            for p in width..(2 * width) {
                let two_p = 1u128 << p;
                let rem = two_p % div;
                // `div` is never a power of two, so `rem > 0`.
                let e = div - rem;
                if e * nc < two_p {
                    return (p, (two_p + e) / div);
                }
            }
            unreachable!("Granlund-Montgomery magic always exists for p < 2*width")
        };

        // Try direct full-width magic first (matches LLVM/GCC/rustc for e.g. `d = 10` -> `0xcccccccd`).
        // Only pre-shift even divisors by `d.trailing_zeros()` if the direct magic overflows `w` bits.
        let direct = find_magic(w, d128);
        let tz = d.trailing_zeros() as usize;
        let (k, w_eff, d_eff, magic_p, magic_m) = if tz > 0 && direct.1 >= (1u128 << w) {
            let w_e = w - tz;
            let d_e = d128 >> tz;
            let (p_e, m_e) = find_magic(w_e, d_e);
            (tz, w_e, d_e, p_e, m_e)
        } else {
            (0usize, w, d128, direct.0, direct.1)
        };

        let a_hi = if k == 0 { a.clone() } else { a.extract(w - 1, k) };
        let m_width = (128 - magic_m.leading_zeros()) as usize;
        let prod_w = w_eff + m_width;
        let m_bits: Vec<bool> = (0..prod_w)
            .map(|i| i < 128 && ((magic_m >> i) & 1) != 0)
            .collect();
        let a_ext = a_hi.zero_ext(prod_w - w_eff);
        let prod = self.bv_mul_const_bits(&a_ext, &m_bits);
        let hi = (prod_w - 1).min(magic_p + w_eff - 1);
        let q_slice = prod.extract(hi, magic_p);
        let q_eff = if q_slice.width() < w_eff {
            q_slice.zero_ext(w_eff - q_slice.width())
        } else {
            q_slice
        };

        let d_eff_bits: Vec<bool> = (0..w_eff)
            .map(|i| ((d_eff >> i) & 1) != 0)
            .collect();
        let qd = self.bv_mul_const_bits(&q_eff, &d_eff_bits);
        let r_hi = self.bv_sub_borrow(&a_hi, &qd).0;

        let q = if k > 0 { q_eff.zero_ext(k) } else { q_eff };
        let r = if k > 0 {
            let mut bits = Vec::with_capacity(w);
            bits.extend_from_slice(&a.bits[..k]);
            bits.extend_from_slice(&r_hi.bits);
            Bv { bits }
        } else {
            r_hi
        };
        (q, r)
    }

    /// Exact SMT-LIB2 two's complement signed division and remainder `(bvsdiv, bvsrem)`.
    /// Handles `b == 0` (`s >= 0 => -1`, `s < 0 => 1`; `srem(s, 0) = s`) and `INT_MIN / -1` exactly.
    pub fn bv_sdiv_srem(&mut self, a: &Bv, b: &Bv) -> (Bv, Bv) {
        let w = a.width();
        let sign_a = a.bits[w - 1];
        let sign_b = b.bits[w - 1];
        let neg_a = self.bv_neg(a);
        let neg_b = self.bv_neg(b);
        let abs_a = self.bv_ite(sign_a, &neg_a, a);
        let abs_b = self.bv_ite(sign_b, &neg_b, b);
        let (uq, ur) = self.bv_udiv_urem(&abs_a, &abs_b);

        let q_neg_cond = self.circuit.xor(sign_a, sign_b);
        let neg_uq = self.bv_neg(&uq);
        let sq = self.bv_ite(q_neg_cond, &neg_uq, &uq);

        let neg_ur = self.bv_neg(&ur);
        let sr = self.bv_ite(sign_a, &neg_ur, &ur);
        (sq, sr)
    }

    /// Exact SMT-LIB2 two's complement signed modulo (`bvsmod`, sign follows divisor `b`).
    pub fn bv_smod(&mut self, a: &Bv, b: &Bv) -> Bv {
        let w = a.width();
        let sign_a = a.bits[w - 1];
        let sign_b = b.bits[w - 1];
        let neg_a = self.bv_neg(a);
        let neg_b = self.bv_neg(b);
        let abs_a = self.bv_ite(sign_a, &neg_a, a);
        let abs_b = self.bv_ite(sign_b, &neg_b, b);
        let (_, u) = self.bv_udiv_urem(&abs_a, &abs_b);

        let zero = Bv::zero(w);
        let u_is_zero = self.bv_eq(&u, &zero);
        let neg_u = self.bv_neg(&u);

        // 4 sign combinations per SMT-LIB2 FixedSizeBitVectors spec:
        // (0, 0) => u
        // (1, 0) => -u + b
        // (0, 1) => u + b
        // (1, 1) => -u
        let c10 = self.bv_add_carry(&neg_u, b, Signal::FALSE).0;
        let c01 = self.bv_add_carry(&u, b, Signal::FALSE).0;
        let b_pos = self.bv_ite(sign_a, &c10, &u);
        let b_neg = self.bv_ite(sign_a, &neg_u, &c01);
        let raw = self.bv_ite(sign_b, &b_neg, &b_pos);
        self.bv_ite(u_is_zero, &zero, &raw)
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

    // --- Pare Loop IR v2 shifts (wrapping shift count modulo w for power-of-two widths) ---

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

    // --- Strict SMT-LIB2 shifts (return 0 / sign-fill whenever shift_amount >= width) ---

    fn smt2_shift_overflow(&mut self, b: &Bv, w: usize, stages: usize) -> Signal {
        if w == 1 {
            return b.bits[0];
        }
        if w.is_power_of_two() {
            return self.circuit.or_many(&b.bits[stages..w]);
        }
        let w_bv = Bv::from_usize(w, w);
        self.bv_uge(b, &w_bv)
    }

    pub fn bv_shl_smt2(&mut self, a: &Bv, b: &Bv) -> Bv {
        let w = a.width();
        if let Some(cb_bits) = b.as_const_bits() {
            let shift = const_bits_to_usize_capped(&cb_bits, w);
            return self.bv_shl_const_raw(a, shift);
        }
        let stages = ceil_log2(w).min(w);
        let mut cur = a.clone();
        for stage in 0..stages {
            let amt = 1usize << stage;
            let sel = b.bits[stage];
            if sel == Signal::FALSE {
                continue;
            }
            let shifted = self.bv_shl_const_raw(&cur, amt);
            cur = self.bv_ite(sel, &shifted, &cur);
        }
        let ovf = self.smt2_shift_overflow(b, w, stages);
        let zero = Bv::zero(w);
        self.bv_ite(ovf, &zero, &cur)
    }

    pub fn bv_lshr_smt2(&mut self, a: &Bv, b: &Bv) -> Bv {
        let w = a.width();
        if let Some(cb_bits) = b.as_const_bits() {
            let shift = const_bits_to_usize_capped(&cb_bits, w);
            return self.bv_shr_const_raw(a, shift);
        }
        let stages = ceil_log2(w).min(w);
        let mut cur = a.clone();
        for stage in 0..stages {
            let amt = 1usize << stage;
            let sel = b.bits[stage];
            if sel == Signal::FALSE {
                continue;
            }
            let shifted = self.bv_shr_const_raw(&cur, amt);
            cur = self.bv_ite(sel, &shifted, &cur);
        }
        let ovf = self.smt2_shift_overflow(b, w, stages);
        let zero = Bv::zero(w);
        self.bv_ite(ovf, &zero, &cur)
    }

    pub fn bv_ashr_smt2(&mut self, a: &Bv, b: &Bv) -> Bv {
        let w = a.width();
        if let Some(cb_bits) = b.as_const_bits() {
            let shift = const_bits_to_usize_capped(&cb_bits, w);
            return self.bv_ashr_const_raw(a, shift);
        }
        let stages = ceil_log2(w).min(w);
        let mut cur = a.clone();
        for stage in 0..stages {
            let amt = 1usize << stage;
            let sel = b.bits[stage];
            if sel == Signal::FALSE {
                continue;
            }
            let shifted = self.bv_ashr_const_raw(&cur, amt);
            cur = self.bv_ite(sel, &shifted, &cur);
        }
        let ovf = self.smt2_shift_overflow(b, w, stages);
        let sign_fill = Bv {
            bits: vec![a.bits[w - 1]; w],
        };
        self.bv_ite(ovf, &sign_fill, &cur)
    }

    /// 1-bit bitwise OR reduction (`bvredor`).
    pub fn bv_redor(&mut self, a: &Bv) -> Bv {
        Bv {
            bits: vec![self.circuit.or_many(&a.bits)],
        }
    }

    /// 1-bit bitwise AND reduction (`bvredand`).
    pub fn bv_redand(&mut self, a: &Bv) -> Bv {
        Bv {
            bits: vec![self.circuit.and_many(&a.bits)],
        }
    }

    /// Dynamic rotate left (`ext_rotate_left(a, b)`): rotates `a` left by `b mod width`.
    pub fn bv_ext_rotate_left(&mut self, a: &Bv, b: &Bv) -> Bv {
        let w = a.width();
        debug_assert_eq!(w, b.width());
        if w <= 1 {
            return a.clone();
        }
        if let Some(cb_bits) = b.as_const_bits() {
            let mut rem = 0usize;
            for &bit in cb_bits.iter().rev() {
                rem = (rem * 2 + usize::from(bit)) % w;
            }
            return a.rotate_left(rem);
        }
        let rot_amt = if w.is_power_of_two() {
            b.clone()
        } else {
            let w_bv = Bv::from_usize(w, w);
            self.bv_udiv_urem(b, &w_bv).1
        };
        let stages = ceil_log2(w).min(w);
        let mut cur = a.clone();
        for stage in 0..stages {
            let amt = 1usize << stage;
            let sel = rot_amt.bits[stage];
            if sel == Signal::FALSE {
                continue;
            }
            let rotated = cur.rotate_left(amt);
            cur = self.bv_ite(sel, &rotated, &cur);
        }
        cur
    }

    /// Dynamic rotate right (`ext_rotate_right(a, b)`): rotates `a` right by `b mod width`.
    pub fn bv_ext_rotate_right(&mut self, a: &Bv, b: &Bv) -> Bv {
        let w = a.width();
        debug_assert_eq!(w, b.width());
        if w <= 1 {
            return a.clone();
        }
        if let Some(cb_bits) = b.as_const_bits() {
            let mut rem = 0usize;
            for &bit in cb_bits.iter().rev() {
                rem = (rem * 2 + usize::from(bit)) % w;
            }
            return a.rotate_right(rem);
        }
        let rot_amt = if w.is_power_of_two() {
            b.clone()
        } else {
            let w_bv = Bv::from_usize(w, w);
            self.bv_udiv_urem(b, &w_bv).1
        };
        let stages = ceil_log2(w).min(w);
        let mut cur = a.clone();
        for stage in 0..stages {
            let amt = 1usize << stage;
            let sel = rot_amt.bits[stage];
            if sel == Signal::FALSE {
                continue;
            }
            let rotated = cur.rotate_right(amt);
            cur = self.bv_ite(sel, &rotated, &cur);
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
                let w_const = Bv::from_usize(w, w);
                let sh_lt = self.bv_ult(&sh, &w_const);
                let one = Bv::constant(1, w);
                let pow = self.bv_shl(&one, &sh);
                let k_eq = self.bv_eq(&k, &pow);
                self.circuit.and(sh_lt, k_eq)
            }
        }
    }

    pub fn assert_signal(&mut self, sig: Signal) {
        let lit = self.lowerer.lower(&self.circuit, &mut self.sat, sig);
        self.sat.add_unit(lit);
    }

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
            for (i, &sig) in bv.bits.iter().enumerate().take(64) {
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

#[derive(Debug, Clone, Copy)]
enum OperandExt {
    Unsigned(usize),
    Signed(usize),
}

fn detect_extension(x: &Bv) -> OperandExt {
    let w = x.width();
    // Trim trailing FALSE bits (zero-extension).
    let mut zlen = w;
    while zlen > 0 && x.bits[zlen - 1] == Signal::FALSE {
        zlen -= 1;
    }
    if zlen < w {
        return OperandExt::Unsigned(zlen);
    }
    // Trim trailing identical sign bits (sign-extension).
    if w >= 2 {
        let top = x.bits[w - 1];
        let mut slen = w;
        while slen >= 2 && x.bits[slen - 2] == top {
            slen -= 1;
        }
        if slen < w {
            return OperandExt::Signed(slen);
        }
    }
    OperandExt::Unsigned(w)
}

#[inline]
fn ceil_log2(w: usize) -> usize {
    if w <= 1 {
        0
    } else {
        (usize::BITS - (w - 1).leading_zeros()) as usize
    }
}

fn const_bits_to_usize_capped(bits: &[bool], cap: usize) -> usize {
    let mut val = 0usize;
    for (i, &b) in bits.iter().enumerate() {
        if b {
            if i >= usize::BITS as usize {
                return cap;
            }
            let add = 1usize << i;
            val = val.saturating_add(add);
            if val >= cap {
                return cap;
            }
        }
    }
    val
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
    if out_width <= 64
        && out_width == cand.infer_width(width as u32)
        && crate::ring::ring_equiv(orig, cand, out_width)
    {
        return Ok(BvResult::Unsat);
    }

    if width <= 64 {
        if let Some(cex) = concrete_counterexample(orig, cand, guard, width) {
            return Ok(BvResult::Sat(cex));
        }
    }

    let (lhs, rhs) = if out_width <= 64 && out_width == width as u32 {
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
            if width <= 64 {
                let ov = eval_expr(orig, &model, width as u32);
                let cv = eval_expr(cand, &model, width as u32);
                if ov == cv {
                    return Err(format!("spurious SAT counterexample: {model:?}"));
                }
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

/// Arbitrary-width LSB-first two's complement negation (`-c mod 2^w`).
fn twos_complement_bits(bits: &[bool]) -> Vec<bool> {
    let mut out = Vec::with_capacity(bits.len());
    let mut carry = true;
    for &b in bits {
        let inv = !b;
        out.push(inv ^ carry);
        carry = inv && carry;
    }
    out
}
