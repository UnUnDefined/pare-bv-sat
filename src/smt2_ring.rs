//! Exact mod-2^w word-level commutative-ring normalizer (up to 256 bits) + unsigned
//! interval/bounds tracker + x86-64 multi-limb (`MULX`/`ADCX`/`ADOX`/`SBB`) carry-chain
//! coalescing for `smt2_parser.rs`.
//!
//! Soundness invariants:
//! - `RingPoly` is an exact polynomial in `Z / 2^w Z` over atomic bit-vectors (identified by
//!   their bit-level `Signal` slice so hash-consed / GF(2)-collapsed atoms unify automatically).
//! - Unsigned intervals `[min_val, max_val]` are sound over-approximations (`min_val <= x <= max_val`)
//!   used both to prove `no_unsigned_overflow` for exact `zero_extend` polynomial lifting AND to
//!   discharge x86-64 Family-5 linear pointer/bounds/page-safety guards before bit-blasting!
//! - Carry-chain recombination for `concat(H, L)` mod 2^(w_h + w_l) uses the exact ring
//!   homomorphism `((A + c) mod 2^w_h) * 2^w_l + lo == A * 2^w_l + S (mod 2^(w_h + w_l))`
//!   whenever `L = S[w_l-1:0]` and `c = zext(S[w_s-1:w_l])`.

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::aig::Signal;
use crate::bv::Bv;

/// Compact 256-bit unsigned integer (`[lo, hi]` as two `u128`s) for zero-dependency
/// exact modular arithmetic up to 256 bits (covers 4×64-bit x86 multi-limb arithmetic!).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct U256 {
    pub hi: u128,
    pub lo: u128,
}

impl U256 {
    pub const ZERO: Self = Self { hi: 0, lo: 0 };
    pub const ONE: Self = Self { hi: 0, lo: 1 };
    pub const MAX: Self = Self {
        hi: u128::MAX,
        lo: u128::MAX,
    };

    #[inline]
    pub fn from_u128(v: u128) -> Self {
        Self { hi: 0, lo: v }
    }

    pub fn mask(width: usize) -> Self {
        if width == 0 {
            Self::ZERO
        } else if width < 128 {
            Self {
                hi: 0,
                lo: (1u128 << width) - 1,
            }
        } else if width == 128 {
            Self {
                hi: 0,
                lo: u128::MAX,
            }
        } else if width < 256 {
            Self {
                hi: (1u128 << (width - 128)) - 1,
                lo: u128::MAX,
            }
        } else {
            Self::MAX
        }
    }

    pub fn from_bool_bits(bits: &[bool]) -> Option<Self> {
        if bits.len() > 256 {
            return None;
        }
        let mut lo = 0u128;
        let mut hi = 0u128;
        for (i, &b) in bits.iter().enumerate() {
            if b {
                if i < 128 {
                    lo |= 1u128 << i;
                } else {
                    hi |= 1u128 << (i - 128);
                }
            }
        }
        Some(Self { hi, lo })
    }

    pub fn to_bv(self, width: usize) -> Bv {
        let mut bits = Vec::with_capacity(width);
        for i in 0..width {
            let bit = if i < 128 {
                ((self.lo >> i) & 1) != 0
            } else if i < 256 {
                ((self.hi >> (i - 128)) & 1) != 0
            } else {
                false
            };
            bits.push(Signal::from_bool(bit));
        }
        Bv { bits }
    }

    #[inline]
    pub fn is_zero(self) -> bool {
        self.hi == 0 && self.lo == 0
    }

    #[inline]
    pub fn trailing_zeros(self) -> usize {
        if self.lo != 0 {
            self.lo.trailing_zeros() as usize
        } else if self.hi != 0 {
            128 + self.hi.trailing_zeros() as usize
        } else {
            256
        }
    }

    #[inline]
    pub fn bitand(self, rhs: Self) -> Self {
        Self {
            hi: self.hi & rhs.hi,
            lo: self.lo & rhs.lo,
        }
    }

    #[inline]
    pub fn bitor(self, rhs: Self) -> Self {
        Self {
            hi: self.hi | rhs.hi,
            lo: self.lo | rhs.lo,
        }
    }

    #[inline]
    pub fn bitnot(self) -> Self {
        Self {
            hi: !self.hi,
            lo: !self.lo,
        }
    }

    #[inline]
    pub fn wrapping_add(self, rhs: Self) -> Self {
        let (lo, c) = self.lo.overflowing_add(rhs.lo);
        let hi = self.hi.wrapping_add(rhs.hi).wrapping_add(u128::from(c));
        Self { hi, lo }
    }

    #[inline]
    pub fn checked_add_width(self, rhs: Self, width: usize) -> Option<Self> {
        let (lo, c1) = self.lo.overflowing_add(rhs.lo);
        let (hi1, c2) = self.hi.overflowing_add(rhs.hi);
        let (hi, c3) = hi1.overflowing_add(u128::from(c1));
        if c2 || c3 {
            return None;
        }
        let sum = Self { hi, lo };
        if sum <= Self::mask(width) {
            Some(sum)
        } else {
            None
        }
    }

    #[inline]
    pub fn wrapping_sub(self, rhs: Self) -> Self {
        let (lo, b) = self.lo.overflowing_sub(rhs.lo);
        let hi = self.hi.wrapping_sub(rhs.hi).wrapping_sub(u128::from(b));
        Self { hi, lo }
    }

    #[inline]
    pub fn wrapping_neg(self) -> Self {
        Self::ZERO.wrapping_sub(self)
    }

    #[inline]
    pub fn shl(self, shift: usize) -> Self {
        if shift == 0 {
            self
        } else if shift < 128 {
            Self {
                hi: (self.hi << shift) | (self.lo >> (128 - shift)),
                lo: self.lo << shift,
            }
        } else if shift < 256 {
            Self {
                hi: self.lo << (shift - 128),
                lo: 0,
            }
        } else {
            Self::ZERO
        }
    }

    #[inline]
    pub fn lshr(self, shift: usize) -> Self {
        if shift == 0 {
            self
        } else if shift < 128 {
            Self {
                hi: self.hi >> shift,
                lo: (self.lo >> shift) | (self.hi << (128 - shift)),
            }
        } else if shift < 256 {
            Self {
                hi: 0,
                lo: self.hi >> (shift - 128),
            }
        } else {
            Self::ZERO
        }
    }

    pub fn wrapping_mul(self, rhs: Self) -> Self {
        // Exact 256-bit mod 2^256 multiplication using 64-bit limbs.
        let a = [
            self.lo as u64 as u128,
            (self.lo >> 64) as u64 as u128,
            self.hi as u64 as u128,
            (self.hi >> 64) as u64 as u128,
        ];
        let b = [
            rhs.lo as u64 as u128,
            (rhs.lo >> 64) as u64 as u128,
            rhs.hi as u64 as u128,
            (rhs.hi >> 64) as u64 as u128,
        ];
        let mut r = [0u128; 4];
        for i in 0..4 {
            let mut carry = 0u128;
            for j in 0..(4 - i) {
                let prod = a[i] * b[j] + r[i + j] + carry;
                r[i + j] = prod & 0xFFFF_FFFF_FFFF_FFFF;
                carry = prod >> 64;
            }
        }
        Self {
            lo: r[0] | (r[1] << 64),
            hi: r[2] | (r[3] << 64),
        }
    }

    /// Exact checked multiplication within `width <= 256` bits (returns `None` on overflow).
    pub fn checked_mul_width(self, rhs: Self, width: usize) -> Option<Self> {
        if self.is_zero() || rhs.is_zero() {
            return Some(Self::ZERO);
        }
        let a = [
            self.lo as u64 as u128,
            (self.lo >> 64) as u64 as u128,
            self.hi as u64 as u128,
            (self.hi >> 64) as u64 as u128,
        ];
        let b = [
            rhs.lo as u64 as u128,
            (rhs.lo >> 64) as u64 as u128,
            rhs.hi as u64 as u128,
            (rhs.hi >> 64) as u64 as u128,
        ];
        let mut r = [0u128; 8];
        for i in 0..4 {
            let mut carry = 0u128;
            for j in 0..4 {
                let prod = a[i] * b[j] + r[i + j] + carry;
                r[i + j] = prod & 0xFFFF_FFFF_FFFF_FFFF;
                carry = prod >> 64;
            }
            r[i + 4] += carry;
        }
        if r[4] != 0 || r[5] != 0 || r[6] != 0 || r[7] != 0 {
            return None;
        }
        let prod = Self {
            lo: r[0] | (r[1] << 64),
            hi: r[2] | (r[3] << 64),
        };
        if prod <= Self::mask(width) {
            Some(prod)
        } else {
            None
        }
    }
}

/// Exact unsigned interval `[lo, hi]` for a bit-vector of width `w <= 256`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UInterval {
    pub lo: U256,
    pub hi: U256,
}

impl UInterval {
    pub fn full(width: usize) -> Self {
        Self {
            lo: U256::ZERO,
            hi: U256::mask(width),
        }
    }

    pub fn exact(v: U256) -> Self {
        Self { lo: v, hi: v }
    }

    pub fn add(a: Self, b: Self, width: usize) -> (Self, bool) {
        if let Some(hi) = a.hi.checked_add_width(b.hi, width) {
            let lo = a.lo.wrapping_add(b.lo);
            (Self { lo, hi }, true)
        } else {
            (Self::full(width), false)
        }
    }

    pub fn sub(a: Self, b: Self, width: usize) -> (Self, bool) {
        if a.lo >= b.hi {
            (
                Self {
                    lo: a.lo.wrapping_sub(b.hi),
                    hi: a.hi.wrapping_sub(b.lo),
                },
                true,
            )
        } else {
            (Self::full(width), false)
        }
    }

    pub fn mul(a: Self, b: Self, width: usize) -> (Self, bool) {
        if let Some(hi) = a.hi.checked_mul_width(b.hi, width) {
            let lo = a.lo.wrapping_mul(b.lo);
            (Self { lo, hi }, true)
        } else {
            (Self::full(width), false)
        }
    }

    pub fn bitand(a: Self, b: Self) -> Self {
        // Sound upper bound: `x & y <= min(x, y)`.
        Self {
            lo: U256::ZERO,
            hi: a.hi.min(b.hi),
        }
    }

    pub fn bitor(a: Self, b: Self, width: usize) -> Self {
        // Sound lower bound: `x | y >= max(x, y)`.
        Self {
            lo: a.lo.max(b.lo),
            hi: U256::mask(width),
        }
    }

    pub fn lshr_const(a: Self, shift: usize) -> Self {
        Self {
            lo: a.lo.lshr(shift),
            hi: a.hi.lshr(shift),
        }
    }

    pub fn shl_const(a: Self, shift: usize, width: usize) -> (Self, bool) {
        if shift >= width {
            return (Self::exact(U256::ZERO), true);
        }
        // Check if shifting `a.hi` loses any set bits above `width`.
        if a.hi.lshr(width - shift).is_zero() {
            (
                Self {
                    lo: a.lo.shl(shift),
                    hi: a.hi.shl(shift),
                },
                true,
            )
        } else {
            (Self::full(width), false)
        }
    }

    pub fn udiv(a: Self, b: Self, width: usize) -> Self {
        if b.lo.is_zero() {
            return Self::full(width);
        }
        if width <= 128 && a.hi.hi == 0 && b.hi.hi == 0 {
            let lo = a.lo.lo / b.hi.lo;
            let hi = a.hi.lo / b.lo.lo;
            return Self {
                lo: U256::from_u128(lo),
                hi: U256::from_u128(hi),
            };
        }
        Self {
            lo: U256::ZERO,
            hi: a.hi,
        }
    }

    pub fn urem(a: Self, b: Self, _width: usize) -> Self {
        let hi = if b.lo.is_zero() {
            a.hi
        } else {
            a.hi.min(b.hi.wrapping_sub(U256::ONE))
        };
        Self { lo: U256::ZERO, hi }
    }

    pub fn join(a: Self, b: Self) -> Self {
        Self {
            lo: a.lo.min(b.lo),
            hi: a.hi.max(b.hi),
        }
    }

    /// Soundly decide `a < b` (unsigned) if intervals are strictly separated!
    pub fn provably_ult(a: Self, b: Self) -> Option<bool> {
        if a.hi < b.lo {
            Some(true)
        } else if a.lo >= b.hi {
            Some(false)
        } else {
            None
        }
    }

    /// Soundly decide `a <= b` (unsigned) if intervals are separated!
    pub fn provably_ule(a: Self, b: Self) -> Option<bool> {
        if a.hi <= b.lo {
            Some(true)
        } else if a.lo > b.hi {
            Some(false)
        } else {
            None
        }
    }

    /// Tighten unsigned interval using constant `Signal::FALSE` / `Signal::TRUE` known bits of `bv`.
    pub fn tighten_known_bits(self, bv: &Bv) -> Self {
        let w = bv.width();
        if w == 0 || w > 256 {
            return self;
        }
        let mut k0_lo = 0u128;
        let mut k0_hi = 0u128;
        let mut k1_lo = 0u128;
        let mut k1_hi = 0u128;
        for (i, &s) in bv.bits.iter().enumerate() {
            if s == Signal::FALSE {
                if i < 128 {
                    k0_lo |= 1u128 << i;
                } else {
                    k0_hi |= 1u128 << (i - 128);
                }
            } else if s == Signal::TRUE {
                if i < 128 {
                    k1_lo |= 1u128 << i;
                } else {
                    k1_hi |= 1u128 << (i - 128);
                }
            }
        }
        let known_ones = U256 { hi: k1_hi, lo: k1_lo };
        let known_zeros = U256 { hi: k0_hi, lo: k0_lo };
        let max_by_bits = U256::mask(w).bitand(known_zeros.bitnot());
        let lo = self.lo.max(known_ones);
        let hi = self.hi.min(max_by_bits);
        if lo <= hi {
            Self { lo, hi }
        } else {
            self
        }
    }

    /// Soundly decide `a == b` if disjoint or both exact!
    pub fn provably_eq(a: Self, b: Self) -> Option<bool> {
        if a.lo == a.hi && b.lo == b.hi {
            Some(a.lo == b.lo)
        } else if a.hi < b.lo || b.hi < a.lo {
            Some(false)
        } else {
            None
        }
    }
}

const MAX_RING_TERMS: usize = 256;

/// Exact polynomial in `Z / 2^width Z` (`1 <= width <= 256`) over sorted monomials of atom IDs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RingPoly {
    pub width: usize,
    /// Monomial (sorted atom IDs; empty vec = constant 1) -> non-zero coeff mod `2^width`.
    pub terms: BTreeMap<Vec<u32>, U256>,
    /// True iff this polynomial's value in Z matches its value mod `2^width` (no unsigned overflow).
    pub no_uoverflow: bool,
}

impl RingPoly {
    pub fn constant(width: usize, val: U256) -> Self {
        let m = U256::mask(width);
        let c = val.bitand(m);
        let mut terms = BTreeMap::new();
        if !c.is_zero() {
            terms.insert(Vec::new(), c);
        }
        Self {
            width,
            terms,
            no_uoverflow: true,
        }
    }

    pub fn atom(width: usize, id: u32) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(vec![id], U256::ONE);
        Self {
            width,
            terms,
            no_uoverflow: true,
        }
    }

    pub fn add(&self, rhs: &Self, no_uoverflow: bool) -> Option<Self> {
        if self.width != rhs.width {
            return None;
        }
        let mask = U256::mask(self.width);
        let mut terms = self.terms.clone();
        for (m, &c) in &rhs.terms {
            let entry = terms.entry(m.clone()).or_insert(U256::ZERO);
            *entry = entry.wrapping_add(c).bitand(mask);
            if entry.is_zero() {
                terms.remove(m);
            }
        }
        if terms.len() > MAX_RING_TERMS {
            return None;
        }
        Some(Self {
            width: self.width,
            terms,
            no_uoverflow: self.no_uoverflow && rhs.no_uoverflow && no_uoverflow,
        })
    }

    pub fn sub(&self, rhs: &Self, _no_uoverflow: bool) -> Option<Self> {
        if self.width != rhs.width {
            return None;
        }
        let mask = U256::mask(self.width);
        let mut terms = self.terms.clone();
        for (m, &c) in &rhs.terms {
            let entry = terms.entry(m.clone()).or_insert(U256::ZERO);
            *entry = entry.wrapping_sub(c).bitand(mask);
            if entry.is_zero() {
                terms.remove(m);
            }
        }
        if terms.len() > MAX_RING_TERMS {
            return None;
        }
        Some(Self {
            width: self.width,
            terms,
            // Subtraction can produce negative mod-2^w coefficients, so never mark as
            // pure non-negative overflow-free integer sum.
            no_uoverflow: false,
        })
    }

    pub fn neg(&self) -> Self {
        let mask = U256::mask(self.width);
        let mut terms = BTreeMap::new();
        for (m, &c) in &self.terms {
            let nc = c.wrapping_neg().bitand(mask);
            if !nc.is_zero() {
                terms.insert(m.clone(), nc);
            }
        }
        Self {
            width: self.width,
            terms,
            no_uoverflow: self.terms.is_empty(),
        }
    }

    /// Exact two's-complement bitwise NOT in `Z / 2^w Z`: `~x == -x - 1 (mod 2^w)`.
    pub fn bit_not(&self) -> Option<Self> {
        let neg = self.neg();
        let one = Self::constant(self.width, U256::ONE);
        neg.sub(&one, false)
    }

    pub fn shl_const(&self, shift: usize, no_uoverflow: bool) -> Self {
        if shift >= self.width {
            return Self::constant(self.width, U256::ZERO);
        }
        let mask = U256::mask(self.width);
        let mut terms = BTreeMap::new();
        for (m, &c) in &self.terms {
            let sc = c.shl(shift).bitand(mask);
            if !sc.is_zero() {
                terms.insert(m.clone(), sc);
            }
        }
        Self {
            width: self.width,
            terms,
            no_uoverflow: self.no_uoverflow && no_uoverflow,
        }
    }

    /// Exact logical right shift by `shift` when `self` is proved unsigned-overflow-free
    /// AND every monomial coefficient is divisible by `2^shift`.
    pub fn shr_const_exact(&self, shift: usize) -> Option<Self> {
        if !self.no_uoverflow {
            return None;
        }
        if shift == 0 {
            return Some(self.clone());
        }
        if shift >= self.width {
            return Some(Self::constant(self.width, U256::ZERO));
        }
        for &c in self.terms.values() {
            if c.trailing_zeros() < shift {
                return None;
            }
        }
        let mut terms = BTreeMap::new();
        for (m, &c) in &self.terms {
            let sc = c.lshr(shift);
            if !sc.is_zero() {
                terms.insert(m.clone(), sc);
            }
        }
        Some(Self {
            width: self.width,
            terms,
            no_uoverflow: true,
        })
    }

    pub fn scale_const(&self, factor: U256, no_uoverflow: bool) -> Self {
        let mask = U256::mask(self.width);
        let f = factor.bitand(mask);
        if f.is_zero() {
            return Self::constant(self.width, U256::ZERO);
        }
        let mut terms = BTreeMap::new();
        for (m, &c) in &self.terms {
            let sc = c.wrapping_mul(f).bitand(mask);
            if !sc.is_zero() {
                terms.insert(m.clone(), sc);
            }
        }
        Self {
            width: self.width,
            terms,
            no_uoverflow: self.no_uoverflow && no_uoverflow,
        }
    }

    pub fn mul(&self, rhs: &Self, no_uoverflow: bool) -> Option<Self> {
        self.mul_with_bools(rhs, no_uoverflow, None)
    }

    pub fn mul_with_bools(
        &self,
        rhs: &Self,
        no_uoverflow: bool,
        bool_atoms: Option<&HashSet<u32>>,
    ) -> Option<Self> {
        if self.width != rhs.width {
            return None;
        }
        if self.terms.len() * rhs.terms.len() > MAX_RING_TERMS * 4 {
            return None;
        }
        let mask = U256::mask(self.width);
        let mut terms: BTreeMap<Vec<u32>, U256> = BTreeMap::new();
        for (m1, &c1) in &self.terms {
            for (m2, &c2) in &rhs.terms {
                let prod_c = c1.wrapping_mul(c2).bitand(mask);
                if prod_c.is_zero() {
                    continue;
                }
                let mut merged = Vec::with_capacity(m1.len() + m2.len());
                merged.extend_from_slice(m1);
                merged.extend_from_slice(m2);
                merged.sort_unstable();
                if let Some(ba) = bool_atoms {
                    // Boolean 0/1 atoms are idempotent (`b * b == b` in Z / 2^w Z)!
                    let mut write = 0usize;
                    for read in 0..merged.len() {
                        let v = merged[read];
                        if write > 0 && merged[write - 1] == v && ba.contains(&v) {
                            continue;
                        }
                        merged[write] = v;
                        write += 1;
                    }
                    merged.truncate(write);
                }
                let key_clone = merged.clone();
                let entry = terms.entry(merged).or_insert(U256::ZERO);
                *entry = entry.wrapping_add(prod_c).bitand(mask);
                if entry.is_zero() {
                    terms.remove(&key_clone);
                }
                if terms.len() > MAX_RING_TERMS {
                    return None;
                }
            }
        }
        Some(Self {
            width: self.width,
            terms,
            no_uoverflow: self.no_uoverflow && rhs.no_uoverflow && no_uoverflow,
        })
    }

    /// Return `Some(c)` if this polynomial is identically equal to constant `c`.
    pub fn as_const(&self) -> Option<U256> {
        if self.terms.is_empty() {
            Some(U256::ZERO)
        } else if self.terms.len() == 1 {
            self.terms.get(&Vec::new()).copied()
        } else {
            None
        }
    }

    /// Canonical key ignoring `no_uoverflow` so algebraically identical polynomials unify in O(1).
    pub fn canonical_key(&self) -> (usize, Vec<(Vec<u32>, U256)>) {
        (
            self.width,
            self.terms.iter().map(|(m, &c)| (m.clone(), c)).collect(),
        )
    }

    /// Check if `self - other` is a known constant (`Some(0)` => identically equal,
    /// `Some(nonzero)` => identically distinct!).
    pub fn diff_const(&self, other: &Self) -> Option<U256> {
        if self.width != other.width {
            return None;
        }
        let diff = self.sub(other, false)?;
        if diff.terms.is_empty() {
            Some(U256::ZERO)
        } else if diff.terms.len() == 1 {
            diff.terms.get(&Vec::new()).copied()
        } else {
            None
        }
    }

    /// Soundly prove `self >= other` (unsigned) when BOTH polynomials are non-negative
    /// overflow-free integer sums (`no_uoverflow == true`) and `c_self(m) >= c_other(m)` for all `m`.
    pub fn provably_uge(&self, other: &Self) -> bool {
        if !self.no_uoverflow || !other.no_uoverflow || self.width != other.width {
            return false;
        }
        for (m, &cb) in &other.terms {
            let ca = self.terms.get(m).copied().unwrap_or(U256::ZERO);
            if ca < cb {
                return false;
            }
        }
        true
    }

    /// Soundly prove `self > other` (unsigned) when `provably_uge` holds AND the constant
    /// term of `self` is strictly greater than `other`'s constant term!
    pub fn provably_ugt(&self, other: &Self) -> bool {
        if !self.provably_uge(other) {
            return false;
        }
        let ca0 = self.terms.get(&Vec::new()).copied().unwrap_or(U256::ZERO);
        let cb0 = other.terms.get(&Vec::new()).copied().unwrap_or(U256::ZERO);
        ca0 > cb0
    }
}

/// Metadata attached to a lowered bit-vector for exact ring & carry-chain tracking.
#[derive(Debug, Clone)]
pub struct BvMeta {
    pub interval: Option<UInterval>,
    pub poly: Option<RingPoly>,
    /// If this BV was created as `((_ extract hi lo) src)`, remember `(src_id, src_width, hi, lo)`.
    pub slice_of: Option<(u32, usize, usize, usize)>,
    /// Unique source ID assigned if this BV is referenced by `extract` (for carry-chain recombination).
    pub src_id: Option<u32>,
}

impl BvMeta {
    pub fn none() -> Self {
        Self {
            interval: None,
            poly: None,
            slice_of: None,
            src_id: None,
        }
    }
}

/// Per-context table mapping structural bit-vectors (`Vec<Signal>`) to canonical ring atom IDs,
/// supporting exact `zero_extend`/`sign_extend`/`extract`/`ite` lifting and multi-limb carry-chain
/// recombination!
pub struct RingTable {
    sig_to_atom: HashMap<Vec<Signal>, u32>,
    atom_to_bits: Vec<Vec<Signal>>,
    /// Atom IDs known to take values strictly in `{0, 1}` (idempotent: `b * b == b`).
    bool_atoms: HashSet<u32>,
    /// Map `(src_id)` -> `(src_bits, src_poly, src_interval)` for carry-chain recombination in `concat`.
    sources: Vec<(Vec<Signal>, Option<RingPoly>, Option<UInterval>)>,
    /// Exact algebraic CSE table: canonical `(width, terms)` -> first lowered `Bv` representative.
    /// Unifies ring-equivalent sub-expressions (e.g. `x - y*c` vs `x + y*(-c)`) BEFORE non-ring ops
    /// like `bvashr`, `bvlshr`, `ite`, or `bvmul`!
    poly_canon: HashMap<(usize, Vec<(Vec<u32>, U256)>), Bv>,
}

impl RingTable {
    pub fn new() -> Self {
        Self {
            sig_to_atom: HashMap::new(),
            atom_to_bits: Vec::new(),
            bool_atoms: HashSet::new(),
            sources: Vec::new(),
            poly_canon: HashMap::new(),
        }
    }

    pub fn lookup_poly(&self, poly: &RingPoly) -> Option<Bv> {
        if poly.terms.len() > MAX_RING_TERMS {
            return None;
        }
        self.poly_canon.get(&poly.canonical_key()).cloned()
    }

    pub fn register_poly(&mut self, poly: &RingPoly, bv: &Bv) {
        if poly.terms.len() > MAX_RING_TERMS || self.poly_canon.len() >= 16_384 {
            return;
        }
        self.poly_canon.entry(poly.canonical_key()).or_insert_with(|| bv.clone());
    }

    pub fn atom_for(&mut self, bv: &Bv) -> u32 {
        if let Some(&id) = self.sig_to_atom.get(&bv.bits) {
            return id;
        }
        let id = self.atom_to_bits.len() as u32;
        if bv.bits.len() >= 1 && bv.bits[1..].iter().all(|&s| s == Signal::FALSE) {
            self.bool_atoms.insert(id);
        }
        self.sig_to_atom.insert(bv.bits.clone(), id);
        self.atom_to_bits.push(bv.bits.clone());
        id
    }

    pub fn mul_poly(&self, a: &RingPoly, b: &RingPoly, no_uoverflow: bool) -> Option<RingPoly> {
        a.mul_with_bools(b, no_uoverflow, Some(&self.bool_atoms))
    }

    /// Canonical `0/1` `RingPoly` for a Boolean `Signal` in `Z / 2^width Z`:
    /// `!sig.is_inv() => b`, `sig.is_inv() => 1 - b` so `ite(c, t, e)` and `ite(!c, e, t)` unify!
    pub fn bool_atom_poly(&mut self, sig: Signal, width: usize) -> RingPoly {
        if sig == Signal::FALSE {
            return RingPoly::constant(width, U256::ZERO);
        }
        if sig == Signal::TRUE {
            return RingPoly::constant(width, U256::ONE);
        }
        let base_sig = if sig.is_inv() { sig.inv() } else { sig };
        let mut bits = vec![Signal::FALSE; width];
        bits[0] = base_sig;
        let aid = self.atom_for(&Bv { bits });
        self.bool_atoms.insert(aid);
        let p = RingPoly::atom(width, aid);
        if sig.is_inv() {
            RingPoly::constant(width, U256::ONE)
                .sub(&p, false)
                .unwrap_or(p)
        } else {
            p
        }
    }

    /// Exact low-bit ring homomorphism `extract(out_w - 1, 0, poly)` (`1 <= out_w <= poly.width`).
    pub fn trunc_poly(&mut self, poly: &RingPoly, out_w: usize, fits_in_out: bool) -> Option<RingPoly> {
        if out_w == 0 || out_w > poly.width {
            return None;
        }
        if out_w == poly.width {
            return Some(poly.clone());
        }
        let mask = U256::mask(out_w);
        let mut new_terms: BTreeMap<Vec<u32>, U256> = BTreeMap::new();
        for (mon, &coeff) in &poly.terms {
            let tc = coeff.bitand(mask);
            if tc.is_zero() {
                continue;
            }
            let mut new_mon = Vec::with_capacity(mon.len());
            for &aid in mon {
                let trunc_bits = self.atom_to_bits[aid as usize][..out_w].to_vec();
                let tid = self.atom_for(&Bv { bits: trunc_bits });
                if self.bool_atoms.contains(&aid) {
                    self.bool_atoms.insert(tid);
                }
                new_mon.push(tid);
            }
            new_mon.sort_unstable();
            let mut write = 0usize;
            for read in 0..new_mon.len() {
                let v = new_mon[read];
                if write > 0 && new_mon[write - 1] == v && self.bool_atoms.contains(&v) {
                    continue;
                }
                new_mon[write] = v;
                write += 1;
            }
            new_mon.truncate(write);
            let key_clone = new_mon.clone();
            let entry = new_terms.entry(new_mon).or_insert(U256::ZERO);
            *entry = entry.wrapping_add(tc).bitand(mask);
            if entry.is_zero() {
                new_terms.remove(&key_clone);
            }
            if new_terms.len() > MAX_RING_TERMS {
                return None;
            }
        }
        Some(RingPoly {
            width: out_w,
            terms: new_terms,
            no_uoverflow: poly.no_uoverflow && fits_in_out,
        })
    }

    /// Exact `ite(cond, pt, pe) == pe + bool(cond) * (pt - pe)` in `Z / 2^w Z`.
    pub fn ite_poly(&mut self, cond: Signal, pt: &RingPoly, pe: &RingPoly) -> Option<RingPoly> {
        if pt.width != pe.width {
            return None;
        }
        if pt.diff_const(pe) == Some(U256::ZERO) {
            return Some(pt.clone());
        }
        if pt.terms.len() > 32 || pe.terms.len() > 32 {
            return None;
        }
        let diff = pt.sub(pe, false)?;
        let c_poly = self.bool_atom_poly(cond, pt.width);
        let scaled = self.mul_poly(&c_poly, &diff, false)?;
        let mut res = pe.add(&scaled, false)?;
        res.no_uoverflow = false;
        Some(res)
    }

    /// Exact `sign_extend(pad, bv)` in `Z / 2^(w + pad) Z`:
    /// `sext(pad, x) == zext(pad, x) + (2^(w+pad) - 2^w) * sign_bit(x)`.
    pub fn sext_meta(&mut self, bv: &Bv, meta: &BvMeta, pad: usize) -> BvMeta {
        let w = bv.width();
        let target_w = w + pad;
        if target_w > 256 {
            return BvMeta::none();
        }
        if pad == 0 {
            return meta.clone();
        }
        let sign_sig = bv.bits[w - 1];
        if sign_sig == Signal::FALSE {
            return self.zext_meta(bv, meta, pad);
        }
        let s_bv = bv.sign_ext(pad);
        let interval = Some(UInterval::full(target_w).tighten_known_bits(&s_bv));
        let z_meta = self.zext_meta(bv, meta, pad);
        let poly = z_meta.poly.and_then(|z_poly| {
            let sign_poly = self.bool_atom_poly(sign_sig, target_w);
            let upper_mask = U256::mask(target_w).wrapping_sub(U256::mask(w));
            let sign_term = sign_poly.scale_const(upper_mask, false);
            let mut sum = z_poly.add(&sign_term, false)?;
            sum.no_uoverflow = false;
            Some(sum)
        }).or_else(|| Some(RingPoly::atom(target_w, self.atom_for(&s_bv))));
        BvMeta {
            interval,
            poly,
            slice_of: None,
            src_id: None,
        }
    }

    pub fn register_source(
        &mut self,
        bv: &Bv,
        poly: Option<RingPoly>,
        interval: Option<UInterval>,
    ) -> u32 {
        let id = self.sources.len() as u32;
        self.sources.push((bv.bits.clone(), poly, interval));
        id
    }

    /// Lift a non-overflowing `RingPoly` (or a shifted mod-`2^w` `RingPoly`) to a wider
    /// width `target_w` by zero-extending each atomic bit-vector to `target_w`!
    fn lift_poly_zext(&mut self, poly: &RingPoly, target_w: usize, require_no_ovf: bool) -> Option<RingPoly> {
        if target_w > 256 || target_w < poly.width {
            return None;
        }
        if target_w == poly.width {
            return Some(poly.clone());
        }
        if require_no_ovf && !poly.no_uoverflow {
            return None;
        }
        let pad = target_w - poly.width;
        let mut new_terms: BTreeMap<Vec<u32>, U256> = BTreeMap::new();
        for (mon, &coeff) in &poly.terms {
            let mut new_mon = Vec::with_capacity(mon.len());
            for &aid in mon {
                let mut zbits = self.atom_to_bits[aid as usize].clone();
                zbits.resize(zbits.len() + pad, Signal::FALSE);
                let zid = self.atom_for(&Bv { bits: zbits });
                if self.bool_atoms.contains(&aid) {
                    self.bool_atoms.insert(zid);
                }
                new_mon.push(zid);
            }
            new_mon.sort_unstable();
            let key_clone = new_mon.clone();
            let entry = new_terms.entry(new_mon).or_insert(U256::ZERO);
            *entry = entry.wrapping_add(coeff).bitand(U256::mask(target_w));
            if entry.is_zero() {
                new_terms.remove(&key_clone);
            }
        }
        Some(RingPoly {
            width: target_w,
            terms: new_terms,
            no_uoverflow: poly.no_uoverflow,
        })
    }

    /// Exact `zero_extend(pad, bv)` metadata propagation.
    pub fn zext_meta(&mut self, bv: &Bv, meta: &BvMeta, pad: usize) -> BvMeta {
        let target_w = bv.width() + pad;
        if target_w > 256 {
            return BvMeta::none();
        }
        let z_bv = bv.zero_ext(pad);
        let interval = meta
            .interval
            .map(|iv| iv.tighten_known_bits(&z_bv))
            .or_else(|| Some(UInterval::full(target_w).tighten_known_bits(&z_bv)));
        // Exact polynomial lifting ONLY when `meta.poly` is proved unsigned-overflow-free!
        let poly = meta
            .poly
            .as_ref()
            .and_then(|p| self.lift_poly_zext(p, target_w, true))
            .or_else(|| Some(RingPoly::atom(target_w, self.atom_for(&z_bv))));
        // Preserve carry-slice provenance through `zero_extend` (`zext63(S[64:64])`)!
        let slice_of = meta.slice_of;
        BvMeta {
            interval,
            poly,
            slice_of,
            src_id: None,
        }
    }

    /// Exact multi-limb carry-chain recombination on `concat(H, L)` (`W = w_h + w_l <= 256`):
    ///
    /// If `L == S[w_l-1 : 0]` for a wider source `S` of width `w_s = w_l + m` (`1 <= m <= w_h`),
    /// AND `H`'s `RingPoly` contains `+1 * carry` where `carry` is `zext(w_h - m, S[w_s-1 : w_l])`,
    /// then by the exact ring homomorphism mod `2^W`:
    ///   `concat(H, L) == ((H - carry) << w_l) + zext(W - w_s, S)  (mod 2^W)`!
    ///
    /// Also handles the simpler split-recombine case `concat(S[W-1:w_l], S[w_l-1:0]) == S`,
    /// and constant-high / zero-high `concat(#x0, L) == zext(L)`.
    pub fn concat_meta(
        &mut self,
        hi: &Bv,
        hi_meta: &BvMeta,
        lo: &Bv,
        lo_meta: &BvMeta,
        result_bv: &Bv,
    ) -> BvMeta {
        let w_h = hi.width();
        let w_l = lo.width();
        let w = w_h + w_l;
        if w > 256 {
            return BvMeta::none();
        }

        // Interval for `concat(hi, lo)` = `(hi << w_l) + lo` (exact, never overflows W!).
        let interval = match (hi_meta.interval, lo_meta.interval) {
            (Some(ih), Some(il)) => Some(UInterval {
                lo: ih.lo.shl(w_l).wrapping_add(il.lo),
                hi: ih.hi.shl(w_l).wrapping_add(il.hi),
            }),
            _ => Some(UInterval::full(w)),
        };

        // Case 0: `hi` is all-zero -> exact `zero_extend(w_h, lo)`!
        if hi.bits.iter().all(|&s| s == Signal::FALSE) {
            return self.zext_meta(lo, lo_meta, w_h);
        }

        // Case 1: Direct split recombination `concat(S[w-1:w_l], S[w_l-1:0]) == S`!
        if let (Some((sh, wsh, h_hi, h_lo)), Some((sl, wsl, l_hi, l_lo))) =
            (hi_meta.slice_of, lo_meta.slice_of)
        {
            if sh == sl && wsh == w && wsl == w && l_lo == 0 && l_hi + 1 == w_l && h_lo == w_l && h_hi + 1 == w {
                let (ref _sbits, ref spoly, _) = self.sources[sh as usize];
                if let Some(p) = spoly.clone() {
                    return BvMeta {
                        interval,
                        poly: Some(p),
                        slice_of: None,
                        src_id: Some(sh),
                    };
                }
            }
        }

        // Case 2: Multi-limb carry-chain recombination!
        // `lo == S[w_l-1 : 0]` with `w_s = w_l + m`, `1 <= m <= w_h`.
        if let (Some((sid, w_s, l_hi, l_lo)), Some(p_hi)) = (lo_meta.slice_of, hi_meta.poly.as_ref())
        {
            if l_lo == 0 && l_hi + 1 == w_l && w_s > w_l && w_s <= w {
                let (src_bits, src_poly_opt, _) = self.sources[sid as usize].clone();
                // Build expected carry bits `zext(w_h - m, S[w_s-1 : w_l])`!
                let mut carry_bits = src_bits[w_l..w_s].to_vec();
                carry_bits.resize(w_h, Signal::FALSE);
                if let Some(&carry_aid) = self.sig_to_atom.get(&carry_bits) {
                    let carry_mon = vec![carry_aid];
                    if p_hi.terms.get(&carry_mon) == Some(&U256::ONE) {
                        // Subtract `1 * carry` from `p_hi` mod 2^w_h:
                        let mut p_rem = p_hi.clone();
                        p_rem.terms.remove(&carry_mon);
                        // Lift `p_rem` to width `W` (safe WITHOUT `no_uoverflow` because
                        // we immediately shift left by `w_l` mod `2^(w_h + w_l)`!!).
                        if let Some(p_rem_wide) = self.lift_poly_zext(&p_rem, w, false) {
                            let shifted = p_rem_wide.shl_const(w_l, false);
                            // Lift `S` to width `W` (exact ONLY if `S` had no overflow, else atomic `zext(S)`!)
                            let mut s_zext_bits = src_bits;
                            s_zext_bits.resize(w, Signal::FALSE);
                            let s_wide = src_poly_opt
                                .as_ref()
                                .and_then(|sp| self.lift_poly_zext(sp, w, true))
                                .unwrap_or_else(|| {
                                    let aid = self.atom_for(&Bv { bits: s_zext_bits });
                                    RingPoly::atom(w, aid)
                                });
                            if let Some(combined) = shifted.add(&s_wide, false) {
                                return BvMeta {
                                    interval,
                                    poly: Some(combined),
                                    slice_of: None,
                                    src_id: None,
                                };
                            }
                        }
                    }
                }
            }
        }

        // Case 3: General non-carrying `concat(H, L)` when `L` is atomic or non-overflowing:
        // `concat(H, L) == (lift(H) << w_l) + zext(w_h, L) (mod 2^W)`!
        if let Some(p_hi) = hi_meta.poly.as_ref() {
            if let Some(p_hi_wide) = self.lift_poly_zext(p_hi, w, false) {
                let shifted = p_hi_wide.shl_const(w_l, false);
                let lo_zext = self.zext_meta(lo, lo_meta, w_h);
                if let Some(p_lo_wide) = lo_zext.poly {
                    if let Some(combined) = shifted.add(&p_lo_wide, false) {
                        return BvMeta {
                            interval,
                            poly: Some(combined),
                            slice_of: None,
                            src_id: None,
                        };
                    }
                }
            }
        }

        let aid = self.atom_for(result_bv);
        BvMeta {
            interval,
            poly: Some(RingPoly::atom(w, aid)),
            slice_of: None,
            src_id: None,
        }
    }
}
