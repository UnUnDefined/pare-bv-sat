//! Exact commutative-ring normalization modulo 2^w for `{Add, Sub, Mul, Shl-by-const}`.
//!
//! Over Z / 2^w Z, wrapping addition, subtraction, multiplication, and left shift by a
//! constant `c` (`x << c == x * 2^(c mod w)`) satisfy exact ring axioms.
//! Normalizing maximal arithmetic subexpressions into canonical sorted sums of monomials
//! resolves identities like distributivity `(a + b) * k == a * k + b * k` and additive
//! cancellation `(dst + A) == (dst + B) <=> A == B` in microseconds instead of exponential
//! multiplier bit-blasting.

use std::collections::BTreeMap;

use crate::ir::{Expr, Op, width_mask};

const MAX_POLY_TERMS: usize = 64;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Monomial(pub Vec<Expr>);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Poly {
    pub terms: BTreeMap<Monomial, u64>,
}

impl Poly {
    pub fn zero() -> Self {
        Self {
            terms: BTreeMap::new(),
        }
    }

    pub fn constant(c: u64, mask: u64) -> Self {
        let mut p = Self::zero();
        let v = c & mask;
        if v != 0 {
            p.terms.insert(Monomial(Vec::new()), v);
        }
        p
    }

    pub fn atom(e: Expr) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(Monomial(vec![e]), 1);
        Self { terms }
    }

    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn add(&self, other: &Self, mask: u64) -> Option<Self> {
        let mut terms = self.terms.clone();
        for (m, &c) in &other.terms {
            let entry = terms.entry(m.clone()).or_insert(0);
            let sum = entry.wrapping_add(c) & mask;
            if sum == 0 {
                terms.remove(m);
            } else {
                *entry = sum;
            }
            if terms.len() > MAX_POLY_TERMS {
                return None;
            }
        }
        Some(Self { terms })
    }

    pub fn sub(&self, other: &Self, mask: u64) -> Option<Self> {
        let mut terms = self.terms.clone();
        for (m, &c) in &other.terms {
            let entry = terms.entry(m.clone()).or_insert(0);
            let diff = entry.wrapping_sub(c) & mask;
            if diff == 0 {
                terms.remove(m);
            } else {
                *entry = diff;
            }
            if terms.len() > MAX_POLY_TERMS {
                return None;
            }
        }
        Some(Self { terms })
    }

    pub fn scale(&self, factor: u64, mask: u64) -> Self {
        let f = factor & mask;
        if f == 0 {
            return Self::zero();
        }
        let mut terms = BTreeMap::new();
        for (m, &c) in &self.terms {
            let prod = c.wrapping_mul(f) & mask;
            if prod != 0 {
                terms.insert(m.clone(), prod);
            }
        }
        Self { terms }
    }

    pub fn mul(&self, other: &Self, mask: u64) -> Option<Self> {
        if self.is_zero() || other.is_zero() {
            return Some(Self::zero());
        }
        let mut terms: BTreeMap<Monomial, u64> = BTreeMap::new();
        for (m1, &c1) in &self.terms {
            for (m2, &c2) in &other.terms {
                let prod_c = c1.wrapping_mul(c2) & mask;
                if prod_c == 0 {
                    continue;
                }
                let mut factors = Vec::with_capacity(m1.0.len() + m2.0.len());
                factors.extend_from_slice(&m1.0);
                factors.extend_from_slice(&m2.0);
                factors.sort();
                let m = Monomial(factors);
                let entry = terms.entry(m.clone()).or_insert(0);
                let sum = entry.wrapping_add(prod_c) & mask;
                if sum == 0 {
                    terms.remove(&m);
                } else {
                    *entry = sum;
                }
                if terms.len() > MAX_POLY_TERMS {
                    return None;
                }
            }
        }
        Some(Self { terms })
    }

    /// Reconstruct a canonical `Expr` from this polynomial.
    pub fn to_expr(&self) -> Expr {
        if self.terms.is_empty() {
            return Expr::Lit(0);
        }
        let mut acc: Option<Expr> = None;
        for (m, &c) in &self.terms {
            let term_expr = if m.0.is_empty() {
                Expr::Lit(c)
            } else {
                let mut prod = m.0[0].clone();
                for f in &m.0[1..] {
                    prod = Expr::bin(Op::Mul, prod, f.clone());
                }
                if c == 1 {
                    prod
                } else {
                    Expr::bin(Op::Mul, Expr::Lit(c), prod)
                }
            };
            acc = Some(match acc {
                None => term_expr,
                Some(prev) => Expr::bin(Op::Add, prev, term_expr),
            });
        }
        acc.unwrap()
    }
}

/// Convert an expression into a canonical polynomial over Z / 2^w Z, normalizing
/// non-ring subexpressions recursively as canonical atoms.
pub fn to_poly(expr: &Expr, width: u32) -> Option<Poly> {
    let mask = width_mask(width);
    match expr {
        Expr::Lit(c) => Some(Poly::constant(*c, mask)),
        Expr::Var(_) => Some(Poly::atom(expr.clone())),
        Expr::Extract { .. } | Expr::Concat(_, _) | Expr::ZeroExt { .. } | Expr::SignExt { .. } => {
            Some(Poly::atom(expr.clone()))
        }
        Expr::Bin(op, a, b) => match op {
            Op::Add => {
                let pa = to_poly(a, width)?;
                let pb = to_poly(b, width)?;
                pa.add(&pb, mask)
            }
            Op::Sub => {
                let pa = to_poly(a, width)?;
                let pb = to_poly(b, width)?;
                pa.sub(&pb, mask)
            }
            Op::Mul => {
                let pa = to_poly(a, width)?;
                let pb = to_poly(b, width)?;
                pa.mul(&pb, mask)
            }
            Op::Shl => {
                if let Expr::Lit(c) = b.as_ref() {
                    let sh = (*c as u32) & (width - 1);
                    let factor = 1u64.wrapping_shl(sh) & mask;
                    let pa = to_poly(a, width)?;
                    return Some(pa.scale(factor, mask));
                }
                let na = normalize_expr(a, width);
                let nb = normalize_expr(b, width);
                Some(Poly::atom(Expr::bin(Op::Shl, na, nb)))
            }
            other => {
                let na = normalize_expr(a, width);
                let nb = normalize_expr(b, width);
                let mut norm = Expr::bin(*other, na, nb);
                if other.is_commutative() {
                    norm = norm.canonicalize();
                }
                Some(Poly::atom(norm))
            }
        },
    }
}

pub fn normalize_expr(expr: &Expr, width: u32) -> Expr {
    match to_poly(expr, width) {
        Some(p) => p.to_expr(),
        None => expr.clone(),
    }
}

/// Returns `true` iff `orig` and `cand` are provably identical in the ring Z / 2^w Z.
pub fn ring_equiv(orig: &Expr, cand: &Expr, width: u32) -> bool {
    let mask = width_mask(width);
    match (to_poly(orig, width), to_poly(cand, width)) {
        (Some(pa), Some(pb)) => pa.sub(&pb, mask).is_some_and(|d| d.is_zero()),
        _ => false,
    }
}

/// If `orig - cand` cancels common additive terms (e.g. `dst + A == dst + B`),
/// returns a simplified `(lhs, rhs)` pair that is equivalent to `orig == cand` over Z / 2^w Z.
pub fn cancel_common_terms(orig: &Expr, cand: &Expr, width: u32) -> Option<(Expr, Expr)> {
    let mask = width_mask(width);
    let pa = to_poly(orig, width)?;
    let pb = to_poly(cand, width)?;
    let diff = pa.sub(&pb, mask)?;
    if diff.is_zero() {
        return Some((Expr::Lit(0), Expr::Lit(0)));
    }
    // Only replace if cancellation strictly shrunk total term count!
    if diff.terms.len() < pa.terms.len() + pb.terms.len() {
        // Split positive vs negated terms cleanly when possible:
        // e.g. `A - B == 0` -> `(A, B)` instead of `(A + (-1)*B, 0)`!
        let mut lhs_terms = BTreeMap::new();
        let mut rhs_terms = BTreeMap::new();
        for (m, &c) in &diff.terms {
            let neg_c = 0u64.wrapping_sub(c) & mask;
            if neg_c < c {
                rhs_terms.insert(m.clone(), neg_c);
            } else {
                lhs_terms.insert(m.clone(), c);
            }
        }
        return Some((
            Poly { terms: lhs_terms }.to_expr(),
            Poly { terms: rhs_terms }.to_expr(),
        ));
    }
    None
}
