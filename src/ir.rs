//! Pare Loop IR v2 + extended QF_BV bit-vector expressions, guards, canonicalization,
//! mixed-width type inference, and concrete evaluation.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Op {
    Add,
    Sub,
    Mul,
    UDiv,
    URem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Ashr,
    Min,
    Max,
    SatAdd,
    SatSub,
    Eq,
    Uge,
    Slt,
}

impl Op {
    pub const fn is_commutative(self) -> bool {
        matches!(
            self,
            Op::Add | Op::Mul | Op::And | Op::Or | Op::Xor | Op::Min | Op::Max | Op::SatAdd | Op::Eq
        )
    }

    pub const fn name(self) -> &'static str {
        match self {
            Op::Add => "add",
            Op::Sub => "sub",
            Op::Mul => "mul",
            Op::UDiv => "udiv",
            Op::URem => "urem",
            Op::And => "and",
            Op::Or => "or",
            Op::Xor => "xor",
            Op::Shl => "shl",
            Op::Shr => "shr",
            Op::Ashr => "ashr",
            Op::Min => "min",
            Op::Max => "max",
            Op::SatAdd => "sat_add",
            Op::SatSub => "sat_sub",
            Op::Eq => "eq",
            Op::Uge => "uge",
            Op::Slt => "slt",
        }
    }

    pub fn from_name(s: &str) -> Option<Self> {
        match s {
            "add" => Some(Op::Add),
            "sub" => Some(Op::Sub),
            "mul" => Some(Op::Mul),
            "udiv" => Some(Op::UDiv),
            "urem" => Some(Op::URem),
            "and" => Some(Op::And),
            "or" => Some(Op::Or),
            "xor" => Some(Op::Xor),
            "shl" => Some(Op::Shl),
            "shr" => Some(Op::Shr),
            "ashr" => Some(Op::Ashr),
            "min" => Some(Op::Min),
            "max" => Some(Op::Max),
            "sat_add" => Some(Op::SatAdd),
            "sat_sub" => Some(Op::SatSub),
            "eq" => Some(Op::Eq),
            "uge" => Some(Op::Uge),
            "slt" => Some(Op::Slt),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Expr {
    Var(String),
    Lit(u64),
    Bin(Op, Box<Expr>, Box<Expr>),
    /// Extract inclusive bit slice `[lo..=hi]` (width `hi - lo + 1`), matching SMT-LIB `extract`.
    Extract { hi: u16, lo: u16, expr: Box<Expr> },
    /// Concatenate `(hi, lo)` with `hi` in the upper bits and `lo` in the lower bits.
    Concat(Box<Expr>, Box<Expr>),
    /// Zero-extend by `extra` upper zero bits.
    ZeroExt { extra: u16, expr: Box<Expr> },
    /// Sign-extend by `extra` copies of the sign (MSB) bit.
    SignExt { extra: u16, expr: Box<Expr> },
}

impl Expr {
    pub fn var(name: impl Into<String>) -> Self {
        Expr::Var(name.into())
    }

    pub fn lit(val: u64) -> Self {
        Expr::Lit(val)
    }

    pub fn bin(op: Op, a: Expr, b: Expr) -> Self {
        Expr::Bin(op, Box::new(a), Box::new(b))
    }

    pub fn extract(hi: u16, lo: u16, expr: Expr) -> Self {
        assert!(hi >= lo, "extract requires hi >= lo");
        Expr::Extract {
            hi,
            lo,
            expr: Box::new(expr),
        }
    }

    pub fn concat(hi: Expr, lo: Expr) -> Self {
        Expr::Concat(Box::new(hi), Box::new(lo))
    }

    pub fn zero_ext(extra: u16, expr: Expr) -> Self {
        Expr::ZeroExt {
            extra,
            expr: Box::new(expr),
        }
    }

    pub fn sign_ext(extra: u16, expr: Expr) -> Self {
        Expr::SignExt {
            extra,
            expr: Box::new(expr),
        }
    }

    pub fn size(&self) -> usize {
        match self {
            Expr::Var(_) | Expr::Lit(_) => 1,
            Expr::Bin(_, a, b) | Expr::Concat(a, b) => 1 + a.size() + b.size(),
            Expr::Extract { expr, .. } | Expr::ZeroExt { expr, .. } | Expr::SignExt { expr, .. } => {
                1 + expr.size()
            }
        }
    }

    pub fn vars(&self, out: &mut BTreeSet<String>) {
        match self {
            Expr::Var(v) => {
                out.insert(v.clone());
            }
            Expr::Lit(_) => {}
            Expr::Bin(_, a, b) | Expr::Concat(a, b) => {
                a.vars(out);
                b.vars(out);
            }
            Expr::Extract { expr, .. } | Expr::ZeroExt { expr, .. } | Expr::SignExt { expr, .. } => {
                expr.vars(out);
            }
        }
    }

    pub fn constants(&self, out: &mut BTreeSet<u64>) {
        match self {
            Expr::Var(_) => {}
            Expr::Lit(c) => {
                out.insert(*c);
            }
            Expr::Bin(_, a, b) | Expr::Concat(a, b) => {
                a.constants(out);
                b.constants(out);
            }
            Expr::Extract { expr, .. } | Expr::ZeroExt { expr, .. } | Expr::SignExt { expr, .. } => {
                expr.constants(out);
            }
        }
    }

    pub fn substitute(&self, var_name: &str, replacement: &Expr) -> Expr {
        match self {
            Expr::Var(v) if v == var_name => replacement.clone(),
            Expr::Var(_) | Expr::Lit(_) => self.clone(),
            Expr::Bin(op, a, b) => Expr::bin(
                *op,
                a.substitute(var_name, replacement),
                b.substitute(var_name, replacement),
            ),
            Expr::Extract { hi, lo, expr } => Expr::Extract {
                hi: *hi,
                lo: *lo,
                expr: Box::new(expr.substitute(var_name, replacement)),
            },
            Expr::Concat(hi, lo) => Expr::concat(
                hi.substitute(var_name, replacement),
                lo.substitute(var_name, replacement),
            ),
            Expr::ZeroExt { extra, expr } => Expr::ZeroExt {
                extra: *extra,
                expr: Box::new(expr.substitute(var_name, replacement)),
            },
            Expr::SignExt { extra, expr } => Expr::SignExt {
                extra: *extra,
                expr: Box::new(expr.substitute(var_name, replacement)),
            },
        }
    }

    pub fn canonicalize(&self) -> Expr {
        match self {
            Expr::Var(_) | Expr::Lit(_) => self.clone(),
            Expr::Bin(op, a, b) => {
                let ca = a.canonicalize();
                let cb = b.canonicalize();
                if op.is_commutative() && canon_key(&cb) < canon_key(&ca) {
                    Expr::bin(*op, cb, ca)
                } else {
                    Expr::bin(*op, ca, cb)
                }
            }
            Expr::Extract { hi, lo, expr } => Expr::Extract {
                hi: *hi,
                lo: *lo,
                expr: Box::new(expr.canonicalize()),
            },
            Expr::Concat(hi, lo) => Expr::concat(hi.canonicalize(), lo.canonicalize()),
            Expr::ZeroExt { extra, expr } => Expr::ZeroExt {
                extra: *extra,
                expr: Box::new(expr.canonicalize()),
            },
            Expr::SignExt { extra, expr } => Expr::SignExt {
                extra: *extra,
                expr: Box::new(expr.canonicalize()),
            },
        }
    }

    /// Infer bit-width of this expression given the default width of free variables.
    pub fn infer_width(&self, default_width: u32) -> u32 {
        match self {
            Expr::Var(_) | Expr::Lit(_) => default_width,
            Expr::Extract { hi, lo, .. } => (*hi as u32) - (*lo as u32) + 1,
            Expr::Concat(hi, lo) => hi.infer_width(default_width) + lo.infer_width(default_width),
            Expr::ZeroExt { extra, expr } | Expr::SignExt { extra, expr } => {
                expr.infer_width(default_width) + (*extra as u32)
            }
            Expr::Bin(_, a, b) => {
                if matches!(a.as_ref(), Expr::Lit(_)) {
                    b.infer_width(default_width)
                } else {
                    a.infer_width(default_width)
                }
            }
        }
    }

    pub fn to_sexpr(&self) -> String {
        match self {
            Expr::Var(v) => v.clone(),
            Expr::Lit(c) => format!("{c}"),
            Expr::Bin(op, a, b) => format!("({} {} {})", op.name(), a.to_sexpr(), b.to_sexpr()),
            Expr::Extract { hi, lo, expr } => format!("(extract {hi} {lo} {})", expr.to_sexpr()),
            Expr::Concat(hi, lo) => format!("(concat {} {})", hi.to_sexpr(), lo.to_sexpr()),
            Expr::ZeroExt { extra, expr } => format!("(zext {extra} {})", expr.to_sexpr()),
            Expr::SignExt { extra, expr } => format!("(sext {extra} {})", expr.to_sexpr()),
        }
    }
}

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_sexpr())
    }
}

fn canon_key(node: &Expr) -> (u8, u64, String) {
    match node {
        Expr::Var(s) => {
            let ord = match s.as_str() {
                "dst" => 0,
                "src" => 1,
                "k" => 2,
                "k_shift" => 3,
                "acc" => 4,
                "elem" => 5,
                _ => 99,
            };
            (0, ord, s.clone())
        }
        Expr::Lit(c) => (1, *c, String::new()),
        _ => (2, node.size() as u64, node.to_sexpr()),
    }
}

#[inline]
pub const fn width_mask(width: u32) -> u64 {
    if width >= 64 {
        u64::MAX
    } else if width == 0 {
        0
    } else {
        (1u64 << width) - 1
    }
}

#[inline]
pub fn sign_extend_u64(val: u64, from_width: u32, to_width: u32) -> u64 {
    let from_mask = width_mask(from_width);
    let to_mask = width_mask(to_width);
    let v = val & from_mask;
    if from_width == 0 || to_width <= from_width {
        return v & to_mask;
    }
    let sign_bit = (v >> (from_width - 1)) & 1;
    if sign_bit == 1 {
        (v | !from_mask) & to_mask
    } else {
        v
    }
}

#[inline]
pub fn eval_op(op: Op, a: u64, b: u64, width: u32) -> u64 {
    let mask = width_mask(width);
    let av = a & mask;
    let bv = b & mask;
    let shift_mask = if width.is_power_of_two() {
        (width as u64).saturating_sub(1)
    } else {
        mask
    };
    match op {
        Op::Add => av.wrapping_add(bv) & mask,
        Op::Sub => av.wrapping_sub(bv) & mask,
        Op::Mul => av.wrapping_mul(bv) & mask,
        Op::UDiv => {
            if bv == 0 {
                mask
            } else {
                (av / bv) & mask
            }
        }
        Op::URem => {
            if bv == 0 {
                av
            } else {
                (av % bv) & mask
            }
        }
        Op::And => av & bv,
        Op::Or => av | bv,
        Op::Xor => av ^ bv,
        Op::Min => av.min(bv),
        Op::Max => av.max(bv),
        Op::Shl => {
            let sh = (bv & shift_mask) as u32;
            if sh >= width {
                0
            } else {
                av.wrapping_shl(sh) & mask
            }
        }
        Op::Shr => {
            let sh = (bv & shift_mask) as u32;
            if sh >= width {
                0
            } else {
                av.wrapping_shr(sh) & mask
            }
        }
        Op::Ashr => {
            let sh = (bv & shift_mask) as u32;
            let sa = sign_extend_u64(av, width, 64) as i64;
            let shifted = if sh >= 64 { sa >> 63 } else { sa >> sh };
            (shifted as u64) & mask
        }
        Op::SatAdd => {
            let sum = (av as u128) + (bv as u128);
            if sum > mask as u128 {
                mask
            } else {
                sum as u64
            }
        }
        Op::SatSub => av.saturating_sub(bv),
        Op::Eq => u64::from(av == bv),
        Op::Uge => u64::from(av >= bv),
        Op::Slt => {
            let sa = sign_extend_u64(av, width, 64) as i64;
            let sb = sign_extend_u64(bv, width, 64) as i64;
            u64::from(sa < sb)
        }
    }
}

pub fn eval_expr_typed(expr: &Expr, env: &BTreeMap<String, u64>, default_width: u32) -> (u64, u32) {
    match expr {
        Expr::Var(v) => (
            env.get(v).copied().unwrap_or(0) & width_mask(default_width),
            default_width,
        ),
        Expr::Lit(c) => (*c & width_mask(default_width), default_width),
        Expr::Extract { hi, lo, expr } => {
            let (val, _) = eval_expr_typed(expr, env, default_width);
            let out_w = (*hi as u32) - (*lo as u32) + 1;
            ((val >> (*lo as u32)) & width_mask(out_w), out_w)
        }
        Expr::Concat(hi, lo) => {
            let (hv, hw) = eval_expr_typed(hi, env, default_width);
            let (lv, lw) = eval_expr_typed(lo, env, default_width);
            let out_w = hw + lw;
            (((hv << lw) | lv) & width_mask(out_w), out_w)
        }
        Expr::ZeroExt { extra, expr } => {
            let (val, w) = eval_expr_typed(expr, env, default_width);
            let out_w = w + (*extra as u32);
            (val & width_mask(w), out_w)
        }
        Expr::SignExt { extra, expr } => {
            let (val, w) = eval_expr_typed(expr, env, default_width);
            let out_w = w + (*extra as u32);
            (sign_extend_u64(val, w, out_w), out_w)
        }
        Expr::Bin(op, a, b) => {
            let w = expr.infer_width(default_width);
            let av = match a.as_ref() {
                Expr::Lit(c) => *c & width_mask(w),
                _ => eval_expr_typed(a, env, default_width).0 & width_mask(w),
            };
            let bv = match b.as_ref() {
                Expr::Lit(c) => *c & width_mask(w),
                _ => eval_expr_typed(b, env, default_width).0 & width_mask(w),
            };
            (eval_op(*op, av, bv, w), w)
        }
    }
}

pub fn eval_expr(expr: &Expr, env: &BTreeMap<String, u64>, default_width: u32) -> u64 {
    eval_expr_typed(expr, env, default_width).0
}

/// Fast direct evaluator for standard 3-variable (dst, src, k) u32 expressions.
#[inline]
pub fn eval_u32_dsk(expr: &Expr, dst: u32, src: u32, k: u32) -> u32 {
    match expr {
        Expr::Var(v) => match v.as_str() {
            "dst" => dst,
            "src" => src,
            "k" => k,
            "k_shift" => k.trailing_zeros(),
            _ => 0,
        },
        Expr::Lit(c) => *c as u32,
        Expr::Bin(op, a, b) => {
            let av = eval_u32_dsk(a, dst, src, k);
            let bv = eval_u32_dsk(b, dst, src, k);
            match op {
                Op::Add => av.wrapping_add(bv),
                Op::Sub => av.wrapping_sub(bv),
                Op::Mul => av.wrapping_mul(bv),
                Op::UDiv => {
                    if bv == 0 {
                        u32::MAX
                    } else {
                        av / bv
                    }
                }
                Op::URem => {
                    if bv == 0 {
                        av
                    } else {
                        av % bv
                    }
                }
                Op::And => av & bv,
                Op::Or => av | bv,
                Op::Xor => av ^ bv,
                Op::Min => av.min(bv),
                Op::Max => av.max(bv),
                Op::Shl => av.wrapping_shl(bv & 31),
                Op::Shr => av.wrapping_shr(bv & 31),
                Op::Ashr => ((av as i32).wrapping_shr(bv & 31)) as u32,
                Op::SatAdd => av.saturating_add(bv),
                Op::SatSub => av.saturating_sub(bv),
                Op::Eq => u32::from(av == bv),
                Op::Uge => u32::from(av >= bv),
                Op::Slt => u32::from((av as i32) < (bv as i32)),
            }
        }
        Expr::Extract { .. } | Expr::Concat(_, _) | Expr::ZeroExt { .. } | Expr::SignExt { .. } => {
            let mut env = BTreeMap::new();
            env.insert("dst".to_string(), dst as u64);
            env.insert("src".to_string(), src as u64);
            env.insert("k".to_string(), k as u64);
            eval_expr(expr, &env, 32) as u32
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Guard {
    Always,
    Eq(u64),
    Ge(u64),
    Le(u64),
    Range(u64, u64),
    Pow2,
}

impl Guard {
    pub fn matches_u32(&self, k: u32) -> bool {
        match *self {
            Guard::Always => true,
            Guard::Eq(v) => k == v as u32,
            Guard::Ge(v) => k >= v as u32,
            Guard::Le(v) => k <= v as u32,
            Guard::Range(lo, hi) => k >= lo as u32 && k <= hi as u32,
            Guard::Pow2 => k != 0 && (k & (k - 1)) == 0,
        }
    }
}
