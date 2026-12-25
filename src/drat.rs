//! Independent RUP / DRAT proof verifier for fail-closed UNSAT certification.
//!
//! Deliberately kept tiny, self-contained, and completely independent of the
//! CDCL solver so an UNSAT certificate can be audited on its own.

use crate::sat::Lit;

#[derive(Debug, Clone)]
pub enum ProofStep {
    Add(Vec<Lit>),
    Del(Vec<Lit>),
}

#[derive(Debug, Clone, Default)]
pub struct DratProof {
    pub steps: Vec<ProofStep>,
}

/// Independently verify that `proof` derives the empty clause from `original_clauses`
/// via Reverse Unit Propagation (RUP) checks.
pub fn verify_rup_proof(
    num_vars: usize,
    original_clauses: &[Vec<Lit>],
    proof: &DratProof,
) -> Result<(), String> {
    let mut active: Vec<Vec<Lit>> = Vec::with_capacity(original_clauses.len() + proof.steps.len());
    for cl in original_clauses {
        if cl.is_empty() {
            return Ok(());
        }
        active.push(cl.clone());
    }

    let mut assigns: Vec<i8> = vec![0; num_vars];
    let mut trail: Vec<Lit> = Vec::with_capacity(num_vars);

    for (idx, step) in proof.steps.iter().enumerate() {
        match step {
            ProofStep::Del(cl) => {
                if let Some(pos) = active.iter().rposition(|c| c == cl) {
                    active.swap_remove(pos);
                }
            }
            ProofStep::Add(cl) => {
                // Check RUP: assuming negation of all literals in `cl` must yield a conflict
                // under unit propagation over `active`.
                trail.clear();
                let mut conflict = false;
                for &lit in cl {
                    let neg = lit.neg();
                    let v = neg.var();
                    if v >= assigns.len() {
                        assigns.resize(v + 1, 0);
                    }
                    let val = lit_val(&assigns, neg);
                    if val == -1 {
                        conflict = true;
                        break;
                    } else if val == 0 {
                        assign_lit(&mut assigns, &mut trail, neg);
                    }
                }

                if !conflict {
                    conflict = unit_propagate_to_conflict(&active, &mut assigns, &mut trail);
                }

                // Undo trail assignments.
                for &lit in &trail {
                    assigns[lit.var()] = 0;
                }

                if !conflict {
                    return Err(format!("RUP check failed at proof step {idx}: {cl:?}"));
                }

                if cl.is_empty() {
                    return Ok(());
                }
                active.push(cl.clone());
            }
        }
    }

    // Final check: does the active database already derive empty clause via UP?
    trail.clear();
    let derived = unit_propagate_to_conflict(&active, &mut assigns, &mut trail);
    for &lit in &trail {
        assigns[lit.var()] = 0;
    }
    if derived {
        Ok(())
    } else {
        Err("proof ended without deriving the empty clause".to_string())
    }
}

#[inline]
fn lit_val(assigns: &[i8], lit: Lit) -> i8 {
    let v = assigns[lit.var()];
    if lit.is_neg() { -v } else { v }
}

#[inline]
fn assign_lit(assigns: &mut [i8], trail: &mut Vec<Lit>, lit: Lit) {
    assigns[lit.var()] = if lit.is_neg() { -1 } else { 1 };
    trail.push(lit);
}

fn unit_propagate_to_conflict(
    clauses: &[Vec<Lit>],
    assigns: &mut [i8],
    trail: &mut Vec<Lit>,
) -> bool {
    loop {
        let mut propagated = false;
        for cl in clauses {
            let mut sat = false;
            let mut unassigned_count = 0usize;
            let mut unit_lit = Lit(0);
            for &lit in cl {
                let v = lit_val(assigns, lit);
                if v == 1 {
                    sat = true;
                    break;
                } else if v == 0 {
                    unassigned_count += 1;
                    unit_lit = lit;
                    if unassigned_count > 1 {
                        break;
                    }
                }
            }
            if sat {
                continue;
            }
            if unassigned_count == 0 {
                return true;
            }
            if unassigned_count == 1 {
                assign_lit(assigns, trail, unit_lit);
                propagated = true;
            }
        }
        if !propagated {
            return false;
        }
    }
}
