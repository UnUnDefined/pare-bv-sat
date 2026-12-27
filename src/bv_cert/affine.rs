//! Four-input parity cuts for dense XOR feedback chains. Between two CRC
//! taps, many intermediate wires have only one consumer. A cut replaces
//! three consecutive propagations by one. Each row follows from three
//! original clauses, independent of whether the inputs are one-hot.

use super::{CanonicalCnf, GateDef, Instant, Lit, LratState, compute_active_gate_coi};

#[derive(Clone, Copy, Default)]
pub(super) struct Cut {
    // Zero-based SAT variables, in increasing order of row bit significance.
    pub inputs: [usize; 4],
    pub first: u64,
}

// Return a single-consumer XOR child and the other input of v.
fn child(cnf: &CanonicalCnf, uses: &[u32], v: usize) -> Option<(usize, usize)> {
    let GateDef::Xor(x, y) = cnf.gates[v] else {
        return None;
    };
    let (x, y) = (x as usize, y as usize);
    [(x, y), (y, x)]
        .into_iter()
        .find(|&(u, _)| uses[u] == 1 && matches!(cnf.gates[u], GateDef::Xor(..)))
}

fn table(cnf: &CanonicalCnf, proof: &mut LratState, gates: [usize; 3], inputs: [usize; 4]) -> Cut {
    let first = proof.next_id;
    // For each pair of input bits (00, 01, 10, 11), which original
    // clause forces the output? mk_xor sorts the wires, so the accumulated
    // parity can be either the first or the second argument.
    let mut left = inputs[0];
    let reasons = gates.map(|gate| {
        let GateDef::Xor(x, _) = cnf.gates[gate] else {
            unreachable!()
        };
        let offsets = if x as usize == left {
            [1, 3, 2, 0]
        } else {
            [1, 2, 3, 0]
        };
        left = gate;
        offsets.map(|off| cnf.first_cid[gate] + off)
    });
    for row in 0..16usize {
        let mut bit = row & 1;
        let mut hints = [0; 3];
        for i in 0..3 {
            let next = (row >> (i + 1)) & 1;
            hints[i] = reasons[i][2 * bit + next];
            bit ^= next;
        }
        // Negate the four input assignments. Assuming the opposite
        // output makes the last hint a conflict instead of a propagation.
        let mut clause = [Lit(0); 5];
        for (i, &u) in inputs.iter().enumerate() {
            clause[i] = if row >> i & 1 == 0 {
                Lit::pos(u - 1)
            } else {
                Lit::neg_var(u - 1)
            };
        }
        let v = gates[2] - 1;
        clause[4] = if bit == 1 {
            Lit::pos(v)
        } else {
            Lit::neg_var(v)
        };
        proof.log_add(&clause, &hints);
    }
    Cut {
        inputs: inputs.map(|x| x - 1),
        first,
    }
}

pub(super) fn plan(
    cnf: &CanonicalCnf,
    proof: &mut LratState,
    deadline: Option<Instant>,
) -> Option<Vec<Cut>> {
    let n = cnf.gates.len();
    // Only the shift path with an AND guard and eight remaining input
    // bits uses this pass. Keep the entire range of IDs at three bytes.
    if n > 65_537 || proof.next_id < 0x4000 || proof.next_id + 16 * n as u64 > 0x20_0000 {
        return Some(Vec::new());
    }
    let live = compute_active_gate_coi(cnf, None, None);
    let mut uses = vec![0u32; n];
    let mut support = vec![[0u64; 4]; n];
    let mut count = 0;
    // Estimate reuse by counting distinct decoder outputs. Use union
    // (not symmetric difference) since even cancelled terms need hints.
    for (v, &gate) in cnf.gates.iter().enumerate().skip(1) {
        if !live[v] {
            continue;
        }
        if v % 1024 == 0 && deadline.is_some_and(|dl| Instant::now() >= dl) {
            return None;
        }
        match gate {
            GateDef::Xor(x, y) => {
                let (x, y) = (x as usize, y as usize);
                for u in [x, y] {
                    uses[u] += 1;
                    if !matches!(cnf.gates[u], GateDef::Xor(..)) && uses[u] == 1 {
                        if count == 256 || !matches!(cnf.gates[u], GateDef::And(..)) {
                            return Some(Vec::new());
                        }
                        support[u][count / 64] = 1 << (count % 64);
                        count += 1;
                    }
                }
                support[v] = std::array::from_fn(|i| support[x][i] | support[y][i]);
            }
            GateDef::And(a, b) => {
                uses[a.unsigned_abs() as usize] += 1;
                uses[b.unsigned_abs() as usize] += 1;
            }
            GateDef::Ite(..) => return Some(Vec::new()),
            GateDef::Input => {}
        }
    }
    // A full table costs up to 480 bytes. Saving two three-byte hints
    // per row breaks even at 80 uses. Allow headroom for tree hoisting.
    const MIN_SUPPORT: u32 = 128;
    if count < MIN_SUPPORT as usize {
        return Some(Vec::new());
    }
    let mut cuts = vec![Cut::default(); n];
    for v in (1..n).rev() {
        if v % 512 == 0 && deadline.is_some_and(|dl| Instant::now() >= dl) {
            return None;
        }
        if uses[v] == 0 || support[v].iter().map(|w| w.count_ones()).sum::<u32>() < MIN_SUPPORT {
            continue;
        }
        let Some((m, d)) = child(cnf, &uses, v) else {
            continue;
        };
        let Some((l, c)) = child(cnf, &uses, m) else {
            continue;
        };
        let GateDef::Xor(a, b) = cnf.gates[l] else {
            unreachable!()
        };
        let inputs = [a as usize, b as usize, c, d];
        if inputs[..2].contains(&c) || inputs[..3].contains(&d) {
            continue;
        }
        uses[m] = 0;
        uses[l] = 0;
        cuts[v] = table(cnf, proof, [l, m, v], inputs);
        if proof.budget_exceeded || proof.body.len() > proof.max_bytes {
            return None;
        }
    }
    Some(cuts)
}

impl Cut {
    pub(super) fn scatter(&self, hints: &mut [Vec<u8>], mut mask: u64, false_at: &[u64]) {
        let [a, b, c, d] = self.inputs.map(|u| false_at[2 * u + 1]);
        let append = |bytes: &mut Vec<u8>, j: usize| {
            let row = (a >> j & 1) | (b >> j & 1) << 1 | (c >> j & 1) << 2 | (d >> j & 1) << 3;
            let id = self.first + row;
            debug_assert!((0x4000..0x20_0000).contains(&id));
            bytes.extend_from_slice(&[(id >> 14) as u8, (id >> 7) as u8 | 128, id as u8 | 128]);
        };
        if mask == u64::MAX << 32 {
            for (i, lane) in hints[32..].iter_mut().enumerate() {
                append(lane, i + 32);
            }
        } else {
            while mask != 0 {
                let j = mask.trailing_zeros() as usize;
                append(&mut hints[j], j);
                mask &= mask - 1;
            }
        }
    }
}

#[test]
fn scatter_matches_scalar_rows_across_byte_boundaries() {
    use crate::lrat::write_uleb128;
    let mut false_at = [0u64; 8];
    for row in 0..64 {
        for bit in 0..4 {
            false_at[2 * bit + 1] |= ((row as u64 >> bit) & 1) << row;
        }
    }
    for mask in [u64::MAX << 32, 0x8000_0000_0000_fffe] {
        let mut lanes = vec![Vec::new(); 64];
        let cut = Cut {
            inputs: [0, 1, 2, 3],
            first: 0x7ff8,
        };
        cut.scatter(&mut lanes, mask, &false_at);
        for (j, mut bytes) in lanes.into_iter().enumerate() {
            let mut expected = vec![];
            if mask >> j & 1 != 0 {
                write_uleb128(&mut expected, cut.first + (j % 16) as u64);
            }
            bytes.reverse();
            assert_eq!(bytes, expected);
        }
    }
}
