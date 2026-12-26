//! Native streaming binary `EVIS-CERT-v1` (`LRAT`) proof logger for `SatSolver`.
//!
//! Zero external crates (`std` only). When disabled (`SatSolver.lrat == None`),
//! incurs zero memory or runtime overhead on the CDCL hot path.

use crate::sat::Lit;

pub const CERT_MAGIC: &[u8; 8] = b"EVISCRT1";
pub const CERT_VERSION: u16 = 1;
pub const CERT_HEADER_SIZE: usize = 64;
pub const DEFAULT_CERT_MAX_BYTES: usize = 64 * 1024 * 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CertFinishError {
    BudgetExceeded { max_bytes: usize },
    IncompleteProof(String),
}

/// Pure-Rust FIPS 180-4 SHA-256 digest returning raw 32 bytes.
pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];

    let bit_len = (data.len() as u64).wrapping_mul(8);

    #[inline(always)]
    fn compress(h: &mut [u32; 8], chunk: &[u8]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = *h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let chunks = data.chunks_exact(64);
    let rem = chunks.remainder();
    for chunk in chunks {
        compress(&mut h, chunk);
    }
    let mut tail = [0u8; 128];
    tail[..rem.len()].copy_from_slice(rem);
    tail[rem.len()] = 0x80;
    let total_tail = if rem.len() < 56 { 64 } else { 128 };
    tail[total_tail - 8..total_tail].copy_from_slice(&bit_len.to_be_bytes());
    compress(&mut h, &tail[..64]);
    if total_tail == 128 {
        compress(&mut h, &tail[64..128]);
    }

    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

pub fn bytes_to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0xF) as usize] as char);
    }
    s
}

#[inline(always)]
pub fn write_uleb128(out: &mut Vec<u8>, mut val: u64) {
    if val < 0x80 {
        out.push(val as u8);
        return;
    }
    if val < 0x4000 {
        out.extend_from_slice(&[((val & 0x7F) as u8) | 0x80, (val >> 7) as u8]);
        return;
    }
    if val < 0x20_0000 {
        out.extend_from_slice(&[
            ((val & 0x7F) as u8) | 0x80,
            (((val >> 7) & 0x7F) as u8) | 0x80,
            (val >> 14) as u8,
        ]);
        return;
    }
    loop {
        let mut byte = (val & 0x7F) as u8;
        val >>= 7;
        if val != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if val == 0 {
            break;
        }
    }
}

#[inline]
pub fn encode_sat_lit(lit: Lit) -> u64 {
    let v1 = (lit.var() as u64) + 1;
    (v1 << 1) | (lit.is_neg() as u64)
}

/// Internal LRAT proof state owned by `SatSolver` only when LRAT logging is enabled.
#[derive(Debug, Clone)]
pub struct LratState {
    pub num_vars: u32,
    pub num_orig_clauses: u64,
    pub next_id: u64,
    pub num_steps: u64,
    pub derived_empty: bool,
    pub budget_exceeded: bool,
    pub max_bytes: usize,
    pub body: Vec<u8>,

    /// Per-variable 1-based LRAT unit-clause ID for variables assigned at decision level 0.
    pub unit_id: Vec<u64>,
    /// Per-variable current trail index (for ascending topological hint ordering).
    pub trail_pos: Vec<u32>,
    /// Parallel to `SatSolver.clauses`: LRAT clause ID of each attached clause `cref`.
    pub clause_ids: Vec<u64>,

    // Reusable scratch buffers (zero per-conflict heap allocation).
    pub l0_seen: Vec<u32>,
    pub l0_stamp: u32,
    pub hint_buf: Vec<u64>,
    pub res_vars: Vec<usize>,
    pub res_cids: Vec<u64>,
    pub l0_vars: Vec<usize>,
    pub del_buf: Vec<u64>,
}

impl LratState {
    pub fn new(num_vars: usize, num_orig_clauses: u64, max_bytes: usize) -> Self {
        let budget_exceeded = max_bytes < CERT_HEADER_SIZE;
        let mut body = if budget_exceeded {
            Vec::new()
        } else {
            let mut v = Vec::with_capacity(4096);
            v.resize(CERT_HEADER_SIZE, 0);
            v
        };
        if budget_exceeded {
            body.clear();
        }
        Self {
            num_vars: num_vars as u32,
            num_orig_clauses,
            next_id: num_orig_clauses + 1,
            num_steps: 0,
            derived_empty: false,
            budget_exceeded,
            max_bytes,
            body,
            unit_id: vec![0; num_vars],
            trail_pos: vec![0; num_vars],
            clause_ids: Vec::new(),
            l0_seen: vec![0; num_vars],
            l0_stamp: 0,
            hint_buf: Vec::with_capacity(64),
            res_vars: Vec::with_capacity(64),
            res_cids: Vec::with_capacity(64),
            l0_vars: Vec::with_capacity(64),
            del_buf: Vec::with_capacity(64),
        }
    }

    pub fn on_new_var(&mut self) {
        self.num_vars += 1;
        self.unit_id.push(0);
        self.trail_pos.push(0);
        self.l0_seen.push(0);
    }

    #[inline]
    pub fn next_l0_stamp(&mut self) -> u32 {
        self.l0_stamp = self.l0_stamp.wrapping_add(1);
        if self.l0_stamp == 0 {
            self.l0_seen.fill(0);
            self.l0_stamp = 1;
        }
        self.l0_stamp
    }

    #[inline]
    pub fn push_l0_unit_hint(&mut self, var: usize, stamp: u32) {
        if self.l0_seen[var] != stamp {
            self.l0_seen[var] = stamp;
            let uid = self.unit_id[var];
            debug_assert!(uid != 0, "level-0 variable {var} missing LRAT unit_id");
            self.hint_buf.push(uid);
        }
    }

    /// Log an `a <new_id> <lits...> 0 <hints...> 0` LRAT addition step and return `<new_id>`.
    pub fn log_add(&mut self, lits: &[Lit], hints: &[u64]) -> u64 {
        let id = self.next_id;
        self.next_id += 1;
        if lits.is_empty() {
            self.derived_empty = true;
        }
        if self.budget_exceeded {
            return id;
        }
        self.num_steps += 1;
        self.body.reserve(16 + (lits.len() + hints.len()) * 4);
        self.body.push(b'a');
        write_uleb128(&mut self.body, id);
        for &lit in lits {
            write_uleb128(&mut self.body, encode_sat_lit(lit));
        }
        self.body.push(0);
        for &h in hints {
            debug_assert!(h != 0, "LRAT hint ID cannot be 0");
            write_uleb128(&mut self.body, h);
        }
        self.body.push(0);
        if self.body.len() > self.max_bytes {
            self.budget_exceeded = true;
            self.body.clear();
            self.body.shrink_to_fit();
        }
        id
    }

    /// Stream an `a <new_id> <lits...> 0 <h1...> <h2...> <last_hint> 0` step without merging slices.
    pub fn log_add_parts(
        &mut self,
        lits: &[Lit],
        h1: &[u64],
        h2: &[u64],
        last_hint: u64,
    ) -> u64 {
        let id = self.next_id;
        self.next_id += 1;
        if lits.is_empty() {
            self.derived_empty = true;
        }
        if self.budget_exceeded {
            return id;
        }
        self.num_steps += 1;
        self.body.reserve(20 + (lits.len() + h1.len() + h2.len() + 1) * 4);
        self.body.push(b'a');
        write_uleb128(&mut self.body, id);
        for &lit in lits {
            write_uleb128(&mut self.body, encode_sat_lit(lit));
        }
        self.body.push(0);
        for &h in h1 {
            debug_assert!(h != 0, "LRAT hint ID cannot be 0");
            write_uleb128(&mut self.body, h);
        }
        for &h in h2 {
            debug_assert!(h != 0, "LRAT hint ID cannot be 0");
            write_uleb128(&mut self.body, h);
        }
        debug_assert!(last_hint != 0, "LRAT hint ID cannot be 0");
        write_uleb128(&mut self.body, last_hint);
        self.body.push(0);
        if self.body.len() > self.max_bytes {
            self.budget_exceeded = true;
            self.body.clear();
            self.body.shrink_to_fit();
        }
        id
    }

    /// Log a `d <id1> <id2> ... 0` LRAT deletion step (skipped if `ids` is empty).
    pub fn log_delete_batch(&mut self, ids: &[u64]) {
        if ids.is_empty() || self.budget_exceeded {
            return;
        }
        self.num_steps += 1;
        self.body.reserve(8 + ids.len() * 4);
        self.body.push(b'd');
        for &id in ids {
            debug_assert!(id != 0, "LRAT delete ID cannot be 0");
            write_uleb128(&mut self.body, id);
        }
        self.body.push(0);
        if self.body.len() > self.max_bytes {
            self.budget_exceeded = true;
            self.body.clear();
            self.body.shrink_to_fit();
        }
    }

    fn write_header_into(&self, dst: &mut [u8], evbd_sha256: [u8; 32]) {
        dst[0..8].copy_from_slice(CERT_MAGIC);
        dst[8..10].copy_from_slice(&CERT_VERSION.to_le_bytes());
        dst[10..12].copy_from_slice(&0u16.to_le_bytes()); // flags = 0
        dst[12..16].copy_from_slice(&self.num_vars.to_le_bytes());
        dst[16..24].copy_from_slice(&self.num_orig_clauses.to_le_bytes());
        dst[24..32].copy_from_slice(&self.num_steps.to_le_bytes());
        dst[32..64].copy_from_slice(&evbd_sha256);
    }

    /// Consume `LratState` and return the final `EVIS-CERT-v1` bytes in place (zero copy!).
    pub fn into_cert(mut self, evbd_sha256: [u8; 32]) -> Result<Vec<u8>, CertFinishError> {
        if self.budget_exceeded {
            return Err(CertFinishError::BudgetExceeded {
                max_bytes: self.max_bytes,
            });
        }
        if !self.derived_empty {
            return Err(CertFinishError::IncompleteProof(
                "LRAT stream did not derive the empty clause".to_string(),
            ));
        }
        if self.body.len() > self.max_bytes {
            return Err(CertFinishError::BudgetExceeded {
                max_bytes: self.max_bytes,
            });
        }
        debug_assert!(self.body.len() >= CERT_HEADER_SIZE);
        let mut out = std::mem::take(&mut self.body);
        self.write_header_into(&mut out[..CERT_HEADER_SIZE], evbd_sha256);
        Ok(out)
    }

    /// Assemble a cloned copy of the final `EVIS-CERT-v1` binary certificate.
    pub fn finish_cert(&self, evbd_sha256: [u8; 32]) -> Result<Vec<u8>, CertFinishError> {
        if self.budget_exceeded {
            return Err(CertFinishError::BudgetExceeded {
                max_bytes: self.max_bytes,
            });
        }
        if !self.derived_empty {
            return Err(CertFinishError::IncompleteProof(
                "LRAT stream did not derive the empty clause".to_string(),
            ));
        }
        if self.body.len() > self.max_bytes {
            return Err(CertFinishError::BudgetExceeded {
                max_bytes: self.max_bytes,
            });
        }
        let mut out = self.body.clone();
        self.write_header_into(&mut out[..CERT_HEADER_SIZE], evbd_sha256);
        Ok(out)
    }
}
