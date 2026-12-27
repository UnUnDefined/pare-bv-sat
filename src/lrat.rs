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
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = *h;
        // Interleave message expansion with compression. Eight rounds
        // return the working words to the same register rotation.
        macro_rules! round {
            ($i:expr) => {{
                let i = $i;
                if i >= 16 {
                    let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
                    let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
                    w[i] = w[i - 16]
                        .wrapping_add(s0)
                        .wrapping_add(w[i - 7])
                        .wrapping_add(s1);
                }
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
            }};
        }
        for base in (0..64).step_by(8) {
            round!(base);
            round!(base + 1);
            round!(base + 2);
            round!(base + 3);
            round!(base + 4);
            round!(base + 5);
            round!(base + 6);
            round!(base + 7);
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

    // Multi-megabyte LRAT certificates are hashed in full before the reply.
    // Use the processor's SHA-256 rounds for complete blocks where available.
    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "sha,ssse3")]
    fn compress_blocks(h: &mut [u32; 8], blocks: &[[u8; 64]]) {
        use std::arch::x86_64::*;

        // SHA256RNDS2 takes the state in ABEF and CDGH order, high lane first.
        let [a, b, c, d, e, f, g, hh] = h.map(|x| x as i32);
        let mut abef = _mm_set_epi32(a, b, e, f);
        let mut cdgh = _mm_set_epi32(c, d, g, hh);
        let swap = _mm_setr_epi8(3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12);
        for block in blocks {
            let (old_abef, old_cdgh) = (abef, cdgh);
            let mut w: [__m128i; 4] = std::array::from_fn(|i| {
                let bytes = &block.as_chunks::<16>().0[i];
                // SAFETY: the array contains exactly 16 readable bytes.
                let raw = unsafe { _mm_loadu_si128(bytes.as_ptr().cast()) };
                _mm_shuffle_epi8(raw, swap)
            });
            for (i, k) in K.as_chunks::<4>().0.iter().enumerate() {
                let j = i & 3;
                if i >= 4 {
                    let lo = _mm_sha256msg1_epu32(w[j], w[(j + 1) & 3]);
                    let prev = w[(j + 3) & 3];
                    let mid = _mm_alignr_epi8::<4>(prev, w[(j + 2) & 3]);
                    w[j] = _mm_sha256msg2_epu32(_mm_add_epi32(lo, mid), prev);
                }
                // SAFETY: each group of four round constants occupies 16 bytes.
                let round = unsafe { _mm_loadu_si128(k.as_ptr().cast()) };
                let wk = _mm_add_epi32(w[j], round);
                cdgh = _mm_sha256rnds2_epu32(cdgh, abef, wk);
                abef = _mm_sha256rnds2_epu32(abef, cdgh, _mm_shuffle_epi32::<0x0e>(wk));
            }
            abef = _mm_add_epi32(abef, old_abef);
            cdgh = _mm_add_epi32(cdgh, old_cdgh);
        }
        // SAFETY: both types occupy 16 bytes and accept every bit pattern.
        let [[f, e, b, a], [hh, g, d, c]] =
            [abef, cdgh].map(|v| unsafe { std::mem::transmute::<__m128i, [u32; 4]>(v) });
        *h = [a, b, c, d, e, f, g, hh];
    }

    let (blocks, rem) = data.as_chunks::<64>();
    #[cfg(target_arch = "x86_64")]
    let blocks = if !blocks.is_empty()
        && is_x86_feature_detected!("sha")
        && is_x86_feature_detected!("ssse3")
    {
        // SAFETY: both features required by compress_blocks were detected.
        unsafe { compress_blocks(&mut h, blocks) };
        &[][..]
    } else {
        blocks
    };
    for chunk in blocks {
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

#[inline(always)]
fn read_uleb128(data: &[u8], pos: &mut usize) -> Result<u64, CertFinishError> {
    // Most literals and original clause IDs fit in two bytes.
    if let Some(&[first, second, ..]) = data.get(*pos..) {
        if first < 0x80 {
            *pos += 1;
            return Ok(first as u64);
        }
        if second < 0x80 {
            *pos += 2;
            return Ok(u64::from(first & 0x7f) | (u64::from(second) << 7));
        }
        if let Some(&third) = data.get(*pos + 2) {
            if third < 0x80 {
                *pos += 3;
                return Ok(u64::from(first & 0x7f)
                    | (u64::from(second & 0x7f) << 7)
                    | (u64::from(third) << 14));
            }
        }
    }
    let mut val = 0u64;
    for shift in (0..64).step_by(7) {
        let b = *data.get(*pos).ok_or_else(|| {
            CertFinishError::IncompleteProof("unexpected EOF reading LRAT uleb128".to_string())
        })?;
        *pos += 1;
        if shift == 63 && b > 1 {
            break;
        }
        val |= u64::from(b & 0x7f) << shift;
        if b < 0x80 {
            return Ok(val);
        }
    }
    Err(CertFinishError::IncompleteProof(
        "overflow reading LRAT uleb128".to_string(),
    ))
}

/// Read raw CDCL additions before trimming. The interpolation consumer
/// retains the clause DAG, so deletion records need no action.
pub(crate) fn next_addition(
    body: &[u8],
    pos: &mut usize,
    lits: &mut Vec<Lit>,
    hints: &mut Vec<usize>,
) -> Result<Option<usize>, CertFinishError> {
    lits.clear();
    hints.clear();
    while let Some(&tag) = body.get(*pos) {
        *pos += 1;
        if tag == b'd' {
            while read_uleb128(body, pos)? != 0 {}
            continue;
        }
        if tag != b'a' {
            return Err(CertFinishError::IncompleteProof("expected addition".into()));
        }
        let id = read_uleb128(body, pos)? as usize;
        loop {
            match read_uleb128(body, pos)? {
                0 => break,
                n if (2..=u32::MAX as u64).contains(&n) => lits.push(Lit((n - 2) as u32)),
                _ => return Err(CertFinishError::IncompleteProof("invalid literal".into())),
            }
        }
        loop {
            match read_uleb128(body, pos)? {
                0 => return Ok(Some(id)),
                n => hints.push(n as usize),
            }
        }
    }
    Ok(None)
}

/// Perform in-memory backward cone-of-influence (COI) trimming on a raw LRAT body
/// (starting at `CERT_HEADER_SIZE`):
/// 1. Parses `a` steps (stopping at the first derived empty clause `[]`) and skips old `d` steps.
/// 2. Marks only the transitive hint ancestors of the empty clause via an O(N) backward pass.
/// 3. Densely renumbers kept derived clauses (`num_orig + 1 ..= num_orig + K`) for compact ULEB128.
/// 4. Synthesizes batched post-last-use `d` deletion steps for kept derived clauses to keep
///    verifier live-clause memory small without adding per-clause tag overhead.
///
/// Output stays 100% within `EVIS-CERT-v1` (`+0` new proof rules).
fn trim_lrat_stream(
    raw: &[u8],
    num_orig: u64,
) -> Result<(Vec<u8>, u64), CertFinishError> {
    if raw.len() < CERT_HEADER_SIZE {
        return Err(CertFinishError::IncompleteProof(
            "LRAT buffer smaller than header".to_string(),
        ));
    }

    struct AddStep {
        orig_id: u64,
        lits_start: usize,
        lits_end: usize,
        hints_end: usize,
        hints_start: usize,
        hints_len: u32,
        is_empty: bool,
    }

    // Reserve for typical multi-MiB proofs, bounding speculative space for
    // larger streams whose bytes may mostly be literals or deletions.
    let estimate = raw.len().min(4 * 1024 * 1024);
    let mut steps: Vec<AddStep> = Vec::with_capacity(estimate / 128);
    let mut all_hints: Vec<u64> = Vec::with_capacity(estimate / 4);
    let mut pos = CERT_HEADER_SIZE;
    let mut empty_step_idx: Option<usize> = None;
    let mut is_dense_sequential = true;

    while pos < raw.len() {
        let tag = raw[pos];
        pos += 1;
        match tag {
            b'd' => {
                loop {
                    let id = read_uleb128(raw, &mut pos)?;
                    if id == 0 {
                        break;
                    }
                }
            }
            b'a' => {
                let id = read_uleb128(raw, &mut pos)?;
                let expected = num_orig.saturating_add(1).saturating_add(steps.len() as u64);
                if id != expected {
                    is_dense_sequential = false;
                }
                let lits_start = pos;
                let mut lit_count = 0usize;
                loop {
                    let enc = read_uleb128(raw, &mut pos)?;
                    if enc == 0 {
                        break;
                    }
                    lit_count += 1;
                }
                let lits_end = pos; // includes trailing 0 byte
                let hints_start = all_hints.len();
                loop {
                    let h = read_uleb128(raw, &mut pos)?;
                    if h == 0 {
                        break;
                    }
                    all_hints.push(h);
                }
                let hints_len = (all_hints.len() - hints_start) as u32;
                let is_empty = lit_count == 0;
                let idx = steps.len();
                steps.push(AddStep {
                    orig_id: id,
                    lits_start,
                    lits_end,
                    hints_end: pos,
                    hints_start,
                    hints_len,
                    is_empty,
                });
                if is_empty {
                    empty_step_idx = Some(idx);
                    break;
                }
            }
            other => {
                return Err(CertFinishError::IncompleteProof(format!(
                    "unexpected LRAT tag byte {other:#x}"
                )));
            }
        }
    }

    let Some(end_idx) = empty_step_idx else {
        return Err(CertFinishError::IncompleteProof(
            "LRAT stream did not derive the empty clause".to_string(),
        ));
    };

    let n = end_idx + 1;
    // In reverse order, the first retained reference to a clause is its
    // last use. Record the original step index and skip a second hint scan.
    let mut last_use = vec![usize::MAX; n];
    last_use[end_idx] = end_idx;

    let find_step_idx = |cid: u64| -> Option<usize> {
        if cid <= num_orig {
            return None;
        }
        if is_dense_sequential {
            let idx = (cid - num_orig - 1) as usize;
            if idx < n { Some(idx) } else { None }
        } else {
            steps[..n].binary_search_by_key(&cid, |s| s.orig_id).ok()
        }
    };

    // Backward COI mark pass from empty clause over hint dependencies.
    for i in (0..n).rev() {
        if last_use[i] == usize::MAX {
            continue;
        }
        let hs = steps[i].hints_start;
        let he = hs + steps[i].hints_len as usize;
        for &h in &all_hints[hs..he] {
            if let Some(pidx) = find_step_idx(h) {
                if last_use[pidx] == usize::MAX {
                    last_use[pidx] = i;
                }
            }
        }
    }

    // Dense renumbering of kept derived clauses (`1..=kept_count` -> `num_orig + 1 ..= num_orig + kept_count`).
    let mut old_to_kept: Vec<u32> = vec![u32::MAX; n];
    let mut kept_steps = Vec::with_capacity(n);
    for i in 0..n {
        if last_use[i] != usize::MAX {
            old_to_kept[i] = kept_steps.len() as u32;
            kept_steps.push(i);
        }
    }
    let kept_count = kept_steps.len();
    debug_assert!(kept_count >= 1 && steps[*kept_steps.last().unwrap()].is_empty);

    // Group kept derived clauses by the kept step after which they become permanently dead.
    // Skip clauses whose last use is the final empty-clause step (no deletion needed after EOF).
    let final_k = kept_count - 1;
    let mut dead_head: Vec<u32> = vec![u32::MAX; kept_count];
    let mut dead_next: Vec<u32> = vec![u32::MAX; kept_count];
    for k in 0..final_k {
        let lu = old_to_kept[last_use[kept_steps[k]]] as usize;
        if lu < final_k {
            dead_next[k] = dead_head[lu];
            dead_head[lu] = k as u32;
        }
    }

    // Serialize trimmed LRAT stream (header bytes [0..64] filled by caller).
    let mut out = Vec::with_capacity((raw.len() / 2).max(CERT_HEADER_SIZE + 64));
    out.resize(CERT_HEADER_SIZE, 0);
    let mut emitted_steps: u64 = 0;
    let mut pending_dels: Vec<u64> = Vec::with_capacity(64);

    for (k_idx, &old_i) in kept_steps.iter().enumerate() {
        let s = &steps[old_i];
        let new_id = num_orig + 1 + (k_idx as u64);
        out.push(b'a');
        write_uleb128(&mut out, new_id);
        if is_dense_sequential && kept_count == n {
            // IDs are unchanged. Copy this addition through its hint terminator,
            // excluding any old deletions between it and the next addition.
            out.extend_from_slice(&raw[s.lits_start..s.hints_end]);
        } else {
            out.extend_from_slice(&raw[s.lits_start..s.lits_end]);
            let hs = s.hints_start;
            let he = hs + s.hints_len as usize;
            for &h in &all_hints[hs..he] {
                let mapped = if let Some(pidx) = find_step_idx(h) {
                    let pk = old_to_kept[pidx];
                    debug_assert_ne!(pk, u32::MAX);
                    num_orig + 1 + (pk as u64)
                } else {
                    h
                };
                write_uleb128(&mut out, mapped);
            }
            out.push(0);
        }
        emitted_steps += 1;

        // Collect newly dead derived clauses; flush in batches of >= 32 to keep checker RAM low
        // while keeping `d`-step framing overhead negligible.
        let mut cur = dead_head[k_idx];
        while cur != u32::MAX {
            pending_dels.push(num_orig + 1 + (cur as u64));
            cur = dead_next[cur as usize];
        }
        if k_idx < final_k && pending_dels.len() >= 32 {
            out.push(b'd');
            for &did in &pending_dels {
                write_uleb128(&mut out, did);
            }
            out.push(0);
            emitted_steps += 1;
            pending_dels.clear();
        }
    }

    Ok((out, emitted_steps))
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

    /// Soft in-memory recording cap before backward COI trimming (allows up to 4x `max_bytes`,
    /// capped at 256 MiB, so proofs that trim under `max_bytes` are not prematurely aborted).
    #[inline]
    fn record_limit(&self) -> usize {
        if self.max_bytes < CERT_HEADER_SIZE {
            return self.max_bytes;
        }
        self.max_bytes
            .saturating_mul(4)
            .min(256 * 1024 * 1024)
            .max(self.max_bytes)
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
        self.log_add_with(lits, hints.len() * 4, |body| {
            for &h in hints {
                debug_assert!(h != 0, "LRAT hint ID cannot be 0");
                write_uleb128(body, h);
            }
        })
    }

    /// Share framing, ID allocation and limits with pre-encoded tree hints.
    pub(crate) fn log_add_with(
        &mut self,
        lits: &[Lit],
        hint_bytes: usize,
        write_hints: impl FnOnce(&mut Vec<u8>),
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
        self.body.reserve(16 + lits.len() * 4 + hint_bytes);
        self.body.push(b'a');
        write_uleb128(&mut self.body, id);
        for &lit in lits {
            write_uleb128(&mut self.body, encode_sat_lit(lit));
        }
        self.body.push(0);
        write_hints(&mut self.body);
        self.body.push(0);
        if self.body.len() > self.record_limit() {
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
        if self.body.len() > self.record_limit() {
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
        if self.body.len() > self.record_limit() {
            self.budget_exceeded = true;
            self.body.clear();
            self.body.shrink_to_fit();
        }
    }

    fn write_header_into(&self, dst: &mut [u8], evbd_sha256: [u8; 32], num_steps: u64) {
        dst[0..8].copy_from_slice(CERT_MAGIC);
        dst[8..10].copy_from_slice(&CERT_VERSION.to_le_bytes());
        dst[10..12].copy_from_slice(&0u16.to_le_bytes()); // flags = 0
        dst[12..16].copy_from_slice(&self.num_vars.to_le_bytes());
        dst[16..24].copy_from_slice(&self.num_orig_clauses.to_le_bytes());
        dst[24..32].copy_from_slice(&num_steps.to_le_bytes());
        dst[32..64].copy_from_slice(&evbd_sha256);
    }

    /// Shift all derived clause IDs (`id > orig_base`) by `+delta` so `delta` new original
    /// suffix clauses can be appended at IDs `orig_base + 1 ..= orig_base + delta` while
    /// preserving every already-derived base LRAT step and level-0 unit ID!
    pub fn shift_derived_ids(&mut self, orig_base: u64, delta: u64) -> Result<(), CertFinishError> {
        if delta == 0 {
            return Ok(());
        }
        self.num_orig_clauses = self.num_orig_clauses.saturating_add(delta);
        self.next_id = self.next_id.saturating_add(delta);
        for uid in &mut self.unit_id {
            if *uid > orig_base {
                *uid += delta;
            }
        }
        for cid in &mut self.clause_ids {
            if *cid > orig_base {
                *cid += delta;
            }
        }
        if self.budget_exceeded || self.body.len() <= CERT_HEADER_SIZE {
            return Ok(());
        }
        let mut out = Vec::with_capacity(self.body.len() + 64);
        out.resize(CERT_HEADER_SIZE, 0);
        let mut pos = CERT_HEADER_SIZE;
        let shift_id = |id: u64| if id > orig_base { id + delta } else { id };
        while pos < self.body.len() {
            let tag = self.body[pos];
            pos += 1;
            out.push(tag);
            match tag {
                b'd' => loop {
                    let id = read_uleb128(&self.body, &mut pos)?;
                    if id == 0 {
                        out.push(0);
                        break;
                    }
                    write_uleb128(&mut out, shift_id(id));
                },
                b'a' => {
                    let id = read_uleb128(&self.body, &mut pos)?;
                    write_uleb128(&mut out, shift_id(id));
                    let lits_start = pos;
                    loop {
                        let enc = read_uleb128(&self.body, &mut pos)?;
                        if enc == 0 {
                            break;
                        }
                    }
                    out.extend_from_slice(&self.body[lits_start..pos]);
                    loop {
                        let h = read_uleb128(&self.body, &mut pos)?;
                        if h == 0 {
                            out.push(0);
                            break;
                        }
                        write_uleb128(&mut out, shift_id(h));
                    }
                }
                other => {
                    return Err(CertFinishError::IncompleteProof(format!(
                        "unexpected LRAT tag byte {other:#x} during shift_derived_ids"
                    )));
                }
            }
        }
        self.body = out;
        Ok(())
    }

    /// Finish a proof already sliced during construction. This is only for
    /// append-only direct proofs. CDCL still needs backward trimming.
    pub(crate) fn into_direct_cert(
        mut self,
        evbd_sha256: [u8; 32],
    ) -> Result<Vec<u8>, CertFinishError> {
        if self.budget_exceeded || self.body.len() > self.max_bytes {
            return Err(CertFinishError::BudgetExceeded { max_bytes: self.max_bytes });
        }
        if !self.derived_empty {
            return Err(CertFinishError::IncompleteProof("missing empty clause".into()));
        }
        let mut out = std::mem::take(&mut self.body);
        self.write_header_into(&mut out[..CERT_HEADER_SIZE], evbd_sha256, self.num_steps);
        Ok(out)
    }

    /// Consume `LratState`, run backward COI trimming, and return the final `EVIS-CERT-v1` bytes.
    pub fn into_cert(self, evbd_sha256: [u8; 32]) -> Result<Vec<u8>, CertFinishError> {
        self.finish_cert(evbd_sha256)
    }

    /// Run backward COI trimming and assemble the final `EVIS-CERT-v1` binary certificate.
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
        let (mut out, trimmed_steps) = trim_lrat_stream(&self.body, self.num_orig_clauses)?;
        if out.len() > self.max_bytes {
            return Err(CertFinishError::BudgetExceeded {
                max_bytes: self.max_bytes,
            });
        }
        self.write_header_into(&mut out[..CERT_HEADER_SIZE], evbd_sha256, trimmed_steps);
        Ok(out)
    }
}


#[cfg(test)]
mod trim_tests {
    use super::*;

    #[test]
    fn uleb_boundaries_and_invalid_encodings() {
        let values = [0, 1, 127, 128, 16383, 16384, 2097151, 2097152, u64::MAX, 0];
        let mut data = Vec::new();
        for value in values {
            write_uleb128(&mut data, value);
        }
        let mut pos = 0;
        for value in values {
            assert_eq!(read_uleb128(&data, &mut pos).unwrap(), value);
        }
        assert_eq!(pos, data.len());
        for invalid in [&[][..], &[128], &[255, 128], &[255; 10], &[128; 11]] {
            assert!(read_uleb128(invalid, &mut 0).is_err());
        }
        let mut overflow = [0x80; 10];
        overflow[9] = 2;
        assert!(read_uleb128(&overflow, &mut 0).is_err());
    }

    fn body(bytes: &[u8]) -> Vec<u8> {
        let mut data = vec![0; CERT_HEADER_SIZE];
        data.extend_from_slice(bytes);
        data
    }

    #[test]
    fn dense_copy_stops_before_old_deletes_and_after_empty_clause() {
        let first = [b'a', 128, 1, 128, 2, 0, 1, 0];
        let last = [b'a', 129, 1, 0, 128, 1, 2, 0];
        let raw = body(&[&first[..], &[b'd', 1, 0], &last, &[b'd', 2, 0]].concat());
        let expected = body(&[first, last].concat());
        assert!(trim_lrat_stream(&expected[..expected.len() - 1], 127).is_err());
        assert_eq!(trim_lrat_stream(&raw, 127).unwrap(), (expected, 2));
    }

    #[test]
    fn sparse_last_use_ignores_dead_steps_and_preserves_repeated_references() {
        // Keep 32 clauses alive across an intermediate use. A dead addition
        // creates a gap in the retained indices. Deleting these clauses at
        // their first use instead of their last would move the whole batch.
        let mut raw = body(&[]);
        let mut expected = body(&[]);
        for id in 0..32 {
            raw.extend([b'a', 5 + id, 2, 0, 1, 0]);
            expected.extend([b'a', 3 + id, 2, 0, 1, 0]);
        }
        for (old, new) in [(37, 35), (39, 36)] {
            raw.extend([b'a', old, 4, 0]);
            raw.extend(5..37);
            expected.extend([b'a', new, 4, 0]);
            expected.extend(3..35);
            if old == 37 {
                raw.extend([0, b'a', 38, 6, 0, 1, 0]);
                expected.push(0);
            } else {
                raw.extend([37, 0]);
                expected.extend([35, 0]);
            }
        }
        raw.extend([b'a', 40, 0, 39, 2, 0]);
        expected.push(b'd');
        expected.extend((3..=35).rev());
        expected.extend([0, b'a', 37, 0, 36, 2, 0]);
        assert_eq!(trim_lrat_stream(&raw, 2).unwrap(), (expected, 36));
    }
}

#[cfg(test)]
mod sha256_tests {
    use super::*;

    #[test]
    fn sha256_shani_matches_nist_and_multiblock_portable() {
        assert_eq!(
            bytes_to_hex(&sha256_bytes(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            bytes_to_hex(&sha256_bytes(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            bytes_to_hex(&sha256_bytes(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        let million_a = vec![b'a'; 1_000_000];
        assert_eq!(
            bytes_to_hex(&sha256_bytes(&million_a)),
            "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
        );
    }
}
