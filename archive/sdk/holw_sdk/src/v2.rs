//! Stage 4 Milestone 2 (v2) HOL-W SDK: pure-Rust `v2:sha512+sha3_512` hashing,
//! canonical §4.3 encoding, interleaved `.holb`/`.chk`/`.reg` v2 wire formats,
//! `encode_pkg`, `build_prog_tree`, `soundness_template`, `compute_defgraph_digest`,
//! and `.hol` v2 S-expression parsing/printing (§5.6).
//!
//! Zero external crates, zero `unsafe`, and zero panics in production code.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;

use crate::hol::{
    ConstSig, FoundationalAxiomKind, HolArena, Kernel, ProofOp, TermId, TermKind, TypeId, TypeKind,
    CONST_CHOICE as LEGACY_CHOICE, CONST_EQ as LEGACY_EQ, CONST_IND_TYPE_ID as LEGACY_TY_IND,
    TY_BOOL as LEGACY_TY_BOOL, TY_FUN as LEGACY_TY_FUN,
};

// ============================================================================
// Locked Milestone 2 Constants (§1.1, §1.5, §2.1, §2.3, §3.5, §4.1, §4.4)
// ============================================================================

pub const V2_TY_BOOL: u32 = 0;
pub const V2_TY_FUN: u32 = 1;
pub const V2_TY_IND: u32 = 2;

pub const V2_CONST_EQ: u32 = 0;
pub const V2_CONST_CHOICE: u32 = 1;

pub const AX_ETA: u32 = 1 << 0;
pub const AX_CHOICE: u32 = 1 << 1;
pub const AX_INFINITY: u32 = 1 << 2;
pub const ALLOWED_AXIOMS_V2: u32 = 0x07;

pub const TAG_TY_VAR: u8 = 0x00;
pub const TAG_TY_APP: u8 = 0x01;
pub const TAG_TM_BVAR: u8 = 0x10;
pub const TAG_TM_FVAR: u8 = 0x11;
pub const TAG_TM_CONST: u8 = 0x12;
pub const TAG_TM_APP: u8 = 0x13;
pub const TAG_TM_ABS: u8 = 0x14;
pub const TAG_OP_BASE: u8 = 0x20;

pub const MAGIC_HOLB_V2: &[u8; 4] = b"HOLB";
pub const MAGIC_CHK_V2: &[u8; 4] = b"CHKA";
pub const MAGIC_REG_V2: &[u8; 4] = b"CHKR";
pub const MAGIC_LEDGER_V2: &[u8; 4] = b"LDG2";

pub const WIRE_VERSION_V2: u8 = 2;
pub const DIGEST_ALG_V2: u8 = 2;
pub const DIGEST_ALG_NAME_V2: &str = "v2:sha512+sha3_512";

pub const LEDGER_KIND_HOLB: u8 = 1;
pub const LEDGER_KIND_REG: u8 = 2;
pub const LEDGER_KIND_CHK: u8 = 3;
pub const LEDGER_RECORD_BYTES: usize = 272;

pub const MAX_AST_DEPTH: usize = 1024;
pub const MAX_TY_ARITY: u16 = 64;
pub const MAX_SUBST_LEN: usize = 4096;
pub const MAX_CANON_BYTES: usize = 4_194_304;
pub const MAX_HOLB_BYTES: usize = 16_777_216;
pub const MAX_CHK_BYTES: usize = 16_777_216;
pub const MAX_REG_BYTES: usize = 16_777_216;
pub const MAX_PROOF_OPS: usize = 262_144;
pub const MAX_RECORDS: usize = 4_194_304;
pub const MAX_CHK_INSTRS: usize = 65_536;
pub const MAX_CHK_REFS: usize = 256;
pub const MAX_CHK_ENV: usize = 4_194_304;
pub const MAX_CHK_FUEL: u64 = 1u64 << 32;
pub const VM_MEM_BYTES: usize = 8_388_608;
pub const MAX_DEFGRAPH: usize = 65_536;
pub const CHK_HEADER_BYTES: usize = 136;

// Locked domain tags (§4.1 & §5.6)
pub const TAG_V2_THM: &[u8] = b"WRELA-V2-THM\0";
pub const TAG_V2_PROG: &[u8] = b"WRELA-V2-PROG\0";
pub const TAG_V2_HOLB: &[u8] = b"WRELA-V2-HOLB\0";
pub const TAG_V2_CHK: &[u8] = b"WRELA-V2-CHK\0";
pub const TAG_V2_REG: &[u8] = b"WRELA-V2-REG\0";
pub const TAG_V2_DEFGRAPH: &[u8] = b"WRELA-V2-DEFGRAPH\0";
pub const TAG_V2_LEDGER: &[u8] = b"WRELA-V2-LEDGER\0";
pub const TAG_V2_HOLFILE: &[u8] = b"WRELA-V2-HOLFILE\0";

// Locked §3.5 reflection root constants (all arity 0)
pub const C_PROV_HOLW_V2: u32 = 0x3010_0000;
pub const C_VM_RUN_SPEC: u32 = 0x3011_0000;
pub const C_PACK_ENV: u32 = 0x3011_0001;
pub const C_VM_ACCEPT: u32 = 0x3011_0002;
pub const C_BYTES_LEN: u32 = 0x3011_0003;
pub const C_N128: u32 = 0x3011_0004;
pub const C_PROG_LEAF: u32 = 0x3011_0011;
pub const C_PROG_NODE: u32 = 0x3011_0012;
pub const C_W32: u32 = 0x3011_0013;
pub const C_NIB_BASE: u32 = 0x3011_0020;

// Locked §3.5 byte-literal constructors
pub const C_BNIL: u32 = 0x3012_0000;
pub const C_BCONS: u32 = 0x3012_0001;
pub const C_B8: u32 = 0x3012_0002;

/// Semantic anchor roots whose definition closure is pinned in
/// `kernel/c99/hol.c` (`PIN_REFLECT_DEFGRAPH`). Per-root closure digests
/// are recorded in the pin manifest (see `holw-seed defgraph --cas`).
pub const REFLECT_PIN_ROOTS: [u32; 4] = [C_PROV_HOLW_V2, C_VM_RUN_SPEC, C_PACK_ENV, C_VM_ACCEPT];

/// Template-vocabulary constants used by `build_template` /
/// `soundness_template_with` (the former 25-root list). Not part of the
/// kernel pin digest; bound by the genesis CAS tip hash instead.
pub const REFLECT_VOCAB_ROOTS: [u32; 25] = [
    C_PROV_HOLW_V2,
    C_VM_RUN_SPEC,
    C_PACK_ENV,
    C_VM_ACCEPT,
    C_BYTES_LEN,
    C_N128,
    C_PROG_LEAF,
    C_PROG_NODE,
    C_W32,
    C_NIB_BASE,
    C_NIB_BASE + 1,
    C_NIB_BASE + 2,
    C_NIB_BASE + 3,
    C_NIB_BASE + 4,
    C_NIB_BASE + 5,
    C_NIB_BASE + 6,
    C_NIB_BASE + 7,
    C_NIB_BASE + 8,
    C_NIB_BASE + 9,
    C_NIB_BASE + 10,
    C_NIB_BASE + 11,
    C_NIB_BASE + 12,
    C_NIB_BASE + 13,
    C_NIB_BASE + 14,
    C_NIB_BASE + 15,
];

// ============================================================================
// Error Type
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum V2Error {
    Decode(String),
    Limit(String),
    InvalidArg(String),
    LegacyBuiltinForbidden(u32),
    LegacyLiteralForbidden(&'static str),
    MissingDef(String),
    HolSyntax(String),
    PinMismatch { expected: String, actual: String },
}

impl fmt::Display for V2Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Decode(s) => write!(f, "v2 decode error: {s}"),
            Self::Limit(s) => write!(f, "v2 limit exceeded: {s}"),
            Self::InvalidArg(s) => write!(f, "v2 invalid argument: {s}"),
            Self::LegacyBuiltinForbidden(id) => {
                write!(f, "legacy non-0x07 builtin id forbidden in v2: {id}")
            }
            Self::LegacyLiteralForbidden(k) => {
                write!(f, "legacy literal term kind forbidden in v2: {k}")
            }
            Self::MissingDef(s) => write!(f, "missing v2 definition: {s}"),
            Self::HolSyntax(s) => write!(f, ".hol v2 syntax error: {s}"),
            Self::PinMismatch { expected, actual } => {
                write!(f, ".hol v2 pin mismatch: expected {expected}, got {actual}")
            }
        }
    }
}

impl std::error::Error for V2Error {}

// ============================================================================
// Pure-Rust FIPS 180-4 SHA-512 & FIPS 202 SHA3-512 + Digest128 (§4.1–§4.2)
// ============================================================================

const SHA512_H0: [u64; 8] = [
    0x6a09_e667_f3bc_c908,
    0xbb67_ae85_84ca_a73b,
    0x3c6e_f372_fe94_f82b,
    0xa54f_f53a_5f1d_36f1,
    0x510e_527f_ade6_82d1,
    0x9b05_688c_2b3e_6c1f,
    0x1f83_d9ab_fb41_bd6b,
    0x5be0_cd19_137e_2179,
];

const SHA512_K: [u64; 80] = [
    0x428a_2f98_d728_ae22, 0x7137_4491_23ef_65cd, 0xb5c0_fbcf_ec4d_3b2f, 0xe9b5_dba5_8189_dbbc,
    0x3956_c25b_f348_b538, 0x59f1_11f1_b605_d019, 0x923f_82a4_af19_4f9b, 0xab1c_5ed5_da6d_8118,
    0xd807_aa98_a303_0242, 0x1283_5b01_4570_6fbe, 0x2431_85be_4ee4_b28c, 0x550c_7dc3_d5ff_b4e2,
    0x72be_5d74_f27b_896f, 0x80de_b1fe_3b16_96b1, 0x9bdc_06a7_25c7_1235, 0xc19b_f174_cf69_2694,
    0xe49b_69c1_9ef1_4ad2, 0xefbe_4786_384f_25e3, 0x0fc1_9dc6_8b8c_d5b5, 0x240c_a1cc_77ac_9c65,
    0x2de9_2c6f_592b_0275, 0x4a74_84aa_6ea6_e483, 0x5cb0_a9dc_bd41_fbd4, 0x76f9_88da_8311_53b5,
    0x983e_5152_ee66_dfab, 0xa831_c66d_2db4_3210, 0xb003_27c8_98fb_213f, 0xbf59_7fc7_beef_0ee4,
    0xc6e0_0bf3_3da8_8fc2, 0xd5a7_9147_930a_a725, 0x06ca_6351_e003_826f, 0x1429_2967_0a0e_6e70,
    0x27b7_0a85_46d2_2ffc, 0x2e1b_2138_5c26_c926, 0x4d2c_6dfc_5ac4_2aed, 0x5338_0d13_9d95_b3df,
    0x650a_7354_8baf_63de, 0x766a_0abb_3c77_b2a8, 0x81c2_c92e_47ed_aee6, 0x9272_2c85_1482_353b,
    0xa2bf_e8a1_4cf1_0364, 0xa81a_664b_bc42_3001, 0xc24b_8b70_d0f8_9791, 0xc76c_51a3_0654_be30,
    0xd192_e819_d6ef_5218, 0xd699_0624_5565_a910, 0xf40e_3585_5771_202a, 0x106a_a070_32bb_d1b8,
    0x19a4_c116_b8d2_d0c8, 0x1e37_6c08_5141_ab53, 0x2748_774c_df8e_eb99, 0x34b0_bcb5_e19b_48a8,
    0x391c_0cb3_c5c9_5a63, 0x4ed8_aa4a_e341_8acb, 0x5b9c_ca4f_7763_e373, 0x682e_6ff3_d6b2_b8a3,
    0x748f_82ee_5def_b2fc, 0x78a5_636f_4317_2f60, 0x84c8_7814_a1f0_ab72, 0x8cc7_0208_1a64_39ec,
    0x90be_fffa_2363_1e28, 0xa450_6ceb_de82_bde9, 0xbef9_a3f7_b2c6_7915, 0xc671_78f2_e372_532b,
    0xca27_3ece_ea26_619c, 0xd186_b8c7_21c0_c207, 0xeada_7dd6_cde0_eb1e, 0xf57d_4f7f_ee6e_d178,
    0x06f0_67aa_7217_6fba, 0x0a63_7dc5_a2c8_98a6, 0x113f_9804_bef9_0dae, 0x1b71_0b35_131c_471b,
    0x28db_77f5_2304_7d84, 0x32ca_ab7b_40c7_2493, 0x3c9e_be0a_15c9_bebc, 0x431d_67c4_9c10_0d4c,
    0x4cc5_d4be_cb3e_42b6, 0x597f_299c_fc65_7e2a, 0x5fcb_6fab_3ad6_faec, 0x6c44_198c_4a47_5817,
];

#[derive(Clone)]
pub struct Sha512 {
    h: [u64; 8],
    buf: [u8; 128],
    pos: usize,
    nb: u64,
}

impl Default for Sha512 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha512 {
    pub fn new() -> Self {
        Self {
            h: SHA512_H0,
            buf: [0u8; 128],
            pos: 0,
            nb: 0,
        }
    }

    fn compress(h: &mut [u64; 8], block: &[u8; 128]) {
        let mut w = [0u64; 80];
        let mut i = 0usize;
        while i < 16 {
            let off = i * 8;
            w[i] = u64::from_be_bytes([
                block[off],
                block[off + 1],
                block[off + 2],
                block[off + 3],
                block[off + 4],
                block[off + 5],
                block[off + 6],
                block[off + 7],
            ]);
            i += 1;
        }
        while i < 80 {
            let s0 = w[i - 15].rotate_right(1) ^ w[i - 15].rotate_right(8) ^ (w[i - 15] >> 7);
            let s1 = w[i - 2].rotate_right(19) ^ w[i - 2].rotate_right(61) ^ (w[i - 2] >> 6);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
            i += 1;
        }
        let mut a = h[0];
        let mut b = h[1];
        let mut c = h[2];
        let mut d = h[3];
        let mut e = h[4];
        let mut f = h[5];
        let mut g = h[6];
        let mut hh = h[7];
        let mut r = 0usize;
        while r < 80 {
            let big_s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(big_s1)
                .wrapping_add(ch)
                .wrapping_add(SHA512_K[r])
                .wrapping_add(w[r]);
            let big_s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = big_s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
            r += 1;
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

    pub fn update(&mut self, data: &[u8]) {
        self.nb = self.nb.wrapping_add(data.len() as u64);
        let mut offset = 0usize;
        if self.pos > 0 {
            let need = 128 - self.pos;
            let take = need.min(data.len());
            self.buf[self.pos..self.pos + take].copy_from_slice(&data[..take]);
            self.pos += take;
            offset += take;
            if self.pos == 128 {
                let blk = self.buf;
                Self::compress(&mut self.h, &blk);
                self.pos = 0;
            }
        }
        while offset + 128 <= data.len() {
            let mut blk = [0u8; 128];
            blk.copy_from_slice(&data[offset..offset + 128]);
            Self::compress(&mut self.h, &blk);
            offset += 128;
        }
        let rem = data.len() - offset;
        if rem > 0 {
            self.buf[..rem].copy_from_slice(&data[offset..]);
            self.pos = rem;
        }
    }

    pub fn finalize(mut self) -> [u8; 64] {
        let nb = self.nb;
        let hi = nb >> 61;
        let lo = nb << 3;
        self.buf[self.pos] = 0x80;
        self.pos += 1;
        if self.pos > 112 {
            for b in &mut self.buf[self.pos..128] {
                *b = 0;
            }
            let blk = self.buf;
            Self::compress(&mut self.h, &blk);
            self.buf = [0u8; 128];
            self.pos = 0;
        } else {
            for b in &mut self.buf[self.pos..112] {
                *b = 0;
            }
        }
        self.buf[112..120].copy_from_slice(&hi.to_be_bytes());
        self.buf[120..128].copy_from_slice(&lo.to_be_bytes());
        let blk = self.buf;
        Self::compress(&mut self.h, &blk);
        let mut out = [0u8; 64];
        let mut i = 0usize;
        while i < 8 {
            out[i * 8..i * 8 + 8].copy_from_slice(&self.h[i].to_be_bytes());
            i += 1;
        }
        out
    }
}

pub fn sha512(data: &[u8]) -> [u8; 64] {
    let mut h = Sha512::new();
    h.update(data);
    h.finalize()
}

/// FIPS 202 SHA3-512 (rate = 72 bytes, zero-table Keccak-f[1600]).
#[derive(Clone)]
pub struct Sha3_512 {
    state: [u64; 25],
    pos: usize,
}

impl Default for Sha3_512 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha3_512 {
    const RATE: usize = 72;

    pub fn new() -> Self {
        Self {
            state: [0u64; 25],
            pos: 0,
        }
    }

    fn keccak_f1600(a: &mut [u64; 25]) {
        let mut lfsr: u8 = 0x01;
        let mut round = 0usize;
        while round < 24 {
            // Theta
            let mut c = [0u64; 5];
            let mut x = 0usize;
            while x < 5 {
                c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
                x += 1;
            }
            x = 0;
            while x < 5 {
                let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
                let mut y = 0usize;
                while y < 5 {
                    a[x + 5 * y] ^= d;
                    y += 1;
                }
                x += 1;
            }

            // Rho and Pi
            let mut cur = a[1];
            let mut px = 1usize;
            let mut py = 0usize;
            let mut t = 0usize;
            while t < 24 {
                let r = (((t + 1) * (t + 2)) / 2) % 64;
                let nx = py;
                let ny = (2 * px + 3 * py) % 5;
                let tmp = a[nx + 5 * ny];
                a[nx + 5 * ny] = cur.rotate_left(r as u32);
                cur = tmp;
                px = nx;
                py = ny;
                t += 1;
            }

            // Chi
            let mut y = 0usize;
            while y < 5 {
                let base = 5 * y;
                let row = [
                    a[base],
                    a[base + 1],
                    a[base + 2],
                    a[base + 3],
                    a[base + 4],
                ];
                let mut cx = 0usize;
                while cx < 5 {
                    a[base + cx] = row[cx] ^ ((!row[(cx + 1) % 5]) & row[(cx + 2) % 5]);
                    cx += 1;
                }
                y += 1;
            }

            // Iota (FIPS 202 Algorithm 5 LFSR)
            let mut rc = 0u64;
            let mut j = 0usize;
            while j < 7 {
                if (lfsr & 1) != 0 {
                    rc ^= 1u64 << ((1usize << j) - 1);
                }
                let hi = lfsr & 0x80;
                lfsr <<= 1;
                if hi != 0 {
                    lfsr ^= 0x71;
                }
                j += 1;
            }
            a[0] ^= rc;
            round += 1;
        }
    }

    pub fn update(&mut self, data: &[u8]) {
        for &byte in data {
            let lane = self.pos / 8;
            let shift = (self.pos % 8) * 8;
            self.state[lane] ^= u64::from(byte) << shift;
            self.pos += 1;
            if self.pos == Self::RATE {
                Self::keccak_f1600(&mut self.state);
                self.pos = 0;
            }
        }
    }

    pub fn finalize(mut self) -> [u8; 64] {
        // FIPS 202 SHA3 domain suffix 0x06 + final bit 0x80 at byte 71 (0x86 if pos == 71)
        let p_lane = self.pos / 8;
        let p_shift = (self.pos % 8) * 8;
        self.state[p_lane] ^= 0x06u64 << p_shift;
        self.state[(Self::RATE - 1) / 8] ^= 0x80u64 << (((Self::RATE - 1) % 8) * 8);
        Self::keccak_f1600(&mut self.state);
        let mut out = [0u8; 64];
        let mut i = 0usize;
        while i < 8 {
            out[i * 8..i * 8 + 8].copy_from_slice(&self.state[i].to_le_bytes());
            i += 1;
        }
        out
    }
}

pub fn sha3_512(data: &[u8]) -> [u8; 64] {
    let mut h = Sha3_512::new();
    h.update(data);
    h.finalize()
}

/// Dual-family 128-byte v2 digest: `b[0..64] = SHA-512`, `b[64..128] = SHA3-512`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Digest128(pub [u8; 128]);

impl Digest128 {
    pub const ZERO: Self = Self([0u8; 128]);

    pub fn from_halves(s512: [u8; 64], s3: [u8; 64]) -> Self {
        let mut b = [0u8; 128];
        b[..64].copy_from_slice(&s512);
        b[64..].copy_from_slice(&s3);
        Self(b)
    }

    pub fn as_bytes(&self) -> &[u8; 128] {
        &self.0
    }

    pub fn sha512_bytes(&self) -> &[u8] {
        &self.0[..64]
    }

    pub fn sha3_512_bytes(&self) -> &[u8] {
        &self.0[64..]
    }

    pub fn to_hex(&self) -> String {
        bytes_to_hex(&self.0)
    }

    pub fn sha512_hex(&self) -> String {
        bytes_to_hex(&self.0[..64])
    }

    pub fn sha3_512_hex(&self) -> String {
        bytes_to_hex(&self.0[64..])
    }

    pub fn from_hex(s: &str) -> Result<Self, V2Error> {
        let bytes = s.as_bytes();
        if bytes.len() != 256 {
            return Err(V2Error::Decode(format!(
                "expected 256 lowercase hex chars, got {}",
                bytes.len()
            )));
        }
        let mut out = [0u8; 128];
        let mut i = 0usize;
        while i < 128 {
            let hi = decode_lower_hex_nibble(bytes[2 * i])?;
            let lo = decode_lower_hex_nibble(bytes[2 * i + 1])?;
            out[i] = (hi << 4) | lo;
            i += 1;
        }
        Ok(Self(out))
    }

    /// Locked §4.4 ext4-safe CAS relative path: `v2/<hex[0:2]>/<hex[2:128]>.<ext>`.
    pub fn cas_rel_path(&self, ext: &str) -> String {
        let h512 = self.sha512_hex();
        format!("v2/{}/{}.{ext}", &h512[..2], &h512[2..])
    }
}

impl fmt::Debug for Digest128 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Digest128({})", self.to_hex())
    }
}

impl fmt::Display for Digest128 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

pub fn bytes_to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn decode_lower_hex_nibble(b: u8) -> Result<u8, V2Error> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        _ => Err(V2Error::Decode(format!(
            "invalid lowercase hex byte: 0x{b:02x}"
        ))),
    }
}

/// Streaming dual-family v2 hasher (`SHA-512 || SHA3-512`).
#[derive(Clone)]
pub struct HashV2 {
    s512: Sha512,
    s3: Sha3_512,
}

impl HashV2 {
    pub fn new_untagged() -> Self {
        Self {
            s512: Sha512::new(),
            s3: Sha3_512::new(),
        }
    }

    pub fn new_tagged(tag: &[u8]) -> Self {
        let mut h = Self::new_untagged();
        h.update(tag);
        h
    }

    pub fn update(&mut self, data: &[u8]) {
        self.s512.update(data);
        self.s3.update(data);
    }

    pub fn finalize(self) -> Digest128 {
        Digest128::from_halves(self.s512.finalize(), self.s3.finalize())
    }
}

pub fn hv2_tagged(tag: &[u8], payload: &[u8]) -> Digest128 {
    let mut h = HashV2::new_tagged(tag);
    h.update(payload);
    h.finalize()
}

pub fn hv2_thm(canon_concl: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_THM, canon_concl)
}

pub fn hv2_prog(code_bytes: &[u8]) -> Result<Digest128, V2Error> {
    if code_bytes.len() < 4 || !code_bytes.len().is_multiple_of(4) {
        return Err(V2Error::InvalidArg(
            "program code must be a non-empty multiple of 4 bytes".to_string(),
        ));
    }
    let n_instrs = code_bytes.len() / 4;
    if n_instrs > MAX_CHK_INSTRS {
        return Err(V2Error::Limit(format!(
            "program instruction count {n_instrs} exceeds MAX_CHK_INSTRS"
        )));
    }
    let mut h = HashV2::new_tagged(TAG_V2_PROG);
    h.update(&(n_instrs as u32).to_le_bytes());
    h.update(code_bytes);
    Ok(h.finalize())
}

pub fn hv2_holb(blob: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_HOLB, blob)
}

pub fn hv2_chk(blob: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_CHK, blob)
}

pub fn hv2_reg(blob: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_REG, blob)
}

pub fn hv2_defgraph(stream: &[u8]) -> Digest128 {
    hv2_tagged(TAG_V2_DEFGRAPH, stream)
}

pub fn hv2_ledger(prev_tip: &Digest128, record_272: &[u8; LEDGER_RECORD_BYTES]) -> Digest128 {
    let mut h = HashV2::new_tagged(TAG_V2_LEDGER);
    h.update(&prev_tip.0);
    h.update(record_272);
    h.finalize()
}

pub fn hv2_file_untagged(bytes: &[u8]) -> Digest128 {
    let mut h = HashV2::new_untagged();
    h.update(bytes);
    h.finalize()
}

// ============================================================================
// Legacy-to-v2 Built-in Mapping
// ============================================================================

/// Maps a legacy Rust `HolArena` type ctor ID to its locked v2 ext_id (§1.1).
pub fn map_legacy_ctor_to_v2(ext: u32) -> Result<u32, V2Error> {
    match ext {
        LEGACY_TY_BOOL => Ok(V2_TY_BOOL),
        LEGACY_TY_FUN => Ok(V2_TY_FUN),
        LEGACY_TY_IND => Ok(V2_TY_IND),
        2..=6 | 8 => Err(V2Error::LegacyBuiltinForbidden(ext)),
        other => Ok(other),
    }
}

/// Maps a legacy Rust `HolArena` constant ID to its locked v2 ext_id (§1.1).
pub fn map_legacy_const_to_v2(ext: u32) -> Result<u32, V2Error> {
    match ext {
        LEGACY_EQ => Ok(V2_CONST_EQ),
        LEGACY_CHOICE => Ok(V2_CONST_CHOICE),
        1 | 3..=31 => Err(V2Error::LegacyBuiltinForbidden(ext)),
        other => Ok(other),
    }
}

// ============================================================================
// v2 AST Representation & Canonical §4.3 Encoding (Iterative, Mid-Stream Cap)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum V2Type {
    Var(u16),
    App(u32, Vec<V2Type>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum V2Term {
    BVar(u32, V2Type),
    FVar(u32, V2Type),
    Const(u32, Vec<V2Type>),
    App(Box<V2Term>, Box<V2Term>),
    Abs(V2Type, Box<V2Term>),
}

impl V2Type {
    pub fn bool_ty() -> Self {
        Self::App(V2_TY_BOOL, Vec::new())
    }
    pub fn ind_ty() -> Self {
        Self::App(V2_TY_IND, Vec::new())
    }
    pub fn fun_ty(dom: Self, cod: Self) -> Self {
        Self::App(V2_TY_FUN, vec![dom, cod])
    }
    pub fn app(ctor: u32, args: Vec<Self>) -> Self {
        Self::App(ctor, args)
    }
}

impl V2Term {
    pub fn const0(ext_id: u32) -> Self {
        Self::Const(ext_id, Vec::new())
    }
    pub fn app(fn_t: Self, arg_t: Self) -> Self {
        Self::App(Box::new(fn_t), Box::new(arg_t))
    }
    pub fn abs(dom: V2Type, body: Self) -> Self {
        Self::Abs(dom, Box::new(body))
    }
    pub fn eq_typed(ty: V2Type, lhs: Self, rhs: Self) -> Self {
        Self::app(Self::app(Self::Const(V2_CONST_EQ, vec![ty]), lhs), rhs)
    }
}

trait ByteSink {
    fn write_bytes(&mut self, data: &[u8]) -> Result<(), V2Error>;
    fn push_u8(&mut self, b: u8) -> Result<(), V2Error> {
        self.write_bytes(&[b])
    }
}

struct BoundedVecSink<'a> {
    out: &'a mut Vec<u8>,
    remaining: usize,
}

impl ByteSink for BoundedVecSink<'_> {
    fn write_bytes(&mut self, data: &[u8]) -> Result<(), V2Error> {
        if data.len() > self.remaining {
            return Err(V2Error::Limit(
                "canonical encoding exceeded MAX_CANON_BYTES".to_string(),
            ));
        }
        self.remaining -= data.len();
        self.out.extend_from_slice(data);
        Ok(())
    }
}

struct BoundedHashSink<'a> {
    hasher: &'a mut HashV2,
    remaining: usize,
}

impl ByteSink for BoundedHashSink<'_> {
    fn write_bytes(&mut self, data: &[u8]) -> Result<(), V2Error> {
        if data.len() > self.remaining {
            return Err(V2Error::Limit(
                "canonical encoding exceeded MAX_CANON_BYTES".to_string(),
            ));
        }
        self.remaining -= data.len();
        self.hasher.update(data);
        Ok(())
    }
}

fn canon_type_into_sink<S: ByteSink>(ty: &V2Type, sink: &mut S) -> Result<(), V2Error> {
    let mut stack: Vec<(&V2Type, usize)> = vec![(ty, 0)];
    while let Some((cur, depth)) = stack.pop() {
        if depth > MAX_AST_DEPTH {
            return Err(V2Error::Limit("type AST depth exceeded".to_string()));
        }
        match cur {
            V2Type::Var(v) => {
                sink.push_u8(TAG_TY_VAR)?;
                sink.write_bytes(&v.to_le_bytes())?;
            }
            V2Type::App(ctor, args) => {
                if args.len() > MAX_TY_ARITY as usize {
                    return Err(V2Error::Limit("type arity exceeded MAX_TY_ARITY".to_string()));
                }
                sink.push_u8(TAG_TY_APP)?;
                sink.write_bytes(&ctor.to_le_bytes())?;
                sink.write_bytes(&(args.len() as u16).to_le_bytes())?;
                for a in args.iter().rev() {
                    stack.push((a, depth + 1));
                }
            }
        }
    }
    Ok(())
}

fn canon_term_into_sink<S: ByteSink>(tm: &V2Term, sink: &mut S) -> Result<(), V2Error> {
    enum Frame<'a> {
        Ty(&'a V2Type, usize),
        Tm(&'a V2Term, usize),
    }
    let mut stack: Vec<Frame<'_>> = vec![Frame::Tm(tm, 0)];
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Ty(ty, depth) => {
                if depth > MAX_AST_DEPTH {
                    return Err(V2Error::Limit("AST depth exceeded".to_string()));
                }
                canon_type_into_sink(ty, sink)?;
            }
            Frame::Tm(cur, depth) => {
                if depth > MAX_AST_DEPTH {
                    return Err(V2Error::Limit("term AST depth exceeded".to_string()));
                }
                match cur {
                    V2Term::BVar(idx, ty) => {
                        sink.push_u8(TAG_TM_BVAR)?;
                        sink.write_bytes(&idx.to_le_bytes())?;
                        stack.push(Frame::Ty(ty, depth + 1));
                    }
                    V2Term::FVar(id, ty) => {
                        sink.push_u8(TAG_TM_FVAR)?;
                        sink.write_bytes(&id.to_le_bytes())?;
                        stack.push(Frame::Ty(ty, depth + 1));
                    }
                    V2Term::Const(ext, args) => {
                        if args.len() > MAX_TY_ARITY as usize {
                            return Err(V2Error::Limit(
                                "const type arity exceeded MAX_TY_ARITY".to_string(),
                            ));
                        }
                        sink.push_u8(TAG_TM_CONST)?;
                        sink.write_bytes(&ext.to_le_bytes())?;
                        sink.write_bytes(&(args.len() as u16).to_le_bytes())?;
                        for a in args.iter().rev() {
                            stack.push(Frame::Ty(a, depth + 1));
                        }
                    }
                    V2Term::App(f, x) => {
                        sink.push_u8(TAG_TM_APP)?;
                        stack.push(Frame::Tm(x, depth + 1));
                        stack.push(Frame::Tm(f, depth + 1));
                    }
                    V2Term::Abs(dom, body) => {
                        sink.push_u8(TAG_TM_ABS)?;
                        stack.push(Frame::Tm(body, depth + 1));
                        stack.push(Frame::Ty(dom, depth + 1));
                    }
                }
            }
        }
    }
    Ok(())
}

pub fn canon_type(ty: &V2Type) -> Result<Vec<u8>, V2Error> {
    let mut out = Vec::new();
    let mut sink = BoundedVecSink {
        out: &mut out,
        remaining: MAX_CANON_BYTES,
    };
    canon_type_into_sink(ty, &mut sink)?;
    Ok(out)
}

pub fn canon_term(tm: &V2Term) -> Result<Vec<u8>, V2Error> {
    let mut out = Vec::new();
    let mut sink = BoundedVecSink {
        out: &mut out,
        remaining: MAX_CANON_BYTES,
    };
    canon_term_into_sink(tm, &mut sink)?;
    Ok(out)
}

pub fn hash_v2_thm(tm: &V2Term) -> Result<Digest128, V2Error> {
    let mut hasher = HashV2::new_tagged(TAG_V2_THM);
    let mut sink = BoundedHashSink {
        hasher: &mut hasher,
        remaining: MAX_CANON_BYTES,
    };
    canon_term_into_sink(tm, &mut sink)?;
    Ok(hasher.finalize())
}

/// Convert a legacy `HolArena` `TypeId` into a pure v2 `V2Type` (mapping `ind=7 -> 2`).
pub fn legacy_type_to_v2(arena: &HolArena, ty: TypeId) -> Result<V2Type, V2Error> {
    fn go(arena: &HolArena, ty: TypeId, depth: usize) -> Result<V2Type, V2Error> {
        if depth > MAX_AST_DEPTH {
            return Err(V2Error::Limit("type AST depth exceeded".to_string()));
        }
        let kind = arena
            .types
            .get(ty)
            .map_err(|e| V2Error::InvalidArg(format!("invalid legacy TypeId: {e:?}")))?;
        match kind {
            TypeKind::Var(v) => Ok(V2Type::Var(*v)),
            TypeKind::App(ctor, args) => {
                let v2_ctor = map_legacy_ctor_to_v2(*ctor)?;
                let mut out = Vec::with_capacity(args.len());
                for &a in args {
                    out.push(go(arena, a, depth + 1)?);
                }
                Ok(V2Type::App(v2_ctor, out))
            }
        }
    }
    go(arena, ty, 0)
}

/// Convert a legacy `HolArena` `TermId` into a pure v2 `V2Term` (mapping `ind=7 -> 2`, `CHOICE=2 -> 1`).
pub fn legacy_term_to_v2(arena: &HolArena, tm: TermId) -> Result<V2Term, V2Error> {
    fn go(arena: &HolArena, tm: TermId, depth: usize) -> Result<V2Term, V2Error> {
        if depth > MAX_AST_DEPTH {
            return Err(V2Error::Limit("term AST depth exceeded".to_string()));
        }
        let kind = arena
            .terms
            .get(tm)
            .map_err(|e| V2Error::InvalidArg(format!("invalid legacy TermId: {e:?}")))?;
        match kind {
            TermKind::BVar(i, ty) => Ok(V2Term::BVar(*i, legacy_type_to_v2(arena, *ty)?)),
            TermKind::FVar(id, ty) => Ok(V2Term::FVar(*id, legacy_type_to_v2(arena, *ty)?)),
            TermKind::Const(id, args) => {
                let v2_id = map_legacy_const_to_v2(*id)?;
                let mut out = Vec::with_capacity(args.len());
                for &a in args {
                    out.push(legacy_type_to_v2(arena, a)?);
                }
                Ok(V2Term::Const(v2_id, out))
            }
            TermKind::App(f, x) => Ok(V2Term::App(
                Box::new(go(arena, *f, depth + 1)?),
                Box::new(go(arena, *x, depth + 1)?),
            )),
            TermKind::Abs(dom, body) => Ok(V2Term::Abs(
                legacy_type_to_v2(arena, *dom)?,
                Box::new(go(arena, *body, depth + 1)?),
            )),
            TermKind::HashLit(_) => Err(V2Error::LegacyLiteralForbidden("HashLit")),
            TermKind::BytesLit(_) => Err(V2Error::LegacyLiteralForbidden("BytesLit")),
            TermKind::U32Lit(_) => Err(V2Error::LegacyLiteralForbidden("U32Lit")),
            TermKind::U64Lit(_) => Err(V2Error::LegacyLiteralForbidden("U64Lit")),
            TermKind::OutcomeLit(_) => Err(V2Error::LegacyLiteralForbidden("OutcomeLit")),
        }
    }
    go(arena, tm, 0)
}

fn canon_legacy_type_into_sink<S: ByteSink>(
    arena: &HolArena,
    ty: TypeId,
    sink: &mut S,
) -> Result<(), V2Error> {
    let mut stack: Vec<(TypeId, usize)> = vec![(ty, 0)];
    while let Some((cur, depth)) = stack.pop() {
        if depth > MAX_AST_DEPTH {
            return Err(V2Error::Limit("type AST depth exceeded".to_string()));
        }
        let kind = arena
            .types
            .get(cur)
            .map_err(|e| V2Error::InvalidArg(format!("invalid TypeId: {e:?}")))?;
        match kind {
            TypeKind::Var(v) => {
                sink.push_u8(TAG_TY_VAR)?;
                sink.write_bytes(&v.to_le_bytes())?;
            }
            TypeKind::App(ctor, args) => {
                let v2_ctor = map_legacy_ctor_to_v2(*ctor)?;
                if args.len() > MAX_TY_ARITY as usize {
                    return Err(V2Error::Limit("type arity exceeded MAX_TY_ARITY".to_string()));
                }
                sink.push_u8(TAG_TY_APP)?;
                sink.write_bytes(&v2_ctor.to_le_bytes())?;
                sink.write_bytes(&(args.len() as u16).to_le_bytes())?;
                for &a in args.iter().rev() {
                    stack.push((a, depth + 1));
                }
            }
        }
    }
    Ok(())
}

fn canon_legacy_term_into_sink<S: ByteSink>(
    arena: &HolArena,
    tm: TermId,
    sink: &mut S,
) -> Result<(), V2Error> {
    enum Frame {
        Ty(TypeId, usize),
        Tm(TermId, usize),
    }
    let mut stack: Vec<Frame> = vec![Frame::Tm(tm, 0)];
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Ty(ty, depth) => {
                if depth > MAX_AST_DEPTH {
                    return Err(V2Error::Limit("AST depth exceeded".to_string()));
                }
                canon_legacy_type_into_sink(arena, ty, sink)?;
            }
            Frame::Tm(cur, depth) => {
                if depth > MAX_AST_DEPTH {
                    return Err(V2Error::Limit("term AST depth exceeded".to_string()));
                }
                let kind = arena
                    .terms
                    .get(cur)
                    .map_err(|e| V2Error::InvalidArg(format!("invalid TermId: {e:?}")))?;
                match kind {
                    TermKind::BVar(idx, ty) => {
                        sink.push_u8(TAG_TM_BVAR)?;
                        sink.write_bytes(&idx.to_le_bytes())?;
                        stack.push(Frame::Ty(*ty, depth + 1));
                    }
                    TermKind::FVar(id, ty) => {
                        sink.push_u8(TAG_TM_FVAR)?;
                        sink.write_bytes(&id.to_le_bytes())?;
                        stack.push(Frame::Ty(*ty, depth + 1));
                    }
                    TermKind::Const(id, args) => {
                        let v2_id = map_legacy_const_to_v2(*id)?;
                        if args.len() > MAX_TY_ARITY as usize {
                            return Err(V2Error::Limit(
                                "const type arity exceeded MAX_TY_ARITY".to_string(),
                            ));
                        }
                        sink.push_u8(TAG_TM_CONST)?;
                        sink.write_bytes(&v2_id.to_le_bytes())?;
                        sink.write_bytes(&(args.len() as u16).to_le_bytes())?;
                        for &a in args.iter().rev() {
                            stack.push(Frame::Ty(a, depth + 1));
                        }
                    }
                    TermKind::App(f, x) => {
                        sink.push_u8(TAG_TM_APP)?;
                        stack.push(Frame::Tm(*x, depth + 1));
                        stack.push(Frame::Tm(*f, depth + 1));
                    }
                    TermKind::Abs(dom, body) => {
                        sink.push_u8(TAG_TM_ABS)?;
                        stack.push(Frame::Tm(*body, depth + 1));
                        stack.push(Frame::Ty(*dom, depth + 1));
                    }
                    TermKind::HashLit(_) => return Err(V2Error::LegacyLiteralForbidden("HashLit")),
                    TermKind::BytesLit(_) => return Err(V2Error::LegacyLiteralForbidden("BytesLit")),
                    TermKind::U32Lit(_) => return Err(V2Error::LegacyLiteralForbidden("U32Lit")),
                    TermKind::U64Lit(_) => return Err(V2Error::LegacyLiteralForbidden("U64Lit")),
                    TermKind::OutcomeLit(_) => {
                        return Err(V2Error::LegacyLiteralForbidden("OutcomeLit"))
                    }
                }
            }
        }
    }
    Ok(())
}

pub fn canon_type_from_legacy(arena: &HolArena, ty: TypeId) -> Result<Vec<u8>, V2Error> {
    let mut out = Vec::new();
    let mut sink = BoundedVecSink {
        out: &mut out,
        remaining: MAX_CANON_BYTES,
    };
    canon_legacy_type_into_sink(arena, ty, &mut sink)?;
    Ok(out)
}

pub fn canon_term_from_legacy(arena: &HolArena, tm: TermId) -> Result<Vec<u8>, V2Error> {
    let mut out = Vec::new();
    let mut sink = BoundedVecSink {
        out: &mut out,
        remaining: MAX_CANON_BYTES,
    };
    canon_legacy_term_into_sink(arena, tm, &mut sink)?;
    Ok(out)
}

pub fn hash_v2_thm_from_legacy(arena: &HolArena, concl: TermId) -> Result<Digest128, V2Error> {
    let mut hasher = HashV2::new_tagged(TAG_V2_THM);
    let mut sink = BoundedHashSink {
        hasher: &mut hasher,
        remaining: MAX_CANON_BYTES,
    };
    canon_legacy_term_into_sink(arena, concl, &mut sink)?;
    Ok(hasher.finalize())
}

// ============================================================================
// Interleaved v2 Record Stream, .holb / .chk / .reg / Ledger v2 (§1.6, §4.4)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum V2Record {
    TyVar { var_id: u16 },
    TyApp { ctor_ext: u32, args: Vec<u32> },
    TmBVar { idx: u32, ty_idx: u32 },
    TmFVar { id: u32, ty_idx: u32 },
    TmConst { const_ext: u32, ty_args: Vec<u32> },
    TmApp { fn_idx: u32, arg_idx: u32 },
    TmAbs { dom_ty_idx: u32, body_tm_idx: u32 },
    Op(V2ProofOp),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum V2ProofOp {
    Refl { term: u32 },
    Trans { s1: u32, s2: u32 },
    MkComb { s1: u32, s2: u32 },
    Abs { fvar_id: u32, ty: u32, step: u32 },
    Beta { abs_t: u32, arg: u32 },
    Assume { prop: u32 },
    EqMp { s_eq: u32, s_p: u32 },
    DeductAntisym { s1: u32, s2: u32 },
    InstType { subst: Vec<(u16, u32)>, step: u32 },
    InstTerm { subst: Vec<(u32, u32, u32)>, step: u32 },
    DefConst { ext_id: u32, arity: u16, rhs: u32 },
    DefType {
        ty_ext: u32,
        arity: u16,
        abs_ext: u32,
        rep_ext: u32,
        s_wit: u32,
    },
    Axiom { k: u8 },
    RefThm { digest: Digest128 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct V2Holb {
    pub records: Vec<V2Record>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct V2Chk {
    pub checker_hash: Digest128,
    pub fuel: u64,
    pub used: Vec<Digest128>,
    pub records: Vec<V2Record>,
    pub claim_idx: u32,
    pub cert: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct V2Reg {
    pub code: Vec<u8>,
    pub sound_thm: Digest128,
    pub w_fuel: u64,
    pub w_used: Vec<Digest128>,
    pub records: Vec<V2Record>,
    pub w_claim_idx: u32,
    pub w_cert: Vec<u8>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct V2LedgerRecord {
    pub entry_id: u64,
    pub kind: u8,
    pub blob_digest: Digest128,
    pub result_digest: Digest128,
}

impl V2LedgerRecord {
    pub fn encode(&self) -> Result<[u8; LEDGER_RECORD_BYTES], V2Error> {
        if !matches!(self.kind, LEDGER_KIND_HOLB | LEDGER_KIND_REG | LEDGER_KIND_CHK) {
            return Err(V2Error::InvalidArg(format!(
                "invalid ledger kind {}",
                self.kind
            )));
        }
        let mut out = [0u8; LEDGER_RECORD_BYTES];
        out[0..4].copy_from_slice(MAGIC_LEDGER_V2);
        out[4..12].copy_from_slice(&self.entry_id.to_le_bytes());
        out[12] = self.kind;
        out[13..16].copy_from_slice(&[0u8; 3]);
        out[16..144].copy_from_slice(&self.blob_digest.0);
        out[144..272].copy_from_slice(&self.result_digest.0);
        Ok(out)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, V2Error> {
        if bytes.len() != LEDGER_RECORD_BYTES {
            return Err(V2Error::Decode(format!(
                "ledger record must be {LEDGER_RECORD_BYTES} bytes, got {}",
                bytes.len()
            )));
        }
        if &bytes[0..4] != MAGIC_LEDGER_V2 {
            return Err(V2Error::Decode("bad ledger magic".to_string()));
        }
        let mut eid = [0u8; 8];
        eid.copy_from_slice(&bytes[4..12]);
        let entry_id = u64::from_le_bytes(eid);
        let kind = bytes[12];
        if !matches!(kind, LEDGER_KIND_HOLB | LEDGER_KIND_REG | LEDGER_KIND_CHK) {
            return Err(V2Error::Decode(format!("bad ledger kind {kind}")));
        }
        if bytes[13..16] != [0u8; 3] {
            return Err(V2Error::Decode("non-zero ledger reserved bytes".to_string()));
        }
        let mut blob_d = [0u8; 128];
        blob_d.copy_from_slice(&bytes[16..144]);
        let mut res_d = [0u8; 128];
        res_d.copy_from_slice(&bytes[144..272]);
        Ok(Self {
            entry_id,
            kind,
            blob_digest: Digest128(blob_d),
            result_digest: Digest128(res_d),
        })
    }
}

struct WireReader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> WireReader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }
    fn remaining(&self) -> usize {
        self.bytes.len() - self.pos
    }
    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], V2Error> {
        let end = self
            .pos
            .checked_add(len)
            .ok_or_else(|| V2Error::Decode("offset overflow".to_string()))?;
        if end > self.bytes.len() {
            return Err(V2Error::Decode("unexpected EOF".to_string()));
        }
        let s = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(s)
    }
    fn read_u8(&mut self) -> Result<u8, V2Error> {
        Ok(self.read_slice(1)?[0])
    }
    fn read_u16(&mut self) -> Result<u16, V2Error> {
        let s = self.read_slice(2)?;
        Ok(u16::from_le_bytes([s[0], s[1]]))
    }
    fn read_u32(&mut self) -> Result<u32, V2Error> {
        let s = self.read_slice(4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }
    fn read_u64(&mut self) -> Result<u64, V2Error> {
        let s = self.read_slice(8)?;
        Ok(u64::from_le_bytes([
            s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
        ]))
    }
    fn read_digest(&mut self) -> Result<Digest128, V2Error> {
        let s = self.read_slice(128)?;
        let mut d = [0u8; 128];
        d.copy_from_slice(s);
        Ok(Digest128(d))
    }
}

fn write_header(out: &mut Vec<u8>, magic: &[u8; 4]) {
    out.extend_from_slice(magic);
    out.push(WIRE_VERSION_V2);
    out.push(DIGEST_ALG_V2);
    out.extend_from_slice(&0u16.to_le_bytes());
}

fn read_header(r: &mut WireReader<'_>, expected_magic: &[u8; 4]) -> Result<(), V2Error> {
    let magic = r.read_slice(4)?;
    if magic != expected_magic {
        return Err(V2Error::Decode("bad magic".to_string()));
    }
    let ver = r.read_u8()?;
    let alg = r.read_u8()?;
    let res = r.read_u16()?;
    if ver != WIRE_VERSION_V2 || alg != DIGEST_ALG_V2 || res != 0 {
        return Err(V2Error::Decode(format!(
            "bad header fields: ver={ver} alg={alg} reserved={res}"
        )));
    }
    Ok(())
}

fn write_record_stream(
    records: &[V2Record],
    allow_ops: bool,
    out: &mut Vec<u8>,
) -> Result<(u32, u32, u32), V2Error> {
    if records.len() > MAX_RECORDS {
        return Err(V2Error::Limit("record count exceeded MAX_RECORDS".to_string()));
    }
    out.extend_from_slice(&(records.len() as u32).to_le_bytes());
    let (mut n_ty, mut n_tm, mut n_op) = (0u32, 0u32, 0u32);
    let mut last_was_op = false;
    for rec in records {
        match rec {
            V2Record::TyVar { var_id } => {
                out.push(TAG_TY_VAR);
                out.extend_from_slice(&var_id.to_le_bytes());
                n_ty += 1;
                last_was_op = false;
            }
            V2Record::TyApp { ctor_ext, args } => {
                if args.len() > MAX_TY_ARITY as usize {
                    return Err(V2Error::Limit("type arity exceeded MAX_TY_ARITY".to_string()));
                }
                out.push(TAG_TY_APP);
                out.extend_from_slice(&ctor_ext.to_le_bytes());
                out.extend_from_slice(&(args.len() as u16).to_le_bytes());
                for &idx in args {
                    if idx >= n_ty {
                        return Err(V2Error::Decode("forward type reference".to_string()));
                    }
                    out.extend_from_slice(&idx.to_le_bytes());
                }
                n_ty += 1;
                last_was_op = false;
            }
            V2Record::TmBVar { idx, ty_idx } => {
                if *ty_idx >= n_ty {
                    return Err(V2Error::Decode("forward type reference".to_string()));
                }
                out.push(TAG_TM_BVAR);
                out.extend_from_slice(&idx.to_le_bytes());
                out.extend_from_slice(&ty_idx.to_le_bytes());
                n_tm += 1;
                last_was_op = false;
            }
            V2Record::TmFVar { id, ty_idx } => {
                if *ty_idx >= n_ty {
                    return Err(V2Error::Decode("forward type reference".to_string()));
                }
                out.push(TAG_TM_FVAR);
                out.extend_from_slice(&id.to_le_bytes());
                out.extend_from_slice(&ty_idx.to_le_bytes());
                n_tm += 1;
                last_was_op = false;
            }
            V2Record::TmConst { const_ext, ty_args } => {
                if ty_args.len() > MAX_TY_ARITY as usize {
                    return Err(V2Error::Limit("const arity exceeded MAX_TY_ARITY".to_string()));
                }
                out.push(TAG_TM_CONST);
                out.extend_from_slice(&const_ext.to_le_bytes());
                out.extend_from_slice(&(ty_args.len() as u16).to_le_bytes());
                for &idx in ty_args {
                    if idx >= n_ty {
                        return Err(V2Error::Decode("forward type reference".to_string()));
                    }
                    out.extend_from_slice(&idx.to_le_bytes());
                }
                n_tm += 1;
                last_was_op = false;
            }
            V2Record::TmApp { fn_idx, arg_idx } => {
                if *fn_idx >= n_tm || *arg_idx >= n_tm {
                    return Err(V2Error::Decode("forward term reference".to_string()));
                }
                out.push(TAG_TM_APP);
                out.extend_from_slice(&fn_idx.to_le_bytes());
                out.extend_from_slice(&arg_idx.to_le_bytes());
                n_tm += 1;
                last_was_op = false;
            }
            V2Record::TmAbs {
                dom_ty_idx,
                body_tm_idx,
            } => {
                if *dom_ty_idx >= n_ty || *body_tm_idx >= n_tm {
                    return Err(V2Error::Decode("forward ref in ABS".to_string()));
                }
                out.push(TAG_TM_ABS);
                out.extend_from_slice(&dom_ty_idx.to_le_bytes());
                out.extend_from_slice(&body_tm_idx.to_le_bytes());
                n_tm += 1;
                last_was_op = false;
            }
            V2Record::Op(op) => {
                if !allow_ops {
                    return Err(V2Error::Decode(
                        "ProofOp forbidden in non-.holb record stream".to_string(),
                    ));
                }
                if (n_op as usize) >= MAX_PROOF_OPS {
                    return Err(V2Error::Limit("op count exceeded MAX_PROOF_OPS".to_string()));
                }
                write_v2_op(op, n_ty, n_tm, n_op, out)?;
                n_op += 1;
                last_was_op = true;
            }
        }
    }
    if allow_ops && (n_op == 0 || !last_was_op) {
        return Err(V2Error::Decode(
            ".holb must contain >= 1 op and end with an op record".to_string(),
        ));
    }
    Ok((n_ty, n_tm, n_op))
}

fn write_v2_op(
    op: &V2ProofOp,
    n_ty: u32,
    n_tm: u32,
    n_op: u32,
    out: &mut Vec<u8>,
) -> Result<(), V2Error> {
    let chk_ty = |i: u32| {
        if i < n_ty {
            Ok(())
        } else {
            Err(V2Error::Decode("op type index out of range".to_string()))
        }
    };
    let chk_tm = |i: u32| {
        if i < n_tm {
            Ok(())
        } else {
            Err(V2Error::Decode("op term index out of range".to_string()))
        }
    };
    let chk_st = |i: u32| {
        if i < n_op {
            Ok(())
        } else {
            Err(V2Error::Decode("op step index out of range".to_string()))
        }
    };
    match op {
        V2ProofOp::Refl { term } => {
            chk_tm(*term)?;
            out.push(TAG_OP_BASE);
            out.extend_from_slice(&term.to_le_bytes());
        }
        V2ProofOp::Trans { s1, s2 } => {
            chk_st(*s1)?;
            chk_st(*s2)?;
            out.push(TAG_OP_BASE + 1);
            out.extend_from_slice(&s1.to_le_bytes());
            out.extend_from_slice(&s2.to_le_bytes());
        }
        V2ProofOp::MkComb { s1, s2 } => {
            chk_st(*s1)?;
            chk_st(*s2)?;
            out.push(TAG_OP_BASE + 2);
            out.extend_from_slice(&s1.to_le_bytes());
            out.extend_from_slice(&s2.to_le_bytes());
        }
        V2ProofOp::Abs { fvar_id, ty, step } => {
            chk_ty(*ty)?;
            chk_st(*step)?;
            out.push(TAG_OP_BASE + 3);
            out.extend_from_slice(&fvar_id.to_le_bytes());
            out.extend_from_slice(&ty.to_le_bytes());
            out.extend_from_slice(&step.to_le_bytes());
        }
        V2ProofOp::Beta { abs_t, arg } => {
            chk_tm(*abs_t)?;
            chk_tm(*arg)?;
            out.push(TAG_OP_BASE + 4);
            out.extend_from_slice(&abs_t.to_le_bytes());
            out.extend_from_slice(&arg.to_le_bytes());
        }
        V2ProofOp::Assume { prop } => {
            chk_tm(*prop)?;
            out.push(TAG_OP_BASE + 5);
            out.extend_from_slice(&prop.to_le_bytes());
        }
        V2ProofOp::EqMp { s_eq, s_p } => {
            chk_st(*s_eq)?;
            chk_st(*s_p)?;
            out.push(TAG_OP_BASE + 6);
            out.extend_from_slice(&s_eq.to_le_bytes());
            out.extend_from_slice(&s_p.to_le_bytes());
        }
        V2ProofOp::DeductAntisym { s1, s2 } => {
            chk_st(*s1)?;
            chk_st(*s2)?;
            out.push(TAG_OP_BASE + 7);
            out.extend_from_slice(&s1.to_le_bytes());
            out.extend_from_slice(&s2.to_le_bytes());
        }
        V2ProofOp::InstType { subst, step } => {
            if subst.len() > MAX_SUBST_LEN {
                return Err(V2Error::Limit("subst len exceeded MAX_SUBST_LEN".to_string()));
            }
            chk_st(*step)?;
            out.push(TAG_OP_BASE + 8);
            out.extend_from_slice(&(subst.len() as u32).to_le_bytes());
            for &(v, ty) in subst {
                chk_ty(ty)?;
                out.extend_from_slice(&v.to_le_bytes());
                out.extend_from_slice(&ty.to_le_bytes());
            }
            out.extend_from_slice(&step.to_le_bytes());
        }
        V2ProofOp::InstTerm { subst, step } => {
            if subst.len() > MAX_SUBST_LEN {
                return Err(V2Error::Limit("subst len exceeded MAX_SUBST_LEN".to_string()));
            }
            chk_st(*step)?;
            out.push(TAG_OP_BASE + 9);
            out.extend_from_slice(&(subst.len() as u32).to_le_bytes());
            for &(id, ty, tm) in subst {
                chk_ty(ty)?;
                chk_tm(tm)?;
                out.extend_from_slice(&id.to_le_bytes());
                out.extend_from_slice(&ty.to_le_bytes());
                out.extend_from_slice(&tm.to_le_bytes());
            }
            out.extend_from_slice(&step.to_le_bytes());
        }
        V2ProofOp::DefConst { ext_id, arity, rhs } => {
            if *arity > MAX_TY_ARITY {
                return Err(V2Error::Limit("DefConst arity > MAX_TY_ARITY".to_string()));
            }
            chk_tm(*rhs)?;
            out.push(TAG_OP_BASE + 10);
            out.extend_from_slice(&ext_id.to_le_bytes());
            out.extend_from_slice(&arity.to_le_bytes());
            out.extend_from_slice(&rhs.to_le_bytes());
        }
        V2ProofOp::DefType {
            ty_ext,
            arity,
            abs_ext,
            rep_ext,
            s_wit,
        } => {
            if *arity > MAX_TY_ARITY {
                return Err(V2Error::Limit("DefType arity > MAX_TY_ARITY".to_string()));
            }
            chk_st(*s_wit)?;
            out.push(TAG_OP_BASE + 11);
            out.extend_from_slice(&ty_ext.to_le_bytes());
            out.extend_from_slice(&arity.to_le_bytes());
            out.extend_from_slice(&abs_ext.to_le_bytes());
            out.extend_from_slice(&rep_ext.to_le_bytes());
            out.extend_from_slice(&s_wit.to_le_bytes());
        }
        V2ProofOp::Axiom { k } => {
            if *k > 2 {
                return Err(V2Error::InvalidArg(format!("invalid axiom index {k}")));
            }
            out.push(TAG_OP_BASE + 12);
            out.push(*k);
        }
        V2ProofOp::RefThm { digest } => {
            out.push(TAG_OP_BASE + 13);
            out.extend_from_slice(&digest.0);
        }
    }
    Ok(())
}

fn read_record_stream(
    r: &mut WireReader<'_>,
    allow_ops: bool,
) -> Result<(Vec<V2Record>, u32, u32, u32), V2Error> {
    let n_records = r.read_u32()? as usize;
    if n_records > MAX_RECORDS {
        return Err(V2Error::Limit("record count exceeded MAX_RECORDS".to_string()));
    }
    if n_records > r.remaining() {
        return Err(V2Error::Decode("record count exceeds remaining bytes".to_string()));
    }
    let mut records = Vec::with_capacity(n_records.min(4096));
    let (mut n_ty, mut n_tm, mut n_op) = (0u32, 0u32, 0u32);
    let mut last_was_op = false;
    for _ in 0..n_records {
        let tag = r.read_u8()?;
        let rec = match tag {
            TAG_TY_VAR => {
                let var_id = r.read_u16()?;
                n_ty += 1;
                last_was_op = false;
                V2Record::TyVar { var_id }
            }
            TAG_TY_APP => {
                let ctor_ext = r.read_u32()?;
                let n = r.read_u16()? as usize;
                if n > MAX_TY_ARITY as usize {
                    return Err(V2Error::Limit("type arity exceeded MAX_TY_ARITY".to_string()));
                }
                let mut args = Vec::with_capacity(n);
                for _ in 0..n {
                    let idx = r.read_u32()?;
                    if idx >= n_ty {
                        return Err(V2Error::Decode("forward type reference".to_string()));
                    }
                    args.push(idx);
                }
                n_ty += 1;
                last_was_op = false;
                V2Record::TyApp { ctor_ext, args }
            }
            TAG_TM_BVAR => {
                let idx = r.read_u32()?;
                let ty_idx = r.read_u32()?;
                if ty_idx >= n_ty {
                    return Err(V2Error::Decode("forward type reference".to_string()));
                }
                n_tm += 1;
                last_was_op = false;
                V2Record::TmBVar { idx, ty_idx }
            }
            TAG_TM_FVAR => {
                let id = r.read_u32()?;
                let ty_idx = r.read_u32()?;
                if ty_idx >= n_ty {
                    return Err(V2Error::Decode("forward type reference".to_string()));
                }
                n_tm += 1;
                last_was_op = false;
                V2Record::TmFVar { id, ty_idx }
            }
            TAG_TM_CONST => {
                let const_ext = r.read_u32()?;
                let n = r.read_u16()? as usize;
                if n > MAX_TY_ARITY as usize {
                    return Err(V2Error::Limit("const arity exceeded MAX_TY_ARITY".to_string()));
                }
                let mut ty_args = Vec::with_capacity(n);
                for _ in 0..n {
                    let idx = r.read_u32()?;
                    if idx >= n_ty {
                        return Err(V2Error::Decode("forward type reference".to_string()));
                    }
                    ty_args.push(idx);
                }
                n_tm += 1;
                last_was_op = false;
                V2Record::TmConst { const_ext, ty_args }
            }
            TAG_TM_APP => {
                let fn_idx = r.read_u32()?;
                let arg_idx = r.read_u32()?;
                if fn_idx >= n_tm || arg_idx >= n_tm {
                    return Err(V2Error::Decode("forward term reference".to_string()));
                }
                n_tm += 1;
                last_was_op = false;
                V2Record::TmApp { fn_idx, arg_idx }
            }
            TAG_TM_ABS => {
                let dom_ty_idx = r.read_u32()?;
                let body_tm_idx = r.read_u32()?;
                if dom_ty_idx >= n_ty || body_tm_idx >= n_tm {
                    return Err(V2Error::Decode("forward reference in ABS".to_string()));
                }
                n_tm += 1;
                last_was_op = false;
                V2Record::TmAbs {
                    dom_ty_idx,
                    body_tm_idx,
                }
            }
            0x20..=0x2D => {
                if !allow_ops {
                    return Err(V2Error::Decode(
                        "ProofOp forbidden in non-.holb stream".to_string(),
                    ));
                }
                if (n_op as usize) >= MAX_PROOF_OPS {
                    return Err(V2Error::Limit("op count exceeded MAX_PROOF_OPS".to_string()));
                }
                let op = read_v2_op(tag - TAG_OP_BASE, n_ty, n_tm, n_op, r)?;
                n_op += 1;
                last_was_op = true;
                V2Record::Op(op)
            }
            other => {
                return Err(V2Error::Decode(format!("unknown record tag 0x{other:02x}")));
            }
        };
        records.push(rec);
    }
    if allow_ops && (n_op == 0 || !last_was_op) {
        return Err(V2Error::Decode(
            ".holb must contain >= 1 op and end with an op".to_string(),
        ));
    }
    Ok((records, n_ty, n_tm, n_op))
}

fn read_v2_op(
    op_code: u8,
    n_ty: u32,
    n_tm: u32,
    n_op: u32,
    r: &mut WireReader<'_>,
) -> Result<V2ProofOp, V2Error> {
    let chk_ty = |i: u32| {
        if i < n_ty {
            Ok(i)
        } else {
            Err(V2Error::Decode("op type index out of range".to_string()))
        }
    };
    let chk_tm = |i: u32| {
        if i < n_tm {
            Ok(i)
        } else {
            Err(V2Error::Decode("op term index out of range".to_string()))
        }
    };
    let chk_st = |i: u32| {
        if i < n_op {
            Ok(i)
        } else {
            Err(V2Error::Decode("op step index out of range".to_string()))
        }
    };
    match op_code {
        0 => Ok(V2ProofOp::Refl {
            term: chk_tm(r.read_u32()?)?,
        }),
        1 => Ok(V2ProofOp::Trans {
            s1: chk_st(r.read_u32()?)?,
            s2: chk_st(r.read_u32()?)?,
        }),
        2 => Ok(V2ProofOp::MkComb {
            s1: chk_st(r.read_u32()?)?,
            s2: chk_st(r.read_u32()?)?,
        }),
        3 => Ok(V2ProofOp::Abs {
            fvar_id: r.read_u32()?,
            ty: chk_ty(r.read_u32()?)?,
            step: chk_st(r.read_u32()?)?,
        }),
        4 => Ok(V2ProofOp::Beta {
            abs_t: chk_tm(r.read_u32()?)?,
            arg: chk_tm(r.read_u32()?)?,
        }),
        5 => Ok(V2ProofOp::Assume {
            prop: chk_tm(r.read_u32()?)?,
        }),
        6 => Ok(V2ProofOp::EqMp {
            s_eq: chk_st(r.read_u32()?)?,
            s_p: chk_st(r.read_u32()?)?,
        }),
        7 => Ok(V2ProofOp::DeductAntisym {
            s1: chk_st(r.read_u32()?)?,
            s2: chk_st(r.read_u32()?)?,
        }),
        8 => {
            let n = r.read_u32()? as usize;
            if n > MAX_SUBST_LEN {
                return Err(V2Error::Limit("INST_TYPE len > MAX_SUBST_LEN".to_string()));
            }
            let mut subst = Vec::with_capacity(n);
            for _ in 0..n {
                let v = r.read_u16()?;
                let ty = chk_ty(r.read_u32()?)?;
                subst.push((v, ty));
            }
            let step = chk_st(r.read_u32()?)?;
            Ok(V2ProofOp::InstType { subst, step })
        }
        9 => {
            let n = r.read_u32()? as usize;
            if n > MAX_SUBST_LEN {
                return Err(V2Error::Limit("INST_TERM len > MAX_SUBST_LEN".to_string()));
            }
            let mut subst = Vec::with_capacity(n);
            for _ in 0..n {
                let id = r.read_u32()?;
                let ty = chk_ty(r.read_u32()?)?;
                let tm = chk_tm(r.read_u32()?)?;
                subst.push((id, ty, tm));
            }
            let step = chk_st(r.read_u32()?)?;
            Ok(V2ProofOp::InstTerm { subst, step })
        }
        10 => {
            let ext_id = r.read_u32()?;
            let arity = r.read_u16()?;
            if arity > MAX_TY_ARITY {
                return Err(V2Error::Limit("DEF_CONST arity > MAX_TY_ARITY".to_string()));
            }
            let rhs = chk_tm(r.read_u32()?)?;
            Ok(V2ProofOp::DefConst { ext_id, arity, rhs })
        }
        11 => {
            let ty_ext = r.read_u32()?;
            let arity = r.read_u16()?;
            if arity > MAX_TY_ARITY {
                return Err(V2Error::Limit("DEF_TYPE arity > MAX_TY_ARITY".to_string()));
            }
            let abs_ext = r.read_u32()?;
            let rep_ext = r.read_u32()?;
            let s_wit = chk_st(r.read_u32()?)?;
            Ok(V2ProofOp::DefType {
                ty_ext,
                arity,
                abs_ext,
                rep_ext,
                s_wit,
            })
        }
        12 => {
            let k = r.read_u8()?;
            Ok(V2ProofOp::Axiom { k })
        }
        13 => Ok(V2ProofOp::RefThm {
            digest: r.read_digest()?,
        }),
        other => Err(V2Error::Decode(format!("invalid op code {other}"))),
    }
}

pub fn encode_holb_v2(holb: &V2Holb) -> Result<Vec<u8>, V2Error> {
    let mut out = Vec::with_capacity(128);
    write_header(&mut out, MAGIC_HOLB_V2);
    write_record_stream(&holb.records, true, &mut out)?;
    if out.len() > MAX_HOLB_BYTES {
        return Err(V2Error::Limit(".holb v2 exceeded MAX_HOLB_BYTES".to_string()));
    }
    Ok(out)
}

pub fn decode_holb_v2(bytes: &[u8]) -> Result<V2Holb, V2Error> {
    if bytes.len() > MAX_HOLB_BYTES {
        return Err(V2Error::Limit(".holb v2 exceeded MAX_HOLB_BYTES".to_string()));
    }
    let mut r = WireReader::new(bytes);
    read_header(&mut r, MAGIC_HOLB_V2)?;
    let (records, _, _, _) = read_record_stream(&mut r, true)?;
    if r.remaining() != 0 {
        return Err(V2Error::Decode("trailing bytes in .holb v2".to_string()));
    }
    Ok(V2Holb { records })
}

pub fn encode_chk_v2(chk: &V2Chk) -> Result<Vec<u8>, V2Error> {
    if chk.fuel > MAX_CHK_FUEL {
        return Err(V2Error::Limit("chk fuel exceeded MAX_CHK_FUEL".to_string()));
    }
    if chk.used.len() > MAX_CHK_REFS {
        return Err(V2Error::Limit("chk used refs exceeded MAX_CHK_REFS".to_string()));
    }
    let mut out = Vec::with_capacity(256 + chk.cert.len());
    write_header(&mut out, MAGIC_CHK_V2);
    out.extend_from_slice(&chk.checker_hash.0);
    out.extend_from_slice(&chk.fuel.to_le_bytes());
    out.extend_from_slice(&(chk.used.len() as u32).to_le_bytes());
    for u in &chk.used {
        out.extend_from_slice(&u.0);
    }
    let (_, n_tm, _) = write_record_stream(&chk.records, false, &mut out)?;
    if chk.claim_idx >= n_tm {
        return Err(V2Error::Decode("chk claim_idx out of range".to_string()));
    }
    out.extend_from_slice(&chk.claim_idx.to_le_bytes());
    out.extend_from_slice(&(chk.cert.len() as u32).to_le_bytes());
    out.extend_from_slice(&chk.cert);
    if out.len() > MAX_CHK_BYTES {
        return Err(V2Error::Limit(".chk v2 exceeded MAX_CHK_BYTES".to_string()));
    }
    Ok(out)
}

pub fn decode_chk_v2(bytes: &[u8]) -> Result<V2Chk, V2Error> {
    if bytes.len() > MAX_CHK_BYTES {
        return Err(V2Error::Limit(".chk v2 exceeded MAX_CHK_BYTES".to_string()));
    }
    let mut r = WireReader::new(bytes);
    read_header(&mut r, MAGIC_CHK_V2)?;
    let checker_hash = r.read_digest()?;
    let fuel = r.read_u64()?;
    if fuel > MAX_CHK_FUEL {
        return Err(V2Error::Limit("chk fuel exceeded MAX_CHK_FUEL".to_string()));
    }
    let n_used = r.read_u32()? as usize;
    if n_used > MAX_CHK_REFS {
        return Err(V2Error::Limit("chk used refs exceeded MAX_CHK_REFS".to_string()));
    }
    let mut used = Vec::with_capacity(n_used);
    for _ in 0..n_used {
        used.push(r.read_digest()?);
    }
    let (records, _, n_tm, _) = read_record_stream(&mut r, false)?;
    let claim_idx = r.read_u32()?;
    if claim_idx >= n_tm {
        return Err(V2Error::Decode("chk claim_idx out of range".to_string()));
    }
    let cert_len = r.read_u32()? as usize;
    let cert = r.read_slice(cert_len)?.to_vec();
    if r.remaining() != 0 {
        return Err(V2Error::Decode("trailing bytes in .chk v2".to_string()));
    }
    Ok(V2Chk {
        checker_hash,
        fuel,
        used,
        records,
        claim_idx,
        cert,
    })
}

pub fn encode_reg_v2(reg: &V2Reg) -> Result<Vec<u8>, V2Error> {
    if reg.code.len() < 4 || !reg.code.len().is_multiple_of(4) {
        return Err(V2Error::InvalidArg(
            "reg code must be non-empty multiple of 4 bytes".to_string(),
        ));
    }
    let n_instrs = reg.code.len() / 4;
    if n_instrs > MAX_CHK_INSTRS {
        return Err(V2Error::Limit("reg n_instrs exceeded MAX_CHK_INSTRS".to_string()));
    }
    if reg.w_fuel > MAX_CHK_FUEL {
        return Err(V2Error::Limit("reg w_fuel exceeded MAX_CHK_FUEL".to_string()));
    }
    if reg.w_used.len() > MAX_CHK_REFS {
        return Err(V2Error::Limit("reg w_used exceeded MAX_CHK_REFS".to_string()));
    }
    let mut out = Vec::with_capacity(256 + reg.code.len() + reg.w_cert.len());
    write_header(&mut out, MAGIC_REG_V2);
    out.extend_from_slice(&(n_instrs as u32).to_le_bytes());
    out.extend_from_slice(&reg.code);
    out.extend_from_slice(&reg.sound_thm.0);
    out.extend_from_slice(&reg.w_fuel.to_le_bytes());
    out.extend_from_slice(&(reg.w_used.len() as u32).to_le_bytes());
    for u in &reg.w_used {
        out.extend_from_slice(&u.0);
    }
    let (_, n_tm, _) = write_record_stream(&reg.records, false, &mut out)?;
    if reg.w_claim_idx >= n_tm {
        return Err(V2Error::Decode("reg w_claim_idx out of range".to_string()));
    }
    out.extend_from_slice(&reg.w_claim_idx.to_le_bytes());
    out.extend_from_slice(&(reg.w_cert.len() as u32).to_le_bytes());
    out.extend_from_slice(&reg.w_cert);
    if out.len() > MAX_REG_BYTES {
        return Err(V2Error::Limit(".reg v2 exceeded MAX_REG_BYTES".to_string()));
    }
    Ok(out)
}

pub fn decode_reg_v2(bytes: &[u8]) -> Result<V2Reg, V2Error> {
    if bytes.len() > MAX_REG_BYTES {
        return Err(V2Error::Limit(".reg v2 exceeded MAX_REG_BYTES".to_string()));
    }
    let mut r = WireReader::new(bytes);
    read_header(&mut r, MAGIC_REG_V2)?;
    let n_instrs = r.read_u32()? as usize;
    if n_instrs == 0 || n_instrs > MAX_CHK_INSTRS {
        return Err(V2Error::Limit(format!(
            "reg n_instrs {n_instrs} out of range 1..={MAX_CHK_INSTRS}"
        )));
    }
    let code = r.read_slice(n_instrs * 4)?.to_vec();
    let sound_thm = r.read_digest()?;
    let w_fuel = r.read_u64()?;
    if w_fuel > MAX_CHK_FUEL {
        return Err(V2Error::Limit("reg w_fuel exceeded MAX_CHK_FUEL".to_string()));
    }
    let w_n_used = r.read_u32()? as usize;
    if w_n_used > MAX_CHK_REFS {
        return Err(V2Error::Limit("reg w_used exceeded MAX_CHK_REFS".to_string()));
    }
    let mut w_used = Vec::with_capacity(w_n_used);
    for _ in 0..w_n_used {
        w_used.push(r.read_digest()?);
    }
    let (records, _, n_tm, _) = read_record_stream(&mut r, false)?;
    let w_claim_idx = r.read_u32()?;
    if w_claim_idx >= n_tm {
        return Err(V2Error::Decode("reg w_claim_idx out of range".to_string()));
    }
    let w_cert_len = r.read_u32()? as usize;
    let w_cert = r.read_slice(w_cert_len)?.to_vec();
    if r.remaining() != 0 {
        return Err(V2Error::Decode("trailing bytes in .reg v2".to_string()));
    }
    Ok(V2Reg {
        code,
        sound_thm,
        w_fuel,
        w_used,
        records,
        w_claim_idx,
        w_cert,
    })
}

/// Interleaved stream builder emitting type/term records strictly on demand
/// before the `ProofOp` that uses them (Rule 1.5 compliant for in-blob `DEF_CONST`).
pub struct V2StreamBuilder {
    records: Vec<V2Record>,
    ty_map: HashMap<TypeId, u32>,
    tm_map: HashMap<TermId, u32>,
    n_ty: u32,
    n_tm: u32,
}

impl Default for V2StreamBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl V2StreamBuilder {
    pub fn new() -> Self {
        Self {
            records: Vec::new(),
            ty_map: HashMap::new(),
            tm_map: HashMap::new(),
            n_ty: 0,
            n_tm: 0,
        }
    }

    pub fn emit_legacy_type(&mut self, arena: &HolArena, ty: TypeId) -> Result<u32, V2Error> {
        if let Some(&idx) = self.ty_map.get(&ty) {
            return Ok(idx);
        }
        let kind = arena
            .types
            .get(ty)
            .map_err(|e| V2Error::InvalidArg(format!("invalid TypeId: {e:?}")))?;
        let rec = match kind {
            TypeKind::Var(v) => V2Record::TyVar { var_id: *v },
            TypeKind::App(ctor, args) => {
                let v2_ctor = map_legacy_ctor_to_v2(*ctor)?;
                let mut arg_idxs = Vec::with_capacity(args.len());
                for &a in args {
                    arg_idxs.push(self.emit_legacy_type(arena, a)?);
                }
                V2Record::TyApp {
                    ctor_ext: v2_ctor,
                    args: arg_idxs,
                }
            }
        };
        let idx = self.n_ty;
        self.n_ty += 1;
        self.records.push(rec);
        self.ty_map.insert(ty, idx);
        Ok(idx)
    }

    pub fn emit_legacy_term(&mut self, arena: &HolArena, tm: TermId) -> Result<u32, V2Error> {
        if let Some(&idx) = self.tm_map.get(&tm) {
            return Ok(idx);
        }
        let kind = arena
            .terms
            .get(tm)
            .map_err(|e| V2Error::InvalidArg(format!("invalid TermId: {e:?}")))?;
        let rec = match kind {
            TermKind::BVar(i, ty) => {
                let ty_idx = self.emit_legacy_type(arena, *ty)?;
                V2Record::TmBVar { idx: *i, ty_idx }
            }
            TermKind::FVar(id, ty) => {
                let ty_idx = self.emit_legacy_type(arena, *ty)?;
                V2Record::TmFVar { id: *id, ty_idx }
            }
            TermKind::Const(id, args) => {
                let v2_id = map_legacy_const_to_v2(*id)?;
                let mut ty_args = Vec::with_capacity(args.len());
                for &a in args {
                    ty_args.push(self.emit_legacy_type(arena, a)?);
                }
                V2Record::TmConst {
                    const_ext: v2_id,
                    ty_args,
                }
            }
            TermKind::App(f, x) => {
                let fn_idx = self.emit_legacy_term(arena, *f)?;
                let arg_idx = self.emit_legacy_term(arena, *x)?;
                V2Record::TmApp { fn_idx, arg_idx }
            }
            TermKind::Abs(dom, body) => {
                let dom_ty_idx = self.emit_legacy_type(arena, *dom)?;
                let body_tm_idx = self.emit_legacy_term(arena, *body)?;
                V2Record::TmAbs {
                    dom_ty_idx,
                    body_tm_idx,
                }
            }
            TermKind::HashLit(_) => return Err(V2Error::LegacyLiteralForbidden("HashLit")),
            TermKind::BytesLit(_) => return Err(V2Error::LegacyLiteralForbidden("BytesLit")),
            TermKind::U32Lit(_) => return Err(V2Error::LegacyLiteralForbidden("U32Lit")),
            TermKind::U64Lit(_) => return Err(V2Error::LegacyLiteralForbidden("U64Lit")),
            TermKind::OutcomeLit(_) => return Err(V2Error::LegacyLiteralForbidden("OutcomeLit")),
        };
        let idx = self.n_tm;
        self.n_tm += 1;
        self.records.push(rec);
        self.tm_map.insert(tm, idx);
        Ok(idx)
    }

    pub fn push_op(&mut self, op: V2ProofOp) {
        self.records.push(V2Record::Op(op));
    }

    pub fn into_records(self) -> Vec<V2Record> {
        self.records
    }
}

/// Encode legacy `(HolArena, &[ProofOp])` into an interleaved `.holb` v2 blob.
/// `thm_digest_map` maps legacy 32-byte SHA-256 `RefThm` hashes to v2 128-byte `Digest128`s.
pub fn encode_holb_v2_from_legacy<F>(
    arena: &HolArena,
    ops: &[ProofOp],
    mut resolve_ref_thm: F,
) -> Result<Vec<u8>, V2Error>
where
    F: FnMut(&[u8; 32]) -> Result<Digest128, V2Error>,
{
    let mut sb = V2StreamBuilder::new();
    for op in ops {
        let v2_op = match op {
            ProofOp::Refl(t) => V2ProofOp::Refl {
                term: sb.emit_legacy_term(arena, *t)?,
            },
            ProofOp::Trans(s1, s2) => V2ProofOp::Trans { s1: *s1, s2: *s2 },
            ProofOp::MkComb(s1, s2) => V2ProofOp::MkComb { s1: *s1, s2: *s2 },
            ProofOp::Abs { fvar_id, ty, thm } => V2ProofOp::Abs {
                fvar_id: *fvar_id,
                ty: sb.emit_legacy_type(arena, *ty)?,
                step: *thm,
            },
            ProofOp::Beta { abs, arg } => V2ProofOp::Beta {
                abs_t: sb.emit_legacy_term(arena, *abs)?,
                arg: sb.emit_legacy_term(arena, *arg)?,
            },
            ProofOp::Assume(p) => V2ProofOp::Assume {
                prop: sb.emit_legacy_term(arena, *p)?,
            },
            ProofOp::EqMp { eq_thm, p_thm } => V2ProofOp::EqMp {
                s_eq: *eq_thm,
                s_p: *p_thm,
            },
            ProofOp::DeductAntisym(s1, s2) => V2ProofOp::DeductAntisym { s1: *s1, s2: *s2 },
            ProofOp::InstType { subst, thm } => {
                let mut v = Vec::with_capacity(subst.len());
                for &(var, ty) in subst {
                    v.push((var, sb.emit_legacy_type(arena, ty)?));
                }
                V2ProofOp::InstType {
                    subst: v,
                    step: *thm,
                }
            }
            ProofOp::InstTerm { subst, thm } => {
                let mut v = Vec::with_capacity(subst.len());
                for &(id, ty, tm) in subst {
                    let ty_i = sb.emit_legacy_type(arena, ty)?;
                    let tm_i = sb.emit_legacy_term(arena, tm)?;
                    v.push((id, ty_i, tm_i));
                }
                V2ProofOp::InstTerm {
                    subst: v,
                    step: *thm,
                }
            }
            ProofOp::DefConst { id, ty_arity, rhs } => V2ProofOp::DefConst {
                ext_id: *id,
                arity: *ty_arity,
                rhs: sb.emit_legacy_term(arena, *rhs)?,
            },
            ProofOp::DefType {
                ty_id,
                ty_arity,
                abs_id,
                rep_id,
                witness_thm,
            } => V2ProofOp::DefType {
                ty_ext: *ty_id,
                arity: *ty_arity,
                abs_ext: *abs_id,
                rep_ext: *rep_id,
                s_wit: *witness_thm,
            },
            ProofOp::FoundationalAxiom(kind) => {
                let k = match kind {
                    FoundationalAxiomKind::HolEta => 0u8,
                    FoundationalAxiomKind::HolChoice => 1u8,
                    FoundationalAxiomKind::HolInfinity => 2u8,
                    _ => {
                        return Err(V2Error::InvalidArg(
                            "non-0x07 Wasm axiom forbidden in .holb v2".to_string(),
                        ))
                    }
                };
                V2ProofOp::Axiom { k }
            }
            ProofOp::RefThm(h) => V2ProofOp::RefThm {
                digest: resolve_ref_thm(h)?,
            },
            ProofOp::WasmEval { .. }
            | ProofOp::WasmBridge { .. }
            | ProofOp::WasmBytes { .. }
            | ProofOp::WasmStepRefl { .. } => {
                return Err(V2Error::InvalidArg(
                    "legacy Wasm ProofOp forbidden in .holb v2".to_string(),
                ))
            }
        };
        sb.push_op(v2_op);
    }
    encode_holb_v2(&V2Holb {
        records: sb.into_records(),
    })
}

// ============================================================================
// `encode_pkg` (§3.2), `build_prog_tree`, `soundness_template` (§3.7)
// ============================================================================

/// Encode a `ClaimPackage(sig, ctx, claim)` byte-for-byte per §3.2.
/// `sig_tycs` and `sig_consts` MUST be sorted strictly ascending by `ext_id`
/// and contain only non-built-in IDs (`ctor > 2`, `const > 1`).
pub fn encode_pkg(
    sig_tycs: &[(u32, u16)],
    sig_consts: &[(u32, u16, V2Type)],
    ctx: &[V2Term],
    claim: &V2Term,
) -> Result<Vec<u8>, V2Error> {
    if ctx.len() > MAX_CHK_REFS {
        return Err(V2Error::Limit("ctx len exceeded MAX_CHK_REFS".to_string()));
    }
    for w in sig_tycs.windows(2) {
        if w[0].0 >= w[1].0 {
            return Err(V2Error::InvalidArg(
                "sig_tycs must be sorted strictly ascending".to_string(),
            ));
        }
    }
    for &(ext, arity) in sig_tycs {
        if ext <= V2_TY_IND {
            return Err(V2Error::InvalidArg(
                "sig_tycs must contain only non-builtin ctors (> 2)".to_string(),
            ));
        }
        if arity > MAX_TY_ARITY {
            return Err(V2Error::Limit("ctor arity > MAX_TY_ARITY".to_string()));
        }
    }
    for w in sig_consts.windows(2) {
        if w[0].0 >= w[1].0 {
            return Err(V2Error::InvalidArg(
                "sig_consts must be sorted strictly ascending".to_string(),
            ));
        }
    }
    for &(ext, arity, _) in sig_consts {
        if ext <= V2_CONST_CHOICE {
            return Err(V2Error::InvalidArg(
                "sig_consts must contain only non-builtin consts (> 1)".to_string(),
            ));
        }
        if arity > MAX_TY_ARITY {
            return Err(V2Error::Limit("const arity > MAX_TY_ARITY".to_string()));
        }
    }

    let mut out = Vec::with_capacity(256);
    let mut sink = BoundedVecSink {
        out: &mut out,
        remaining: MAX_CHK_ENV - CHK_HEADER_BYTES,
    };
    sink.write_bytes(&(sig_tycs.len() as u32).to_le_bytes())?;
    for &(ext, arity) in sig_tycs {
        sink.write_bytes(&ext.to_le_bytes())?;
        sink.write_bytes(&arity.to_le_bytes())?;
    }
    sink.write_bytes(&(sig_consts.len() as u32).to_le_bytes())?;
    for (ext, arity, ty) in sig_consts {
        sink.write_bytes(&ext.to_le_bytes())?;
        sink.write_bytes(&arity.to_le_bytes())?;
        canon_type_into_sink(ty, &mut sink)?;
    }
    sink.write_bytes(&(ctx.len() as u32).to_le_bytes())?;
    for c in ctx {
        canon_term_into_sink(c, &mut sink)?;
    }
    canon_term_into_sink(claim, &mut sink)?;
    Ok(out)
}

fn collect_type_ctors_v2(ty: &V2Type, ctors: &mut BTreeSet<u32>) {
    let mut st = vec![ty];
    while let Some(cur) = st.pop() {
        if let V2Type::App(c, args) = cur {
            if *c > V2_TY_IND {
                ctors.insert(*c);
            }
            for a in args {
                st.push(a);
            }
        }
    }
}

fn collect_term_sig_v2(tm: &V2Term, ctors: &mut BTreeSet<u32>, consts: &mut BTreeSet<u32>) {
    let mut st = vec![tm];
    while let Some(cur) = st.pop() {
        match cur {
            V2Term::BVar(_, ty) | V2Term::FVar(_, ty) => collect_type_ctors_v2(ty, ctors),
            V2Term::Const(c, args) => {
                if *c > V2_CONST_CHOICE {
                    consts.insert(*c);
                }
                for a in args {
                    collect_type_ctors_v2(a, ctors);
                }
            }
            V2Term::App(f, x) => {
                st.push(f);
                st.push(x);
            }
            V2Term::Abs(dom, body) => {
                collect_type_ctors_v2(dom, ctors);
                st.push(body);
            }
        }
    }
}

/// Collect `sig` per §3.2 from a legacy `HolArena` for `(ctx, claim)` and encode `pkg`.
pub fn encode_pkg_from_arena(
    arena: &HolArena,
    ctx: &[TermId],
    claim: TermId,
) -> Result<Vec<u8>, V2Error> {
    if ctx.len() > MAX_CHK_REFS {
        return Err(V2Error::Limit("ctx len exceeded MAX_CHK_REFS".to_string()));
    }
    let mut v2_ctx = Vec::with_capacity(ctx.len());
    for &c in ctx {
        v2_ctx.push(legacy_term_to_v2(arena, c)?);
    }
    let v2_claim = legacy_term_to_v2(arena, claim)?;

    let mut ctors = BTreeSet::new();
    let mut consts = BTreeSet::new();
    for c in &v2_ctx {
        collect_term_sig_v2(c, &mut ctors, &mut consts);
    }
    collect_term_sig_v2(&v2_claim, &mut ctors, &mut consts);

    let mut sig_consts = Vec::with_capacity(consts.len());
    for &cid in &consts {
        let sig = arena
            .const_sig(cid)
            .ok_or_else(|| V2Error::MissingDef(format!("unknown const 0x{cid:08x}")))?;
        let v2_ty = legacy_type_to_v2(arena, sig.ty)?;
        collect_type_ctors_v2(&v2_ty, &mut ctors);
        sig_consts.push((cid, sig.ty_arity, v2_ty));
    }

    let mut sig_tycs = Vec::with_capacity(ctors.len());
    for &tid in &ctors {
        let arity = arena
            .type_arity(tid)
            .ok_or_else(|| V2Error::MissingDef(format!("unknown type ctor 0x{tid:08x}")))?;
        sig_tycs.push((tid, arity));
    }

    encode_pkg(&sig_tycs, &sig_consts, &v2_ctx, &v2_claim)
}

/// Build the exact balanced pairwise `ProgTree` term in a `HolArena` (§3.7).
pub fn build_prog_tree(arena: &mut HolArena, code: &[u8]) -> Result<TermId, V2Error> {
    if code.len() < 4 || !code.len().is_multiple_of(4) {
        return Err(V2Error::InvalidArg(
            "code must be a non-empty multiple of 4 bytes".to_string(),
        ));
    }
    let n_instrs = code.len() / 4;
    if n_instrs > MAX_CHK_INSTRS {
        return Err(V2Error::Limit(format!(
            "code has {n_instrs} instructions (> MAX_CHK_INSTRS)"
        )));
    }
    let c_w32 = arena.mk_const0(C_W32);
    let c_leaf = arena.mk_const0(C_PROG_LEAF);
    let c_node = arena.mk_const0(C_PROG_NODE);
    let mut nibs = [TermId(0); 16];
    let mut k = 0u32;
    while k < 16 {
        nibs[k as usize] = arena.mk_const0(C_NIB_BASE + k);
        k += 1;
    }

    let mut level = Vec::with_capacity(n_instrs);
    for chunk in code.as_chunks::<4>().0 {
        let w = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        let mut word = c_w32;
        let mut j = 0u32;
        while j < 8 {
            let nib_idx = ((w >> (4 * j)) & 0x0f) as usize;
            word = arena.mk_app(word, nibs[nib_idx]);
            j += 1;
        }
        level.push(arena.mk_app(c_leaf, word));
    }

    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len().div_ceil(2));
        let mut i = 0usize;
        while i + 1 < level.len() {
            let n1 = arena.mk_app(c_node, level[i]);
            let n2 = arena.mk_app(n1, level[i + 1]);
            next.push(n2);
            i += 2;
        }
        if i < level.len() {
            next.push(level[i]);
        }
        level = next;
    }
    level
        .into_iter()
        .next()
        .ok_or_else(|| V2Error::InvalidArg("empty program".to_string()))
}

/// Build the exact balanced pairwise `ProgTree` as a pure `V2Term` (§3.7).
pub fn build_prog_tree_v2(code: &[u8]) -> Result<V2Term, V2Error> {
    if code.len() < 4 || !code.len().is_multiple_of(4) {
        return Err(V2Error::InvalidArg(
            "code must be a non-empty multiple of 4 bytes".to_string(),
        ));
    }
    let n_instrs = code.len() / 4;
    if n_instrs > MAX_CHK_INSTRS {
        return Err(V2Error::Limit(format!(
            "code has {n_instrs} instructions (> MAX_CHK_INSTRS)"
        )));
    }
    let mut level = Vec::with_capacity(n_instrs);
    for chunk in code.as_chunks::<4>().0 {
        let w = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        let mut word = V2Term::const0(C_W32);
        let mut j = 0u32;
        while j < 8 {
            let nib_idx = (w >> (4 * j)) & 0x0f;
            word = V2Term::app(word, V2Term::const0(C_NIB_BASE + nib_idx));
            j += 1;
        }
        level.push(V2Term::app(V2Term::const0(C_PROG_LEAF), word));
    }
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len().div_ceil(2));
        let mut iter = level.into_iter();
        while let Some(left) = iter.next() {
            if let Some(right) = iter.next() {
                next.push(V2Term::app(
                    V2Term::app(V2Term::const0(C_PROG_NODE), left),
                    right,
                ));
            } else {
                next.push(left);
            }
        }
        level = next;
    }
    level
        .into_iter()
        .next()
        .ok_or_else(|| V2Error::InvalidArg("empty program".to_string()))
}

/// Build the exact kernel-matched soundness template `S_expected` (§3.7) in `HolArena`
/// using a constant-signature resolver (supports both `Kernel::arena` and `TheoryArena`).
pub fn soundness_template_with<F>(
    arena: &mut HolArena,
    code: &[u8],
    resolve_const: F,
) -> Result<TermId, V2Error>
where
    F: Fn(&HolArena, u32) -> Option<ConstSig>,
{
    let prov_sig = resolve_const(arena, C_PROV_HOLW_V2)
        .ok_or_else(|| V2Error::MissingDef("C_PROV_HOLW (0x30100000) not in arena".to_string()))?;
    let (ty_b, _) = arena
        .dest_fun(prov_sig.ty)
        .map_err(|_| V2Error::InvalidArg("C_PROV_HOLW must have function type".to_string()))?;

    let vm_sig = resolve_const(arena, C_VM_RUN_SPEC)
        .ok_or_else(|| V2Error::MissingDef("C_VM_RUN_SPEC (0x30110000) not in arena".to_string()))?;
    let (_, after_p) = arena
        .dest_fun(vm_sig.ty)
        .map_err(|_| V2Error::InvalidArg("C_VM_RUN_SPEC arity < 1".to_string()))?;
    let (_, after_env) = arena
        .dest_fun(after_p)
        .map_err(|_| V2Error::InvalidArg("C_VM_RUN_SPEC arity < 2".to_string()))?;
    let (ty_w, _) = arena
        .dest_fun(after_env)
        .map_err(|_| V2Error::InvalidArg("C_VM_RUN_SPEC arity < 3".to_string()))?;

    let len_sig = resolve_const(arena, C_BYTES_LEN)
        .ok_or_else(|| V2Error::MissingDef("C_BYTES_LEN (0x30110003) not in arena".to_string()))?;
    let (_, ty_nat) = arena
        .dest_fun(len_sig.ty)
        .map_err(|_| V2Error::InvalidArg("C_BYTES_LEN must have function type".to_string()))?;

    let acc_sig = resolve_const(arena, C_VM_ACCEPT)
        .ok_or_else(|| V2Error::MissingDef("C_VM_ACCEPT (0x30110002) not in arena".to_string()))?;
    let ty_vmres = acc_sig.ty;

    let prog = build_prog_tree(arena, code)?;

    let h = arena.mk_fvar(0, ty_b);
    let p = arena.mk_fvar(1, ty_b);
    let c = arena.mk_fvar(2, ty_b);
    let f = arena.mk_fvar(3, ty_w);

    let c_len = arena.mk_const0(C_BYTES_LEN);
    let c_n128 = arena.mk_const0(C_N128);
    let len_h = arena.mk_app(c_len, h);
    let a1 = arena.mk_eq_typed(ty_nat, len_h, c_n128);

    let c_pack = arena.mk_const0(C_PACK_ENV);
    let pk1 = arena.mk_app(c_pack, h);
    let pk2 = arena.mk_app(pk1, p);
    let env = arena.mk_app(pk2, c);

    let c_run = arena.mk_const0(C_VM_RUN_SPEC);
    let r1 = arena.mk_app(c_run, prog);
    let r2 = arena.mk_app(r1, env);
    let run_val = arena.mk_app(r2, f);
    let c_acc = arena.mk_const0(C_VM_ACCEPT);
    let a2 = arena.mk_eq_typed(ty_vmres, run_val, c_acc);

    let c_prov = arena.mk_const0(C_PROV_HOLW_V2);
    let a3 = arena.mk_app(c_prov, p);

    let imp2 = arena.mk_imp(a2, a3);
    let imp1 = arena.mk_imp(a1, imp2);
    let fa_f = arena.mk_forall(3, ty_w, imp1);
    let fa_c = arena.mk_forall(2, ty_b, fa_f);
    let fa_p = arena.mk_forall(1, ty_b, fa_c);
    let fa_h = arena.mk_forall(0, ty_b, fa_p);
    Ok(fa_h)
}

/// Build the exact kernel-matched soundness template `S_expected` (§3.7) in `HolArena`:
/// `∀h p c f. len(h) = 128 ⇒ vm_run_spec(P, pack_env(h, p, c), f) = VM_ACCEPT ⇒ Prov_HOLW(p)`.
pub fn soundness_template(arena: &mut HolArena, code: &[u8]) -> Result<TermId, V2Error> {
    soundness_template_with(arena, code, |a, id| a.const_sig(id))
}

// ============================================================================
// `compute_defgraph_digest` (§3.5 exact sorted closure hashing)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum V2ConstDefKind {
    Def(V2Term),
    Abs { owner_ctor: u32 },
    Rep { owner_ctor: u32 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct V2ConstRecord {
    pub ext_id: u32,
    pub arity: u16,
    pub ty: V2Type,
    pub kind: V2ConstDefKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct V2CtorRecord {
    pub ext_id: u32,
    pub arity: u16,
    pub abs_ext: u32,
    pub rep_ext: u32,
    pub rep_abs_concl: V2Term,
}

#[derive(Debug, Default, Clone)]
pub struct V2DefGraphEnv {
    pub consts: BTreeMap<u32, V2ConstRecord>,
    pub ctors: BTreeMap<u32, V2CtorRecord>,
}

/// Compute the exact §3.5 `defgraph_digest` over a pure `V2DefGraphEnv` seeded with `roots`.
pub fn compute_defgraph_digest(
    env: &V2DefGraphEnv,
    roots: &[u32],
) -> Result<(Digest128, usize, usize), V2Error> {
    let mut visited_consts: BTreeSet<u32> = BTreeSet::new();
    let mut visited_ctors: BTreeSet<u32> = BTreeSet::new();
    let mut const_work: Vec<u32> = Vec::new();
    let mut ctor_work: Vec<u32> = Vec::new();

    for &r in roots {
        let rec = env
            .consts
            .get(&r)
            .ok_or_else(|| V2Error::MissingDef(format!("missing root const 0x{r:08x}")))?;
        if rec.arity != 0 {
            return Err(V2Error::InvalidArg(format!(
                "root const 0x{r:08x} must have arity 0, got {}",
                rec.arity
            )));
        }
        if visited_consts.insert(r) {
            const_work.push(r);
        }
    }

    while !const_work.is_empty() || !ctor_work.is_empty() {
        while let Some(cid) = const_work.pop() {
            let rec = env
                .consts
                .get(&cid)
                .ok_or_else(|| V2Error::MissingDef(format!("missing const 0x{cid:08x}")))?;
            let mut ty_ctors = BTreeSet::new();
            collect_type_ctors_v2(&rec.ty, &mut ty_ctors);
            for tid in ty_ctors {
                if visited_ctors.insert(tid) {
                    ctor_work.push(tid);
                }
            }
            match &rec.kind {
                V2ConstDefKind::Def(rhs) => {
                    let mut c_set = BTreeSet::new();
                    let mut t_set = BTreeSet::new();
                    collect_term_sig_v2(rhs, &mut t_set, &mut c_set);
                    for nc in c_set {
                        if visited_consts.insert(nc) {
                            const_work.push(nc);
                        }
                    }
                    for nt in t_set {
                        if visited_ctors.insert(nt) {
                            ctor_work.push(nt);
                        }
                    }
                }
                V2ConstDefKind::Abs { owner_ctor } | V2ConstDefKind::Rep { owner_ctor } => {
                    if *owner_ctor > V2_TY_IND && visited_ctors.insert(*owner_ctor) {
                        ctor_work.push(*owner_ctor);
                    }
                }
            }
            if visited_consts.len() + visited_ctors.len() > MAX_DEFGRAPH {
                return Err(V2Error::Limit(
                    "defgraph closure exceeded MAX_DEFGRAPH".to_string(),
                ));
            }
        }
        while let Some(tid) = ctor_work.pop() {
            let rec = env
                .ctors
                .get(&tid)
                .ok_or_else(|| V2Error::MissingDef(format!("missing ctor 0x{tid:08x}")))?;
            let mut c_set = BTreeSet::new();
            let mut t_set = BTreeSet::new();
            collect_term_sig_v2(&rec.rep_abs_concl, &mut t_set, &mut c_set);
            for nc in c_set {
                if visited_consts.insert(nc) {
                    const_work.push(nc);
                }
            }
            for nt in t_set {
                if visited_ctors.insert(nt) {
                    ctor_work.push(nt);
                }
            }
            if visited_consts.len() + visited_ctors.len() > MAX_DEFGRAPH {
                return Err(V2Error::Limit(
                    "defgraph closure exceeded MAX_DEFGRAPH".to_string(),
                ));
            }
        }
    }

    let n_consts = visited_consts.len();
    let n_ctors = visited_ctors.len();
    let total = n_consts + n_ctors;
    if total > MAX_DEFGRAPH {
        return Err(V2Error::Limit(
            "defgraph record count exceeded MAX_DEFGRAPH".to_string(),
        ));
    }

    // BTreeSet yields strictly ascending ext_id order; consts (0x01) before ctors (0x02).
    let mut hasher = HashV2::new_tagged(TAG_V2_DEFGRAPH);
    hasher.update(&(total as u32).to_le_bytes());

    for &cid in &visited_consts {
        let rec = env
            .consts
            .get(&cid)
            .ok_or_else(|| V2Error::MissingDef(format!("missing const 0x{cid:08x}")))?;
        hasher.update(&[0x01]);
        hasher.update(&rec.ext_id.to_le_bytes());
        hasher.update(&rec.arity.to_le_bytes());
        let kind_byte: u8 = match rec.kind {
            V2ConstDefKind::Def(_) => 1,
            V2ConstDefKind::Abs { .. } => 2,
            V2ConstDefKind::Rep { .. } => 3,
        };
        hasher.update(&[kind_byte]);
        {
            let mut sink = BoundedHashSink {
                hasher: &mut hasher,
                remaining: MAX_CANON_BYTES,
            };
            canon_type_into_sink(&rec.ty, &mut sink)?;
        }
        match &rec.kind {
            V2ConstDefKind::Def(rhs) => {
                let mut sink = BoundedHashSink {
                    hasher: &mut hasher,
                    remaining: MAX_CANON_BYTES,
                };
                canon_term_into_sink(rhs, &mut sink)?;
            }
            V2ConstDefKind::Abs { owner_ctor } | V2ConstDefKind::Rep { owner_ctor } => {
                hasher.update(&owner_ctor.to_le_bytes());
            }
        }
    }

    for &tid in &visited_ctors {
        let rec = env
            .ctors
            .get(&tid)
            .ok_or_else(|| V2Error::MissingDef(format!("missing ctor 0x{tid:08x}")))?;
        hasher.update(&[0x02]);
        hasher.update(&rec.ext_id.to_le_bytes());
        hasher.update(&rec.arity.to_le_bytes());
        hasher.update(&rec.abs_ext.to_le_bytes());
        hasher.update(&rec.rep_ext.to_le_bytes());
        let mut sink = BoundedHashSink {
            hasher: &mut hasher,
            remaining: MAX_CANON_BYTES,
        };
        canon_term_into_sink(&rec.rep_abs_concl, &mut sink)?;
    }

    Ok((hasher.finalize(), n_consts, n_ctors))
}

/// Extract `(abs_ext, rep_ext)` from a kernel `rep_abs_thm` conclusion:
/// `Eq_{R->bool}(Abs(R, App(P, BVar(0, R))), Abs(R, Eq_R(App(rep, App(abs, BVar(0, R))), BVar(0, R))))`.
fn extract_abs_rep_from_rep_abs(arena: &HolArena, concl: TermId) -> Result<(u32, u32), V2Error> {
    let (_, _, ra_rhs) = arena
        .dest_eq(concl)
        .map_err(|_| V2Error::InvalidArg("rep_abs concl is not an equality".to_string()))?;
    let TermKind::Abs(_, eq_r) = *arena
        .terms
        .get(ra_rhs)
        .map_err(|_| V2Error::InvalidArg("invalid rep_abs rhs".to_string()))?
    else {
        return Err(V2Error::InvalidArg("rep_abs rhs is not Abs".to_string()));
    };
    let (_, rep_abs_r0, _) = arena
        .dest_eq(eq_r)
        .map_err(|_| V2Error::InvalidArg("rep_abs body is not equality".to_string()))?;
    let TermKind::App(rep_c, abs_r0) = *arena
        .terms
        .get(rep_abs_r0)
        .map_err(|_| V2Error::InvalidArg("invalid rep(abs r0)".to_string()))?
    else {
        return Err(V2Error::InvalidArg("rep(abs r0) not App".to_string()));
    };
    let TermKind::App(abs_c, _) = *arena
        .terms
        .get(abs_r0)
        .map_err(|_| V2Error::InvalidArg("invalid abs r0".to_string()))?
    else {
        return Err(V2Error::InvalidArg("abs r0 not App".to_string()));
    };
    let TermKind::Const(rep_ext, _) = *arena
        .terms
        .get(rep_c)
        .map_err(|_| V2Error::InvalidArg("invalid rep const".to_string()))?
    else {
        return Err(V2Error::InvalidArg("rep not Const".to_string()));
    };
    let TermKind::Const(abs_ext, _) = *arena
        .terms
        .get(abs_c)
        .map_err(|_| V2Error::InvalidArg("invalid abs const".to_string()))?
    else {
        return Err(V2Error::InvalidArg("abs not Const".to_string()));
    };
    Ok((abs_ext, rep_ext))
}

/// Extract a pure `V2DefGraphEnv` closure from the legacy Rust `Kernel` starting at `roots`
/// and compute the exact §3.5 `defgraph_digest` (identical byte-for-byte to `hol.c` PR-48).
pub fn compute_defgraph_digest_from_kernel(
    kernel: &Kernel,
    roots: &[u32],
) -> Result<(Digest128, usize, usize), V2Error> {
    let arena = kernel.arena();
    let mut env = V2DefGraphEnv::default();
    let mut const_work: Vec<u32> = Vec::new();
    let mut ctor_work: Vec<u32> = Vec::new();
    let mut seen_consts: BTreeSet<u32> = BTreeSet::new();
    let mut seen_ctors: BTreeSet<u32> = BTreeSet::new();

    for &r in roots {
        if r <= V2_CONST_CHOICE {
            return Err(V2Error::InvalidArg(format!(
                "root 0x{r:08x} must be a non-builtin constant"
            )));
        }
        if seen_consts.insert(r) {
            const_work.push(r);
        }
    }

    while !const_work.is_empty() || !ctor_work.is_empty() {
        while let Some(cid) = const_work.pop() {
            let sig = arena
                .const_sig(cid)
                .ok_or_else(|| V2Error::MissingDef(format!("const 0x{cid:08x} not in kernel")))?;
            let v2_ty = legacy_type_to_v2(arena, sig.ty)?;
            let mut ty_ctors = BTreeSet::new();
            collect_type_ctors_v2(&v2_ty, &mut ty_ctors);
            for tid in ty_ctors {
                if seen_ctors.insert(tid) {
                    ctor_work.push(tid);
                }
            }

            let kind = if let Some(rhs_id) = kernel.const_def(cid) {
                let v2_rhs = legacy_term_to_v2(arena, rhs_id)?;
                let mut c_set = BTreeSet::new();
                let mut t_set = BTreeSet::new();
                collect_term_sig_v2(&v2_rhs, &mut t_set, &mut c_set);
                for nc in c_set {
                    if seen_consts.insert(nc) {
                        const_work.push(nc);
                    }
                }
                for nt in t_set {
                    if seen_ctors.insert(nt) {
                        ctor_work.push(nt);
                    }
                }
                V2ConstDefKind::Def(v2_rhs)
            } else {
                // Must be an abs or rep constant of a defined type constructor.
                let (dom, cod) = arena.dest_fun(sig.ty).map_err(|_| {
                    V2Error::MissingDef(format!(
                        "const 0x{cid:08x} has no DefConst rhs and is not a function"
                    ))
                })?;
                let mut found: Option<V2ConstDefKind> = None;
                if let Ok(TypeKind::App(cod_ctor, _)) = arena.types.get(cod) {
                    if let Some(ra_thm) = kernel.rep_abs_thm(*cod_ctor) {
                        let (abs_ext, _) = extract_abs_rep_from_rep_abs(arena, ra_thm.concl)?;
                        if abs_ext == cid {
                            let v2_owner = map_legacy_ctor_to_v2(*cod_ctor)?;
                            if v2_owner > V2_TY_IND && seen_ctors.insert(v2_owner) {
                                ctor_work.push(v2_owner);
                            }
                            found = Some(V2ConstDefKind::Abs {
                                owner_ctor: v2_owner,
                            });
                        }
                    }
                }
                if found.is_none() {
                    if let Ok(TypeKind::App(dom_ctor, _)) = arena.types.get(dom) {
                        if let Some(ra_thm) = kernel.rep_abs_thm(*dom_ctor) {
                            let (_, rep_ext) = extract_abs_rep_from_rep_abs(arena, ra_thm.concl)?;
                            if rep_ext == cid {
                                let v2_owner = map_legacy_ctor_to_v2(*dom_ctor)?;
                                if v2_owner > V2_TY_IND && seen_ctors.insert(v2_owner) {
                                    ctor_work.push(v2_owner);
                                }
                                found = Some(V2ConstDefKind::Rep {
                                    owner_ctor: v2_owner,
                                });
                            }
                        }
                    }
                }
                found.ok_or_else(|| {
                    V2Error::MissingDef(format!(
                        "const 0x{cid:08x} is neither DefConst nor abs/rep of a DefType"
                    ))
                })?
            };

            env.consts.insert(
                cid,
                V2ConstRecord {
                    ext_id: cid,
                    arity: sig.ty_arity,
                    ty: v2_ty,
                    kind,
                },
            );
            if env.consts.len() + env.ctors.len() > MAX_DEFGRAPH {
                return Err(V2Error::Limit(
                    "defgraph closure exceeded MAX_DEFGRAPH".to_string(),
                ));
            }
        }

        while let Some(tid) = ctor_work.pop() {
            let arity = arena
                .type_arity(tid)
                .ok_or_else(|| V2Error::MissingDef(format!("ctor 0x{tid:08x} not in kernel")))?;
            let ra_thm = kernel.rep_abs_thm(tid).ok_or_else(|| {
                V2Error::MissingDef(format!("ctor 0x{tid:08x} missing rep_abs_thm"))
            })?;
            let (abs_ext, rep_ext) = extract_abs_rep_from_rep_abs(arena, ra_thm.concl)?;
            let v2_concl = legacy_term_to_v2(arena, ra_thm.concl)?;
            let mut c_set = BTreeSet::new();
            let mut t_set = BTreeSet::new();
            collect_term_sig_v2(&v2_concl, &mut t_set, &mut c_set);
            for nc in c_set {
                if seen_consts.insert(nc) {
                    const_work.push(nc);
                }
            }
            for nt in t_set {
                if seen_ctors.insert(nt) {
                    ctor_work.push(nt);
                }
            }
            env.ctors.insert(
                tid,
                V2CtorRecord {
                    ext_id: tid,
                    arity,
                    abs_ext,
                    rep_ext,
                    rep_abs_concl: v2_concl,
                },
            );
            if env.consts.len() + env.ctors.len() > MAX_DEFGRAPH {
                return Err(V2Error::Limit(
                    "defgraph closure exceeded MAX_DEFGRAPH".to_string(),
                ));
            }
        }
    }

    compute_defgraph_digest(&env, roots)
}

// ============================================================================
// `.hol` v2 S-Expression Parser & Canonical Byte-Exact Printer (§5.6)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HolV2Form {
    Def {
        ext_id: u32,
        arity: u16,
        rhs: V2Term,
    },
    DefType {
        ext_id: u32,
        arity: u16,
        abs_ext: u32,
        rep_ext: u32,
        wit_digest: Digest128,
    },
    Formula {
        name: String,
        term: V2Term,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HolV2File {
    pub forms: Vec<HolV2Form>,
    pub pin: Digest128,
}

pub fn print_hol_v2_type(ty: &V2Type, out: &mut String) {
    match ty {
        V2Type::Var(v) => {
            out.push('\'');
            out.push_str(&v.to_string());
        }
        V2Type::App(V2_TY_BOOL, args) if args.is_empty() => out.push_str("bool"),
        V2Type::App(V2_TY_IND, args) if args.is_empty() => out.push_str("ind"),
        V2Type::App(V2_TY_FUN, args) if args.len() == 2 => {
            out.push_str("(fun ");
            print_hol_v2_type(&args[0], out);
            out.push(' ');
            print_hol_v2_type(&args[1], out);
            out.push(')');
        }
        V2Type::App(ctor, args) => {
            out.push_str(&format!("(T 0x{ctor:08x}"));
            for a in args {
                out.push(' ');
                print_hol_v2_type(a, out);
            }
            out.push(')');
        }
    }
}

pub fn print_hol_v2_term(tm: &V2Term, out: &mut String) {
    match tm {
        V2Term::BVar(idx, ty) => {
            out.push_str(&format!("(bvar {idx} "));
            print_hol_v2_type(ty, out);
            out.push(')');
        }
        V2Term::FVar(id, ty) => {
            out.push_str(&format!("(fvar {id} "));
            print_hol_v2_type(ty, out);
            out.push(')');
        }
        V2Term::Const(ext, args) => {
            out.push_str(&format!("(const 0x{ext:08x}"));
            for a in args {
                out.push(' ');
                print_hol_v2_type(a, out);
            }
            out.push(')');
        }
        V2Term::App(f, x) => {
            out.push_str("(app ");
            print_hol_v2_term(f, out);
            out.push(' ');
            print_hol_v2_term(x, out);
            out.push(')');
        }
        V2Term::Abs(dom, body) => {
            out.push_str("(lam ");
            print_hol_v2_type(dom, out);
            out.push(' ');
            print_hol_v2_term(body, out);
            out.push(')');
        }
    }
}

pub fn print_hol_v2_form(form: &HolV2Form, out: &mut String) {
    match form {
        HolV2Form::Def { ext_id, arity, rhs } => {
            out.push_str(&format!("(def 0x{ext_id:08x} {arity} "));
            print_hol_v2_term(rhs, out);
            out.push(')');
        }
        HolV2Form::DefType {
            ext_id,
            arity,
            abs_ext,
            rep_ext,
            wit_digest,
        } => {
            out.push_str(&format!(
                "(deftype 0x{ext_id:08x} {arity} 0x{abs_ext:08x} 0x{rep_ext:08x} {})",
                wit_digest.to_hex()
            ));
        }
        HolV2Form::Formula { name, term } => {
            out.push_str(&format!("(formula {name} "));
            print_hol_v2_term(term, out);
            out.push(')');
        }
    }
}

pub fn print_hol_v2_file(file: &HolV2File) -> String {
    let mut out = String::new();
    for f in &file.forms {
        print_hol_v2_form(f, &mut out);
        out.push('\n');
    }
    out.push_str(&format!("(pin {})\n", file.pin.to_hex()));
    out
}

/// Compute the locked `.hol` v2 canonical content pin (`WRELA-V2-HOLFILE\0`, matching `hol_v2.py`).
pub fn compute_hol_v2_pin(forms: &[HolV2Form]) -> Result<Digest128, V2Error> {
    let mut hasher = HashV2::new_tagged(TAG_V2_HOLFILE);
    hasher.update(&(forms.len() as u32).to_le_bytes());
    for f in forms {
        match f {
            HolV2Form::Def { ext_id, arity, rhs } => {
                hasher.update(&[0x01]);
                hasher.update(&ext_id.to_le_bytes());
                hasher.update(&arity.to_le_bytes());
                let mut sink = BoundedHashSink {
                    hasher: &mut hasher,
                    remaining: MAX_CANON_BYTES,
                };
                canon_term_into_sink(rhs, &mut sink)?;
            }
            HolV2Form::DefType {
                ext_id,
                arity,
                abs_ext,
                rep_ext,
                wit_digest,
            } => {
                hasher.update(&[0x02]);
                hasher.update(&ext_id.to_le_bytes());
                hasher.update(&arity.to_le_bytes());
                hasher.update(&abs_ext.to_le_bytes());
                hasher.update(&rep_ext.to_le_bytes());
                hasher.update(&wit_digest.0);
            }
            HolV2Form::Formula { name, term } => {
                let nb = name.as_bytes();
                hasher.update(&[0x03]);
                hasher.update(&(nb.len() as u32).to_le_bytes());
                hasher.update(nb);
                let mut sink = BoundedHashSink {
                    hasher: &mut hasher,
                    remaining: MAX_CANON_BYTES,
                };
                canon_term_into_sink(term, &mut sink)?;
            }
        }
    }
    Ok(hasher.finalize())
}

#[derive(Debug)]
enum SExpr<'a> {
    Atom(&'a str),
    List(Vec<SExpr<'a>>),
}

fn tokenize_sexpr(src: &str) -> Vec<&str> {
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut tokens = Vec::new();
    let mut i = 0usize;
    while i < n {
        match bytes[i] {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            b';' => {
                while i < n && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'(' => {
                tokens.push(&src[i..i + 1]);
                i += 1;
            }
            b')' => {
                tokens.push(&src[i..i + 1]);
                i += 1;
            }
            _ => {
                let start = i;
                while i < n
                    && !matches!(bytes[i], b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' | b';')
                {
                    i += 1;
                }
                tokens.push(&src[start..i]);
            }
        }
    }
    tokens
}

fn parse_sexprs<'a>(tokens: &[&'a str]) -> Result<Vec<SExpr<'a>>, V2Error> {
    let mut stack: Vec<Vec<SExpr<'a>>> = vec![Vec::new()];
    for &tok in tokens {
        if tok == "(" {
            stack.push(Vec::new());
        } else if tok == ")" {
            if stack.len() == 1 {
                return Err(V2Error::HolSyntax("unmatched ')'".to_string()));
            }
            if let Some(list) = stack.pop() {
                if let Some(parent) = stack.last_mut() {
                    parent.push(SExpr::List(list));
                }
            }
        } else if let Some(parent) = stack.last_mut() {
            parent.push(SExpr::Atom(tok));
        }
    }
    if stack.len() != 1 {
        return Err(V2Error::HolSyntax("unclosed '('".to_string()));
    }
    Ok(stack.pop().unwrap_or_default())
}

fn expect_atom<'a>(sx: &'a SExpr<'a>, what: &str) -> Result<&'a str, V2Error> {
    match sx {
        SExpr::Atom(s) => Ok(*s),
        SExpr::List(_) => Err(V2Error::HolSyntax(format!("expected atom for {what}"))),
    }
}

fn parse_hex32_atom(sx: &SExpr<'_>) -> Result<u32, V2Error> {
    let tok = expect_atom(sx, "hex32")?;
    if tok.len() != 10 || !tok.starts_with("0x") {
        return Err(V2Error::HolSyntax(format!(
            "expected 0xXXXXXXXX hex32, got {tok}"
        )));
    }
    let hex_bytes = &tok.as_bytes()[2..];
    let mut val = 0u32;
    for &b in hex_bytes {
        let nib = decode_lower_hex_nibble(b)
            .map_err(|_| V2Error::HolSyntax(format!("invalid lowercase hex32: {tok}")))?;
        val = (val << 4) | u32::from(nib);
    }
    Ok(val)
}

fn parse_u32_atom(sx: &SExpr<'_>, max_val: u32) -> Result<u32, V2Error> {
    let tok = expect_atom(sx, "uint")?;
    if tok.is_empty() || !tok.bytes().all(|b| b.is_ascii_digit()) {
        return Err(V2Error::HolSyntax(format!("expected uint, got {tok}")));
    }
    let v = tok
        .parse::<u32>()
        .map_err(|_| V2Error::HolSyntax(format!("uint overflow: {tok}")))?;
    if v > max_val {
        return Err(V2Error::HolSyntax(format!(
            "uint {v} exceeds max {max_val}"
        )));
    }
    Ok(v)
}

fn parse_hol_v2_type(sx: &SExpr<'_>, depth: usize) -> Result<V2Type, V2Error> {
    if depth > MAX_AST_DEPTH {
        return Err(V2Error::Limit("type depth exceeded".to_string()));
    }
    match sx {
        SExpr::Atom("bool") => Ok(V2Type::bool_ty()),
        SExpr::Atom("ind") => Ok(V2Type::ind_ty()),
        SExpr::Atom(s) if s.starts_with('\'') => {
            let num = &s[1..];
            if num.is_empty() || !num.bytes().all(|b| b.is_ascii_digit()) {
                return Err(V2Error::HolSyntax(format!("invalid tyvar: {s}")));
            }
            let v = num
                .parse::<u16>()
                .map_err(|_| V2Error::HolSyntax(format!("tyvar out of range: {s}")))?;
            Ok(V2Type::Var(v))
        }
        SExpr::Atom(s) => Err(V2Error::HolSyntax(format!("unknown type atom: {s}"))),
        SExpr::List(items) => {
            let head = items
                .first()
                .ok_or_else(|| V2Error::HolSyntax("empty type list".to_string()))?;
            match expect_atom(head, "type head")? {
                "fun" => {
                    if items.len() != 3 {
                        return Err(V2Error::HolSyntax("(fun A B) expects 2 args".to_string()));
                    }
                    Ok(V2Type::fun_ty(
                        parse_hol_v2_type(&items[1], depth + 1)?,
                        parse_hol_v2_type(&items[2], depth + 1)?,
                    ))
                }
                "T" => {
                    if items.len() < 2 {
                        return Err(V2Error::HolSyntax("(T ext A*) expects ext".to_string()));
                    }
                    let ctor = parse_hex32_atom(&items[1])?;
                    let mut args = Vec::with_capacity(items.len() - 2);
                    for a in &items[2..] {
                        args.push(parse_hol_v2_type(a, depth + 1)?);
                    }
                    Ok(V2Type::App(ctor, args))
                }
                other => Err(V2Error::HolSyntax(format!("unknown type head: {other}"))),
            }
        }
    }
}

fn parse_hol_v2_term(sx: &SExpr<'_>, depth: usize) -> Result<V2Term, V2Error> {
    if depth > MAX_AST_DEPTH {
        return Err(V2Error::Limit("term depth exceeded".to_string()));
    }
    let SExpr::List(items) = sx else {
        return Err(V2Error::HolSyntax(
            "expected S-expression list for term".to_string(),
        ));
    };
    let head = items
        .first()
        .ok_or_else(|| V2Error::HolSyntax("empty term list".to_string()))?;
    match expect_atom(head, "term head")? {
        "bvar" => {
            if items.len() != 3 {
                return Err(V2Error::HolSyntax("(bvar i A) expects 2 args".to_string()));
            }
            Ok(V2Term::BVar(
                parse_u32_atom(&items[1], u32::MAX)?,
                parse_hol_v2_type(&items[2], depth + 1)?,
            ))
        }
        "fvar" => {
            if items.len() != 3 {
                return Err(V2Error::HolSyntax("(fvar id A) expects 2 args".to_string()));
            }
            Ok(V2Term::FVar(
                parse_u32_atom(&items[1], u32::MAX)?,
                parse_hol_v2_type(&items[2], depth + 1)?,
            ))
        }
        "const" => {
            if items.len() < 2 {
                return Err(V2Error::HolSyntax("(const ext A*) expects ext".to_string()));
            }
            let ext = parse_hex32_atom(&items[1])?;
            let mut ty_args = Vec::with_capacity(items.len() - 2);
            for a in &items[2..] {
                ty_args.push(parse_hol_v2_type(a, depth + 1)?);
            }
            Ok(V2Term::Const(ext, ty_args))
        }
        "app" => {
            if items.len() != 3 {
                return Err(V2Error::HolSyntax("(app t u) expects 2 args".to_string()));
            }
            Ok(V2Term::app(
                parse_hol_v2_term(&items[1], depth + 1)?,
                parse_hol_v2_term(&items[2], depth + 1)?,
            ))
        }
        "lam" => {
            if items.len() != 3 {
                return Err(V2Error::HolSyntax("(lam A t) expects 2 args".to_string()));
            }
            Ok(V2Term::abs(
                parse_hol_v2_type(&items[1], depth + 1)?,
                parse_hol_v2_term(&items[2], depth + 1)?,
            ))
        }
        other => Err(V2Error::HolSyntax(format!("unknown term head: {other}"))),
    }
}

/// Parse a `.hol` v2 S-expression file (§5.6), optionally verifying its final `(pin <256hex>)`.
pub fn parse_hol_v2(src: &str, verify_pin: bool) -> Result<HolV2File, V2Error> {
    let tokens = tokenize_sexpr(src);
    let exprs = parse_sexprs(&tokens)?;
    if exprs.is_empty() {
        return Err(V2Error::HolSyntax("empty .hol v2 file".to_string()));
    }
    let mut forms = Vec::with_capacity(exprs.len().saturating_sub(1));
    let mut pin: Option<Digest128> = None;
    for (idx, sx) in exprs.iter().enumerate() {
        let SExpr::List(items) = sx else {
            return Err(V2Error::HolSyntax(format!(
                "invalid top-level form at index {idx}"
            )));
        };
        let head = items
            .first()
            .ok_or_else(|| V2Error::HolSyntax("empty top-level list".to_string()))?;
        match expect_atom(head, "top-level head")? {
            "pin" => {
                if idx + 1 != exprs.len() || items.len() != 2 {
                    return Err(V2Error::HolSyntax(
                        "(pin <256hex>) must be the final 1-arg form".to_string(),
                    ));
                }
                let hex = expect_atom(&items[1], "pin digest")?;
                pin = Some(Digest128::from_hex(hex)?);
            }
            "def" => {
                if items.len() != 4 {
                    return Err(V2Error::HolSyntax(
                        "(def ext arity term) expects 3 args".to_string(),
                    ));
                }
                forms.push(HolV2Form::Def {
                    ext_id: parse_hex32_atom(&items[1])?,
                    arity: parse_u32_atom(&items[2], u32::from(MAX_TY_ARITY))? as u16,
                    rhs: parse_hol_v2_term(&items[3], 0)?,
                });
            }
            "deftype" => {
                if items.len() != 6 {
                    return Err(V2Error::HolSyntax(
                        "(deftype ext arity abs rep wit) expects 5 args".to_string(),
                    ));
                }
                let wit_hex = expect_atom(&items[5], "wit digest")?;
                forms.push(HolV2Form::DefType {
                    ext_id: parse_hex32_atom(&items[1])?,
                    arity: parse_u32_atom(&items[2], u32::from(MAX_TY_ARITY))? as u16,
                    abs_ext: parse_hex32_atom(&items[3])?,
                    rep_ext: parse_hex32_atom(&items[4])?,
                    wit_digest: Digest128::from_hex(wit_hex)?,
                });
            }
            "formula" => {
                if items.len() != 3 {
                    return Err(V2Error::HolSyntax(
                        "(formula name term) expects 2 args".to_string(),
                    ));
                }
                let name = expect_atom(&items[1], "formula name")?.to_string();
                forms.push(HolV2Form::Formula {
                    name,
                    term: parse_hol_v2_term(&items[2], 0)?,
                });
            }
            other => {
                return Err(V2Error::HolSyntax(format!(
                    "unknown/forbidden top-level form: {other}"
                )));
            }
        }
    }
    let pin = pin.ok_or_else(|| V2Error::HolSyntax("missing final (pin <256hex>)".to_string()))?;
    if verify_pin {
        let expected = compute_hol_v2_pin(&forms)?;
        if expected != pin {
            return Err(V2Error::PinMismatch {
                expected: expected.to_hex(),
                actual: pin.to_hex(),
            });
        }
    }
    Ok(HolV2File { forms, pin })
}

// ============================================================================
// Unit Tests (NIST CAVP SHA-512 & SHA3-512, Wire Round-Trips, .hol v2)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nist_sha512_official_vectors() {
        // FIPS 180-4 / NIST CAVP official test vectors
        assert_eq!(
            bytes_to_hex(&sha512(b"")),
            "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce\
             47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
        );
        assert_eq!(
            bytes_to_hex(&sha512(b"abc")),
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a\
             2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
        );
        // NIST 896-bit (112-byte) message: exact SHA-512 padding boundary!
        let m896 = b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno\
                     ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu";
        assert_eq!(m896.len(), 112);
        assert_eq!(
            bytes_to_hex(&sha512(m896)),
            "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018\
             501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909"
        );
        // 1,000,000 x 'a' (multi-block streaming test)
        let mut h = Sha512::new();
        let chunk = [b'a'; 1000];
        for _ in 0..1000 {
            h.update(&chunk);
        }
        assert_eq!(
            bytes_to_hex(&h.finalize()),
            "e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973eb\
             de0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b"
        );
    }

    #[test]
    fn nist_sha3_512_official_vectors() {
        // FIPS 202 / NIST CAVP official test vectors
        assert_eq!(
            bytes_to_hex(&sha3_512(b"")),
            "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6\
             15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26"
        );
        assert_eq!(
            bytes_to_hex(&sha3_512(b"abc")),
            "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e\
             10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0"
        );
        // NIST 896-bit (112-byte) multi-block message (rate=72 => crosses block boundary)
        let m896 = b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno\
                     ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu";
        assert_eq!(
            bytes_to_hex(&sha3_512(m896)),
            "afebb2ef542e6579c50cad06d2e578f9f8dd6881d7dc824d26360feebf18a4fa\
             73e3261122948efcfd492e74e82e2189ed0fb440d187f382270cb455f21dd185"
        );
        // 1,000,000 x 'a'
        let mut h = Sha3_512::new();
        let chunk = [b'a'; 1000];
        for _ in 0..1000 {
            h.update(&chunk);
        }
        assert_eq!(
            bytes_to_hex(&h.finalize()),
            "3c3a876da14034ab60627c077bb98f7e120a2a5370212dffb3385a18d4f38859\
             ed311d0a9d5141ce9cc5c66ee689b266a8aa18ace8282a0e0db596c90b0a7b87"
        );
        // Boundary length 71 (single byte 0x86 padding) vs 72 (full block + new pad block)
        let b71 = [0x42u8; 71];
        let mut s71 = Sha3_512::new();
        s71.update(&b71[..30]);
        s71.update(&b71[30..]);
        assert_eq!(s71.finalize(), sha3_512(&b71));

        let b72 = [0x42u8; 72];
        let mut s72 = Sha3_512::new();
        s72.update(&b72[..36]);
        s72.update(&b72[36..]);
        assert_eq!(s72.finalize(), sha3_512(&b72));
    }

    #[test]
    fn wire_formats_and_ledger_roundtrip() {
        let holb = V2Holb {
            records: vec![
                V2Record::TyApp {
                    ctor_ext: V2_TY_BOOL,
                    args: vec![],
                },
                V2Record::TmBVar { idx: 0, ty_idx: 0 },
                V2Record::TmAbs {
                    dom_ty_idx: 0,
                    body_tm_idx: 0,
                },
                V2Record::Op(V2ProofOp::Refl { term: 1 }),
                V2Record::Op(V2ProofOp::DefConst {
                    ext_id: 0x3010_0099,
                    arity: 0,
                    rhs: 1,
                }),
                // Interleaved term referencing just-defined constant (Rule 1.5!)
                V2Record::TmConst {
                    const_ext: 0x3010_0099,
                    ty_args: vec![],
                },
                V2Record::Op(V2ProofOp::Refl { term: 2 }),
            ],
        };
        let bytes = encode_holb_v2(&holb).expect("encode holb v2");
        assert_eq!(&bytes[..8], b"HOLB\x02\x02\x00\x00");
        let decoded = decode_holb_v2(&bytes).expect("decode holb v2");
        assert_eq!(decoded, holb);

        // Reject trailing byte
        let mut bad = bytes.clone();
        bad.push(0);
        assert!(decode_holb_v2(&bad).is_err());

        // .chk v2 round-trip
        let chk = V2Chk {
            checker_hash: hv2_prog(&[22, 1, 0, 0]).expect("prog hash"),
            fuel: 1024,
            used: vec![hv2_thm(&[0x10, 0, 0, 0, 0, 0x01, 0, 0, 0, 0, 0, 0])],
            records: vec![
                V2Record::TyApp {
                    ctor_ext: V2_TY_BOOL,
                    args: vec![],
                },
                V2Record::TmFVar { id: 0, ty_idx: 0 },
            ],
            claim_idx: 0,
            cert: vec![1, 2, 3, 4],
        };
        let chk_bytes = encode_chk_v2(&chk).expect("encode chk v2");
        assert_eq!(&chk_bytes[..8], b"CHKA\x02\x02\x00\x00");
        assert_eq!(decode_chk_v2(&chk_bytes).expect("decode chk v2"), chk);

        // .reg v2 round-trip
        let reg = V2Reg {
            code: vec![22, 1, 0, 0],
            sound_thm: hv2_thm(b"sound"),
            w_fuel: 10,
            w_used: vec![],
            records: chk.records.clone(),
            w_claim_idx: 0,
            w_cert: vec![0xaa, 0xbb],
        };
        let reg_bytes = encode_reg_v2(&reg).expect("encode reg v2");
        assert_eq!(&reg_bytes[..8], b"CHKR\x02\x02\x00\x00");
        assert_eq!(decode_reg_v2(&reg_bytes).expect("decode reg v2"), reg);

        // Ledger record 272-byte round-trip + CAS path check
        let lrec = V2LedgerRecord {
            entry_id: 7,
            kind: LEDGER_KIND_HOLB,
            blob_digest: hv2_holb(&bytes),
            result_digest: hv2_thm(&bytes),
        };
        let enc = lrec.encode().expect("encode ledger");
        assert_eq!(enc.len(), LEDGER_RECORD_BYTES);
        assert_eq!(V2LedgerRecord::decode(&enc).expect("decode ledger"), lrec);
        let tip = hv2_ledger(&Digest128::ZERO, &enc);
        assert_eq!(tip.to_hex().len(), 256);
        assert_eq!(Digest128::from_hex(&tip.to_hex()).expect("hex"), tip);
        let cas_path = tip.cas_rel_path("holb");
        assert!(cas_path.starts_with("v2/"));
        assert!(cas_path.ends_with(".holb"));
        // Filename part must be <= 255 bytes (ext4 NAME_MAX; locked at 131 bytes)
        let fname = cas_path.rsplit('/').next().expect("fname");
        assert_eq!(fname.len(), 126 + 5);
    }

    #[test]
    fn hol_v2_sexpr_roundtrip_and_real_spec_pin_check() {
        let form = HolV2Form::Def {
            ext_id: 0x3019_0000,
            arity: 0,
            rhs: V2Term::abs(
                V2Type::bool_ty(),
                V2Term::BVar(0, V2Type::bool_ty()),
            ),
        };
        let pin = compute_hol_v2_pin(std::slice::from_ref(&form)).expect("pin");
        let file = HolV2File {
            forms: vec![form],
            pin,
        };
        let printed = print_hol_v2_file(&file);
        let parsed = parse_hol_v2(&printed, true).expect("parse printed");
        assert_eq!(parsed, file);
        assert_eq!(print_hol_v2_file(&parsed), printed);

        // Cross-check against real specs/targets/wasm/decode.hol generated by Python hol_v2.py!
        let decode_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../specs/targets/wasm/decode.hol");
        if decode_path.exists() {
            let src = std::fs::read_to_string(&decode_path).expect("read decode.hol");
            let hf = parse_hol_v2(&src, true).expect("parse & verify decode.hol v2 pin");
            assert!(hf.forms.len() > 200);
            let reprinted = print_hol_v2_file(&hf);
            let reparsed = parse_hol_v2(&reprinted, true).expect("reparse decode.hol");
            assert_eq!(reparsed, hf);
        }
    }

    #[test]
    fn encode_pkg_and_prog_tree_canonical() {
        let claim = V2Term::eq_typed(
            V2Type::bool_ty(),
            V2Term::FVar(0, V2Type::bool_ty()),
            V2Term::FVar(0, V2Type::bool_ty()),
        );
        let pkg = encode_pkg(&[], &[], &[], &claim).expect("encode_pkg");
        // 0 tycs (4) + 0 consts (4) + 0 ctx (4) + canon(claim)
        assert_eq!(&pkg[..12], &[0u8; 12]);
        let ct = canon_term(&claim).expect("canon_term");
        assert_eq!(&pkg[12..], ct.as_slice());

        // ProgTree pairwise balance check for 3 instructions: Node(Node(L0, L1), L2)
        let code = [
            0, 0, 1, 0, // instr 0
            0, 1, 2, 0, // instr 1
            22, 1, 0, 0, // instr 2: HALT 1
        ];
        let pt = build_prog_tree_v2(&code).expect("prog tree");
        let c = canon_term(&pt).expect("canon prog tree");
        assert!(!c.is_empty());
    }
}
