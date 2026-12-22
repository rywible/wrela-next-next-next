//! Pure `no_std` FIPS 180-4 SHA-512 + FIPS 202 SHA3-512 (`v2:sha512+sha3_512`)
//! matching Lock 1 §4.1 and Lock 2 §0.2 byte-for-byte.

use alloc::string::String;
use alloc::vec::Vec;

pub const TAG_V2_MIR: &[u8] = b"WRELA-V2-MIR\0";
pub const TAG_V2_DEFAULTS: &[u8] = b"WRELA-V2-DEFAULTS\0";
pub const TAG_V2_MODULE: &[u8] = b"WRELA-V2-MODULE\0";
pub const TAG_V2_HOLFILE: &[u8] = b"WRELA-V2-HOLFILE\0";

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

    fn compress(h: &mut [u64; 8], block: &[u8]) {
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
            Self::compress(&mut self.h, &data[offset..offset + 128]);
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

const KECCAK_RC: [u64; 24] = [
    0x0000_0000_0000_0001, 0x0000_0000_0000_8082, 0x8000_0000_0000_808a, 0x8000_0000_8000_8000,
    0x0000_0000_0000_808b, 0x0000_0000_8000_0001, 0x8000_0000_8000_8081, 0x8000_0000_0000_8009,
    0x0000_0000_0000_008a, 0x0000_0000_0000_0088, 0x0000_0000_8000_8009, 0x0000_0000_8000_000a,
    0x0000_0000_8000_808b, 0x8000_0000_0000_008b, 0x8000_0000_0000_8089, 0x8000_0000_0000_8003,
    0x8000_0000_0000_8002, 0x8000_0000_0000_0080, 0x0000_0000_0000_800a, 0x8000_0000_8000_000a,
    0x8000_0000_8000_8081, 0x8000_0000_0000_8080, 0x0000_0000_8000_0001, 0x8000_0000_8000_8008,
];

const KECCAK_ROT: [u32; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];

const KECCAK_PI: [usize; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];

impl Sha3_512 {
    const RATE: usize = 72;

    pub fn new() -> Self {
        Self {
            state: [0u64; 25],
            pos: 0,
        }
    }

    fn keccak_f1600(a: &mut [u64; 25]) {
        let mut round = 0usize;
        while round < 24 {
            let c0 = a[0] ^ a[5] ^ a[10] ^ a[15] ^ a[20];
            let c1 = a[1] ^ a[6] ^ a[11] ^ a[16] ^ a[21];
            let c2 = a[2] ^ a[7] ^ a[12] ^ a[17] ^ a[22];
            let c3 = a[3] ^ a[8] ^ a[13] ^ a[18] ^ a[23];
            let c4 = a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24];

            let d0 = c4 ^ c1.rotate_left(1);
            let d1 = c0 ^ c2.rotate_left(1);
            let d2 = c1 ^ c3.rotate_left(1);
            let d3 = c2 ^ c4.rotate_left(1);
            let d4 = c3 ^ c0.rotate_left(1);

            let mut y = 0usize;
            while y < 25 {
                a[y] ^= d0;
                a[y + 1] ^= d1;
                a[y + 2] ^= d2;
                a[y + 3] ^= d3;
                a[y + 4] ^= d4;
                y += 5;
            }

            let mut cur = a[1];
            let mut t = 0usize;
            while t < 24 {
                let dst = KECCAK_PI[t];
                let tmp = a[dst];
                a[dst] = cur.rotate_left(KECCAK_ROT[t]);
                cur = tmp;
                t += 1;
            }

            y = 0;
            while y < 25 {
                let r0 = a[y];
                let r1 = a[y + 1];
                let r2 = a[y + 2];
                let r3 = a[y + 3];
                let r4 = a[y + 4];
                a[y] = r0 ^ ((!r1) & r2);
                a[y + 1] = r1 ^ ((!r2) & r3);
                a[y + 2] = r2 ^ ((!r3) & r4);
                a[y + 3] = r3 ^ ((!r4) & r0);
                a[y + 4] = r4 ^ ((!r0) & r1);
                y += 5;
            }

            a[0] ^= KECCAK_RC[round];
            round += 1;
        }
    }

    pub fn update(&mut self, mut data: &[u8]) {
        while !data.is_empty() && (self.pos & 7) != 0 {
            self.state[self.pos >> 3] ^= u64::from(data[0]) << ((self.pos & 7) * 8);
            self.pos += 1;
            data = &data[1..];
            if self.pos == Self::RATE {
                Self::keccak_f1600(&mut self.state);
                self.pos = 0;
            }
        }
        while data.len() >= 8 {
            let w = u64::from_le_bytes([
                data[0], data[1], data[2], data[3], data[4], data[5], data[6], data[7],
            ]);
            self.state[self.pos >> 3] ^= w;
            self.pos += 8;
            data = &data[8..];
            if self.pos == Self::RATE {
                Self::keccak_f1600(&mut self.state);
                self.pos = 0;
            }
        }
        for &byte in data {
            self.state[self.pos >> 3] ^= u64::from(byte) << ((self.pos & 7) * 8);
            self.pos += 1;
            if self.pos == Self::RATE {
                Self::keccak_f1600(&mut self.state);
                self.pos = 0;
            }
        }
    }

    pub fn finalize(mut self) -> [u8; 64] {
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

pub fn hv2_tagged(tag: &[u8], payload: &[u8]) -> [u8; 128] {
    let mut s1 = Sha512::new();
    s1.update(tag);
    s1.update(payload);
    let d1 = s1.finalize();

    let mut s2 = Sha3_512::new();
    s2.update(tag);
    s2.update(payload);
    let d2 = s2.finalize();

    let mut out = [0u8; 128];
    out[..64].copy_from_slice(&d1);
    out[64..].copy_from_slice(&d2);
    out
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

pub fn hex_to_bytes(hex: &str) -> Option<Vec<u8>> {
    let b = hex.as_bytes();
    if b.len() % 2 != 0 {
        return None;
    }
    let mut out = Vec::with_capacity(b.len() / 2);
    let mut i = 0;
    while i < b.len() {
        let hi = hex_nibble(b[i])?;
        let lo = hex_nibble(b[i + 1])?;
        out.push((hi << 4) | lo);
        i += 2;
    }
    Some(out)
}

pub fn hex_to_digest128(hex: &str) -> Option<[u8; 128]> {
    if hex.len() != 256 {
        return None;
    }
    let v = hex_to_bytes(hex)?;
    if v.len() != 128 {
        return None;
    }
    let mut out = [0u8; 128];
    out.copy_from_slice(&v);
    Some(out)
}

#[inline]
fn hex_nibble(c: u8) -> Option<u8> {
    match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        _ => None,
    }
}
