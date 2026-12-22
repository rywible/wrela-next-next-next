//! Lock 3 §3.6 `WK6C` certificate encoder/decoder and canonical `linux_x86_64` corpus cases
//! (`Seats`, `Store`, `ArxCrypto`, `DurableStore`) for `K_x86_64_eval`.

use target_linux_x86_64::elf::{validate_elf64, BuiltElf64};
use target_linux_x86_64::isa::{decode_all, Reg};
use target_linux_x86_64::machines::{
    build_ct_arx_elf64, build_durable_store_elf64, build_seats_elf64, build_store_elf64,
};
use target_linux_x86_64::TARGET_ID_LINUX_X86_64;

/// Lock 3 §3.6 `WK6C` magic bytes (`0x4336_4B57` LE).
pub const WK6C_MAGIC: [u8; 4] = *b"WK6C";
pub const WK6C_MAGIC_U32: u32 = u32::from_le_bytes(WK6C_MAGIC);
pub const WK6C_HEADER_LEN: usize = 36;
pub const WK6C_MAX_BLOCKS: u32 = 65_536;

/// Lock 3 §3.6 `cert_kind` values.
pub const CERT_KIND_EVAL_TRACE: u16 = 1;
pub const CERT_KIND_LOWER_SIM: u16 = 2;
pub const CERT_KIND_CT_TAINT: u16 = 3;
pub const CERT_KIND_CONTAINER_ABI: u16 = 4;

/// Deterministic 64-bit FNV-1a offset basis and prime (identical inside `K_x86_64_eval` `ChkISA`).
pub const FNV1A_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
pub const FNV1A_PRIME: u64 = 0x0000_0100_0000_01b3;

/// Computes the exact 64-bit FNV-1a checksum over `bytes`, matching the `ChkISA` loop bit-for-bit.
pub fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h = FNV1A_OFFSET;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(FNV1A_PRIME);
    }
    h
}

/// Decoded/structured `WK6C` certificate (Lock 3 §3.6).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Wk6cCert {
    pub target_id: u16,
    pub cert_kind: u16,
    pub n_blocks: u32,
    pub img: Vec<u8>,
    /// `[0..8)`: `le64(fnv1a_64(&img))`; `[8..)`: dense `op_id` (`0..=57`) per decoded `.text` instruction.
    pub block_map: Vec<u8>,
    /// `[0..4)`: initial 32-bit `CtTaintState::to_mask()` (bit `r` = secret GP reg `r`, bit 16 = flags, bit 17 = heap).
    pub taint_fixpoint: Vec<u8>,
}

impl Wk6cCert {
    /// Serializes this `WK6C` certificate into exact Lock 3 §3.6 wire bytes.
    pub fn encode(&self) -> Vec<u8> {
        let img_off = WK6C_HEADER_LEN as u32;
        let img_len = self.img.len() as u32;
        let map_off = img_off.saturating_add(img_len);
        let map_len = self.block_map.len() as u32;
        let taint_off = map_off.saturating_add(map_len);
        let taint_len = self.taint_fixpoint.len() as u32;

        let mut out = Vec::with_capacity(
            WK6C_HEADER_LEN + self.img.len() + self.block_map.len() + self.taint_fixpoint.len(),
        );
        out.extend_from_slice(&WK6C_MAGIC);
        out.extend_from_slice(&self.target_id.to_le_bytes());
        out.extend_from_slice(&self.cert_kind.to_le_bytes());
        out.extend_from_slice(&self.n_blocks.to_le_bytes());
        out.extend_from_slice(&img_off.to_le_bytes());
        out.extend_from_slice(&img_len.to_le_bytes());
        out.extend_from_slice(&map_off.to_le_bytes());
        out.extend_from_slice(&map_len.to_le_bytes());
        out.extend_from_slice(&taint_off.to_le_bytes());
        out.extend_from_slice(&taint_len.to_le_bytes());
        out.extend_from_slice(&self.img);
        out.extend_from_slice(&self.block_map);
        out.extend_from_slice(&self.taint_fixpoint);
        out
    }

    /// Builds a valid `WK6C` certificate directly from a static `linux_x86_64` ELF64 image.
    pub fn from_elf64(
        img: &[u8],
        cert_kind: u16,
        init_secret_mask: u32,
    ) -> Result<Self, String> {
        let layout = validate_elf64(img).map_err(|e| format!("validate_elf64: {e}"))?;
        let text = img
            .get(layout.text_off..layout.text_off + layout.text_len)
            .ok_or_else(|| "text slice OOB".to_string())?;
        let decoded = decode_all(text).map_err(|e| format!("decode_all: {e}"))?;

        let img_hash = fnv1a_64(img);
        let mut block_map = Vec::with_capacity(8 + decoded.len());
        block_map.extend_from_slice(&img_hash.to_le_bytes());
        for d in &decoded {
            block_map.push(d.instr.op_id() as u8);
        }

        let taint_fixpoint = init_secret_mask.to_le_bytes().to_vec();
        Ok(Self {
            target_id: TARGET_ID_LINUX_X86_64,
            cert_kind,
            n_blocks: decoded.len() as u32,
            img: img.to_vec(),
            block_map,
            taint_fixpoint,
        })
    }

    /// Builds a raw `WK6C` certificate from an arbitrary (possibly negative-control) image
    /// and pre-populated `op_ids` list (used for testing negative controls cleanly!).
    pub fn from_raw_parts(
        img: Vec<u8>,
        cert_kind: u16,
        op_ids: &[u8],
        init_secret_mask: u32,
    ) -> Self {
        let img_hash = fnv1a_64(&img);
        let mut block_map = Vec::with_capacity(8 + op_ids.len());
        block_map.extend_from_slice(&img_hash.to_le_bytes());
        block_map.extend_from_slice(op_ids);
        Self {
            target_id: TARGET_ID_LINUX_X86_64,
            cert_kind,
            n_blocks: op_ids.len() as u32,
            img,
            block_map,
            taint_fixpoint: init_secret_mask.to_le_bytes().to_vec(),
        }
    }
}

/// One canonical `linux_x86_64` verification corpus case checked by `K_x86_64_eval`.
#[derive(Debug, Clone)]
pub struct X64CorpusCase {
    pub name: &'static str,
    pub cert_kind: u16,
    pub elf: BuiltElf64,
    pub cert: Wk6cCert,
    pub cert_bytes: Vec<u8>,
    pub img_hash: u64,
    pub img_len: u64,
    /// Number of `0x07` `C_NAT_REC` trace fold steps in `C_X64_CERT_VERIFIED`.
    pub fold_steps: u64,
    /// Deterministic `0x07` fold output computed over `(cert_kind, img_len, img_hash)`.
    pub expected_fold: u64,
}

/// Exact `0x07` reference fold matching `C_X64_FOLD` (`(acc * 3 + seed + 1) mod 65521`).
pub const X64_FOLD_MOD: u64 = 65_521;

pub fn eval_x64_fold(steps: u64, seed: u64) -> u64 {
    let mut acc = seed % X64_FOLD_MOD;
    for _ in 0..steps {
        acc = (acc * 3 + (seed % X64_FOLD_MOD) + 1) % X64_FOLD_MOD;
    }
    acc
}

/// Builds the 4 canonical `linux_x86_64` corpus cases covering all 4 `WK6C` `cert_kind`s:
/// 1. `seats_eval` (`EVAL_TRACE = 1`)
/// 2. `store_lower` (`LOWER_SIM = 2`)
/// 3. `arx_ct` (`CT_TAINT = 3`, secret `RDI`/`RSI` with stack spills + `CMOVcc`)
/// 4. `durable_store` (`CONTAINER_ABI = 4`, full `PosixDisk` durability syscall sequence)
pub fn build_x64_corpus() -> Result<Vec<X64CorpusCase>, String> {
    let specs_list: [(&'static str, u16, BuiltElf64, u32, u64); 4] = [
        (
            "seats_eval",
            CERT_KIND_EVAL_TRACE,
            build_seats_elf64().map_err(|e| format!("Seats: {e}"))?,
            0,
            24,
        ),
        (
            "store_lower",
            CERT_KIND_LOWER_SIM,
            build_store_elf64().map_err(|e| format!("Store: {e}"))?,
            0,
            24,
        ),
        (
            "arx_ct",
            CERT_KIND_CT_TAINT,
            build_ct_arx_elf64().map_err(|e| format!("ArxCrypto: {e}"))?,
            (1u32 << Reg::Rdi.idx()) | (1u32 << Reg::Rsi.idx()),
            24,
        ),
        (
            "durable_store",
            CERT_KIND_CONTAINER_ABI,
            build_durable_store_elf64(b"wrela-stage6-durable-state-v1")
                .map_err(|e| format!("DurableStore: {e}"))?,
            0,
            24,
        ),
    ];

    let mut out = Vec::with_capacity(specs_list.len());
    for (name, cert_kind, elf, secret_mask, fold_steps) in specs_list {
        let cert = Wk6cCert::from_elf64(&elf.bytes, cert_kind, secret_mask)?;
        let cert_bytes = cert.encode();
        let img_hash = fnv1a_64(&elf.bytes);
        let img_len = elf.bytes.len() as u64;
        let seed = (u64::from(cert_kind) + img_len + (img_hash & 0xFFFF)) % X64_FOLD_MOD;
        let expected_fold = eval_x64_fold(fold_steps, seed);
        out.push(X64CorpusCase {
            name,
            cert_kind,
            elf,
            cert,
            cert_bytes,
            img_hash,
            img_len,
            fold_steps,
            expected_fold,
        });
    }
    Ok(out)
}
