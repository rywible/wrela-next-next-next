#![forbid(unsafe_code)]

//! Lock 3 §3.6 `WK6C` certificate wire format for `K_arm64_eval`
//! (`target_id = 0x0003`, `cert_kind ∈ {1, 2, 3, 4}`).
//!
//! Wire layout (`cert_bytes` at `vm_mem[136 + claim_len ..]`):
//! ```text
//! [0..4)    magic = "WK6C" (0x43364B57 LE)
//! [4..6)    le16 target_id = 0x0003
//! [6..8)    le16 cert_kind (1=EVAL_TRACE, 2=LOWER_SIM, 3=CT_TAINT, 4=CONTAINER_ABI)
//! [8..12)   le32 n_blocks (<= 65536)
//! [12..16)  le32 img_off     [16..20) le32 img_len
//! [20..24)  le32 map_off     [24..28) le32 map_len
//! [28..32)  le32 taint_off   [32..36) le32 taint_len
//! [36..)    img || block_map || taint_fixpoint
//! ```
//!
//! `block_map` layout:
//! - `[0..4)`   `le32 flags` (`bit0=require_div_guards`, `bit1=require_durability`, `bit2=require_ct`)
//! - `[4..8)`   `le32 code_start_off_in_img` (must match LOAD 1 `p_offset`)
//! - `[8..12)`  `le32 code_len_bytes` (must match LOAD 1 `p_filesz`)
//! - `[12..16)` `le32 reserved (0)`
//! - `[16..24)` `le64 img_mix_a` (full-image rolling checksum A)
//! - `[24..32)` `le64 img_mix_b` (full-image rolling checksum B)
//! - `[32..)`   `n_blocks` records × 16 bytes: `(le32 pc_off, le32 len_bytes, le32 ir_block_id, le32 exit_tag)`
//!
//! `taint_fixpoint` layout (24 bytes):
//! - `[0..4)`   `le32 init_reg_secret_mask` (bits 0..30; bit 31 forced Public)
//! - `[4..8)`   `le32 init_stack_secret_mask`
//! - `[8..12)`  `le32 ct_slice_start_off` (byte offset inside `.text`)
//! - `[12..16)` `le32 ct_slice_len_bytes` (multiple of 4)
//! - `[16..20)` `le32 expected_final_reg_mask`
//! - `[20..24)` `le32 expected_flags_heap`
//!
//! Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!`.

pub use target_linux_arm64::TARGET_ID_LINUX_ARM64;
use target_linux_arm64::CompiledArm64Binary;

pub const WK6C_MAGIC: [u8; 4] = *b"WK6C";
pub const WK6C_MAGIC_U32: u32 = 0x4336_4B57;
pub const WK6C_HEADER_LEN: usize = 36;
pub const WK6C_MAX_BLOCKS: u32 = 65_536;

pub const CERT_KIND_EVAL_TRACE: u16 = 1;
pub const CERT_KIND_LOWER_SIM: u16 = 2;
pub const CERT_KIND_CT_TAINT: u16 = 3;
pub const CERT_KIND_CONTAINER_ABI: u16 = 4;

pub const MAP_FLAG_REQUIRE_DIV_GUARDS: u32 = 0x01;
pub const MAP_FLAG_REQUIRE_DURABILITY: u32 = 0x02;
pub const MAP_FLAG_REQUIRE_CT: u32 = 0x04;

pub const BLOCK_MAP_HEADER_LEN: usize = 32;
pub const BLOCK_REC_LEN: usize = 16;
pub const TAINT_FIXPOINT_LEN: usize = 24;

/// Dual 64-bit deterministic mixing digest matching the exact `ChkISA` loop in `K_arm64_eval`:
/// - `acc_a = (acc_a ^ byte) * 0x100000001b3` (FNV-1a 64-bit, init `0xcbf29ce484222325`)
/// - `acc_b = (acc_b * 131 + byte + 1)` (polynomial rolling hash 64-bit, init `0x5752454c41363203`)
///
/// Computed in 100% pure unsigned 64-bit `ChkISA` arithmetic (`XOR`, `MUL`, `ADD`) so
/// `K_arm64_eval` hashes every single byte of `img` in `O(img_len)` and rejects any 1-byte tamper!
pub const MIX_A_INIT: u64 = 0xCBF2_9CE4_8422_2325;
pub const MIX_A_PRIME: u64 = 0x0000_0100_0000_01B3;
pub const MIX_B_INIT: u64 = 0x5752_454C_4136_3203;
pub const MIX_B_MULT: u64 = 131;

/// Computes `(mix_a, mix_b)` over `bytes` using the exact `ChkISA` byte-mixing loop.
pub fn compute_img_mix_digest(bytes: &[u8]) -> (u64, u64) {
    let mut a = MIX_A_INIT;
    let mut b = MIX_B_INIT;
    for &byte in bytes {
        let bv = u64::from(byte);
        a = (a ^ bv).wrapping_mul(MIX_A_PRIME);
        b = b.wrapping_mul(MIX_B_MULT).wrapping_add(bv).wrapping_add(1);
    }
    (a, b)
}

/// One basic-block refinement record inside `block_map`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Wk6cBlockRec {
    pub pc_off: u32,
    pub len_bytes: u32,
    pub ir_block_id: u32,
    pub exit_tag: u32,
}

/// Complete structured `WK6C` certificate input before wire serialization.
#[derive(Debug, Clone)]
pub struct Wk6cCertSpec {
    pub cert_kind: u16,
    pub flags: u32,
    pub img: Vec<u8>,
    pub code_start_off: u32,
    pub code_len_bytes: u32,
    pub blocks: Vec<Wk6cBlockRec>,
    pub init_reg_secret_mask: u32,
    pub init_stack_secret_mask: u32,
    pub ct_slice_start_off: u32,
    pub ct_slice_len_bytes: u32,
}

impl Wk6cCertSpec {
    /// Builds a valid `WK6C` certificate specification from a compiled `target-linux-arm64` binary.
    pub fn from_compiled(bin: &CompiledArm64Binary, cert_kind: u16) -> Self {
        let mut flags = 0u32;
        if bin.require_div_guards {
            flags |= MAP_FLAG_REQUIRE_DIV_GUARDS;
        }
        if bin.require_durability {
            flags |= MAP_FLAG_REQUIRE_DURABILITY;
        }
        if bin.ct_slice.is_some() || cert_kind == CERT_KIND_CT_TAINT {
            flags |= MAP_FLAG_REQUIRE_CT;
        }
        let code_start_off = bin.image.text_offset as u32;
        let code_len_bytes = bin.image.text_len as u32;
        let (ct_slice_start_off, ct_slice_len_bytes) = bin.ct_slice.unwrap_or((0, 0));

        // Partition `.text` into basic-block witness records (one block covering the entry sequence)
        let blocks = vec![Wk6cBlockRec {
            pc_off: 0,
            len_bytes: code_len_bytes,
            ir_block_id: 0,
            exit_tag: 1,
        }];

        Self {
            cert_kind,
            flags,
            img: bin.image.bytes.clone(),
            code_start_off,
            code_len_bytes,
            blocks,
            init_reg_secret_mask: bin.ct_init_secret_mask,
            init_stack_secret_mask: 0,
            ct_slice_start_off,
            ct_slice_len_bytes,
        }
    }

    /// Serializes into canonical Lock 3 §3.6 `WK6C` wire bytes and returns `(cert_bytes, mix_a, mix_b)`.
    pub fn encode(&self) -> (Vec<u8>, u64, u64) {
        let (mix_a, mix_b) = compute_img_mix_digest(&self.img);
        let n_blocks = self.blocks.len() as u32;
        let img_off = WK6C_HEADER_LEN as u32;
        let img_len = self.img.len() as u32;
        let map_off = img_off + img_len;
        let map_len = (BLOCK_MAP_HEADER_LEN + self.blocks.len() * BLOCK_REC_LEN) as u32;
        let taint_off = map_off + map_len;
        let taint_len = TAINT_FIXPOINT_LEN as u32;

        let total = (taint_off + taint_len) as usize;
        let mut out = Vec::with_capacity(total);

        // 36-byte WK6C header
        out.extend_from_slice(&WK6C_MAGIC);
        out.extend_from_slice(&TARGET_ID_LINUX_ARM64.to_le_bytes());
        out.extend_from_slice(&self.cert_kind.to_le_bytes());
        out.extend_from_slice(&n_blocks.to_le_bytes());
        out.extend_from_slice(&img_off.to_le_bytes());
        out.extend_from_slice(&img_len.to_le_bytes());
        out.extend_from_slice(&map_off.to_le_bytes());
        out.extend_from_slice(&map_len.to_le_bytes());
        out.extend_from_slice(&taint_off.to_le_bytes());
        out.extend_from_slice(&taint_len.to_le_bytes());

        // `img` slice
        out.extend_from_slice(&self.img);

        // `block_map` slice
        out.extend_from_slice(&self.flags.to_le_bytes());
        out.extend_from_slice(&self.code_start_off.to_le_bytes());
        out.extend_from_slice(&self.code_len_bytes.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&mix_a.to_le_bytes());
        out.extend_from_slice(&mix_b.to_le_bytes());
        for blk in &self.blocks {
            out.extend_from_slice(&blk.pc_off.to_le_bytes());
            out.extend_from_slice(&blk.len_bytes.to_le_bytes());
            out.extend_from_slice(&blk.ir_block_id.to_le_bytes());
            out.extend_from_slice(&blk.exit_tag.to_le_bytes());
        }

        // `taint_fixpoint` slice (24 bytes)
        out.extend_from_slice(&self.init_reg_secret_mask.to_le_bytes());
        out.extend_from_slice(&self.init_stack_secret_mask.to_le_bytes());
        out.extend_from_slice(&self.ct_slice_start_off.to_le_bytes());
        out.extend_from_slice(&self.ct_slice_len_bytes.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());

        (out, mix_a, mix_b)
    }
}

/// Extracts `(text_file_offset, text_len_bytes)` from a static ELF64 image's `Phdr[1]` (RX `.text`).
pub fn find_text_section_bounds(elf: &[u8]) -> Result<(usize, usize), String> {
    if elf.len() < 64 + 2 * 56 {
        return Err("ELF64 too small for Phdr[1]".into());
    }
    let ph1 = 64 + 56;
    let p_off = u64::from_le_bytes([
        elf[ph1 + 8],
        elf[ph1 + 9],
        elf[ph1 + 10],
        elf[ph1 + 11],
        elf[ph1 + 12],
        elf[ph1 + 13],
        elf[ph1 + 14],
        elf[ph1 + 15],
    ]) as usize;
    let p_filesz = u64::from_le_bytes([
        elf[ph1 + 32],
        elf[ph1 + 33],
        elf[ph1 + 34],
        elf[ph1 + 35],
        elf[ph1 + 36],
        elf[ph1 + 37],
        elf[ph1 + 38],
        elf[ph1 + 39],
    ]) as usize;
    if p_off.saturating_add(p_filesz) > elf.len() {
        return Err("ELF64 Phdr[1] out of bounds".into());
    }
    Ok((p_off, p_filesz))
}
