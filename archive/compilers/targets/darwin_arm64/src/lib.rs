#![forbid(unsafe_code)]

//! Stage 6 `PR-64` Step 2: Standalone `darwin_arm64` Mach-O 64-bit backend,
//! Tier-D offline structural/ISA/ABI/durability validator, and `WK6C`
//! `CheckerForge` checker (`K_darwin_arm64_lower`, `target_id = 0x0004`).
//!
//! - Exclusive ID block: `0x303D_2000..=0x303D_2FFF` (Lock 3 §1.1 & §5.1).
//! - Parses `specs/targets/linux_arm64/isa.hol` (`0x3036_xxxx`) and
//!   `specs/targets/darwin_arm64/abi.hol` (`0x3037_xxxx`) with `v2:sha512+sha3_512`
//!   pin verification.
//! - Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!` in `src/`.

pub mod arm64_enc;
pub mod checker;
pub mod lower;
pub mod macho;
pub mod spec;
pub mod validator;

use holw_sdk::v2::{hv2_tagged, Digest128};

/// Locked Stage 6 ID range for `wrela-target-darwin-arm64` (Lock 3 §1.1).
pub const _DARWIN_ARM64_ID_RANGE: (u32, u32) = (0x303D_2000, 0x303D_2FFF);

/// Canonical `target_id` for `darwin_arm64` (Lock 3 §1.2).
pub const TARGET_ID_DARWIN_ARM64: u16 = 0x0004;

/// Canonical `format_id` for Mach-O 64-bit executables (Lock 3 §1.2).
pub const FORMAT_ID_MACHO64: u8 = 2;

/// Canonical Stage 6 native binary domain tag (Lock 3 §1.3, 20 bytes incl. NUL).
pub const TAG_V2_NATIVE_BIN: &[u8] = b"WRELA-V2-NATIVE-BIN\0";

/// Computes the canonical Lock 3 §1.3 `WRELA-V2-NATIVE-BIN\0` dual-family
/// (`v2:sha512+sha3_512`) digest for a `darwin_arm64` Mach-O 64-bit image:
/// `le16(0x0004) || u8(2) || u8(0) || le64(image.len()) || image`.
pub fn native_bin_digest(image: &[u8]) -> Digest128 {
    let mut payload = Vec::with_capacity(12 + image.len());
    payload.extend_from_slice(&TARGET_ID_DARWIN_ARM64.to_le_bytes());
    payload.push(FORMAT_ID_MACHO64);
    payload.push(0u8);
    payload.extend_from_slice(&(image.len() as u64).to_le_bytes());
    payload.extend_from_slice(image);
    hv2_tagged(TAG_V2_NATIVE_BIN, &payload)
}
