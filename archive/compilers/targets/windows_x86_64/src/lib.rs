#![forbid(unsafe_code)]

//! Stage 6 `PR-64` Step 2: Standalone `windows_x86_64` PE32+ backend,
//! Tier-D offline structural/ISA/ABI/durability validator, and `WK6C`
//! `CheckerForge` checker (`K_windows_x86_64_lower`, `target_id = 0x0005`).
//!
//! - Exclusive ID block: `0x303D_3000..=0x303D_3FFF` (Lock 3 §1.1 & §5.1).
//! - Parses `specs/targets/linux_x86_64/isa.hol` (`0x3035_xxxx`) and
//!   `specs/targets/windows_x86_64/abi.hol` (`0x3038_xxxx`) with `v2:sha512+sha3_512`
//!   pin verification.
//! - Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!` in `src/`.

pub mod checker;
pub mod lower;
pub mod pe32plus;
pub mod spec;
pub mod validator;
pub mod x64_enc;

use holw_sdk::v2::{hv2_tagged, Digest128};

/// Locked Stage 6 ID range for `wrela-target-windows-x86-64` (Lock 3 §1.1).
pub const _WINDOWS_X86_64_ID_RANGE: (u32, u32) = (0x303D_3000, 0x303D_3FFF);

/// Canonical `target_id` for `windows_x86_64` (Lock 3 §1.2).
pub const TARGET_ID_WINDOWS_X86_64: u16 = 0x0005;

/// Canonical `format_id` for PE32+ executables (Lock 3 §1.2).
pub const FORMAT_ID_PE32PLUS: u8 = 3;

/// Canonical Stage 6 native binary domain tag (Lock 3 §1.3, 20 bytes incl. NUL).
pub const TAG_V2_NATIVE_BIN: &[u8] = b"WRELA-V2-NATIVE-BIN\0";

/// Computes the canonical Lock 3 §1.3 `WRELA-V2-NATIVE-BIN\0` dual-family
/// (`v2:sha512+sha3_512`) digest for a `windows_x86_64` PE32+ image:
/// `le16(0x0005) || u8(3) || u8(0) || le64(image.len()) || image`.
pub fn native_bin_digest(image: &[u8]) -> Digest128 {
    let mut payload = Vec::with_capacity(12 + image.len());
    payload.extend_from_slice(&TARGET_ID_WINDOWS_X86_64.to_le_bytes());
    payload.push(FORMAT_ID_PE32PLUS);
    payload.push(0u8);
    payload.extend_from_slice(&(image.len() as u64).to_le_bytes());
    payload.extend_from_slice(image);
    hv2_tagged(TAG_V2_NATIVE_BIN, &payload)
}
