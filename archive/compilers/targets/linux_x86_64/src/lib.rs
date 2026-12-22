#![forbid(unsafe_code)]

//! Stage 6 `PR-61` Step 2: Zero-`libc` static ELF64 `linux_x86_64` backend
//! (`archive/compilers/targets/linux_x86_64/`, external ID block `0x303D_0xxx`).
//!
//! Guarantees:
//! - `#![forbid(unsafe_code)]`, zero `.unwrap()`, `.expect()`, or `panic!` in `src/`.
//! - Parses pinned Category-2 specs `specs/targets/linux_x86_64/{isa.hol,syscalls.hol}`
//!   via `holw_sdk::v2::parse_hol_v2` and emits strictly the 58 baseline `x86_64-v1` +
//!   SSE2 instructions and 20 Linux `x86_64` syscalls.
//! - Emits deterministic static `ET_EXEC` ELF64 (`e_machine = 0x3E`, base `0x400000`,
//!   `p_align = 0x1000`, `e_shnum = 0`, 3 W^X `PT_LOAD` segments `R`/`RX`/`RW` + NX
//!   `PT_GNU_STACK`, zero `PT_INTERP`/`PT_DYNAMIC`, zero timestamps/UUIDs).
//! - `_start` installs `rt_sigaction(SIGPIPE=13, SIG_IGN=1)`, aligns `RSP` 16B, executes
//!   the compiled payload, and terminates via `exit_group(231)`.
//! - Emits canonical `WRELA-V2-NATIVE-BIN\0` and `WRELA-V2-CONFORM\0` dual-family digests.

pub mod ct_durability;
pub mod elf;
pub mod interp;
pub mod isa;
pub mod machines;
pub mod spec;

use std::fmt;

/// Exclusive `0x07` external ID sub-block reserved for `linux_x86_64` backend (Lock 3 §1.1).
pub const _TARGET_LINUX_X86_64_ID_RANGE: (u32, u32) = (0x303D_0000, 0x303D_0FFF);

/// Canonical target identifier for `linux_x86_64` (Lock 3 §1.2).
pub const TARGET_ID_LINUX_X86_64: u16 = 0x0002;
/// Canonical container format identifier for ELF64 (Lock 3 §1.2).
pub const FORMAT_ID_ELF64: u8 = 1;

/// Lock 3 §1.3 dual-family domain tag for native binary identity.
pub const TAG_V2_NATIVE_BIN: &[u8] = b"WRELA-V2-NATIVE-BIN\0";
/// Lock 3 §1.3 dual-family domain tag for differential conformance transcripts.
pub const TAG_V2_CONFORM: &[u8] = b"WRELA-V2-CONFORM\0";
/// Lock 3 §1.3 dual-family domain tag for `PosixDisk` hash-chained records.
pub const TAG_V2_DISK_BLK: &[u8] = b"WRELA-V2-DISK-BLK\0";

/// `0x303D_0xxx` external IDs for `linux_x86_64` lowering/encoding metadata.
pub const C_X64_TARGET_DESC: u32 = 0x303D_0001;
pub const C_X64_ELF64_LAYOUT: u32 = 0x303D_0002;
pub const C_X64_START_PROLOGUE: u32 = 0x303D_0003;
pub const C_X64_DIV_GUARD_LAW: u32 = 0x303D_0004;
pub const C_X64_DUP3_GUARD_LAW: u32 = 0x303D_0005;
pub const C_X64_DURABLE_PROTOCOL: u32 = 0x303D_0006;

/// Unified non-panicking error type for the `linux_x86_64` backend.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetError {
    Spec(String),
    Encode(String),
    Decode { offset: usize, message: String },
    Elf(String),
    Interp(String),
    CtViolation { pc: usize, reason: String },
    DurabilityViolation(String),
    Io(String),
}

impl fmt::Display for TargetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Spec(s) => write!(f, "x86_64 spec error: {s}"),
            Self::Encode(s) => write!(f, "x86_64 encode error: {s}"),
            Self::Decode { offset, message } => {
                write!(f, "x86_64 decode error at +{offset}: {message}")
            }
            Self::Elf(s) => write!(f, "ELF64 error: {s}"),
            Self::Interp(s) => write!(f, "x86_64 interp error: {s}"),
            Self::CtViolation { pc, reason } => {
                write!(f, "constant-time violation at +{pc}: {reason}")
            }
            Self::DurabilityViolation(s) => write!(f, "PosixDisk durability violation: {s}"),
            Self::Io(s) => write!(f, "I/O error: {s}"),
        }
    }
}

impl std::error::Error for TargetError {}
