#![forbid(unsafe_code)]

//! Stage 6 `PR-62` Step 2: Zero-`libc` static ELF64 `linux_arm64` backend
//! (`0x303D_1xxx`, Lock 3 §1.1, §3.4–§3.6).
//!
//! - Parses & cryptographically pin-verifies `specs/targets/linux_arm64/{isa.hol,syscalls.hol}`
//! - Emits strictly the 58 baseline ARMv8.0-A + NEON instructions with global `x18` reservation
//! - Emits explicit `CBZ -> BRK` and `INT64_MIN / -1 -> BRK` trap guards for `UDIV`/`SDIV`
//! - Emits deterministic zero-`libc` static `ET_EXEC` ELF64 (`EM_AARCH64=0xB7`, `p_align=0x10000`,
//!   3 W^X `PT_LOAD`s + NX `PT_GNU_STACK`, zero `PT_INTERP`/`PT_DYNAMIC`)
//! - Installs `rt_sigaction(SIGPIPE=13, SIG_IGN=1)` in `_start`, guards `dup3(oldfd != newfd)`,
//!   and implements full `PosixDisk` durability (`openat -> write -> fsync(tmp) -> close -> renameat -> fsync(dir)`)
//! - Runs 10,000 differential conformance tests LIVE via `qemu-aarch64` (or native `aarch64`).
//!
//! Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!`.

pub mod diff_suite;
pub mod elf64;
pub mod isa;
pub mod lower;
pub mod runner;
pub mod runtime;
pub mod semantics;
pub mod spec_loader;

pub use diff_suite::{
    run_differential_suite, DiffError, DiffSummary, DEFAULT_DIFF_CASES, DEFAULT_DIFF_SEED,
};
pub use elf64::{
    compute_data_vaddr, compute_native_bin_digest, emit_static_elf64_arm64, validate_elf64_arm64,
    Elf64Image, ElfError, ELF64_BASE_VADDR, ELF64_PAGE_ALIGN, ELF64_RODATA_VADDR, ELF64_TEXT_OFFSET,
    ELF64_TEXT_VADDR, EM_AARCH64, ET_EXEC, PF_R, PF_W, PF_X, PT_DYNAMIC, PT_GNU_STACK, PT_INTERP,
    PT_LOAD, TAG_NATIVE_BIN,
};
pub use isa::{Arm64Asm, Arm64Error, Arm64RegAlloc, Cond, Label, Reg, VReg};
pub use lower::{
    compile_ct_arx_kernel, compile_ct_leaky_binary, compile_durable_store_machine,
    compile_guarded_div_binary, compile_seats_machine, compile_simple_mul_add,
    compile_store_machine, eval_ct_arx_reference, eval_seats_reference, eval_store_reference,
    words_to_le_bytes, CompileError, CompiledArm64Binary, CtLeakKind, SeatsOp, StoreOp,
};
pub use runner::{run_arm64_elf, ExecMode, RunOutcome, RunnerError};
pub use runtime::{
    emit_clone_sigchld, emit_dup3_guarded, emit_exit_group_imm, emit_exit_group_reg,
    emit_posix_disk_atomic_write, emit_start_sigpipe_ign, emit_write_stdout, AT_FDCWD_I64,
    O_CREAT, O_DIRECTORY_ARM64, O_RDONLY, O_TRUNC, O_WRONLY, SIGCHLD, SIGPIPE, SIGSET_SIZE,
    SIG_IGN,
};
pub use semantics::{
    compute_conform_digest, eval_ref_words, Arm64RefState, Nzcv, SemError, TAG_CONFORM,
};
pub use spec_loader::{
    word_touches_x18, IsaSpecRow, LinuxArm64Spec, SpecError, SyscallSpecRow, ARM64_MNEMONICS,
    EXPECTED_ISA_ROW_COUNT, EXPECTED_SYSCALL_ROW_COUNT, FORMAT_ID_ELF64,
    LINUX_ARM64_COMPILER_ID_RANGE, RESERVED_REG_X18, RF_IS_COND_BRANCH, RF_IS_INDIRECT_CF,
    RF_IS_MEM, RF_IS_SYSCALL, RF_IS_TRAP, RF_IS_VARLAT, RF_READS_FLAGS, RF_WRITES_FLAGS,
    TARGET_ID_LINUX_ARM64,
};
