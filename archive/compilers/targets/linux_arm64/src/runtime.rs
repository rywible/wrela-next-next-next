#![forbid(unsafe_code)]

//! Zero-`libc` Linux ARM64 `_start` runtime & `PosixDisk` durability syscall
//! emitters (Lock 3 §3.5–§3.6).
//!
//! All syscall numbers are resolved from `specs/targets/linux_arm64/syscalls.hol`:
//! - `_start` aligns `SP` (16B) and installs `rt_sigaction(SIGPIPE=13, SIG_IGN=1)` (nr `134`)
//! - `dup3` (nr `24`) is guarded with `oldfd != newfd` (preventing `-EINVAL`)
//! - `clone(SIGCHLD)` (nr `220`) spawns child processes without `CLONE_VM` stack hazards
//! - `PosixDisk` atomic write: `openat(56) -> write(64) -> fsync(82) -> close(57) -> renameat(38) -> fsync(dir=82) -> close(57)`
//! - Terminates via `exit_group` (nr `94`).
//!
//! Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!`.

use crate::isa::{
    enc_add_imm_64, enc_mov_reg_64, enc_movz_64, enc_str_x_uimm, enc_sub_imm_64, enc_subs_imm_64,
    enc_subs_reg_64, enc_svc_0, Arm64Asm, Arm64Error, Cond, Reg,
};
use crate::spec_loader::LinuxArm64Spec;

/// Linux AArch64 `fcntl.h` / `signal.h` / `sched.h` constants pinned by `syscalls.hol`.
pub const AT_FDCWD_I64: i64 = -100;
pub const O_RDONLY: u64 = 0x0000;
pub const O_WRONLY: u64 = 0x0001;
pub const O_CREAT: u64 = 0x0040;
pub const O_TRUNC: u64 = 0x0200;
/// AArch64-specific `O_DIRECTORY = 040000` (`0x4000`, distinct from x86_64's `0x10000`!).
pub const O_DIRECTORY_ARM64: u64 = 0x4000;
pub const SIGPIPE: u64 = 13;
pub const SIG_IGN: u64 = 1;
pub const SIGSET_SIZE: u64 = 8;
pub const SIGCHLD: u64 = 17;

fn require_syscall_nr(spec: &LinuxArm64Spec, name: &str) -> Result<u16, Arm64Error> {
    spec.syscall_nr(name)
        .ok_or_else(|| Arm64Error::InvalidOperand(format!("syscall '{name}' missing from spec")))
}

/// Emits `_start` prologue:
/// 1. Reserves a 16-byte aligned 64-byte stack frame for `struct sigaction` (`32` bytes).
/// 2. Zeroes `sa` and writes `sa.sa_handler = SIG_IGN (1)` at `[SP + 0]`.
/// 3. Invokes `rt_sigaction(SIGPIPE=13, &sa, NULL, 8)` (nr `134`) via `svc #0`.
/// 4. Restores `SP` (+64, preserving 16-byte stack alignment).
pub fn emit_start_sigpipe_ign(
    asm: &mut Arm64Asm<'_>,
    spec: &LinuxArm64Spec,
) -> Result<(), Arm64Error> {
    let nr_sigaction = require_syscall_nr(spec, "rt_sigaction")?;
    // Allocate 64-byte 16B-aligned frame on stack.
    asm.emit(enc_sub_imm_64(Reg::SP, Reg::SP, 64, false)?)?;
    // sa.sa_handler = SIG_IGN (1), sa_flags = 0, sa_restorer = 0, sa_mask = 0
    asm.emit(enc_movz_64(Reg::X9, SIG_IGN as u16, 0)?)?;
    asm.emit(enc_str_x_uimm(Reg::X9, Reg::SP, 0)?)?;
    asm.emit(enc_str_x_uimm(Reg::XZR, Reg::SP, 8)?)?;
    asm.emit(enc_str_x_uimm(Reg::XZR, Reg::SP, 16)?)?;
    asm.emit(enc_str_x_uimm(Reg::XZR, Reg::SP, 24)?)?;
    // rt_sigaction(SIGPIPE=13, SP, 0, 8)
    asm.emit(enc_movz_64(Reg::X0, SIGPIPE as u16, 0)?)?;
    asm.emit(enc_add_imm_64(Reg::X1, Reg::SP, 0, false)?)?;
    asm.emit(enc_movz_64(Reg::X2, 0, 0)?)?;
    asm.emit(enc_movz_64(Reg::X3, SIGSET_SIZE as u16, 0)?)?;
    asm.emit(enc_movz_64(Reg::X8, nr_sigaction, 0)?)?;
    asm.emit(enc_svc_0())?;
    asm.emit(enc_add_imm_64(Reg::SP, Reg::SP, 64, false)?)?;
    Ok(())
}

/// Emits `write(fd, buf, len)` (`X8 = 64`) via `svc #0`.
pub fn emit_write_stdout(
    asm: &mut Arm64Asm<'_>,
    spec: &LinuxArm64Spec,
    buf_reg: Reg,
    len_bytes: u64,
) -> Result<(), Arm64Error> {
    let nr_write = require_syscall_nr(spec, "write")?;
    asm.emit(enc_movz_64(Reg::X0, 1, 0)?)?;
    if buf_reg != Reg::X1 {
        asm.emit(enc_mov_reg_64(Reg::X1, buf_reg)?)?;
    }
    asm.emit_mov_imm64(Reg::X2, len_bytes)?;
    asm.emit(enc_movz_64(Reg::X8, nr_write, 0)?)?;
    asm.emit(enc_svc_0())?;
    Ok(())
}

/// Emits `exit_group(code_imm)` (`X8 = 94`) via `svc #0`.
pub fn emit_exit_group_imm(
    asm: &mut Arm64Asm<'_>,
    spec: &LinuxArm64Spec,
    code: u16,
) -> Result<(), Arm64Error> {
    let nr_exit = require_syscall_nr(spec, "exit_group")?;
    asm.emit(enc_movz_64(Reg::X0, code, 0)?)?;
    asm.emit(enc_movz_64(Reg::X8, nr_exit, 0)?)?;
    asm.emit(enc_svc_0())?;
    Ok(())
}

/// Emits `exit_group(code_reg)` (`X8 = 94`) via `svc #0`.
pub fn emit_exit_group_reg(
    asm: &mut Arm64Asm<'_>,
    spec: &LinuxArm64Spec,
    code_reg: Reg,
) -> Result<(), Arm64Error> {
    let nr_exit = require_syscall_nr(spec, "exit_group")?;
    if code_reg != Reg::X0 {
        asm.emit(enc_mov_reg_64(Reg::X0, code_reg)?)?;
    }
    asm.emit(enc_movz_64(Reg::X8, nr_exit, 0)?)?;
    asm.emit(enc_svc_0())?;
    Ok(())
}

/// Emits `dup3(oldfd, newfd, flags)` (`X8 = 24`) guarded with `oldfd != newfd`
/// per Lock 3 §3.5 (`dup3` returns `-EINVAL` when `oldfd == newfd`).
pub fn emit_dup3_guarded(
    asm: &mut Arm64Asm<'_>,
    spec: &LinuxArm64Spec,
    oldfd: Reg,
    newfd: Reg,
    flags: u16,
) -> Result<(), Arm64Error> {
    let nr_dup3 = require_syscall_nr(spec, "dup3")?;
    let skip_lbl = asm.new_label();
    asm.emit(enc_subs_reg_64(Reg::XZR, oldfd, newfd)?)?;
    asm.emit_b_cond_label(Cond::Eq, skip_lbl)?;
    if oldfd != Reg::X0 {
        asm.emit(enc_mov_reg_64(Reg::X0, oldfd)?)?;
    }
    if newfd != Reg::X1 {
        asm.emit(enc_mov_reg_64(Reg::X1, newfd)?)?;
    }
    asm.emit(enc_movz_64(Reg::X2, flags, 0)?)?;
    asm.emit(enc_movz_64(Reg::X8, nr_dup3, 0)?)?;
    asm.emit(enc_svc_0())?;
    asm.bind_label(skip_lbl)?;
    Ok(())
}

/// Emits `clone(SIGCHLD=17, 0, 0, 0, 0)` (`X8 = 220`) per Lock 3 §3.5
/// (plain `SIGCHLD`, zero `CLONE_VM` stack hazard).
pub fn emit_clone_sigchld(
    asm: &mut Arm64Asm<'_>,
    spec: &LinuxArm64Spec,
) -> Result<(), Arm64Error> {
    let nr_clone = require_syscall_nr(spec, "clone")?;
    asm.emit(enc_movz_64(Reg::X0, SIGCHLD as u16, 0)?)?;
    asm.emit(enc_movz_64(Reg::X1, 0, 0)?)?;
    asm.emit(enc_movz_64(Reg::X2, 0, 0)?)?;
    asm.emit(enc_movz_64(Reg::X3, 0, 0)?)?;
    asm.emit(enc_movz_64(Reg::X4, 0, 0)?)?;
    asm.emit(enc_movz_64(Reg::X8, nr_clone, 0)?)?;
    asm.emit(enc_svc_0())?;
    Ok(())
}

/// Emits the complete fail-closed `PosixDisk` atomic-write durability protocol
/// (Lock 3 §2.2, §3.5):
/// 1. `openat(AT_FDCWD, dir_path_vaddr, O_RDONLY | O_DIRECTORY_ARM64, 0)` -> `X19 = dir_fd`
/// 2. `openat(dir_fd, tmp_name_vaddr, O_WRONLY | O_CREAT | O_TRUNC, 0o644)` -> `X20 = tmp_fd`
/// 3. `write(tmp_fd, payload_vaddr, payload_len)`
/// 4. `fsync(tmp_fd)` (optional flag for negative control generation in tests)
/// 5. `close(tmp_fd)`
/// 6. `renameat(dir_fd, tmp_name_vaddr, dir_fd, target_name_vaddr)`
/// 7. `fsync(dir_fd)` (optional flag for negative control generation in tests)
/// 8. `close(dir_fd)`
///
/// Any Linux kernel error (`ret < 0`, checked via `SUBS XZR, X0, #0; B.LT fail`)
/// aborts fail-closed via `exit_group(fail_code)`.
#[allow(clippy::too_many_arguments)]
pub fn emit_posix_disk_atomic_write(
    asm: &mut Arm64Asm<'_>,
    spec: &LinuxArm64Spec,
    dir_path_vaddr: u64,
    tmp_name_vaddr: u64,
    target_name_vaddr: u64,
    payload_vaddr: u64,
    payload_len: u64,
    include_fsync_tmp: bool,
    include_fsync_dir: bool,
) -> Result<(), Arm64Error> {
    let nr_openat = require_syscall_nr(spec, "openat")?;
    let nr_write = require_syscall_nr(spec, "write")?;
    let nr_fsync = require_syscall_nr(spec, "fsync")?;
    let nr_close = require_syscall_nr(spec, "close")?;
    let nr_renameat = require_syscall_nr(spec, "renameat")?;

    let fail_lbl = asm.new_label();
    let done_lbl = asm.new_label();

    // 1. openat(AT_FDCWD, dir_path, O_RDONLY | O_DIRECTORY_ARM64, 0)
    asm.emit_mov_imm64(Reg::X0, AT_FDCWD_I64 as u64)?;
    asm.emit_mov_imm64(Reg::X1, dir_path_vaddr)?;
    asm.emit_mov_imm64(Reg::X2, O_RDONLY | O_DIRECTORY_ARM64)?;
    asm.emit(enc_movz_64(Reg::X3, 0, 0)?)?;
    asm.emit(enc_movz_64(Reg::X8, nr_openat, 0)?)?;
    asm.emit(enc_svc_0())?;
    asm.emit(enc_subs_imm_64(Reg::XZR, Reg::X0, 0, false)?)?;
    asm.emit_b_cond_label(Cond::Lt, fail_lbl)?;
    asm.emit(enc_mov_reg_64(Reg::X19, Reg::X0)?)?; // X19 = dir_fd

    // 2. openat(dir_fd, tmp_name, O_WRONLY | O_CREAT | O_TRUNC, 0o644)
    asm.emit(enc_mov_reg_64(Reg::X0, Reg::X19)?)?;
    asm.emit_mov_imm64(Reg::X1, tmp_name_vaddr)?;
    asm.emit_mov_imm64(Reg::X2, O_WRONLY | O_CREAT | O_TRUNC)?;
    asm.emit(enc_movz_64(Reg::X3, 0o644, 0)?)?;
    asm.emit(enc_movz_64(Reg::X8, nr_openat, 0)?)?;
    asm.emit(enc_svc_0())?;
    asm.emit(enc_subs_imm_64(Reg::XZR, Reg::X0, 0, false)?)?;
    asm.emit_b_cond_label(Cond::Lt, fail_lbl)?;
    asm.emit(enc_mov_reg_64(Reg::X20, Reg::X0)?)?; // X20 = tmp_fd

    // 3. write(tmp_fd, payload, payload_len)
    asm.emit(enc_mov_reg_64(Reg::X0, Reg::X20)?)?;
    asm.emit_mov_imm64(Reg::X1, payload_vaddr)?;
    asm.emit_mov_imm64(Reg::X2, payload_len)?;
    asm.emit(enc_movz_64(Reg::X8, nr_write, 0)?)?;
    asm.emit(enc_svc_0())?;
    asm.emit(enc_subs_imm_64(Reg::XZR, Reg::X0, 0, false)?)?;
    asm.emit_b_cond_label(Cond::Lt, fail_lbl)?;

    // 4. fsync(tmp_fd)
    if include_fsync_tmp {
        asm.emit(enc_mov_reg_64(Reg::X0, Reg::X20)?)?;
        asm.emit(enc_movz_64(Reg::X8, nr_fsync, 0)?)?;
        asm.emit(enc_svc_0())?;
        asm.emit(enc_subs_imm_64(Reg::XZR, Reg::X0, 0, false)?)?;
        asm.emit_b_cond_label(Cond::Lt, fail_lbl)?;
    }

    // 5. close(tmp_fd)
    asm.emit(enc_mov_reg_64(Reg::X0, Reg::X20)?)?;
    asm.emit(enc_movz_64(Reg::X8, nr_close, 0)?)?;
    asm.emit(enc_svc_0())?;
    asm.emit(enc_subs_imm_64(Reg::XZR, Reg::X0, 0, false)?)?;
    asm.emit_b_cond_label(Cond::Lt, fail_lbl)?;

    // 6. renameat(dir_fd, tmp_name, dir_fd, target_name)
    asm.emit(enc_mov_reg_64(Reg::X0, Reg::X19)?)?;
    asm.emit_mov_imm64(Reg::X1, tmp_name_vaddr)?;
    asm.emit(enc_mov_reg_64(Reg::X2, Reg::X19)?)?;
    asm.emit_mov_imm64(Reg::X3, target_name_vaddr)?;
    asm.emit(enc_movz_64(Reg::X8, nr_renameat, 0)?)?;
    asm.emit(enc_svc_0())?;
    asm.emit(enc_subs_imm_64(Reg::XZR, Reg::X0, 0, false)?)?;
    asm.emit_b_cond_label(Cond::Lt, fail_lbl)?;

    // 7. fsync(dir_fd)
    if include_fsync_dir {
        asm.emit(enc_mov_reg_64(Reg::X0, Reg::X19)?)?;
        asm.emit(enc_movz_64(Reg::X8, nr_fsync, 0)?)?;
        asm.emit(enc_svc_0())?;
        asm.emit(enc_subs_imm_64(Reg::XZR, Reg::X0, 0, false)?)?;
        asm.emit_b_cond_label(Cond::Lt, fail_lbl)?;
    }

    // 8. close(dir_fd)
    asm.emit(enc_mov_reg_64(Reg::X0, Reg::X19)?)?;
    asm.emit(enc_movz_64(Reg::X8, nr_close, 0)?)?;
    asm.emit(enc_svc_0())?;
    asm.emit_b_label(done_lbl)?;

    // Fail-closed exit(77)
    asm.bind_label(fail_lbl)?;
    emit_exit_group_imm(asm, spec, 77)?;

    asm.bind_label(done_lbl)?;
    Ok(())
}
