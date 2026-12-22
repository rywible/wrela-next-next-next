#![forbid(unsafe_code)]

//! Live execution harness for static Linux ARM64 ELF64 executables.
//!
//! Automatically runs binaries directly on native `aarch64` hosts
//! (`cfg!(target_arch = "aarch64")`), and via `qemu-aarch64` (or
//! `WRELA_QEMU_AARCH64` env override) on non-`aarch64` hosts such as `x86_64`.
//!
//! Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!`.

use std::fmt;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::os::unix::process::ExitStatusExt;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

static RUN_COUNTER: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExecMode {
    NativeAarch64,
    QemuAarch64(String),
}

impl ExecMode {
    pub fn detect() -> Self {
        if cfg!(target_arch = "aarch64") {
            Self::NativeAarch64
        } else {
            let bin = std::env::var("WRELA_QEMU_AARCH64")
                .unwrap_or_else(|_| "qemu-aarch64".to_string());
            Self::QemuAarch64(bin)
        }
    }

    pub fn label(&self) -> &str {
        match self {
            Self::NativeAarch64 => "native-aarch64",
            Self::QemuAarch64(_) => "qemu-aarch64",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RunOutcome {
    pub mode: ExecMode,
    pub exit_code: Option<i32>,
    pub signal: Option<i32>,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

impl RunOutcome {
    pub const fn exited_zero(&self) -> bool {
        matches!(self.exit_code, Some(0)) && self.signal.is_none()
    }

    /// Returns `true` if the binary trapped via ARM64 `BRK` (`SIGTRAP = 5`, or
    /// `qemu-aarch64` status 133 = `128 + 5`).
    pub const fn trapped_sigtrap(&self) -> bool {
        matches!(self.signal, Some(5)) || matches!(self.exit_code, Some(133))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RunnerError {
    Io(String),
    SpawnFailed(String),
}

impl fmt::Display for RunnerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(s) => write!(f, "runner I/O error: {s}"),
            Self::SpawnFailed(s) => write!(f, "runner spawn error: {s}"),
        }
    }
}

impl std::error::Error for RunnerError {}

fn unique_exec_path(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let seq = RUN_COUNTER.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "wrela_arm64_{tag}_{}_{nanos}_{seq}.elf",
        std::process::id()
    ))
}

/// Writes `elf_bytes` to an executable temp file, executes it natively on
/// `aarch64` or via `qemu-aarch64` on `x86_64`, removes the temp file, and
/// returns the exact outcome.
pub fn run_arm64_elf(tag: &str, elf_bytes: &[u8]) -> Result<RunOutcome, RunnerError> {
    let mode = ExecMode::detect();
    let path = unique_exec_path(tag);
    fs::write(&path, elf_bytes)
        .map_err(|e| RunnerError::Io(format!("write {}: {e}", path.display())))?;
    let mut perms = fs::metadata(&path)
        .map_err(|e| RunnerError::Io(format!("metadata {}: {e}", path.display())))?
        .permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&path, perms)
        .map_err(|e| RunnerError::Io(format!("chmod {}: {e}", path.display())))?;

    let mut cmd = match &mode {
        ExecMode::NativeAarch64 => Command::new(&path),
        ExecMode::QemuAarch64(qemu_bin) => {
            let mut c = Command::new(qemu_bin);
            c.arg(&path);
            c
        }
    };

    let output = cmd.output().map_err(|e| {
        let _ = fs::remove_file(&path);
        RunnerError::SpawnFailed(format!("exec {} ({}): {e}", path.display(), mode.label()))
    })?;
    let _ = fs::remove_file(&path);

    Ok(RunOutcome {
        mode,
        exit_code: output.status.code(),
        signal: output.status.signal(),
        stdout: output.stdout,
        stderr: output.stderr,
    })
}
