#![forbid(unsafe_code)]

use std::env;
use std::process::{self, Command};

use holw_core::seed::seed_binary_path;

fn run() -> Result<i32, String> {
    let bin = seed_binary_path().map_err(|e| e.to_string())?;
    let status = Command::new(&bin)
        .args(env::args_os().skip(1))
        .status()
        .map_err(|e| format!("failed to execute {}: {e}", bin.display()))?;
    Ok(status.code().unwrap_or(1))
}

fn main() {
    match run() {
        Ok(0) => {}
        Ok(code) => process::exit(code),
        Err(e) => {
            eprintln!("ERR: {e}");
            process::exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn seed_binary_path_resolves_and_invokes_holw_seed() {
        let bin = seed_binary_path().expect("resolve holw-seed binary");
        assert!(bin.is_file(), "expected holw-seed binary at {}", bin.display());
        let out = Command::new(&bin)
            .output()
            .expect("invoke holw-seed with no args");
        assert_eq!(out.status.code(), Some(2));
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("usage: holw-seed"),
            "unexpected stderr: {stderr}"
        );
    }
}
