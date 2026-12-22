#![forbid(unsafe_code)]

//! Standalone 10,000-case Linux ARM64 differential conformance runner.
//!
//! Automatically runs natively on `aarch64` silicon (`uname -m == aarch64`) and
//! via `qemu-aarch64` on `x86_64` hosts.
//!
//! Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!`.

use std::process::ExitCode;
use std::time::Instant;

use target_linux_arm64::{
    run_differential_suite, LinuxArm64Spec, DEFAULT_DIFF_CASES, DEFAULT_DIFF_SEED,
    EXPECTED_ISA_ROW_COUNT,
};

fn parse_arg_u32(args: &[String], flag: &str, default: u32) -> Result<u32, String> {
    let mut i = 1usize;
    while i < args.len() {
        if args[i] == flag {
            let val = args
                .get(i + 1)
                .ok_or_else(|| format!("missing value after {flag}"))?;
            return val
                .parse::<u32>()
                .map_err(|e| format!("invalid {flag} '{val}': {e}"));
        }
        i += 1;
    }
    Ok(default)
}

fn parse_arg_u64(args: &[String], flag: &str, default: u64) -> Result<u64, String> {
    let mut i = 1usize;
    while i < args.len() {
        if args[i] == flag {
            let val = args
                .get(i + 1)
                .ok_or_else(|| format!("missing value after {flag}"))?;
            return if let Some(hex) = val.strip_prefix("0x") {
                u64::from_str_radix(hex, 16)
                    .map_err(|e| format!("invalid hex {flag} '{val}': {e}"))
            } else {
                val.parse::<u64>()
                    .map_err(|e| format!("invalid {flag} '{val}': {e}"))
            };
        }
        i += 1;
    }
    Ok(default)
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    let cases = parse_arg_u32(&args, "--cases", DEFAULT_DIFF_CASES)?;
    let seed = parse_arg_u64(&args, "--seed", DEFAULT_DIFF_SEED)?;

    let t0 = Instant::now();
    let spec = LinuxArm64Spec::load_workspace_default().map_err(|e| e.to_string())?;
    let summary = run_differential_suite(&spec, cases, seed).map_err(|e| e.to_string())?;
    let secs = t0.elapsed().as_secs_f64();

    println!(
        "arm64_diff_runner PASS: mode={} cases={}/{} traps={} unique_ops={}/{} seed=0x{:016x} wall={:.2}s",
        summary.mode.label(),
        summary.passed_cases,
        summary.total_cases,
        summary.trap_cases_passed,
        summary.unique_ops_covered,
        EXPECTED_ISA_ROW_COUNT,
        summary.seed,
        secs
    );
    println!("WRELA-V2-CONFORM digest: {}", summary.conform_digest.to_hex());

    if summary.passed_cases != summary.total_cases
        || summary.unique_ops_covered != EXPECTED_ISA_ROW_COUNT
    {
        return Err(format!(
            "incomplete coverage: passed={}/{}, ops={}/{}",
            summary.passed_cases,
            summary.total_cases,
            summary.unique_ops_covered,
            EXPECTED_ISA_ROW_COUNT
        ));
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("arm64_diff_runner FAIL: {e}");
            ExitCode::FAILURE
        }
    }
}
