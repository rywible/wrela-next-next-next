//! Stage 4 PR-50b: Integration tests for `wrela explain --hol [--check-pinned] [--json]`
//! against all pinned `specs/contracts/*.hol` formulas.

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use holw_sdk::v2::parse_hol_v2;
use wrela_cli::explain_hol::{check_pinned_hol, elaborate_wrela_file_to_hol};
use wrela_cli::{execute_command, execute_command_with_status, parse_cli_args};

const ALL_WRELA_CONTRACTS: [&str; 8] = [
    "seats",
    "store",
    "universe",
    "durable_store",
    "renderer",
    "history",
    "observatory",
    "wrapping_i32",
];

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonicalize repo root")
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("wrela_pr50b_explain_{tag}_{pid}_{n}"));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_cli_status(args: &[&str]) -> Result<(String, i32), String> {
    let owned: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
    let cmd = parse_cli_args(&owned)?;
    execute_command_with_status(&cmd)
}

#[test]
fn positive_all_specs_contracts_match_pinned_hol_text_json_and_dir() {
    let root = repo_root();
    let contracts_dir = root.join("specs/contracts");

    for stem in ALL_WRELA_CONTRACTS {
        let wrela_path = contracts_dir.join(format!("{stem}.wrela"));
        let hol_path = contracts_dir.join(format!("{stem}.hol"));
        let wrela_str = wrela_path.to_string_lossy().into_owned();
        let hol_str = hol_path.to_string_lossy().into_owned();

        // 1. Direct pinned .hol pin reference via holw_sdk::v2
        let pinned_raw = fs::read_to_string(&hol_path).expect("read pinned .hol");
        let parsed = parse_hol_v2(&pinned_raw, true)
            .unwrap_or_else(|e| panic!("parse_hol_v2 failed on {stem}.hol: {e}"));
        let expected_pin = parsed.pin.to_hex();

        // 2. `wrela explain <contract>.wrela --hol` prints exact canonical bytes
        let (hol_out, code) = run_cli_status(&["wrela", "explain", &wrela_str, "--hol"])
            .unwrap_or_else(|e| panic!("explain --hol failed on {stem}: {e}"));
        assert_eq!(code, 0, "{stem}: explain --hol non-zero");
        assert_eq!(
            hol_out, pinned_raw,
            "{stem}: elaborated --hol output must match specs/contracts/{stem}.hol byte-for-byte"
        );

        // 3. `wrela explain <contract>.wrela --hol --check-pinned`
        let (text_out, code) =
            run_cli_status(&["wrela", "explain", &wrela_str, "--hol", "--check-pinned"])
                .unwrap_or_else(|e| panic!("explain --hol --check-pinned failed on {stem}: {e}"));
        assert_eq!(code, 0, "{stem}: expected exit 0");
        assert!(
            text_out.contains("exact_match=true") && text_out.contains(&expected_pin),
            "{stem}: unexpected text output: {text_out}"
        );

        // 4. `wrela explain <contract>.wrela --hol --check-pinned --json`
        let (json_out, code) = run_cli_status(&[
            "wrela",
            "explain",
            &wrela_str,
            "--hol",
            "--check-pinned",
            "--json",
        ])
        .unwrap_or_else(|e| panic!("explain --hol --check-pinned --json failed on {stem}: {e}"));
        assert_eq!(code, 0, "{stem}: expected JSON exit 0");
        assert!(json_out.contains(r#""ok":true"#), "{stem}: {json_out}");
        assert!(
            json_out.contains(r#""exact_match":true"#),
            "{stem}: {json_out}"
        );
        assert!(
            json_out.contains(&format!(r#""expected_pin":"{expected_pin}""#)),
            "{stem}: {json_out}"
        );
        assert!(
            json_out.contains(&format!(r#""actual_pin":"{expected_pin}""#)),
            "{stem}: {json_out}"
        );
        assert!(
            json_out.contains(r#""first_diff_byte":null"#),
            "{stem}: {json_out}"
        );
        assert!(json_out.contains(r#""error":null"#), "{stem}: {json_out}");

        // 5. `--pinned <file.hol>` explicit override
        let (_, code) = run_cli_status(&[
            "wrela",
            "explain",
            &wrela_str,
            "--hol",
            "--pinned",
            &hol_str,
        ])
        .unwrap_or_else(|e| panic!("explain --hol --pinned failed on {stem}: {e}"));
        assert_eq!(code, 0, "{stem}: explicit --pinned failed");

        println!("VERIFIED {stem}.wrela == {stem}.hol | pin={expected_pin}");
    }

    // 6. Directory batch mode: `wrela explain specs/contracts --hol --check-pinned --json`
    let dir_str = contracts_dir.to_string_lossy().into_owned();
    let (batch_json, batch_code) = run_cli_status(&[
        "wrela",
        "explain",
        &dir_str,
        "--hol",
        "--check-pinned",
        "--json",
    ])
    .expect("batch directory check");
    assert_eq!(batch_code, 0, "batch check failed: {batch_json}");
    assert!(batch_json.contains(r#""ok":true"#));
    assert!(batch_json.contains(r#""count":8"#));
}

#[test]
fn negative_1_char_wrela_semantic_mutations_fail_closed() {
    let root = repo_root();
    let contracts_dir = root.join("specs/contracts");
    let tmp = TempDir::new("wrela_mutations");

    // Case A: 1-character constant mutation in seats.wrela (`0..3` -> `0..4`)
    {
        let dst_wrela = tmp.path().join("seats.wrela");
        let dst_hol = tmp.path().join("seats.hol");
        let orig = fs::read_to_string(contracts_dir.join("seats.wrela")).unwrap();
        let mutated = orig.replacen("0..3", "0..4", 1);
        assert_ne!(orig, mutated);
        fs::write(&dst_wrela, &mutated).unwrap();
        fs::copy(contracts_dir.join("seats.hol"), &dst_hol).unwrap();

        let wrela_str = dst_wrela.to_string_lossy().into_owned();
        let err = run_cli_status(&["wrela", "explain", &wrela_str, "--hol", "--check-pinned"])
            .expect_err("mutated seats.wrela (0..3 -> 0..4) MUST fail closed");
        assert!(
            err.contains("differs from pinned"),
            "expected clear mismatch diagnostic, got: {err}"
        );

        let (json_out, code) = run_cli_status(&[
            "wrela",
            "explain",
            &wrela_str,
            "--hol",
            "--check-pinned",
            "--json",
        ])
        .expect("json mode returns structured error with non-zero code");
        assert_ne!(code, 0);
        assert!(json_out.contains(r#""ok":false"#), "{json_out}");
        assert!(json_out.contains(r#""exact_match":false"#), "{json_out}");
        assert!(!json_out.contains(r#""first_diff_byte":null"#), "{json_out}");
    }

    // Case B: 1-character invariant operator mutation in seats.wrela (`<=` -> `==`)
    {
        let dst_wrela = tmp.path().join("seats_inv.wrela");
        let dst_hol = tmp.path().join("seats_inv.hol");
        let orig = fs::read_to_string(contracts_dir.join("seats.wrela")).unwrap();
        let mutated = orig.replacen("taken <= Seat.all", "taken == Seat.all", 1);
        assert_ne!(orig, mutated);
        fs::write(&dst_wrela, &mutated).unwrap();
        fs::copy(contracts_dir.join("seats.hol"), &dst_hol).unwrap();

        let res = check_pinned_hol(&dst_wrela, None);
        assert!(!res.ok, "mutated invariant MUST fail closed");
        assert!(!res.exact_match);
        assert!(res.first_diff_byte.is_some());
    }

    // Case C: 1-character arithmetic mutation in wrapping_i32.wrela (`(x + 0) * 1` -> `(x + 1) * 1`)
    {
        let dst_wrela = tmp.path().join("wrapping_i32.wrela");
        let dst_hol = tmp.path().join("wrapping_i32.hol");
        let orig = fs::read_to_string(contracts_dir.join("wrapping_i32.wrela")).unwrap();
        let mutated = orig.replacen("(x + 0) * 1", "(x + 1) * 1", 1);
        assert_ne!(orig, mutated);
        fs::write(&dst_wrela, &mutated).unwrap();
        fs::copy(contracts_dir.join("wrapping_i32.hol"), &dst_hol).unwrap();

        let wrela_str = dst_wrela.to_string_lossy().into_owned();
        let err = run_cli_status(&["wrela", "explain", &wrela_str, "--hol", "--check-pinned"])
            .expect_err("mutated wrapping_i32.wrela MUST fail closed");
        assert!(
            err.contains("differs from pinned"),
            "expected clear mismatch diagnostic, got: {err}"
        );

        let hol_mut = elaborate_wrela_file_to_hol(&dst_wrela).expect("elaborate mutated");
        let hol_orig =
            elaborate_wrela_file_to_hol(&contracts_dir.join("wrapping_i32.wrela")).unwrap();
        assert_ne!(hol_mut.pin, hol_orig.pin);
    }
}

#[test]
fn negative_1_byte_hol_tamper_body_and_pin_fail_closed() {
    let root = repo_root();
    let contracts_dir = root.join("specs/contracts");
    let tmp = TempDir::new("hol_tamper");

    let orig_hol = fs::read_to_string(contracts_dir.join("seats.hol")).unwrap();

    // 1. 1-byte body tamper
    {
        let dst_wrela = tmp.path().join("body_tamper.wrela");
        let dst_hol = tmp.path().join("body_tamper.hol");
        fs::copy(contracts_dir.join("seats.wrela"), &dst_wrela).unwrap();

        let idx = orig_hol.find("0x301b1040").expect("0x301b1040 in seats.hol");
        let mut tampered = orig_hol.clone();
        tampered.replace_range(idx..idx + 10, "0x301b104f");
        fs::write(&dst_hol, &tampered).unwrap();

        let wrela_str = dst_wrela.to_string_lossy().into_owned();
        let err = run_cli_status(&["wrela", "explain", &wrela_str, "--hol", "--check-pinned"])
            .expect_err("1-byte .hol body tamper MUST fail closed");
        assert!(
            err.contains("pin mismatch") || err.contains("verification failed"),
            "unexpected error: {err}"
        );
    }

    // 2. 1-byte pin tamper
    {
        let dst_wrela = tmp.path().join("pin_tamper.wrela");
        let dst_hol = tmp.path().join("pin_tamper.hol");
        fs::copy(contracts_dir.join("seats.wrela"), &dst_wrela).unwrap();

        let pin_pos = orig_hol.rfind("(pin ").expect("(pin in seats.hol") + 5;
        let mut tampered = orig_hol.clone();
        let repl = if &orig_hol[pin_pos..pin_pos + 1] == "0" {
            "1"
        } else {
            "0"
        };
        tampered.replace_range(pin_pos..pin_pos + 1, repl);
        fs::write(&dst_hol, &tampered).unwrap();

        let wrela_str = dst_wrela.to_string_lossy().into_owned();
        let (json_out, code) = run_cli_status(&[
            "wrela",
            "explain",
            &wrela_str,
            "--hol",
            "--check-pinned",
            "--json",
        ])
        .expect("json status");
        assert_ne!(code, 0);
        assert!(json_out.contains(r#""ok":false"#), "{json_out}");
        assert!(json_out.contains("pin mismatch"), "{json_out}");
    }
}

#[test]
fn negative_missing_pinned_hol_fails_closed() {
    let root = repo_root();
    let contracts_dir = root.join("specs/contracts");
    let tmp = TempDir::new("missing_hol");

    let dst_wrela = tmp.path().join("orphan_seats.wrela");
    fs::copy(contracts_dir.join("seats.wrela"), &dst_wrela).unwrap();

    let wrela_str = dst_wrela.to_string_lossy().into_owned();
    let owned: Vec<String> = [
        "wrela",
        "explain",
        &wrela_str,
        "--hol",
        "--check-pinned",
    ]
    .iter()
    .map(|s| (*s).to_owned())
    .collect();
    let cmd = parse_cli_args(&owned).unwrap();
    let err = execute_command(&cmd).expect_err("missing .hol MUST fail closed");
    assert!(
        err.contains("missing or unreadable pinned .hol"),
        "unexpected error: {err}"
    );

    let (json_out, code) = run_cli_status(&[
        "wrela",
        "explain",
        &wrela_str,
        "--hol",
        "--check-pinned",
        "--json",
    ])
    .expect("json status");
    assert_ne!(code, 0);
    assert!(json_out.contains(r#""ok":false"#), "{json_out}");
    assert!(json_out.contains("missing or unreadable pinned .hol"), "{json_out}");
}
