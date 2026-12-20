#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_cli::{execute_command_with_status, parse_cli_args};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_pr44_cli_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn run(argv: &[&str]) -> Result<(String, i32), String> {
    let owned: Vec<String> = argv.iter().map(|s| (*s).to_owned()).collect();
    let cmd = parse_cli_args(&owned)?;
    execute_command_with_status(&cmd)
}

#[test]
fn catalog_help_and_sync_cli_roundtrip_and_drift() {
    let (help_out, help_code) = run(&["wrela", "catalog", "--help"]).expect("catalog --help");
    assert_eq!(help_code, 0);
    assert!(help_out.contains("wrela catalog"));
    assert!(help_out.contains("sync"));

    let root = temp_dir("sync");
    let cas_dir = root.join("cas");
    let out_path = root.join("mechanical.jsonl");
    let cas_s = cas_dir.to_string_lossy().to_string();
    let out_s = out_path.to_string_lossy().to_string();

    let (seed_out, seed_code) =
        run(&["wrela", "catalog", "seed", "--cas", &cas_s, "--json"]).expect("catalog seed");
    assert_eq!(seed_code, 0);
    assert!(seed_out.contains(r#""schema_version":1"#));

    let (sync_out, sync_code) = run(&[
        "wrela",
        "catalog",
        "sync",
        "--cas",
        &cas_s,
        "--out",
        &out_s,
        "--commit",
        "deadbeef",
        "--json",
    ])
    .expect("catalog sync");
    assert_eq!(sync_code, 0);
    assert!(sync_out.contains(r#""changed":true"#));
    assert!(sync_out.contains(r#""admitted_commit":"deadbeef""#));

    let (chk_out, chk_code) = run(&[
        "wrela",
        "catalog",
        "sync",
        "--cas",
        &cas_s,
        "--out",
        &out_s,
        "--commit",
        "deadbeef",
        "--check",
    ])
    .expect("catalog sync --check");
    assert_eq!(chk_code, 0);
    assert!(chk_out.contains("OK: catalog sync (check)"));

    // Flip 1 byte and verify --check fails.
    let mut bytes = fs::read(&out_path).expect("read out");
    bytes[10] = if bytes[10] == b'x' { b'y' } else { b'x' };
    fs::write(&out_path, &bytes).expect("write drifted");
    assert!(
        run(&[
            "wrela",
            "catalog",
            "sync",
            "--cas",
            &cas_s,
            "--out",
            &out_s,
            "--commit",
            "deadbeef",
            "--check",
        ])
        .is_err(),
        "drifted mechanical.jsonl must fail --check"
    );

    let _ = fs::remove_dir_all(&root);
}
