#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use archive_discovery::catalog::{is_valid_digest_hex_for, V1_DIGEST_ALG, V2_DIGEST_ALG};
use archive_discovery::{
    format_curated_card_json, parse_mechanical_jsonl, CuratedCard, CuratedCardStatus,
    CATALOG_SCHEMA_VERSION,
};
use wrela_cli::{execute_command_with_status, parse_cli_args};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_pr49_cli_v2_{tag}_{}_{n}",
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

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

fn flip_hex_char(s: &str, idx: usize) -> String {
    let mut bytes = s.as_bytes().to_vec();
    bytes[idx] = if bytes[idx] == b'a' { b'b' } else { b'a' };
    String::from_utf8(bytes).expect("valid utf8 hex")
}

#[test]
fn catalog_v2_cli_sync_check_queue_validate_query_show_and_rejections() {
    let (help_out, help_code) = run(&["wrela", "catalog", "--help"]).expect("catalog --help");
    assert_eq!(help_code, 0);
    assert!(help_out.contains("--digest-alg"));

    // Invalid --digest-alg must error cleanly.
    assert!(run(&[
        "wrela",
        "catalog",
        "sync",
        "--cas",
        "/tmp/x",
        "--out",
        "/tmp/y",
        "--digest-alg",
        "v3"
    ])
    .is_err());

    let root = temp_dir("v2_e2e");
    let cas_dir = root.join("cas");
    let catalog_dir = root.join("catalog");
    let mech_path = catalog_dir.join("mechanical.jsonl");
    let cas_s = cas_dir.to_string_lossy().to_string();
    let cat_s = catalog_dir.to_string_lossy().to_string();
    let mech_s = mech_path.to_string_lossy().to_string();

    let (_, seed_code) =
        run(&["wrela", "catalog", "seed", "--cas", &cas_s, "--json"]).expect("catalog seed");
    assert_eq!(seed_code, 0);

    // Sync v2 explicitly.
    let (sync_v2_json, sync_v2_code) = run(&[
        "wrela",
        "catalog",
        "sync",
        "--cas",
        &cas_s,
        "--out",
        &mech_s,
        "--digest-alg",
        "v2",
        "--commit",
        "pr49commit",
        "--json",
    ])
    .expect("catalog sync --digest-alg v2");
    assert_eq!(sync_v2_code, 0);
    assert!(sync_v2_json.contains(r#""digest_alg":"v2:sha512+sha3_512""#));
    assert!(sync_v2_json.contains(r#""changed":true"#));
    assert!(sync_v2_json.contains(r#""file_digest":"#));

    // `--check` without `--digest-alg` auto-detects v2 snapshot and succeeds.
    let (chk_auto, chk_auto_code) = run(&[
        "wrela",
        "catalog",
        "sync",
        "--cas",
        &cas_s,
        "--out",
        &mech_s,
        "--commit",
        "pr49commit",
        "--check",
    ])
    .expect("catalog sync --check auto-detect v2");
    assert_eq!(chk_auto_code, 0);
    assert!(chk_auto.contains("OK: catalog sync (check)"));
    assert!(chk_auto.contains("alg=v2:sha512+sha3_512"));

    // Explicit `--digest-alg v2 --check` passes; explicit `--digest-alg v1 --check` fails.
    let (_, chk_v2_code) = run(&[
        "wrela",
        "catalog",
        "sync",
        "--cas",
        &cas_s,
        "--out",
        &mech_s,
        "--digest-alg",
        "v2:sha512+sha3_512",
        "--commit",
        "pr49commit",
        "--check",
    ])
    .expect("catalog sync --digest-alg v2 --check");
    assert_eq!(chk_v2_code, 0);

    assert!(
        run(&[
            "wrela",
            "catalog",
            "sync",
            "--cas",
            &cas_s,
            "--out",
            &mech_s,
            "--digest-alg",
            "v1",
            "--commit",
            "pr49commit",
            "--check",
        ])
        .is_err(),
        "checking v2 file with --digest-alg v1 must fail"
    );

    // Queue without `--digest-alg` auto-detects v2 catalog and emits 256-hex dossiers.
    let (q_json, q_code) = run(&[
        "wrela",
        "catalog",
        "queue",
        "--cas",
        &cas_s,
        "--catalog",
        &cat_s,
        "--limit",
        "5",
        "--json",
    ])
    .expect("catalog queue auto v2");
    assert_eq!(q_code, 0);
    assert!(q_json.contains(r#""digest_alg":"v2:sha512+sha3_512""#));
    for forbidden in [".rs", "archive/", "specs/", "commit"] {
        assert!(!q_json.contains(forbidden));
    }

    // Parse v2 mechanical.jsonl and curate row 0 with full 256-hex hashes.
    let mech_raw = fs::read_to_string(&mech_path).expect("read v2 mech");
    let rows = parse_mechanical_jsonl(&mech_raw).expect("parse v2 mech");
    let r0 = &rows[0];
    assert_eq!(r0.digest_alg, V2_DIGEST_ALG);
    assert!(is_valid_digest_hex_for(V2_DIGEST_ALG, &r0.thm_hash_hex));
    assert!(is_valid_digest_hex_for(
        V2_DIGEST_ALG,
        &r0.statement_digest_hex
    ));

    let card = CuratedCard {
        schema_version: CATALOG_SCHEMA_VERSION,
        digest_alg: r0.digest_alg.clone(),
        thm_hash: r0.thm_hash_hex.clone(),
        statement_digest: r0.statement_digest_hex.clone(),
        canonical_name: "logic.bool.true_def_v2".to_owned(),
        aliases: vec!["truth_def_v2".to_owned()],
        meaning: "Defines boolean truth (curated under v2:sha512+sha3_512).".to_owned(),
        tags: vec!["logic".to_owned(), "v2".to_owned()],
        status: CuratedCardStatus::Curated,
        superseded_by: None,
        curated_by: "curator-v2".to_owned(),
        curated_commit: "pr49v2".to_owned(),
    };
    let logic_dir = catalog_dir.join("curated").join("logic");
    fs::create_dir_all(&logic_dir).expect("mkdir logic");
    let card_path = logic_dir.join(format!("{}.json", &card.thm_hash[..16]));
    fs::write(&card_path, format_curated_card_json(&card)).expect("write v2 card");

    // Validate passes both disk-only and with --cas.
    let (v_out, v_code) = run(&[
        "wrela",
        "catalog",
        "validate",
        "--catalog",
        &cat_s,
        "--cas",
        &cas_s,
        "--json",
    ])
    .expect("catalog validate v2 + cas");
    assert_eq!(v_code, 0);
    assert!(v_out.contains(r#""ok":true"#));
    assert!(v_out.contains(r#""curated_cards":1"#));
    assert!(v_out.contains(r#""cas_checked":true"#));

    // Query and show resolve v2 entry by name, alias, full 256-hex, and 16-hex prefix.
    let (query_json, query_code) = run(&[
        "wrela",
        "catalog",
        "query",
        "--catalog",
        &cat_s,
        "--text",
        "truth_def_v2",
        "--json",
    ])
    .expect("catalog query v2");
    assert_eq!(query_code, 0);
    assert!(query_json.contains(r#""digest_alg":"v2:sha512+sha3_512""#));
    assert!(query_json.contains(&format!(r#""thm_hash":"{}""#, card.thm_hash)));
    assert!(query_json.contains(&format!(
        r#""statement_digest":"{}""#,
        card.statement_digest
    )));

    let (show_name, show_name_code) = run(&[
        "wrela",
        "catalog",
        "show",
        "logic.bool.true_def_v2",
        "--catalog",
        &cat_s,
        "--json",
    ])
    .expect("show by name");
    assert_eq!(show_name_code, 0);

    let (show_full, show_full_code) = run(&[
        "wrela",
        "catalog",
        "show",
        &card.thm_hash,
        "--catalog",
        &cat_s,
        "--json",
    ])
    .expect("show by full 256-hex");
    assert_eq!(show_full_code, 0);
    assert_eq!(show_name, show_full);

    let (show_pref, show_pref_code) = run(&[
        "wrela",
        "catalog",
        "show",
        &card.thm_hash[..16],
        "--catalog",
        &cat_s,
        "--json",
    ])
    .expect("show by 16-hex prefix");
    assert_eq!(show_pref_code, 0);
    assert_eq!(show_name, show_pref);

    // Tamper SHA3-512 tail of statement_digest -> validate fails with statement_digest_mismatch.
    let mut bad_stmt = card.clone();
    bad_stmt.statement_digest = flip_hex_char(&bad_stmt.statement_digest, 210);
    fs::write(&card_path, format_curated_card_json(&bad_stmt)).expect("write bad stmt card");
    let err_stmt = run(&[
        "wrela",
        "catalog",
        "validate",
        "--catalog",
        &cat_s,
        "--json",
    ])
    .expect_err("tampered v2 statement_digest must fail");
    assert!(err_stmt.contains("statement_digest_mismatch"));

    // Alg mismatch (v1 alg on 256-hex v2 card) -> fails with digest_alg_mismatch + invalid_thm_hash.
    let mut bad_alg = card.clone();
    bad_alg.digest_alg = V1_DIGEST_ALG.to_owned();
    fs::write(&card_path, format_curated_card_json(&bad_alg)).expect("write bad alg card");
    let err_alg = run(&[
        "wrela",
        "catalog",
        "validate",
        "--catalog",
        &cat_s,
        "--json",
    ])
    .expect_err("alg mismatch must fail");
    assert!(err_alg.contains("digest_alg_mismatch"));
    assert!(err_alg.contains("invalid_thm_hash"));

    // Explicit `--digest-alg v1` sync into a separate legacy dir works cleanly.
    let v1_dir = root.join("catalog_v1");
    let v1_mech = v1_dir.join("mechanical.jsonl");
    let v1_mech_s = v1_mech.to_string_lossy().to_string();
    let v1_dir_s = v1_dir.to_string_lossy().to_string();
    let (v1_sync_json, v1_sync_code) = run(&[
        "wrela",
        "catalog",
        "sync",
        "--cas",
        &cas_s,
        "--out",
        &v1_mech_s,
        "--digest-alg",
        "v1",
        "--json",
    ])
    .expect("sync v1 explicit");
    assert_eq!(v1_sync_code, 0);
    assert!(v1_sync_json.contains(r#""digest_alg":"v1:sha256""#));

    let (v1_val_json, v1_val_code) = run(&[
        "wrela",
        "catalog",
        "validate",
        "--catalog",
        &v1_dir_s,
        "--cas",
        &cas_s,
        "--json",
    ])
    .expect("validate v1 explicit");
    assert_eq!(v1_val_code, 0);
    assert!(v1_val_json.contains(r#""ok":true"#));

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn real_wrela_binary_validates_committed_legacy_archive_catalog() {
    let wrela_bin = env!("CARGO_BIN_EXE_wrela");
    let repo_catalog = workspace_root().join("archive").join("catalog");
    let out = Command::new(wrela_bin)
        .args([
            "catalog",
            "validate",
            "--catalog",
            &repo_catalog.to_string_lossy(),
            "--json",
        ])
        .output()
        .expect("run wrela catalog validate");
    assert!(
        out.status.success(),
        "wrela catalog validate --catalog archive/catalog failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains(r#""ok":true"#));
}
