#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use archive_discovery::{
    benchmark_catalog_preloaded_reuse, format_curated_card_json, parse_mechanical_jsonl,
    CuratedCard, CuratedCardStatus, MiningConfig, CATALOG_SCHEMA_VERSION,
};
use holw_core::sha256::to_hex;
use wrela_cli::{execute_command_with_status, parse_cli_args};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_pr46_cli_{tag}_{}_{n}",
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

fn write_card(catalog_dir: &Path, domain: &str, card: &CuratedCard) {
    let dir = catalog_dir.join("curated").join(domain);
    fs::create_dir_all(&dir).expect("create domain dir");
    let path = dir.join(format!("{}.json", &card.thm_hash[..16]));
    fs::write(&path, format_curated_card_json(card)).expect("write card");
}

#[test]
fn catalog_query_and_show_cli_filters_json_fields_and_errors() {
    let (help_out, help_code) = run(&["wrela", "catalog", "--help"]).expect("catalog --help");
    assert_eq!(help_code, 0);
    assert!(help_out.contains("query"));
    assert!(help_out.contains("show"));
    assert!(help_out.contains("--proof-scope"));
    assert!(help_out.contains("--head-symbol"));
    assert!(help_out.contains("--max-axioms"));
    assert!(help_out.contains("--relationship"));
    assert!(help_out.contains("--status"));
    assert!(help_out.contains("--min-reuse"));

    let (qhelp_out, qhelp_code) =
        run(&["wrela", "catalog", "query", "--help"]).expect("query --help");
    assert_eq!(qhelp_code, 0);
    assert!(qhelp_out.contains("query"));

    let root = temp_dir("query_show");
    let cas_dir = root.join("cas");
    let catalog_dir = root.join("catalog");
    let mech_path = catalog_dir.join("mechanical.jsonl");
    let cas_s = cas_dir.to_string_lossy().to_string();
    let cat_s = catalog_dir.to_string_lossy().to_string();
    let mech_s = mech_path.to_string_lossy().to_string();

    let (_, seed_code) =
        run(&["wrela", "catalog", "seed", "--cas", &cas_s, "--json"]).expect("seed");
    assert_eq!(seed_code, 0);

    let (_, sync_code) = run(&[
        "wrela",
        "catalog",
        "sync",
        "--cas",
        &cas_s,
        "--out",
        &mech_s,
        "--json",
    ])
    .expect("sync");
    assert_eq!(sync_code, 0);

    let rows = parse_mechanical_jsonl(&fs::read_to_string(&mech_path).expect("read mech"))
        .expect("parse mech");
    assert!(rows.len() >= 10);

    // Query before any curated/ directory exists (mechanical-only degradation).
    let (q_mech_json, q_mech_code) = run(&[
        "wrela",
        "catalog",
        "query",
        "--catalog",
        &cat_s,
        "--head-symbol",
        "wasm_step",
        "--max-axioms",
        "1",
        "--proof-scope",
        "deductive",
        "--relationship",
        "Theorem",
        "--status",
        "uncurated",
        "--limit",
        "3",
        "--json",
    ])
    .expect("query mechanical only");
    assert_eq!(q_mech_code, 0);
    assert!(q_mech_json.contains(r#""total_curated":0"#));
    assert!(q_mech_json.contains(r#""thm_hash":"#));
    assert!(q_mech_json.contains(r#""digest_alg":"v1:sha256""#));
    assert!(q_mech_json.contains(r#""statement_digest":"#));
    assert!(q_mech_json.contains(r#""entry_id":"#));
    assert!(q_mech_json.contains(r#""canonical_statement":"#));
    assert!(q_mech_json.contains(r#""type_signature":"#));
    assert!(q_mech_json.contains(r#""head_symbols":["#));
    assert!(q_mech_json.contains(r#""used_axioms":"#));
    assert!(q_mech_json.contains(r#""proof_scope":"deductive""#));
    assert!(q_mech_json.contains(r#""relationship":{"kind":"theorem"}"#));
    assert!(q_mech_json.contains(r#""reuse_count":"#));
    assert!(q_mech_json.contains(r#""canonical_name":null"#));
    assert!(q_mech_json.contains(r#""domain":null"#));
    assert!(q_mech_json.contains(r#""status":null"#));
    assert!(q_mech_json.contains(r#""aliases":[]"#));
    assert!(q_mech_json.contains(r#""tags":[]"#));
    assert!(q_mech_json.contains(r#""meaning":null"#));
    assert!(q_mech_json.contains(r#""superseded_by":null"#));

    // Seed two curated cards: one active, one deprecated.
    let r0 = &rows[0];
    let r1 = &rows[1];
    let card0 = CuratedCard {
        schema_version: CATALOG_SCHEMA_VERSION,
        digest_alg: r0.digest_alg.clone(),
        thm_hash: to_hex(&r0.thm_hash),
        statement_digest: to_hex(&r0.statement_digest),
        canonical_name: "logic.bool.true_def".to_owned(),
        aliases: vec!["truth_const_def".to_owned()],
        meaning: "Defines boolean true as reflexivity of boolean identity.".to_owned(),
        tags: vec!["logic".to_owned(), "bool".to_owned(), "foundational".to_owned()],
        status: CuratedCardStatus::Curated,
        superseded_by: None,
        curated_by: "curator-agent".to_owned(),
        curated_commit: "abc1234".to_owned(),
    };
    let card1 = CuratedCard {
        schema_version: CATALOG_SCHEMA_VERSION,
        digest_alg: r1.digest_alg.clone(),
        thm_hash: to_hex(&r1.thm_hash),
        statement_digest: to_hex(&r1.statement_digest),
        canonical_name: "logic.bool.truth_old".to_owned(),
        aliases: vec!["old_truth_thm".to_owned()],
        meaning: "Deprecated boolean truth theorem card.".to_owned(),
        tags: vec!["logic".to_owned(), "deprecated_tag".to_owned()],
        status: CuratedCardStatus::Deprecated,
        superseded_by: None,
        curated_by: "curator-agent".to_owned(),
        curated_commit: "abc1234".to_owned(),
    };
    write_card(&catalog_dir, "logic", &card0);
    write_card(&catalog_dir, "logic", &card1);

    // Query with --text, --status active, --min-reuse.
    let (q_cur_json, q_cur_code) = run(&[
        "wrela",
        "catalog",
        "query",
        "--catalog",
        &cat_s,
        "--text",
        "truth_const_def",
        "--status",
        "active",
        "--min-reuse",
        "1",
        "--json",
    ])
    .expect("query curated active");
    assert_eq!(q_cur_code, 0);
    assert!(q_cur_json.contains(r#""total_curated":2"#));
    assert!(q_cur_json.contains(r#""total_matched":1"#));
    assert!(q_cur_json.contains(r#""canonical_name":"logic.bool.true_def""#));
    assert!(q_cur_json.contains(r#""domain":"logic""#));
    assert!(q_cur_json.contains(r#""status":"curated""#));
    assert!(q_cur_json.contains(r#""aliases":["truth_const_def"]"#));
    assert!(q_cur_json.contains(r#""tags":["logic","bool","foundational"]"#));

    let (q_cur_text, q_cur_text_code) = run(&[
        "wrela",
        "catalog",
        "query",
        "--catalog",
        &cat_s,
        "--status",
        "deprecated",
    ])
    .expect("query curated text");
    assert_eq!(q_cur_text_code, 0);
    assert!(q_cur_text.contains("OK: catalog query"));
    assert!(q_cur_text.contains("logic.bool.truth_old"));

    // Show by canonical_name, alias, full hash, and unique prefix.
    let (s_name_json, s_name_code) = run(&[
        "wrela",
        "catalog",
        "show",
        "logic.bool.true_def",
        "--catalog",
        &cat_s,
        "--json",
    ])
    .expect("show by canonical_name");
    assert_eq!(s_name_code, 0);
    assert!(s_name_json.contains(&format!(r#""thm_hash":"{}""#, card0.thm_hash)));
    assert!(s_name_json.contains(r#""canonical_name":"logic.bool.true_def""#));
    assert!(s_name_json.contains(r#""domain":"logic""#));

    let (s_alias_json, s_alias_code) = run(&[
        "wrela",
        "catalog",
        "show",
        "--catalog",
        &cat_s,
        "truth_const_def",
        "--json",
    ])
    .expect("show by alias");
    assert_eq!(s_alias_code, 0);
    assert_eq!(s_alias_json, s_name_json);

    let (s_hash_json, s_hash_code) = run(&[
        "wrela",
        "catalog",
        "show",
        &card0.thm_hash,
        "--catalog",
        &cat_s,
        "--json",
    ])
    .expect("show by full hash");
    assert_eq!(s_hash_code, 0);
    assert_eq!(s_hash_json, s_name_json);

    let (s_pref_text, s_pref_code) = run(&[
        "wrela",
        "catalog",
        "show",
        &card0.thm_hash[..12],
        "--catalog",
        &cat_s,
    ])
    .expect("show by prefix text");
    assert_eq!(s_pref_code, 0);
    assert!(s_pref_text.contains("OK: catalog entry logic.bool.true_def"));

    // Ambiguous 1-char hex prefix must error cleanly.
    let mut amb_char: Option<String> = None;
    for ch in "0123456789abcdef".chars() {
        let p = ch.to_string();
        if rows
            .iter()
            .filter(|r| to_hex(&r.thm_hash).starts_with(&p))
            .count()
            >= 2
        {
            amb_char = Some(p);
            break;
        }
    }
    let amb = amb_char.expect("ambiguous hex char");
    let amb_err = run(&["wrela", "catalog", "show", &amb, "--catalog", &cat_s])
        .expect_err("ambiguous prefix must fail");
    assert!(amb_err.contains("ambiguous"), "got: {amb_err}");

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn live_wrela_cli_and_holw_core_replay_succeed_after_deleting_catalog() {
    let root = temp_dir("live_cli_replay");
    let report = benchmark_catalog_preloaded_reuse(&root, &MiningConfig::default())
        .expect("benchmark_catalog_preloaded_reuse");
    assert!(report.preloaded_proof_ops < report.cold_proof_ops);
    assert!(report.replay_after_catalog_delete_ok);

    let cas_dir = root.join("cas");
    let catalog_dir = root.join("catalog");
    assert!(!catalog_dir.exists(), "catalog dir must already be deleted");

    // Verify real `wrela replay --cas <dir>` succeeds with catalog deleted.
    let wrela_bin = env!("CARGO_BIN_EXE_wrela");
    let replay_out = Command::new(wrela_bin)
        .args(["replay", "--cas", &cas_dir.to_string_lossy()])
        .output()
        .expect("run wrela replay");
    assert!(
        replay_out.status.success(),
        "wrela replay failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&replay_out.stdout),
        String::from_utf8_lossy(&replay_out.stderr)
    );

    // Also verify `wrela catalog query --json` & `show --json` via real compiled binary against repo's archive/catalog.
    let ws_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf();
    let repo_catalog = ws_root.join("archive").join("catalog");
    let q_out = Command::new(wrela_bin)
        .args([
            "catalog",
            "query",
            "--catalog",
            &repo_catalog.to_string_lossy(),
            "--head-symbol",
            "wasm_step",
            "--proof-scope",
            "deductive",
            "--limit",
            "5",
            "--json",
        ])
        .output()
        .expect("run wrela catalog query");
    assert!(
        q_out.status.success(),
        "wrela catalog query failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&q_out.stdout),
        String::from_utf8_lossy(&q_out.stderr)
    );
    let q_stdout = String::from_utf8_lossy(&q_out.stdout);
    assert!(q_stdout.contains(r#""schema_version":1"#));
    assert!(q_stdout.contains(r#""hits":["#));
    assert!(q_stdout.contains(r#""wasm_step""#));

    let _ = fs::remove_dir_all(&root);
}
