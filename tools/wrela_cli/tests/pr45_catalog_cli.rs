#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use archive_discovery::{
    format_curated_card_json, parse_mechanical_jsonl, CuratedCard, CuratedCardStatus,
    CATALOG_SCHEMA_VERSION,
};
use holw_core::sha256::to_hex;
use wrela_cli::{execute_command_with_status, parse_cli_args};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_pr45_cli_{tag}_{}_{n}",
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

fn git_ok(repo: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .current_dir(repo)
        .args(args)
        .output()
        .expect("spawn git");
    assert!(
        out.status.success(),
        "git {:?} failed:\nstdout: {}\nstderr: {}",
        args,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_owned()
}

fn init_temp_git_repo(repo: &Path) {
    git_ok(repo, &["init", "-b", "main"]);
    git_ok(repo, &["config", "user.name", "Wrela Test"]);
    git_ok(repo, &["config", "user.email", "test@wrela.local"]);
    git_ok(repo, &["config", "commit.gpgsign", "false"]);
}

#[test]
fn catalog_queue_and_validate_cli_roundtrip_on_seeded_cas() {
    let (help_out, help_code) = run(&["wrela", "catalog", "--help"]).expect("catalog --help");
    assert_eq!(help_code, 0);
    assert!(help_out.contains("queue"));
    assert!(help_out.contains("validate"));

    let root = temp_dir("queue_validate");
    let cas_dir = root.join("cas");
    let catalog_dir = root.join("catalog");
    let mech_path = catalog_dir.join("mechanical.jsonl");
    let cas_s = cas_dir.to_string_lossy().to_string();
    let cat_s = catalog_dir.to_string_lossy().to_string();
    let mech_s = mech_path.to_string_lossy().to_string();

    let (_, seed_code) =
        run(&["wrela", "catalog", "seed", "--cas", &cas_s, "--json"]).expect("catalog seed");
    assert_eq!(seed_code, 0);

    let (_, sync_code) = run(&[
        "wrela",
        "catalog",
        "sync",
        "--cas",
        &cas_s,
        "--out",
        &mech_s,
        "--commit",
        "seedcommit1234",
        "--json",
    ])
    .expect("catalog sync");
    assert_eq!(sync_code, 0);

    // Queue top 5 uncurated theorems in JSON and text modes.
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
    .expect("catalog queue --json");
    assert_eq!(q_code, 0);
    assert!(q_json.contains(r#""limit":5"#));
    assert!(q_json.contains(r#""dossiers":["#));
    assert!(q_json.contains(r#""const_defs":["#));
    assert!(q_json.contains(r#""used_thms":["#));
    for forbidden in [".rs", "archive/", "specs/", "commit"] {
        assert!(
            !q_json.contains(forbidden),
            "queue JSON must not leak `{forbidden}`"
        );
    }

    let (q_text, q_text_code) = run(&[
        "wrela",
        "catalog",
        "queue",
        "--cas",
        &cas_s,
        "--catalog",
        &cat_s,
        "--limit",
        "5",
    ])
    .expect("catalog queue text");
    assert_eq!(q_text_code, 0);
    assert!(q_text.contains("OK: catalog queue"));
    assert!(q_text.contains("shown=5"));

    // Validate with empty/missing curated/ directory passes with --cas.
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
    .expect("catalog validate empty");
    assert_eq!(v_code, 0);
    assert!(v_out.contains(r#""ok":true"#));
    assert!(v_out.contains(r#""cas_checked":true"#));

    // Write a valid curated card for row 0 and re-validate.
    let mech_raw = fs::read_to_string(&mech_path).expect("read mech");
    let rows = parse_mechanical_jsonl(&mech_raw).expect("parse mech");
    let r0 = &rows[0];
    let card = CuratedCard {
        schema_version: CATALOG_SCHEMA_VERSION,
        digest_alg: r0.digest_alg.clone(),
        thm_hash: to_hex(&r0.thm_hash),
        statement_digest: to_hex(&r0.statement_digest),
        canonical_name: "logic.bool.true_def".to_owned(),
        aliases: vec!["truth_definition".to_owned()],
        meaning: "Defines boolean truth as reflexivity of the boolean identity function."
            .to_owned(),
        tags: vec!["logic".to_owned(), "bool".to_owned()],
        status: CuratedCardStatus::Curated,
        superseded_by: None,
        curated_by: "curator-agent".to_owned(),
        curated_commit: "abc1234".to_owned(),
    };
    let logic_dir = catalog_dir.join("curated").join("logic");
    fs::create_dir_all(&logic_dir).expect("mkdir logic");
    let card_path = logic_dir.join(format!("{}.json", &card.thm_hash[..16]));
    fs::write(&card_path, format_curated_card_json(&card)).expect("write card");

    let (v2_out, v2_code) = run(&[
        "wrela",
        "catalog",
        "validate",
        "--catalog",
        &cat_s,
        "--cas",
        &cas_s,
        "--json",
    ])
    .expect("catalog validate curated");
    assert_eq!(v2_code, 0);
    assert!(v2_out.contains(r#""ok":true"#));
    assert!(v2_out.contains(r#""curated_cards":1"#));

    // Queue now excludes r0 as a dossier (even though downstream theorems may cite r0 in used_thms).
    let (q2_json, _) = run(&[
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
    .expect("catalog queue after curate");
    assert!(q2_json.contains(r#""curated_count":1"#));
    let dossier_marker = format!(r#""thm_hash":"{}","statement_digest":"#, card.thm_hash);
    assert!(
        !q2_json.contains(&dossier_marker),
        "already curated theorem must be excluded from queue dossiers"
    );

    // Tamper statement_digest and verify validate fails with structured JSON diagnostic.
    let mut bad_card = card.clone();
    bad_card.statement_digest = "0".repeat(64);
    fs::write(&card_path, format_curated_card_json(&bad_card)).expect("write bad card");
    let err = run(&[
        "wrela",
        "catalog",
        "validate",
        "--catalog",
        &cat_s,
        "--json",
    ])
    .expect_err("tampered card must fail validate");
    assert!(err.contains(r#""ok":false"#));
    assert!(err.contains("statement_digest_mismatch"));

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn live_parallel_curated_branches_merge_conflict_free_and_respect_scope_isolation() {
    let root = temp_dir("live_git");
    let cas_dir = root.join("cas");
    let repo_dir = root.join("repo");
    fs::create_dir_all(&repo_dir).expect("mkdir repo");

    let cas_s = cas_dir.to_string_lossy().to_string();
    let (_, seed_code) =
        run(&["wrela", "catalog", "seed", "--cas", &cas_s, "--json"]).expect("seed cas");
    assert_eq!(seed_code, 0);

    // Seed temporary git repository with mechanical.jsonl and scripts/check-scope-isolation.sh.
    init_temp_git_repo(&repo_dir);
    let repo_catalog = repo_dir.join("archive").join("catalog");
    fs::create_dir_all(&repo_catalog).expect("mkdir archive/catalog");
    let mech_path = repo_catalog.join("mechanical.jsonl");
    let mech_s = mech_path.to_string_lossy().to_string();
    let (_, sync_code) = run(&[
        "wrela",
        "catalog",
        "sync",
        "--cas",
        &cas_s,
        "--out",
        &mech_s,
    ])
    .expect("sync mech into repo");
    assert_eq!(sync_code, 0);

    let ws_root = workspace_root();
    let script_dst = repo_dir.join("scripts").join("check-scope-isolation.sh");
    fs::create_dir_all(script_dst.parent().expect("scripts dir")).expect("mkdir scripts");
    fs::copy(
        ws_root.join("scripts").join("check-scope-isolation.sh"),
        &script_dst,
    )
    .expect("copy check-scope-isolation.sh");

    git_ok(&repo_dir, &["add", "."]);
    git_ok(&repo_dir, &["commit", "-m", "base: mechanical catalog"]);
    let base_sha = git_ok(&repo_dir, &["rev-parse", "HEAD"]);

    let rows = parse_mechanical_jsonl(&fs::read_to_string(&mech_path).expect("read mech"))
        .expect("parse mech");
    assert!(rows.len() >= 3);
    let r0 = &rows[0];
    let r1 = &rows[1];
    let r2 = &rows[2];

    let mk_card = |row: &archive_discovery::MechanicalCatalogRow, cname: &str, meaning: &str| {
        CuratedCard {
            schema_version: CATALOG_SCHEMA_VERSION,
            digest_alg: row.digest_alg.clone(),
            thm_hash: to_hex(&row.thm_hash),
            statement_digest: to_hex(&row.statement_digest),
            canonical_name: cname.to_owned(),
            aliases: vec![],
            meaning: meaning.to_owned(),
            tags: vec!["logic".to_owned()],
            status: CuratedCardStatus::Curated,
            superseded_by: None,
            curated_by: "blind-curator".to_owned(),
            curated_commit: String::new(),
        }
    };

    // Branch A: curate r0 in archive/catalog/curated/logic/<hash16>.json
    git_ok(&repo_dir, &["checkout", "-b", "curate-a", &base_sha]);
    let card_a = mk_card(
        r0,
        "logic.bool.true_def",
        "Boolean truth constant definition.",
    );
    let logic_dir = repo_catalog.join("curated").join("logic");
    fs::create_dir_all(&logic_dir).expect("mkdir logic a");
    fs::write(
        logic_dir.join(format!("{}.json", &card_a.thm_hash[..16])),
        format_curated_card_json(&card_a),
    )
    .expect("write card a");
    git_ok(&repo_dir, &["add", "archive/catalog/curated"]);
    git_ok(&repo_dir, &["commit", "-m", "curate: theorem A"]);

    // Branch B (parallel from same base): curate r1 in the SAME domain directory logic/
    git_ok(&repo_dir, &["checkout", "-b", "curate-b", &base_sha]);
    let card_b = mk_card(r1, "logic.bool.truth", "Boolean truth theorem.");
    fs::create_dir_all(&logic_dir).expect("mkdir logic b");
    fs::write(
        logic_dir.join(format!("{}.json", &card_b.thm_hash[..16])),
        format_curated_card_json(&card_b),
    )
    .expect("write card b");
    git_ok(&repo_dir, &["add", "archive/catalog/curated"]);
    git_ok(&repo_dir, &["commit", "-m", "curate: theorem B"]);

    // Merge both parallel curation branches into main with ZERO git merge conflicts.
    git_ok(&repo_dir, &["checkout", "main"]);
    git_ok(&repo_dir, &["merge", "--no-ff", "--no-edit", "curate-a"]);
    git_ok(&repo_dir, &["merge", "--no-ff", "--no-edit", "curate-b"]);

    // Verify wrela catalog validate passes via real CLI binary.
    let wrela_bin = env!("CARGO_BIN_EXE_wrela");
    let val_out = Command::new(wrela_bin)
        .args([
            "catalog",
            "validate",
            "--catalog",
            &repo_catalog.to_string_lossy(),
            "--cas",
            &cas_s,
            "--json",
        ])
        .output()
        .expect("run wrela catalog validate");
    assert!(
        val_out.status.success(),
        "wrela catalog validate failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&val_out.stdout),
        String::from_utf8_lossy(&val_out.stderr)
    );
    let val_stdout = String::from_utf8_lossy(&val_out.stdout);
    assert!(val_stdout.contains(r#""ok":true"#));
    assert!(val_stdout.contains(r#""curated_cards":2"#));

    // Verify scripts/check-scope-isolation.sh passes (and invokes WRELA_CLI_BIN catalog validate).
    let iso_ok = Command::new("bash")
        .current_dir(&repo_dir)
        .env("WRELA_CLI_BIN", wrela_bin)
        .args([script_dst.to_str().expect("script"), &base_sha])
        .output()
        .expect("run check-scope-isolation.sh");
    assert!(
        iso_ok.status.success(),
        "check-scope-isolation.sh failed on merged curation branches:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&iso_ok.stdout),
        String::from_utf8_lossy(&iso_ok.stderr)
    );
    assert!(
        String::from_utf8_lossy(&iso_ok.stdout).contains("zone=catalog-curation"),
        "expected zone=catalog-curation, got: {}",
        String::from_utf8_lossy(&iso_ok.stdout)
    );

    // Negative control: combining admission (archive/theories/ + mechanical.jsonl) + curation in ONE commit MUST fail.
    let theories_dir = repo_dir.join("archive").join("theories").join("src");
    fs::create_dir_all(&theories_dir).expect("mkdir theories");
    fs::write(theories_dir.join("new_lemma.rs"), "// synthetic admission\n")
        .expect("write theories file");
    let card_c = mk_card(r2, "logic.bool.mixed_commit", "Mixed zone theorem.");
    fs::write(
        logic_dir.join(format!("{}.json", &card_c.thm_hash[..16])),
        format_curated_card_json(&card_c),
    )
    .expect("write card c");
    git_ok(&repo_dir, &["add", "."]);
    git_ok(
        &repo_dir,
        &["commit", "-m", "bad: mix admission and curation"],
    );

    let iso_bad = Command::new("bash")
        .current_dir(&repo_dir)
        .env("WRELA_CLI_BIN", wrela_bin)
        .args([script_dst.to_str().expect("script"), "HEAD~1"])
        .output()
        .expect("run check-scope-isolation.sh on mixed commit");
    assert!(
        !iso_bad.status.success(),
        "mixed admission + curation commit must fail check-scope-isolation.sh"
    );
    let iso_bad_err = String::from_utf8_lossy(&iso_bad.stderr);
    assert!(
        iso_bad_err.contains("mixes multiple disjoint write zones")
            && iso_bad_err.contains("archive-proofs")
            && iso_bad_err.contains("catalog-curation"),
        "expected mixed write-zone error, got: {iso_bad_err}"
    );

    let _ = fs::remove_dir_all(&root);
}
