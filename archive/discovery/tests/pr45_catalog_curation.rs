#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use archive_discovery::{
    build_curation_queue, build_mechanical_catalog, build_seeded_catalog_cas,
    format_curated_card_json, is_valid_canonical_name, load_curated_cards, parse_curated_card_json,
    sync_mechanical_catalog, validate_catalog, CuratedCard, CuratedCardStatus,
    MechanicalCatalogRow, CATALOG_SCHEMA_VERSION, DEFAULT_DIGEST_ALG,
};
use archive_prelude::admit_prelude;
use holw_core::core::Core;
use holw_core::hol::{HolArena, ProofOp, TermKind, CONST_WASM_STEP};
use holw_core::holb::encode_holb;
use holw_core::relation::Relationship;
use holw_core::sha256::{to_hex, Hash};
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true, ProofBuilder};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_pr45_catalog_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn make_card_for_row(
    row: &MechanicalCatalogRow,
    canonical_name: &str,
    meaning: &str,
) -> CuratedCard {
    CuratedCard {
        schema_version: CATALOG_SCHEMA_VERSION,
        digest_alg: row.digest_alg.clone(),
        thm_hash: to_hex(&row.thm_hash),
        statement_digest: to_hex(&row.statement_digest),
        canonical_name: canonical_name.to_owned(),
        aliases: vec![format!("alias_{}", row.entry_id)],
        meaning: meaning.to_owned(),
        tags: vec!["logic".to_owned(), "seeded".to_owned()],
        status: CuratedCardStatus::Curated,
        superseded_by: None,
        curated_by: "curator-agent".to_owned(),
        curated_commit: "0123456789abcdef".to_owned(),
    }
}

fn write_card(catalog_dir: &Path, domain: &str, card: &CuratedCard) -> PathBuf {
    let dir = catalog_dir.join("curated").join(domain);
    fs::create_dir_all(&dir).expect("create domain dir");
    let fname = format!("{}.json", &card.thm_hash[..16]);
    let path = dir.join(fname);
    fs::write(&path, format_curated_card_json(card)).expect("write curated card");
    path
}

fn admit_u32_refl(core: &mut Core, n: u32) -> Hash {
    let mut arena = HolArena::new();
    let lit = arena.intern_term(TermKind::U32Lit(n));
    let holb = encode_holb(&arena, &[ProofOp::Refl(lit)]).expect("encode refl");
    core.admit(&holb, Relationship::Theorem)
        .expect("admit u32 refl")
        .thm_hash
}

fn admit_ref_conj(
    core: &mut Core,
    prelude_truth: Hash,
    prelude_and_def: Hash,
    dep_thm: Hash,
    n: u32,
) -> Hash {
    let mut arena = HolArena::new();
    let lit = arena.intern_term(TermKind::U32Lit(n));
    let eq_n = arena.mk_eq_typed(arena.ty_u32(), lit, lit);
    let c_true = mk_c_true(&mut arena);
    let mut pb = ProofBuilder::new(&mut arena);
    let th_truth = pb.ref_thm(prelude_truth);
    let th_and_def = pb.ref_thm(prelude_and_def);
    let th_dep = pb.ref_thm(dep_thm);
    let th_n = pb.refl(lit);
    let dep_eq_t = pb.deduct(th_dep, th_truth);
    let th_dep_true = pb.eq_mp(dep_eq_t, th_dep);
    let _ = pb.conj(th_dep_true, c_true, th_n, eq_n, th_truth, th_and_def);
    let holb = pb.encode_holb().expect("encode ref conj");
    core.admit(&holb, Relationship::Theorem)
        .expect("admit ref conj")
        .thm_hash
}

#[test]
fn curated_card_schema_roundtrip_and_strict_parser_checks() {
    assert!(is_valid_canonical_name("logic.bool.and_comm"));
    assert!(is_valid_canonical_name("arith.bv32.xor_self_zero"));
    assert!(is_valid_canonical_name("a0.b_1"));
    assert!(!is_valid_canonical_name("single"));
    assert!(!is_valid_canonical_name("Logic.bool.true"));
    assert!(!is_valid_canonical_name("logic.0bad"));
    assert!(!is_valid_canonical_name("logic._bad"));
    assert!(!is_valid_canonical_name("logic..bad"));
    assert!(!is_valid_canonical_name(".logic.bad"));
    assert!(!is_valid_canonical_name("logic.bad."));
    assert!(!is_valid_canonical_name("logic.bad-name"));

    let card = CuratedCard {
        schema_version: CATALOG_SCHEMA_VERSION,
        digest_alg: DEFAULT_DIGEST_ALG.to_owned(),
        thm_hash: "a".repeat(64),
        statement_digest: "b".repeat(64),
        canonical_name: "arith.bv32.xor_self_zero".to_owned(),
        aliases: vec!["xor_self_cancel".to_owned()],
        meaning: "Bitwise XOR of any 32-bit word with itself equals zero.".to_owned(),
        tags: vec![
            "arith".to_owned(),
            "bv32".to_owned(),
            "xor".to_owned(),
            "identity".to_owned(),
        ],
        status: CuratedCardStatus::Curated,
        superseded_by: None,
        curated_by: "curator-agent".to_owned(),
        curated_commit: "deadbeef".to_owned(),
    };

    let formatted = format_curated_card_json(&card);
    let parsed = parse_curated_card_json(&formatted).expect("parse canonical curated card");
    assert_eq!(parsed, card);
    assert_eq!(format_curated_card_json(&parsed), formatted);

    // Reject unknown field.
    let with_unknown = formatted.replace(
        "  \"curated_commit\": \"deadbeef\"\n",
        "  \"curated_commit\": \"deadbeef\",\n  \"extra_field\": \"bad\"\n",
    );
    assert!(
        parse_curated_card_json(&with_unknown).is_err(),
        "unknown field must be rejected"
    );

    // Reject missing field.
    let missing_meaning = formatted.replace(
        "  \"meaning\": \"Bitwise XOR of any 32-bit word with itself equals zero.\",\n",
        "",
    );
    assert!(
        parse_curated_card_json(&missing_meaning).is_err(),
        "missing field must be rejected"
    );

    // Reject invalid status.
    let bad_status = formatted.replace("\"status\": \"curated\"", "\"status\": \"draft\"");
    assert!(
        parse_curated_card_json(&bad_status).is_err(),
        "invalid status must be rejected"
    );

    // Reject unsupported schema_version.
    let bad_ver = formatted.replace("\"schema_version\": 1", "\"schema_version\": 99");
    assert!(
        parse_curated_card_json(&bad_ver).is_err(),
        "unsupported schema_version must be rejected"
    );
}

#[test]
fn curation_queue_excludes_curated_sorts_expands_defs_and_leaks_zero_provenance() {
    // Deliberately put leaky tokens in the temp path to prove queue output never echoes paths.
    let root = temp_dir("archive_specs_commit_rs_queue");
    let cas_dir = root.join("archive").join("specs").join("cas");
    let catalog_dir = root.join("archive").join("catalog");

    let mut core = Core::open(&cas_dir).expect("open cas");
    let prelude = admit_prelude(&mut core).expect("admit prelude");

    let tie_a = admit_u32_refl(&mut core, 101);
    let tie_b = admit_u32_refl(&mut core, 102);
    let hot = admit_u32_refl(&mut core, 103);

    // Give `hot` 3 dependents, and `tie_a` & `tie_b` 1 dependent each (same reuse_count, distinct entry_id).
    for n in 200u32..203u32 {
        let _ = admit_ref_conj(&mut core, prelude.refs.truth, prelude.refs.and_def, hot, n);
    }
    let dep_on_a = admit_ref_conj(&mut core, prelude.refs.truth, prelude.refs.and_def, tie_a, 300);
    let _ = admit_ref_conj(&mut core, prelude.refs.truth, prelude.refs.and_def, tie_b, 301);
    drop(core);

    let replayed = Core::replay(&cas_dir).expect("replay cas");
    sync_mechanical_catalog(
        &replayed,
        &catalog_dir.join("mechanical.jsonl"),
        false,
        "commit_secret_marker_abc123",
    )
    .expect("sync mechanical");
    let rows = build_mechanical_catalog(&replayed, "commit_secret_marker_abc123").expect("rows");

    // Curate `hot` and `prelude.refs.true_def` so they MUST be excluded from the queue.
    let hot_row = rows.iter().find(|r| r.thm_hash == hot).expect("hot row");
    let truth_def_row = rows
        .iter()
        .find(|r| r.thm_hash == prelude.refs.true_def)
        .expect("truth_def row");
    write_card(
        &catalog_dir,
        "arith",
        &make_card_for_row(hot_row, "arith.u32.hot_refl", "Reflexivity of 103u32."),
    );
    write_card(
        &catalog_dir,
        "logic",
        &make_card_for_row(
            truth_def_row,
            "logic.bool.true_def",
            "Definition of boolean truth.",
        ),
    );

    let loaded = load_curated_cards(&catalog_dir).expect("load curated cards");
    assert_eq!(loaded.len(), 2);
    // Deterministic ordering by relative path: arith/... comes before logic/...
    assert!(loaded[0].0.to_string_lossy().contains("arith"));
    assert!(loaded[1].0.to_string_lossy().contains("logic"));

    let report = build_curation_queue(&replayed, &catalog_dir, 100).expect("build queue");
    assert_eq!(report.total_admitted, rows.len());
    assert_eq!(report.curated_count, 2);
    assert_eq!(report.uncurated_count, rows.len() - 2);
    assert_eq!(report.dossiers.len(), rows.len() - 2);

    // Excluded curated hashes must not appear.
    assert!(
        !report.dossiers.iter().any(|d| d.thm_hash == hot),
        "curated hot hash must be excluded"
    );
    assert!(
        !report
            .dossiers
            .iter()
            .any(|d| d.thm_hash == prelude.refs.true_def),
        "curated truth_def hash must be excluded"
    );

    // Strict ordering: reuse_count DESC, then entry_id ASC.
    for pair in report.dossiers.windows(2) {
        let a = &pair[0];
        let b = &pair[1];
        assert!(
            a.reuse_count > b.reuse_count
                || (a.reuse_count == b.reuse_count && a.entry_id < b.entry_id),
            "queue out of order: ({}, {}) before ({}, {})",
            a.reuse_count,
            a.entry_id,
            b.reuse_count,
            b.entry_id
        );
    }

    // Tie-break check: tie_a and tie_b both have reuse_count == 1, tie_a has smaller entry_id.
    let pos_a = report
        .dossiers
        .iter()
        .position(|d| d.thm_hash == tie_a)
        .expect("tie_a in queue");
    let pos_b = report
        .dossiers
        .iter()
        .position(|d| d.thm_hash == tie_b)
        .expect("tie_b in queue");
    assert_eq!(report.dossiers[pos_a].reuse_count, 1);
    assert_eq!(report.dossiers[pos_b].reuse_count, 1);
    assert!(
        pos_a < pos_b,
        "equal reuse_count must tie-break by entry_id ascending"
    );

    // Check Kernel::const_def unfolding AND direct used_thms canonical statements on `dep_on_a`
    // (which concludes `true /\ (300u32 = 300u32)` and cites prelude.truth, prelude.and_def, tie_a).
    let dep_dossier = report
        .dossiers
        .iter()
        .find(|d| d.thm_hash == dep_on_a)
        .expect("dep_on_a in queue");
    let def_symbols: HashSet<&str> = dep_dossier
        .const_defs
        .iter()
        .map(|d| d.symbol.as_str())
        .collect();
    assert!(
        def_symbols.contains("true") && def_symbols.contains("and"),
        "expected unfolded const_defs for `true` and `and`, got: {:?}",
        dep_dossier.const_defs
    );
    assert!(
        !def_symbols.contains("eq"),
        "built-in `eq` must not appear in Kernel::const_def list"
    );
    for cd in &dep_dossier.const_defs {
        assert!(
            replayed.kernel().const_def(cd.const_id).is_some(),
            "every unfolded const_def must come from Kernel::const_def"
        );
        assert!(!cd.definition.is_empty());
    }

    let used_hashes: HashSet<Hash> = dep_dossier.used_thms.iter().map(|u| u.thm_hash).collect();
    assert!(used_hashes.contains(&tie_a));
    assert!(used_hashes.contains(&prelude.refs.truth));
    assert!(used_hashes.contains(&prelude.refs.and_def));
    let tie_a_dep = dep_dossier
        .used_thms
        .iter()
        .find(|u| u.thm_hash == tie_a)
        .expect("tie_a in used_thms");
    assert_eq!(tie_a_dep.canonical_statement, "101u32 = 101u32");

    // Truncation by `--limit`.
    let limited = build_curation_queue(&replayed, &catalog_dir, 3).expect("limited queue");
    assert_eq!(limited.dossiers.len(), 3);
    assert_eq!(limited.dossiers, report.dossiers[..3]);

    // Blindness check on BOTH JSON and text output: ZERO source filenames or provenance markers.
    let json = report.to_json();
    let text = report.to_text();
    for forbidden in [".rs", "archive/", "specs/", "commit"] {
        assert!(
            !json.contains(forbidden),
            "blind queue JSON leaked forbidden token `{forbidden}`: {json}"
        );
        assert!(
            !text.contains(forbidden),
            "blind queue text leaked forbidden token `{forbidden}`: {text}"
        );
    }

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn validate_catalog_accepts_valid_and_rejects_every_violation() {
    let root = temp_dir("validate");
    let cas_dir = root.join("cas");
    let catalog_dir = root.join("catalog");

    let mut core = Core::open(&cas_dir).expect("open cas");
    let _prelude = admit_prelude(&mut core).expect("admit prelude");
    let h1 = admit_u32_refl(&mut core, 1);
    let h2 = admit_u32_refl(&mut core, 2);
    let h3 = admit_u32_refl(&mut core, 3);
    drop(core);

    let replayed = Core::replay(&cas_dir).expect("replay cas");
    sync_mechanical_catalog(
        &replayed,
        &catalog_dir.join("mechanical.jsonl"),
        false,
        "deadbeef",
    )
    .expect("sync mechanical");
    let rows = build_mechanical_catalog(&replayed, "deadbeef").expect("rows");
    let r1 = rows.iter().find(|r| r.thm_hash == h1).expect("r1");
    let r2 = rows.iter().find(|r| r.thm_hash == h2).expect("r2");
    let r3 = rows.iter().find(|r| r.thm_hash == h3).expect("r3");

    // 0. Valid with missing curated/ directory and with empty curated/ directory.
    let rep_no_dir = validate_catalog(&catalog_dir, Some(&replayed)).expect("validate missing dir");
    assert!(rep_no_dir.ok, "missing curated/ should pass: {:?}", rep_no_dir);
    assert_eq!(rep_no_dir.curated_cards, 0);
    assert!(rep_no_dir.cas_checked);

    fs::create_dir_all(catalog_dir.join("curated")).expect("mkdir curated");
    let rep_empty = validate_catalog(&catalog_dir, Some(&replayed)).expect("validate empty dir");
    assert!(rep_empty.ok, "empty curated/ should pass: {:?}", rep_empty);

    // Valid superseded card + active replacement reusing the same canonical_name across domains.
    let mut c1_sup = make_card_for_row(r1, "arith.u32.refl_v1", "Superseded reflexivity theorem.");
    c1_sup.status = CuratedCardStatus::Superseded;
    c1_sup.superseded_by = Some(to_hex(&r2.thm_hash));
    let c2_act = make_card_for_row(r2, "arith.u32.refl_v1", "Active replacement theorem.");
    write_card(&catalog_dir, "arith", &c1_sup);
    write_card(&catalog_dir, "logic", &c2_act);

    let rep_valid = validate_catalog(&catalog_dir, Some(&replayed)).expect("validate valid cards");
    assert!(rep_valid.ok, "valid cards should pass: {:?}", rep_valid);
    assert_eq!(rep_valid.curated_cards, 2);
    assert_eq!(rep_valid.active_curated_cards, 1);

    let reset_curated = || {
        let curated = catalog_dir.join("curated");
        let _ = fs::remove_dir_all(&curated);
        fs::create_dir_all(&curated).expect("recreate curated");
    };

    // 1. Unknown thm_hash.
    reset_curated();
    let mut bad_unknown = make_card_for_row(r1, "arith.u32.unknown", "Unknown hash.");
    bad_unknown.thm_hash = "f".repeat(64);
    write_card(&catalog_dir, "arith", &bad_unknown);
    let rep = validate_catalog(&catalog_dir, None).expect("validate unknown thm_hash");
    assert!(!rep.ok);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "unknown_thm_hash"),
        "expected unknown_thm_hash, got {:?}",
        rep.diagnostics
    );

    // 2. Filename/hash prefix mismatch.
    reset_curated();
    let c1 = make_card_for_row(r1, "arith.u32.bad_fname", "Filename mismatch.");
    let logic_dir = catalog_dir.join("curated").join("logic");
    fs::create_dir_all(&logic_dir).expect("mkdir logic");
    fs::write(
        logic_dir.join("0000000000000000.json"),
        format_curated_card_json(&c1),
    )
    .expect("write mismatched filename");
    let rep = validate_catalog(&catalog_dir, None).expect("validate filename mismatch");
    assert!(!rep.ok);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "filename_hash_mismatch"),
        "expected filename_hash_mismatch, got {:?}",
        rep.diagnostics
    );

    // 3. Mismatched statement_digest.
    reset_curated();
    let mut bad_stmt = make_card_for_row(r1, "arith.u32.bad_stmt", "Wrong statement digest.");
    bad_stmt.statement_digest = "0".repeat(64);
    write_card(&catalog_dir, "arith", &bad_stmt);
    let rep = validate_catalog(&catalog_dir, None).expect("validate stmt digest mismatch");
    assert!(!rep.ok);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "statement_digest_mismatch"),
        "expected statement_digest_mismatch, got {:?}",
        rep.diagnostics
    );

    // 4. Mismatched digest_alg.
    reset_curated();
    let mut bad_alg = make_card_for_row(r1, "arith.u32.bad_alg", "Wrong digest alg.");
    bad_alg.digest_alg = "v2:sha512+sha3_512".to_owned();
    write_card(&catalog_dir, "arith", &bad_alg);
    let rep = validate_catalog(&catalog_dir, None).expect("validate digest_alg mismatch");
    assert!(!rep.ok);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "digest_alg_mismatch"),
        "expected digest_alg_mismatch, got {:?}",
        rep.diagnostics
    );

    // 5. Duplicate active canonical_name across distinct domain directories.
    reset_curated();
    let dup_a = make_card_for_row(r1, "shared.domain.dup_name", "First active theorem.");
    let dup_b = make_card_for_row(r2, "shared.domain.dup_name", "Second active theorem.");
    write_card(&catalog_dir, "logic", &dup_a);
    write_card(&catalog_dir, "arith", &dup_b);
    let rep = validate_catalog(&catalog_dir, None).expect("validate duplicate canonical_name");
    assert!(!rep.ok);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "duplicate_active_canonical_name"),
        "expected duplicate_active_canonical_name, got {:?}",
        rep.diagnostics
    );

    // 6. Dangling superseded_by AND self-supersede.
    reset_curated();
    let mut dangling = make_card_for_row(r1, "arith.u32.dangling_sup", "Dangling target.");
    dangling.status = CuratedCardStatus::Superseded;
    dangling.superseded_by = Some("e".repeat(64));
    write_card(&catalog_dir, "arith", &dangling);
    let mut self_sup = make_card_for_row(r2, "arith.u32.self_sup", "Self supersede.");
    self_sup.status = CuratedCardStatus::Superseded;
    self_sup.superseded_by = Some(to_hex(&r2.thm_hash));
    write_card(&catalog_dir, "arith", &self_sup);
    let rep = validate_catalog(&catalog_dir, None).expect("validate bad superseded_by");
    assert!(!rep.ok);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "dangling_superseded_by"),
        "expected dangling_superseded_by, got {:?}",
        rep.diagnostics
    );
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "self_supersede"),
        "expected self_supersede, got {:?}",
        rep.diagnostics
    );

    // 7. Non-canonical JSON formatting (compact or extra whitespace).
    reset_curated();
    let c3 = make_card_for_row(r3, "arith.u32.non_canon", "Non-canonical spacing.");
    let non_canon = format_curated_card_json(&c3).replace("  \"schema_version\":", "    \"schema_version\":");
    let arith_dir = catalog_dir.join("curated").join("arith");
    fs::create_dir_all(&arith_dir).expect("mkdir arith");
    fs::write(arith_dir.join(format!("{}.json", &c3.thm_hash[..16])), non_canon)
        .expect("write non-canonical json");
    let rep = validate_catalog(&catalog_dir, None).expect("validate non-canonical json");
    assert!(!rep.ok);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "non_canonical_json"),
        "expected non_canonical_json, got {:?}",
        rep.diagnostics
    );

    // 8. Non-.json file under curated/.
    reset_curated();
    let notes_dir = catalog_dir.join("curated").join("logic");
    fs::create_dir_all(&notes_dir).expect("mkdir notes");
    fs::write(notes_dir.join("notes.txt"), "not allowed").expect("write non-json");
    let rep = validate_catalog(&catalog_dir, None).expect("validate non-json file");
    assert!(!rep.ok);
    assert!(
        rep.diagnostics.iter().any(|d| d.code == "non_json_file"),
        "expected non_json_file, got {:?}",
        rep.diagnostics
    );

    // 9. Malformed JSON, invalid canonical_name, empty meaning, and CAS drift.
    reset_curated();
    let bad_dir = catalog_dir.join("curated").join("logic");
    fs::create_dir_all(&bad_dir).expect("mkdir bad");
    fs::write(bad_dir.join("broken.json"), "{not valid json").expect("write broken");
    let mut bad_name = make_card_for_row(r1, "InvalidName", "   ");
    bad_name.canonical_name = "InvalidName".to_owned();
    write_card(&catalog_dir, "arith", &bad_name);
    let rep = validate_catalog(&catalog_dir, None).expect("validate malformed/invalid");
    assert!(!rep.ok);
    assert!(rep.diagnostics.iter().any(|d| d.code == "malformed_card_json"));
    assert!(rep
        .diagnostics
        .iter()
        .any(|d| d.code == "invalid_canonical_name"));
    assert!(rep.diagnostics.iter().any(|d| d.code == "empty_meaning"));

    // CAS mismatch when mechanical.jsonl drops a row.
    reset_curated();
    let mech_path = catalog_dir.join("mechanical.jsonl");
    let orig_mech = fs::read_to_string(&mech_path).expect("read mech");
    let truncated: String = orig_mech
        .lines()
        .take(orig_mech.lines().count().saturating_sub(1))
        .map(|l| format!("{l}\n"))
        .collect();
    fs::write(&mech_path, truncated).expect("write truncated mech");
    let rep = validate_catalog(&catalog_dir, Some(&replayed)).expect("validate cas drift");
    assert!(!rep.ok);
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == "cas_mechanical_mismatch"),
        "expected cas_mechanical_mismatch, got {:?}",
        rep.diagnostics
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn perf_1000_mechanical_500_curated_queue_and_validate_under_100ms_release() {
    let root = temp_dir("perf1000_500");
    let cas_dir = root.join("cas");
    let catalog_dir = root.join("catalog");
    let _seeded = build_seeded_catalog_cas(&cas_dir).expect("seed base cas");

    let mut core = Core::open(&cas_dir).expect("reopen cas");
    let prelude = admit_prelude(&mut core).expect("prelude");
    let mut prev_thm = prelude.refs.truth;
    let mut idx = 0u32;
    while core.entries().len() < 1000 {
        idx += 1;
        let holb = if idx.is_multiple_of(3) {
            let mut arena = HolArena::new();
            let u32_ty = arena.ty_u32();
            let step = arena.mk_const0(CONST_WASM_STEP);
            let op = arena.intern_term(TermKind::U32Lit(9));
            let k = arena.intern_term(TermKind::U32Lit(idx));
            let x = arena.mk_bvar(0, u32_ty);
            let s1 = arena.mk_app(step, op);
            let s2 = arena.mk_app(s1, x);
            let body = arena.mk_app(s2, k);
            let lam = arena.mk_abs(u32_ty, body);
            encode_holb(&arena, &[ProofOp::Refl(lam)]).expect("encode lam refl")
        } else if idx % 3 == 1 {
            let mut arena = HolArena::new();
            let lit = arena.intern_term(TermKind::U32Lit(20_000 + idx));
            let eq_lit = arena.mk_eq_typed(arena.ty_u32(), lit, lit);
            let c_true = mk_c_true(&mut arena);
            let _imp = mk_c_imp(&mut arena, c_true, eq_lit);
            let _and = mk_c_and(&mut arena, c_true, eq_lit);
            let mut pb = ProofBuilder::new(&mut arena);
            let th_truth = pb.ref_thm(prelude.refs.truth);
            let th_and_def = pb.ref_thm(prelude.refs.and_def);
            let th_prev = pb.ref_thm(prev_thm);
            let th_lit = pb.refl(lit);
            let dep_eq_t = pb.deduct(th_prev, th_truth);
            let th_prev_t = pb.eq_mp(dep_eq_t, th_prev);
            let _ = pb.conj(th_prev_t, c_true, th_lit, eq_lit, th_truth, th_and_def);
            pb.encode_holb().expect("encode conj")
        } else {
            let mut arena = HolArena::new();
            let lit = arena.intern_term(TermKind::U64Lit(u64::from(idx) * 19));
            encode_holb(&arena, &[ProofOp::Refl(lit)]).expect("encode u64 refl")
        };
        let entry = core
            .admit(&holb, Relationship::Theorem)
            .expect("admit synthetic theorem");
        prev_thm = entry.thm_hash;
    }
    assert_eq!(core.entries().len(), 1000);
    drop(core);

    let replayed = Core::replay(&cas_dir).expect("replay 1000-entry cas");
    assert_eq!(replayed.entries().len(), 1000);

    let mech_path = catalog_dir.join("mechanical.jsonl");
    sync_mechanical_catalog(&replayed, &mech_path, false, "perfbase").expect("sync 1000");
    let rows = build_mechanical_catalog(&replayed, "perfbase").expect("rows 1000");
    assert_eq!(rows.len(), 1000);

    // Seed 500 curated cards across 5 domain directories.
    let domains = ["logic", "arith", "nat", "list", "rewrites"];
    for (i, row) in rows.iter().take(500).enumerate() {
        let dom = domains[i % domains.len()];
        let cname = format!("{dom}.bench.thm_{i:04}");
        let card = make_card_for_row(row, &cname, "Synthetic curated theorem for perf test.");
        write_card(&catalog_dir, dom, &card);
    }

    // Warmup both operations once.
    let warm_q = build_curation_queue(&replayed, &catalog_dir, 20).expect("warmup queue");
    assert_eq!(warm_q.total_admitted, 1000);
    assert_eq!(warm_q.curated_count, 500);
    assert_eq!(warm_q.uncurated_count, 500);
    assert_eq!(warm_q.dossiers.len(), 20);

    let warm_v = validate_catalog(&catalog_dir, None).expect("warmup validate");
    assert!(warm_v.ok, "warmup validate failed: {:?}", warm_v.diagnostics);
    assert_eq!(warm_v.mechanical_rows, 1000);
    assert_eq!(warm_v.curated_cards, 500);
    assert_eq!(warm_v.active_curated_cards, 500);

    let warm_v_cas = validate_catalog(&catalog_dir, Some(&replayed)).expect("warmup validate+cas");
    assert!(
        warm_v_cas.ok,
        "warmup validate+cas failed: {:?}",
        warm_v_cas.diagnostics
    );

    const RUNS: usize = 7;
    let mut queue_ms = Vec::with_capacity(RUNS);
    let mut validate_ms = Vec::with_capacity(RUNS);
    let mut validate_cas_ms = Vec::with_capacity(RUNS);

    for _ in 0..RUNS {
        let t0 = Instant::now();
        let q = build_curation_queue(&replayed, &catalog_dir, 20).expect("bench queue");
        let dt = t0.elapsed().as_nanos() as f64 / 1e6;
        assert_eq!(q.dossiers.len(), 20);
        assert_eq!(q.curated_count, 500);
        queue_ms.push(dt);
    }

    for _ in 0..RUNS {
        let t0 = Instant::now();
        let v = validate_catalog(&catalog_dir, None).expect("bench validate");
        let dt = t0.elapsed().as_nanos() as f64 / 1e6;
        assert!(v.ok);
        assert_eq!(v.curated_cards, 500);
        validate_ms.push(dt);
    }

    for _ in 0..RUNS {
        let t0 = Instant::now();
        let v = validate_catalog(&catalog_dir, Some(&replayed)).expect("bench validate+cas");
        let dt = t0.elapsed().as_nanos() as f64 / 1e6;
        assert!(v.ok);
        assert_eq!(v.curated_cards, 500);
        validate_cas_ms.push(dt);
    }

    queue_ms.sort_by(|a, b| a.total_cmp(b));
    validate_ms.sort_by(|a, b| a.total_cmp(b));
    validate_cas_ms.sort_by(|a, b| a.total_cmp(b));

    let q_med = queue_ms[RUNS / 2];
    let v_med = validate_ms[RUNS / 2];
    let vc_med = validate_cas_ms[RUNS / 2];

    println!(
        "PR-45 PERF 1000-mechanical/500-curated ({RUNS} runs): build_curation_queue median={q_med:.2}ms range=[{:.2}..{:.2}]ms | validate_catalog(disk) median={v_med:.2}ms range=[{:.2}..{:.2}]ms | validate_catalog(+cas) median={vc_med:.2}ms range=[{:.2}..{:.2}]ms",
        queue_ms[0],
        queue_ms[RUNS - 1],
        validate_ms[0],
        validate_ms[RUNS - 1],
        validate_cas_ms[0],
        validate_cas_ms[RUNS - 1],
    );

    if !cfg!(debug_assertions) {
        assert!(
            q_med <= 100.0,
            "release perf gate failed for build_curation_queue: median {q_med:.2}ms > 100.0ms"
        );
        assert!(
            v_med <= 100.0,
            "release perf gate failed for validate_catalog: median {v_med:.2}ms > 100.0ms"
        );
        assert!(
            vc_med <= 100.0,
            "release perf gate failed for validate_catalog(+cas): median {vc_med:.2}ms > 100.0ms"
        );
    }

    let _ = fs::remove_dir_all(&root);
}
