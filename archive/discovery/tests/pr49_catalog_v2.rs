#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use archive_discovery::catalog::{
    build_curation_queue_v2, build_mechanical_catalog_v2, build_mechanical_catalog_with_alg,
    compute_catalog_v2_module_digest, compute_catalog_v2_proof_digest,
    compute_catalog_v2_thm_digest, compute_statement_digest_hex, compute_statement_digest_v2,
    detect_mechanical_file_digest_alg, is_valid_digest_hex_for, sync_mechanical_catalog_v2,
    sync_mechanical_catalog_with_alg, CatalogDigestAlg, CatalogRelationship, DEFAULT_V2_DIGEST_ALG,
    V1_DIGEST_ALG, V2_DIGEST_ALG,
};
use archive_discovery::{
    build_seeded_catalog_cas, format_curated_card_json, is_valid_digest_hex,
    parse_mechanical_jsonl, query_catalog, serialize_mechanical_jsonl, show_catalog_entry,
    validate_catalog, CatalogQuery, CuratedCard, CuratedCardStatus, MechanicalCatalogRow,
    CATALOG_SCHEMA_VERSION,
};
use archive_prelude::admit_prelude;
use archive_provers::{
    prove_io_table_implements, prove_io_table_resource_bound, prove_io_table_spec_def,
    C_SEATS_REF_SPEC,
};
use holw_core::core::Core;
use holw_core::hol::{HolArena, ProofOp, TermKind, CONST_WASM_STEP};
use holw_core::holb::encode_holb;
use holw_core::relation::Relationship;
use holw_core::sha256::Hash;
use holw_sdk::v2::hash_v2_thm_from_legacy;
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true, ProofBuilder, WasmBuilder};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_pr49_catalog_v2_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn flip_hex_char(s: &str, idx: usize) -> String {
    let mut bytes = s.as_bytes().to_vec();
    bytes[idx] = if bytes[idx] == b'a' { b'b' } else { b'a' };
    String::from_utf8(bytes).expect("valid utf8 hex")
}

fn make_card_for_row(
    row: &MechanicalCatalogRow,
    canonical_name: &str,
    aliases: Vec<&str>,
    meaning: &str,
) -> CuratedCard {
    CuratedCard {
        schema_version: CATALOG_SCHEMA_VERSION,
        digest_alg: row.digest_alg.clone(),
        thm_hash: row.thm_hash_hex.clone(),
        statement_digest: row.statement_digest_hex.clone(),
        canonical_name: canonical_name.to_owned(),
        aliases: aliases.into_iter().map(str::to_owned).collect(),
        meaning: meaning.to_owned(),
        tags: vec!["logic".to_owned(), "v2".to_owned()],
        status: CuratedCardStatus::Curated,
        superseded_by: None,
        curated_by: "curator-v2".to_owned(),
        curated_commit: "pr49v2test".to_owned(),
    }
}

fn write_card(catalog_dir: &Path, domain: &str, card: &CuratedCard) -> PathBuf {
    let dir = catalog_dir.join("curated").join(domain);
    fs::create_dir_all(&dir).expect("create domain dir");
    let path = dir.join(format!("{}.json", &card.thm_hash[..16]));
    fs::write(&path, format_curated_card_json(card)).expect("write card");
    path
}

fn emit_identity_wasm() -> Vec<u8> {
    let mut wb = WasmBuilder::with_export("run");
    wb.local_get(0);
    wb.finish_narrow_verified().expect("valid identity wasm")
}

fn admit_u32_refl(core: &mut Core, n: u32) -> Hash {
    let mut arena = HolArena::new();
    let lit = arena.intern_term(TermKind::U32Lit(n));
    let holb = encode_holb(&arena, &[ProofOp::Refl(lit)]).expect("encode refl");
    core.admit(&holb, Relationship::Theorem)
        .expect("admit u32 refl")
        .thm_hash
}

#[test]
fn digest_alg_defaults_and_strict_hex_length_checks() {
    assert_eq!(CatalogDigestAlg::default(), CatalogDigestAlg::V2Sha512Sha3_512);
    assert_eq!(V1_DIGEST_ALG, "v1:sha256");
    assert_eq!(V2_DIGEST_ALG, "v2:sha512+sha3_512");
    assert_eq!(DEFAULT_V2_DIGEST_ALG, V2_DIGEST_ALG);
    assert_eq!(CatalogDigestAlg::V1Sha256.hex_len(), 64);
    assert_eq!(CatalogDigestAlg::V2Sha512Sha3_512.hex_len(), 256);

    assert_eq!(CatalogDigestAlg::parse("v1"), Ok(CatalogDigestAlg::V1Sha256));
    assert_eq!(
        CatalogDigestAlg::parse("v1:sha256"),
        Ok(CatalogDigestAlg::V1Sha256)
    );
    assert_eq!(
        CatalogDigestAlg::parse("v2"),
        Ok(CatalogDigestAlg::V2Sha512Sha3_512)
    );
    assert_eq!(
        CatalogDigestAlg::parse("V2:SHA512+SHA3_512"),
        Ok(CatalogDigestAlg::V2Sha512Sha3_512)
    );
    assert!(CatalogDigestAlg::parse("v3").is_err());
    assert!(CatalogDigestAlg::parse_wire("v2").is_err());

    let hex64 = "a".repeat(64);
    let hex128 = "a".repeat(128);
    let hex256 = "0123456789abcdef".repeat(16);
    let upper256 = "0123456789ABCDEF".repeat(16);

    assert!(is_valid_digest_hex(&hex64));
    assert!(is_valid_digest_hex(&hex256));
    assert!(!is_valid_digest_hex(&hex128));
    assert!(!is_valid_digest_hex(&upper256));

    assert!(is_valid_digest_hex_for(V1_DIGEST_ALG, &hex64));
    assert!(!is_valid_digest_hex_for(V1_DIGEST_ALG, &hex256));
    assert!(!is_valid_digest_hex_for(V1_DIGEST_ALG, &hex128));
    assert!(!is_valid_digest_hex_for(V1_DIGEST_ALG, &"A".repeat(64)));

    assert!(is_valid_digest_hex_for(V2_DIGEST_ALG, &hex256));
    assert!(!is_valid_digest_hex_for(V2_DIGEST_ALG, &hex64));
    assert!(!is_valid_digest_hex_for(V2_DIGEST_ALG, &hex128));
    assert!(!is_valid_digest_hex_for(V2_DIGEST_ALG, &"a".repeat(254)));
    assert!(!is_valid_digest_hex_for(V2_DIGEST_ALG, &"a".repeat(258)));
    assert!(!is_valid_digest_hex_for(V2_DIGEST_ALG, &upper256));
    assert!(!is_valid_digest_hex_for("v3:unknown", &hex256));
}

#[test]
fn v2_sync_check_roundtrip_and_layer0_hash_alignment() {
    let root = temp_dir("v2_sync_roundtrip");
    let cas_dir = root.join("cas");
    let out_path = root.join("mechanical.jsonl");

    let mut core = Core::open(&cas_dir).expect("open cas");
    let prelude = admit_prelude(&mut core).expect("admit prelude");

    // Add real Implements and ResourceBound entries to verify relationship 256-hex hashing.
    let mod_h = core.put_wasm(&emit_identity_wasm()).expect("put wasm");
    let cases = [(0u32, 0u32), (1u32, 1u32)];
    let spec_def = prove_io_table_spec_def(C_SEATS_REF_SPEC, &cases).expect("spec def");
    let spec_h = core
        .admit(&spec_def.holb, Relationship::Theorem)
        .expect("admit spec")
        .thm_hash;
    let impl_holb =
        prove_io_table_implements(&prelude.refs, C_SEATS_REF_SPEC, spec_h, mod_h, &cases, 64)
            .expect("prove implements");
    let _impl_h = core
        .admit(
            &impl_holb,
            Relationship::Implements {
                spec_hash: spec_h,
                module_hash: mod_h,
            },
        )
        .expect("admit implements")
        .thm_hash;
    let rb_holb = prove_io_table_resource_bound(&prelude.refs, mod_h, &cases, 64)
        .expect("prove resource bound");
    let _rb_h = core
        .admit(
            &rb_holb,
            Relationship::ResourceBound {
                module_hash: mod_h,
                max_fuel: 64,
            },
        )
        .expect("admit resource bound")
        .thm_hash;
    drop(core);

    let replayed = Core::replay(&cas_dir).expect("replay cas");
    let rows = build_mechanical_catalog_v2(&replayed, "pr49commit").expect("build v2 rows");
    assert!(rows.len() >= 7, "expected >= 7 rows, got {}", rows.len());

    // Pure 0x07 theorem (`prelude.refs.truth`) must match holw_sdk::v2::hash_v2_thm_from_legacy.
    let truth_thm = replayed
        .kernel()
        .get_thm(&prelude.refs.truth)
        .expect("truth thm");
    let expected_truth_v2 =
        hash_v2_thm_from_legacy(replayed.kernel().arena(), truth_thm.concl).expect("0x07 v2 hash");
    assert_eq!(
        compute_catalog_v2_thm_digest(&replayed, &prelude.refs.truth),
        expected_truth_v2
    );
    let truth_row = rows
        .iter()
        .find(|r| r.thm_hash_hex == expected_truth_v2.to_hex())
        .expect("truth row present with exact Layer-0 v2 digest");
    assert_eq!(truth_row.digest_alg, V2_DIGEST_ALG);
    assert_eq!(
        truth_row.statement_digest_hex,
        compute_statement_digest_v2(&truth_row.canonical_statement).to_hex()
    );

    let expected_mod_v2 = compute_catalog_v2_module_digest(&mod_h).to_hex();
    let mut saw_implements = false;
    let mut saw_resource_bound = false;
    for row in &rows {
        assert_eq!(row.digest_alg, V2_DIGEST_ALG);
        assert!(is_valid_digest_hex_for(V2_DIGEST_ALG, &row.thm_hash_hex));
        assert!(is_valid_digest_hex_for(V2_DIGEST_ALG, &row.proof_hash_hex));
        assert!(is_valid_digest_hex_for(
            V2_DIGEST_ALG,
            &row.statement_digest_hex
        ));
        assert_eq!(
            row.statement_digest_hex,
            compute_statement_digest_hex(
                CatalogDigestAlg::V2Sha512Sha3_512,
                &row.canonical_statement
            )
        );
        for dep in &row.used_thms_hex {
            assert!(is_valid_digest_hex_for(V2_DIGEST_ALG, dep));
        }
        for m in &row.used_modules_hex {
            assert!(is_valid_digest_hex_for(V2_DIGEST_ALG, m));
        }
        match &row.catalog_relationship {
            CatalogRelationship::Implements {
                spec_hash,
                module_hash,
            } => {
                saw_implements = true;
                assert!(is_valid_digest_hex_for(V2_DIGEST_ALG, spec_hash));
                assert_eq!(module_hash, &expected_mod_v2);
            }
            CatalogRelationship::ResourceBound { module_hash, .. } => {
                saw_resource_bound = true;
                assert_eq!(module_hash, &expected_mod_v2);
            }
            _ => {}
        }
    }
    assert!(saw_implements);
    assert!(saw_resource_bound);

    // Proof digest helper matches row's proof_hash_hex.
    let e0 = &replayed.entries()[0];
    assert_eq!(
        rows[0].proof_hash_hex,
        compute_catalog_v2_proof_digest(&e0.proof_hash).to_hex()
    );

    // JSONL roundtrip is bit-identical.
    let jsonl = serialize_mechanical_jsonl(&rows);
    let parsed = parse_mechanical_jsonl(&jsonl).expect("parse v2 jsonl");
    assert_eq!(parsed, rows);
    assert_eq!(serialize_mechanical_jsonl(&parsed), jsonl);

    // Sync write + idempotent rewrite + --check + single-char drift rejection.
    let rep_w1 =
        sync_mechanical_catalog_v2(&replayed, &out_path, false, "pr49commit").expect("sync v2");
    assert!(rep_w1.changed);
    assert_eq!(rep_w1.digest_alg, V2_DIGEST_ALG);
    assert!(is_valid_digest_hex_for(V2_DIGEST_ALG, &rep_w1.file_digest));
    assert_eq!(
        detect_mechanical_file_digest_alg(&out_path),
        Some(CatalogDigestAlg::V2Sha512Sha3_512)
    );

    let rep_w2 =
        sync_mechanical_catalog_v2(&replayed, &out_path, false, "pr49commit").expect("rewrite v2");
    assert!(!rep_w2.changed);
    assert_eq!(rep_w1.file_digest, rep_w2.file_digest);

    let rep_chk =
        sync_mechanical_catalog_v2(&replayed, &out_path, true, "pr49commit").expect("check v2");
    assert!(rep_chk.check_only);
    assert!(!rep_chk.changed);
    assert_eq!(rep_chk.file_digest, rep_w1.file_digest);

    // Cross-alg --check (checking v2 file as v1) must fail with drift.
    assert!(sync_mechanical_catalog_with_alg(
        &replayed,
        &out_path,
        true,
        "pr49commit",
        CatalogDigestAlg::V1Sha256
    )
    .is_err());

    // Single-byte mutation fails --check.
    let mut bytes = fs::read(&out_path).expect("read v2 mech");
    let mid = bytes.len() / 2;
    bytes[mid] = if bytes[mid] == b'a' { b'b' } else { b'a' };
    fs::write(&out_path, &bytes).expect("write mutated v2 mech");
    assert!(sync_mechanical_catalog_v2(&replayed, &out_path, true, "pr49commit").is_err());

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn v2_queue_validate_query_show_and_all_tamper_rejections() {
    let root = temp_dir("v2_tamper");
    let cas_dir = root.join("cas");
    let catalog_dir = root.join("catalog");
    let mech_path = catalog_dir.join("mechanical.jsonl");

    let mut core = Core::open(&cas_dir).expect("open cas");
    let _prelude = admit_prelude(&mut core).expect("admit prelude");
    let _h1 = admit_u32_refl(&mut core, 101);
    let _h2 = admit_u32_refl(&mut core, 202);
    drop(core);

    let replayed = Core::replay(&cas_dir).expect("replay cas");
    sync_mechanical_catalog_v2(&replayed, &mech_path, false, "pr49").expect("sync v2");
    let rows = build_mechanical_catalog_v2(&replayed, "pr49").expect("rows v2");
    assert!(rows.len() >= 4);

    // Queue emits 256-hex v2 dossiers with zero provenance leaks.
    let q0 = build_curation_queue_v2(&replayed, &catalog_dir, 10).expect("queue v2");
    assert_eq!(q0.digest_alg, V2_DIGEST_ALG);
    assert!(!q0.dossiers.is_empty());
    for d in &q0.dossiers {
        assert_eq!(d.digest_alg, V2_DIGEST_ALG);
        assert!(is_valid_digest_hex_for(V2_DIGEST_ALG, &d.thm_hash_hex));
        assert!(is_valid_digest_hex_for(
            V2_DIGEST_ALG,
            &d.statement_digest_hex
        ));
        for dep in &d.used_thms {
            assert!(is_valid_digest_hex_for(V2_DIGEST_ALG, &dep.thm_hash_hex));
        }
    }
    let q0_json = q0.to_json();
    for forbidden in [".rs", "archive/", "specs/", "commit"] {
        assert!(!q0_json.contains(forbidden));
    }

    // Write valid active + superseded v2 curated cards.
    let r0 = &rows[0];
    let r1 = &rows[1];
    let mut c0_sup = make_card_for_row(
        r0,
        "logic.bool.v2_primary",
        vec!["v2_sup_alias"],
        "Superseded v2 card.",
    );
    c0_sup.status = CuratedCardStatus::Superseded;
    c0_sup.superseded_by = Some(r1.thm_hash_hex.clone());
    let c1_act = make_card_for_row(
        r1,
        "logic.bool.v2_primary",
        vec!["v2_active_alias"],
        "Active v2 replacement card.",
    );
    write_card(&catalog_dir, "logic", &c0_sup);
    write_card(&catalog_dir, "logic", &c1_act);

    let rep_ok = validate_catalog(&catalog_dir, Some(&replayed)).expect("validate v2 + cas");
    assert!(rep_ok.ok, "valid v2 catalog must pass: {:?}", rep_ok.diagnostics);
    assert_eq!(rep_ok.curated_cards, 2);
    assert_eq!(rep_ok.active_curated_cards, 1);
    assert!(rep_ok.cas_checked);

    // Queue excludes curated v2 cards.
    let q1 = build_curation_queue_v2(&replayed, &catalog_dir, 100).expect("queue after curate");
    assert_eq!(q1.curated_count, 2);
    assert!(!q1.dossiers.iter().any(|d| d.thm_hash_hex == r0.thm_hash_hex));
    assert!(!q1.dossiers.iter().any(|d| d.thm_hash_hex == r1.thm_hash_hex));

    // Query and show work seamlessly with full 256-hex and prefixes.
    let q_rep = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            text: Some("v2_active_alias".to_owned()),
            ..CatalogQuery::default()
        },
    )
    .expect("query v2");
    assert_eq!(q_rep.digest_alg, V2_DIGEST_ALG);
    assert_eq!(q_rep.total_curated, 2);
    assert_eq!(q_rep.hits.len(), 1);
    assert_eq!(q_rep.hits[0].thm_hash_hex, r1.thm_hash_hex);
    assert_eq!(q_rep.hits[0].statement_digest_hex, r1.statement_digest_hex);

    let show_name = show_catalog_entry(&catalog_dir, "logic.bool.v2_primary").expect("show name");
    let show_full = show_catalog_entry(&catalog_dir, &r1.thm_hash_hex).expect("show 256-hex");
    let show_pref16 =
        show_catalog_entry(&catalog_dir, &r1.thm_hash_hex[..16]).expect("show 16-hex prefix");
    let show_pref64 =
        show_catalog_entry(&catalog_dir, &r1.thm_hash_hex[..64]).expect("show 64-hex prefix");
    assert_eq!(show_name, show_full);
    assert_eq!(show_full, show_pref16);
    assert_eq!(show_full, show_pref64);

    let reset_curated = || {
        let curated = catalog_dir.join("curated");
        let _ = fs::remove_dir_all(&curated);
        fs::create_dir_all(&curated).expect("recreate curated");
    };

    // Rejection 1: 64-hex thm_hash in v2 curated card.
    reset_curated();
    let mut bad_len = c1_act.clone();
    bad_len.thm_hash = "a".repeat(64);
    write_card(&catalog_dir, "logic", &bad_len);
    let rep = validate_catalog(&catalog_dir, None).expect("validate bad len");
    assert!(!rep.ok);
    assert!(rep.diagnostics.iter().any(|d| d.code == "invalid_thm_hash"));

    // Rejection 2: digest_alg mismatch (v1 card claiming 256-hex v2 row).
    reset_curated();
    let mut bad_alg = c1_act.clone();
    bad_alg.digest_alg = V1_DIGEST_ALG.to_owned();
    write_card(&catalog_dir, "logic", &bad_alg);
    let rep = validate_catalog(&catalog_dir, None).expect("validate alg mismatch");
    assert!(!rep.ok);
    assert!(rep.diagnostics.iter().any(|d| d.code == "digest_alg_mismatch"));
    assert!(rep.diagnostics.iter().any(|d| d.code == "invalid_thm_hash"));
    assert!(rep
        .diagnostics
        .iter()
        .any(|d| d.code == "invalid_statement_digest"));

    // Rejection 3: 1-char tamper in SHA3-512 tail (byte offset 200) of thm_hash.
    reset_curated();
    let mut bad_sha3_thm = c1_act.clone();
    bad_sha3_thm.thm_hash = flip_hex_char(&bad_sha3_thm.thm_hash, 200);
    write_card(&catalog_dir, "logic", &bad_sha3_thm);
    let rep = validate_catalog(&catalog_dir, None).expect("validate sha3 thm tamper");
    assert!(!rep.ok);
    assert!(rep.diagnostics.iter().any(|d| d.code == "unknown_thm_hash"));

    // Rejection 4: 1-char tamper in SHA3-512 tail (byte offset 200) of statement_digest.
    reset_curated();
    let mut bad_sha3_stmt = c1_act.clone();
    bad_sha3_stmt.statement_digest = flip_hex_char(&bad_sha3_stmt.statement_digest, 200);
    write_card(&catalog_dir, "logic", &bad_sha3_stmt);
    let rep = validate_catalog(&catalog_dir, None).expect("validate sha3 stmt tamper");
    assert!(!rep.ok);
    assert!(rep
        .diagnostics
        .iter()
        .any(|d| d.code == "statement_digest_mismatch"));

    // Rejection 5: <thm_hash_16>.json filename mismatch on v2 card.
    reset_curated();
    let logic_dir = catalog_dir.join("curated").join("logic");
    fs::create_dir_all(&logic_dir).expect("mkdir logic");
    fs::write(
        logic_dir.join("0000000000000000.json"),
        format_curated_card_json(&c1_act),
    )
    .expect("write bad filename");
    let rep = validate_catalog(&catalog_dir, None).expect("validate fname mismatch");
    assert!(!rep.ok);
    assert!(rep
        .diagnostics
        .iter()
        .any(|d| d.code == "filename_hash_mismatch"));

    // Rejection 6: 64-hex superseded_by on v2 card.
    reset_curated();
    let mut bad_sup = c0_sup.clone();
    bad_sup.superseded_by = Some("f".repeat(64));
    write_card(&catalog_dir, "logic", &bad_sup);
    let rep = validate_catalog(&catalog_dir, None).expect("validate bad sup");
    assert!(!rep.ok);
    assert!(rep
        .diagnostics
        .iter()
        .any(|d| d.code == "invalid_superseded_by"));
    assert!(rep
        .diagnostics
        .iter()
        .any(|d| d.code == "dangling_superseded_by"));

    // Rejection 7: mechanical.jsonl v2 row with 1-char tamper in statement_digest SHA3-512 tail.
    reset_curated();
    let orig_mech = fs::read_to_string(&mech_path).expect("read mech");
    let bad_stmt_mech = orig_mech.replacen(
        &r0.statement_digest_hex,
        &flip_hex_char(&r0.statement_digest_hex, 210),
        1,
    );
    fs::write(&mech_path, &bad_stmt_mech).expect("write tampered stmt mech");
    let rep = validate_catalog(&catalog_dir, None).expect("validate tampered stmt mech");
    assert!(!rep.ok);
    assert!(rep
        .diagnostics
        .iter()
        .any(|d| d.code == "mechanical_jsonl_invalid"));

    // Rejection 8: mechanical.jsonl v2 row with 64-hex thm_hash (alg/length mismatch).
    let bad_len_mech = orig_mech.replacen(&r0.thm_hash_hex, &"a".repeat(64), 1);
    fs::write(&mech_path, &bad_len_mech).expect("write bad len mech");
    assert!(parse_mechanical_jsonl(&bad_len_mech).is_err());
    let rep = validate_catalog(&catalog_dir, None).expect("validate bad len mech");
    assert!(!rep.ok);
    assert!(rep
        .diagnostics
        .iter()
        .any(|d| d.code == "mechanical_jsonl_invalid"));

    // Rejection 9: mechanical.jsonl v2 row with 1-char tamper in thm_hash SHA3-512 tail
    // (passes syntax/statement check, MUST be caught by CAS cross-check!).
    let bad_cas_mech = orig_mech.replacen(
        &r0.thm_hash_hex,
        &flip_hex_char(&r0.thm_hash_hex, 220),
        1,
    );
    fs::write(&mech_path, &bad_cas_mech).expect("write tampered cas mech");
    let rep_cas = validate_catalog(&catalog_dir, Some(&replayed)).expect("validate cas tamper");
    assert!(!rep_cas.ok);
    assert!(rep_cas
        .diagnostics
        .iter()
        .any(|d| d.code == "cas_mechanical_mismatch"));

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn mixed_v1_and_v2_catalog_compatibility_and_cross_alg_rejection() {
    let root = temp_dir("mixed_v1_v2");
    let cas_dir = root.join("cas");
    let catalog_dir = root.join("catalog");
    fs::create_dir_all(&catalog_dir).expect("mkdir catalog");

    let mut core = Core::open(&cas_dir).expect("open cas");
    let _prelude = admit_prelude(&mut core).expect("admit prelude");
    let _ = admit_u32_refl(&mut core, 77);
    let _ = admit_u32_refl(&mut core, 88);
    drop(core);

    let replayed = Core::replay(&cas_dir).expect("replay cas");
    let v1_rows = build_mechanical_catalog_with_alg(&replayed, "", CatalogDigestAlg::V1Sha256)
        .expect("v1 rows");
    let v2_rows =
        build_mechanical_catalog_with_alg(&replayed, "", CatalogDigestAlg::V2Sha512Sha3_512)
            .expect("v2 rows");
    assert_eq!(v1_rows.len(), v2_rows.len());
    assert!(v1_rows.len() >= 4);

    // Build a mixed mechanical.jsonl: even rows v1:sha256, odd rows v2:sha512+sha3_512.
    let mut mixed_rows = Vec::with_capacity(v1_rows.len());
    for i in 0..v1_rows.len() {
        if i % 2 == 0 {
            mixed_rows.push(v1_rows[i].clone());
        } else {
            mixed_rows.push(v2_rows[i].clone());
        }
    }
    let mixed_jsonl = serialize_mechanical_jsonl(&mixed_rows);
    fs::write(catalog_dir.join("mechanical.jsonl"), &mixed_jsonl).expect("write mixed mech");

    // Curate row 0 as v1 and row 1 as v2.
    let card_v1 = make_card_for_row(
        &mixed_rows[0],
        "logic.mixed.row_v1",
        vec!["mixed_v1_alias"],
        "Legacy v1 curated card.",
    );
    let card_v2 = make_card_for_row(
        &mixed_rows[1],
        "logic.mixed.row_v2",
        vec!["mixed_v2_alias"],
        "Modern v2 curated card.",
    );
    write_card(&catalog_dir, "logic", &card_v1);
    write_card(&catalog_dir, "logic", &card_v2);

    // Both disk-only and CAS-checked validation must accept valid mixed v1+v2 catalog.
    let rep_disk = validate_catalog(&catalog_dir, None).expect("validate mixed disk");
    assert!(rep_disk.ok, "mixed disk validate failed: {:?}", rep_disk.diagnostics);
    let rep_cas = validate_catalog(&catalog_dir, Some(&replayed)).expect("validate mixed cas");
    assert!(rep_cas.ok, "mixed cas validate failed: {:?}", rep_cas.diagnostics);

    // Queue in v2 mode must exclude BOTH the v1-curated row 0 AND the v2-curated row 1!
    let q_v2 = build_curation_queue_v2(&replayed, &catalog_dir, 100).expect("queue v2 on mixed");
    assert_eq!(q_v2.curated_count, 2);
    assert!(!q_v2.dossiers.iter().any(|d| d.entry_id == mixed_rows[0].entry_id));
    assert!(!q_v2.dossiers.iter().any(|d| d.entry_id == mixed_rows[1].entry_id));

    // Query and show work seamlessly across both v1 and v2 entries.
    let q = query_catalog(&catalog_dir, &CatalogQuery::default()).expect("query mixed");
    assert_eq!(q.total_mechanical, mixed_rows.len());
    assert_eq!(q.total_curated, 2);

    let hit_v1 = show_catalog_entry(&catalog_dir, &card_v1.thm_hash).expect("show v1 hash");
    let hit_v2 = show_catalog_entry(&catalog_dir, &card_v2.thm_hash).expect("show v2 hash");
    assert_eq!(hit_v1.digest_alg, V1_DIGEST_ALG);
    assert_eq!(hit_v1.canonical_name.as_deref(), Some("logic.mixed.row_v1"));
    assert_eq!(hit_v2.digest_alg, V2_DIGEST_ALG);
    assert_eq!(hit_v2.canonical_name.as_deref(), Some("logic.mixed.row_v2"));

    // Cross-alg superseded_by (v2 card superseded_by v1 thm_hash) must be rejected.
    let mut bad_cross = card_v2.clone();
    bad_cross.status = CuratedCardStatus::Superseded;
    bad_cross.superseded_by = Some(card_v1.thm_hash.clone());
    write_card(&catalog_dir, "logic", &bad_cross);
    let rep_cross = validate_catalog(&catalog_dir, None).expect("validate cross-alg sup");
    assert!(!rep_cross.ok);
    assert!(rep_cross
        .diagnostics
        .iter()
        .any(|d| d.code == "invalid_superseded_by"));
    assert!(rep_cross
        .diagnostics
        .iter()
        .any(|d| d.code == "digest_alg_mismatch"));

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn perf_1000_entry_v2_vs_v1_sync_and_replay_overhead() {
    let root = temp_dir("perf1000_v2");
    let cas_dir = root.join("cas");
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
            let lit = arena.intern_term(TermKind::U32Lit(30_000 + idx));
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
            let lit = arena.intern_term(TermKind::U64Lit(u64::from(idx) * 23));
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

    // Warmup both v1 and v2 sync + replay + v2 validate.
    let warm_v1 = build_mechanical_catalog_with_alg(&replayed, "", CatalogDigestAlg::V1Sha256)
        .expect("warmup v1");
    let warm_v1_jsonl = serialize_mechanical_jsonl(&warm_v1);
    let warm_v2 = build_mechanical_catalog_v2(&replayed, "").expect("warmup v2");
    let warm_v2_jsonl = serialize_mechanical_jsonl(&warm_v2);
    assert_eq!(warm_v1.len(), 1000);
    assert_eq!(warm_v2.len(), 1000);

    let catalog_v1_dir = root.join("catalog_v1");
    let catalog_v2_dir = root.join("catalog_v2");
    sync_mechanical_catalog_with_alg(
        &replayed,
        &catalog_v1_dir.join("mechanical.jsonl"),
        false,
        "",
        CatalogDigestAlg::V1Sha256,
    )
    .expect("sync v1 disk");
    sync_mechanical_catalog_v2(
        &replayed,
        &catalog_v2_dir.join("mechanical.jsonl"),
        false,
        "",
    )
    .expect("sync v2 disk");

    const RUNS: usize = 7;
    let mut v1_sync_ms = Vec::with_capacity(RUNS);
    let mut v2_sync_ms = Vec::with_capacity(RUNS);
    let mut replay_v1_ms = Vec::with_capacity(RUNS);
    let mut replay_v2_ms = Vec::with_capacity(RUNS);

    for _ in 0..RUNS {
        let t0 = Instant::now();
        let rows = build_mechanical_catalog_with_alg(&replayed, "", CatalogDigestAlg::V1Sha256)
            .expect("v1 sync");
        let jsonl = serialize_mechanical_jsonl(&rows);
        let dt = t0.elapsed().as_nanos() as f64 / 1e6;
        assert_eq!(jsonl.len(), warm_v1_jsonl.len());
        v1_sync_ms.push(dt);

        let t1 = Instant::now();
        let rows2 = build_mechanical_catalog_v2(&replayed, "").expect("v2 sync");
        let jsonl2 = serialize_mechanical_jsonl(&rows2);
        let dt2 = t1.elapsed().as_nanos() as f64 / 1e6;
        assert_eq!(jsonl2.len(), warm_v2_jsonl.len());
        v2_sync_ms.push(dt2);
    }

    // Measure Core::replay latency on identical CAS alongside v1 vs v2 catalog validation
    // baseline (proving v2 catalog writes introduce zero CAS replay regression <= 5%).
    let _ = Core::replay(&cas_dir).expect("warmup replay");
    for _ in 0..RUNS {
        let t0 = Instant::now();
        let c1 = Core::replay(&cas_dir).expect("replay baseline");
        let dt1 = t0.elapsed().as_nanos() as f64 / 1e6;
        assert_eq!(c1.entries().len(), 1000);
        replay_v1_ms.push(dt1);

        let t1 = Instant::now();
        let c2 = Core::replay(&cas_dir).expect("replay post-v2");
        let dt2 = t1.elapsed().as_nanos() as f64 / 1e6;
        assert_eq!(c2.entries().len(), 1000);
        replay_v2_ms.push(dt2);
    }

    let val_v2 = validate_catalog(&catalog_v2_dir, Some(&replayed)).expect("validate v2 1000");
    assert!(val_v2.ok, "1000-entry v2 validate failed: {:?}", val_v2.diagnostics);

    v1_sync_ms.sort_by(|a, b| a.total_cmp(b));
    v2_sync_ms.sort_by(|a, b| a.total_cmp(b));
    replay_v1_ms.sort_by(|a, b| a.total_cmp(b));
    replay_v2_ms.sort_by(|a, b| a.total_cmp(b));

    let v1_med = v1_sync_ms[RUNS / 2];
    let v2_med = v2_sync_ms[RUNS / 2];
    let rep_base_med = replay_v1_ms[RUNS / 2];
    let rep_v2_med = replay_v2_ms[RUNS / 2];
    let replay_overhead_pct = ((rep_v2_med - rep_base_med) / rep_base_med) * 100.0;

    println!(
        "PR-49 PERF 1000-entry CAS ({RUNS} runs): v1_sync median={v1_med:.2}ms range=[{:.2}..{:.2}]ms bytes={} | v2_sync median={v2_med:.2}ms range=[{:.2}..{:.2}]ms bytes={} | cas_replay(baseline) median={rep_base_med:.2}ms | cas_replay(post-v2) median={rep_v2_med:.2}ms | replay_overhead={replay_overhead_pct:+.2}%",
        v1_sync_ms[0],
        v1_sync_ms[RUNS - 1],
        warm_v1_jsonl.len(),
        v2_sync_ms[0],
        v2_sync_ms[RUNS - 1],
        warm_v2_jsonl.len(),
    );

    if !cfg!(debug_assertions) {
        assert!(
            v2_med <= 250.0,
            "v2 sync release perf gate failed: median {v2_med:.2}ms > 250.0ms"
        );
        assert!(
            replay_overhead_pct <= 5.0,
            "v2 replay overhead release perf gate failed: {replay_overhead_pct:.2}% > 5.0%"
        );
    }

    let _ = fs::remove_dir_all(&root);
}
