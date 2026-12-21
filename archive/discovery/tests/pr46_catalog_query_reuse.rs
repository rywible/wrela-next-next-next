#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use archive_discovery::{
    benchmark_catalog_preloaded_reuse, build_mechanical_catalog, build_seeded_catalog_cas,
    format_curated_card_json, query_catalog, show_catalog_entry, sync_mechanical_catalog,
    CatalogProofScope, CatalogQuery, CatalogRelationshipFilter, CatalogStatusFilter, CuratedCard,
    CuratedCardStatus, MechanicalCatalogRow, MiningConfig, CATALOG_SCHEMA_VERSION,
};
use archive_policy::obligation::tag_probabilistic_theorem_in_core;
use archive_prelude::admit_prelude;
use archive_provers::{
    admit_wrapping_i32_theory_library, prove_io_table_implements, prove_io_table_resource_bound,
    prove_io_table_spec_def, search_proof_levin, CatalogPreloadFilter, CatalogPreloadProofScope,
    CatalogPreloadStatusFilter, LemmaLibrary, LevinSearchBudget, ProofGoal, ProofSearchOutcome,
    WrappingI32Expr, C_SEATS_REF_SPEC,
};
use holw_core::core::Core;
use holw_core::hol::{FoundationalAxiomKind, HolArena, ProofOp, TermKind, CONST_WASM_STEP};
use holw_core::holb::encode_holb;
use holw_core::relation::Relationship;
use holw_core::sha256::{to_hex, Hash};
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true, ProofBuilder, WasmBuilder};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_pr46_catalog_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn make_card(
    row: &MechanicalCatalogRow,
    canonical_name: &str,
    aliases: Vec<&str>,
    tags: Vec<&str>,
    meaning: &str,
    status: CuratedCardStatus,
    superseded_by: Option<String>,
) -> CuratedCard {
    CuratedCard {
        schema_version: CATALOG_SCHEMA_VERSION,
        digest_alg: row.digest_alg.clone(),
        thm_hash: to_hex(&row.thm_hash),
        statement_digest: to_hex(&row.statement_digest),
        canonical_name: canonical_name.to_owned(),
        aliases: aliases.into_iter().map(str::to_owned).collect(),
        meaning: meaning.to_owned(),
        tags: tags.into_iter().map(str::to_owned).collect(),
        status,
        superseded_by,
        curated_by: "curator-agent".to_owned(),
        curated_commit: "0123456789abcdef".to_owned(),
    }
}

fn write_card(catalog_dir: &Path, domain: &str, card: &CuratedCard) -> PathBuf {
    let dir = catalog_dir.join("curated").join(domain);
    fs::create_dir_all(&dir).expect("create curated domain dir");
    let path = dir.join(format!("{}.json", &card.thm_hash[..16]));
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

fn emit_identity_wasm() -> Vec<u8> {
    let mut wb = WasmBuilder::with_export("run");
    wb.local_get(0);
    wb.finish_narrow_verified().expect("valid identity wasm")
}

#[test]
fn query_all_filters_ranking_and_show_resolution_with_probabilistic_exclusion() {
    let root = temp_dir("filters_show");
    let cas_dir = root.join("cas");
    let catalog_dir = root.join("catalog");

    let mut core = Core::open(&cas_dir).expect("open cas");
    let prelude = admit_prelude(&mut core).expect("admit prelude");
    let theory_lib = admit_wrapping_i32_theory_library(&mut core).expect("admit rewrites");

    let h_active = admit_u32_refl(&mut core, 1001);
    let h_deprecated = admit_u32_refl(&mut core, 1002);
    let h_superseded = admit_u32_refl(&mut core, 1003);
    let h_uncurated = admit_u32_refl(&mut core, 1004);
    let h_prob = admit_u32_refl(&mut core, 1005);

    // Admit a 1-axiom theorem (HOL_ETA) and a 2-axiom theorem (HOL_ETA | HOL_CHOICE).
    let h_one_axiom = {
        let arena = HolArena::new();
        let holb = encode_holb(
            &arena,
            &[ProofOp::FoundationalAxiom(FoundationalAxiomKind::HolEta)],
        )
        .expect("encode eta");
        core.admit(&holb, Relationship::Theorem)
            .expect("admit eta")
            .thm_hash
    };
    let h_two_axioms = {
        let mut arena = HolArena::new();
        let lit = arena.intern_term(TermKind::U32Lit(2002));
        let eq_lit = arena.mk_eq_typed(arena.ty_u32(), lit, lit);
        let c_true = mk_c_true(&mut arena);
        let tt = mk_c_and(&mut arena, c_true, c_true);
        let mut pb = ProofBuilder::new(&mut arena);
        let th_truth = pb.ref_thm(prelude.refs.truth);
        let th_and_def = pb.ref_thm(prelude.refs.and_def);
        let th_eta = pb.foundational_axiom(FoundationalAxiomKind::HolEta);
        let th_choice = pb.foundational_axiom(FoundationalAxiomKind::HolChoice);
        let th_lit = pb.refl(lit);
        let eq_eta = pb.deduct(th_eta, th_truth);
        let eta_t = pb.eq_mp(eq_eta, th_eta);
        let eq_ch = pb.deduct(th_choice, th_truth);
        let ch_t = pb.eq_mp(eq_ch, th_choice);
        let th_tt = pb.conj(eta_t, c_true, ch_t, c_true, th_truth, th_and_def);
        let _ = pb.conj(th_tt, tt, th_lit, eq_lit, th_truth, th_and_def);
        let holb = pb.encode_holb().expect("encode two axioms");
        core.admit(&holb, Relationship::Theorem)
            .expect("admit two axioms")
            .thm_hash
    };

    // Admit genuine Implements and ResourceBound relationships for --relationship filtering.
    let mod_h = core.put_wasm(&emit_identity_wasm()).expect("put wasm");
    let cases = [(0u32, 0u32), (1u32, 1u32)];
    let spec_def = prove_io_table_spec_def(C_SEATS_REF_SPEC, &cases).expect("spec def");
    let spec_h = core
        .admit(&spec_def.holb, Relationship::Theorem)
        .expect("admit spec def")
        .thm_hash;
    let impl_holb =
        prove_io_table_implements(&prelude.refs, C_SEATS_REF_SPEC, spec_h, mod_h, &cases, 64)
            .expect("prove implements");
    let h_implements = core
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
    let h_resource_bound = core
        .admit(
            &rb_holb,
            Relationship::ResourceBound {
                module_hash: mod_h,
                max_fuel: 64,
            },
        )
        .expect("admit resource bound")
        .thm_hash;

    // Give h_active 4 dependents so min_reuse filtering is clearly distinguished.
    for n in 5000u32..5004u32 {
        let _ = admit_ref_conj(
            &mut core,
            prelude.refs.truth,
            prelude.refs.and_def,
            h_active,
            n,
        );
    }

    // Tag h_prob as ProbabilisticBound.
    tag_probabilistic_theorem_in_core(&mut core, h_prob, 128, "sz_prob_bound")
        .expect("tag prob theorem");

    drop(core);

    let replayed = Core::replay(&cas_dir).expect("replay cas");
    sync_mechanical_catalog(
        &replayed,
        &catalog_dir.join("mechanical.jsonl"),
        false,
        "deadbeef",
    )
    .expect("sync mechanical");
    let rows = build_mechanical_catalog(&replayed, "deadbeef").expect("build rows");

    // 1. Verify graceful degradation when curated/ directory is absent.
    let no_curated = query_catalog(&catalog_dir, &CatalogQuery::default()).expect("query no curated");
    assert_eq!(no_curated.total_mechanical, rows.len());
    assert_eq!(no_curated.total_curated, 0);
    assert_eq!(no_curated.total_matched, rows.len());
    assert!(no_curated.hits.iter().all(|h| h.canonical_name.is_none()));

    // Write curated cards covering active, deprecated, superseded, and ranking tiers.
    let row_for = |h: Hash| rows.iter().find(|r| r.thm_hash == h).expect("row");
    let add0_mul1 = theory_lib.find_rule("add0_mul1").expect("add0_mul1").thm_hash;
    let shl0_shru0 = theory_lib
        .find_rule("shl0_shru0")
        .expect("shl0_shru0")
        .thm_hash;
    let zero_noise = theory_lib
        .find_rule("zero_noise_elim")
        .expect("zero_noise_elim")
        .thm_hash;

    write_card(
        &catalog_dir,
        "arith",
        &make_card(
            row_for(add0_mul1),
            "arith.bv32.rankprobe",
            vec!["add_zero_mul_one"],
            vec!["bv32", "identity"],
            "Wrapping add zero then multiply one equals input.",
            CuratedCardStatus::Curated,
            None,
        ),
    );
    write_card(
        &catalog_dir,
        "arith",
        &make_card(
            row_for(shl0_shru0),
            "arith.bv32.shift_identity",
            vec!["rankprobe"],
            vec!["bv32", "shift"],
            "Shift left zero then shift right zero equals input.",
            CuratedCardStatus::Curated,
            None,
        ),
    );
    write_card(
        &catalog_dir,
        "arith",
        &make_card(
            row_for(zero_noise),
            "arith.bv32.noise_zero",
            vec!["noise_elim"],
            vec!["bv32", "rankprobe"],
            "Zero noise algebraic expression collapses to zero.",
            CuratedCardStatus::Curated,
            None,
        ),
    );
    write_card(
        &catalog_dir,
        "logic",
        &make_card(
            row_for(h_active),
            "logic.u32.active_refl",
            vec!["active_alias_1001"],
            vec!["logic", "refl"],
            "Contains rankprobe only in the curated meaning description.",
            CuratedCardStatus::Curated,
            None,
        ),
    );
    write_card(
        &catalog_dir,
        "logic",
        &make_card(
            row_for(h_deprecated),
            "logic.u32.deprecated_refl",
            vec!["deprecated_alias"],
            vec!["logic"],
            "Deprecated reflexivity entry.",
            CuratedCardStatus::Deprecated,
            None,
        ),
    );
    write_card(
        &catalog_dir,
        "logic",
        &make_card(
            row_for(h_superseded),
            "logic.u32.active_refl",
            vec!["superseded_alias"],
            vec!["logic"],
            "Superseded version of active_refl.",
            CuratedCardStatus::Superseded,
            Some(to_hex(&h_active)),
        ),
    );
    write_card(
        &catalog_dir,
        "prob",
        &make_card(
            row_for(h_prob),
            "prob.sz.bound_identity",
            vec!["prob_alias"],
            vec!["prob", "bound"],
            "Probabilistic Schwartz-Zippel bound theorem.",
            CuratedCardStatus::Curated,
            None,
        ),
    );

    // 2. Text filter & ranking: canonical_name (sub=500) > alias (exact=400) > tag (exact=300) > meaning (120).
    let text_res = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            text: Some("RANKPROBE".to_owned()),
            ..CatalogQuery::default()
        },
    )
    .expect("query text rankprobe");
    assert_eq!(text_res.hits.len(), 4);
    assert_eq!(text_res.hits[0].thm_hash, add0_mul1);
    assert_eq!(text_res.hits[1].thm_hash, shl0_shru0);
    assert_eq!(text_res.hits[2].thm_hash, zero_noise);
    assert_eq!(text_res.hits[3].thm_hash, h_active);
    assert!(text_res.hits[0].score > text_res.hits[1].score);
    assert!(text_res.hits[1].score > text_res.hits[2].score);
    assert!(text_res.hits[2].score > text_res.hits[3].score);
    assert_eq!(text_res.hits[0].domain.as_deref(), Some("arith"));
    assert_eq!(text_res.hits[3].domain.as_deref(), Some("logic"));

    // Exact canonical_name beats substring canonical_name.
    let exact_name_res = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            text: Some("arith.bv32.rankprobe".to_owned()),
            ..CatalogQuery::default()
        },
    )
    .expect("query exact canonical_name");
    assert_eq!(exact_name_res.hits.len(), 1);
    assert_eq!(exact_name_res.hits[0].thm_hash, add0_mul1);
    assert!(exact_name_res.hits[0].score >= 1000);

    // Multi-token text query across curated meaning/tags.
    let multi_tok = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            text: Some("wrapping multiply".to_owned()),
            ..CatalogQuery::default()
        },
    )
    .expect("query multi token");
    assert_eq!(multi_tok.hits.len(), 1);
    assert_eq!(multi_tok.hits[0].thm_hash, add0_mul1);

    // Fallback text query on uncurated canonical_statement.
    let fallback_stmt = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            text: Some("1004u32".to_owned()),
            ..CatalogQuery::default()
        },
    )
    .expect("query fallback statement");
    assert_eq!(fallback_stmt.hits.len(), 1);
    assert_eq!(fallback_stmt.hits[0].thm_hash, h_uncurated);
    assert_eq!(fallback_stmt.hits[0].status, None);

    // 3. head_symbol filter.
    let hs_res = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            head_symbol: Some("wasm_step".to_owned()),
            ..CatalogQuery::default()
        },
    )
    .expect("query head_symbol");
    assert!(!hs_res.hits.is_empty());
    assert!(hs_res
        .hits
        .iter()
        .all(|h| h.head_symbols.iter().any(|s| s == "wasm_step")));
    assert!(hs_res.hits.iter().any(|h| h.thm_hash == add0_mul1));

    // 4. max_axioms filter (count of set axiom bits).
    let ax0 = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            max_axioms: Some(0),
            ..CatalogQuery::default()
        },
    )
    .expect("query max_axioms 0");
    assert!(ax0.hits.iter().all(|h| h.used_axioms == 0));
    assert!(!ax0.hits.iter().any(|h| h.thm_hash == h_one_axiom));
    assert!(!ax0.hits.iter().any(|h| h.thm_hash == h_two_axioms));

    let ax1 = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            max_axioms: Some(1),
            ..CatalogQuery::default()
        },
    )
    .expect("query max_axioms 1");
    assert!(ax1.hits.iter().all(|h| h.used_axioms.count_ones() <= 1));
    assert!(ax1.hits.iter().any(|h| h.thm_hash == h_one_axiom));
    assert!(ax1.hits.iter().any(|h| h.thm_hash == add0_mul1));
    assert!(!ax1.hits.iter().any(|h| h.thm_hash == h_two_axioms));

    let ax2 = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            max_axioms: Some(2),
            ..CatalogQuery::default()
        },
    )
    .expect("query max_axioms 2");
    assert!(ax2.hits.iter().any(|h| h.thm_hash == h_two_axioms));

    // 5. proof_scope filter: deductive MUST exclude ProbabilisticBound entries.
    let ded = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            proof_scope: Some(CatalogProofScope::Deductive),
            ..CatalogQuery::default()
        },
    )
    .expect("query deductive");
    assert!(ded
        .hits
        .iter()
        .all(|h| h.proof_scope == CatalogProofScope::Deductive));
    assert!(
        !ded.hits.iter().any(|h| h.thm_hash == h_prob),
        "proof_scope=deductive must exclude ProbabilisticBound theorem"
    );

    let prob_res = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            proof_scope: Some(CatalogProofScope::Probabilistic),
            ..CatalogQuery::default()
        },
    )
    .expect("query probabilistic");
    assert_eq!(prob_res.hits.len(), 1);
    assert_eq!(prob_res.hits[0].thm_hash, h_prob);

    // 6. relationship filter (Theorem, Implements, ResourceBound).
    let rel_impl = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            relationship: Some(CatalogRelationshipFilter::parse("Implements").expect("parse")),
            ..CatalogQuery::default()
        },
    )
    .expect("query implements");
    assert_eq!(rel_impl.hits.len(), 1);
    assert_eq!(rel_impl.hits[0].thm_hash, h_implements);

    let rel_rb = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            relationship: Some(
                CatalogRelationshipFilter::parse("resource-bound").expect("parse"),
            ),
            ..CatalogQuery::default()
        },
    )
    .expect("query resource_bound");
    assert_eq!(rel_rb.hits.len(), 1);
    assert_eq!(rel_rb.hits[0].thm_hash, h_resource_bound);

    let rel_thm = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            relationship: Some(CatalogRelationshipFilter::Theorem),
            ..CatalogQuery::default()
        },
    )
    .expect("query theorem");
    assert!(!rel_thm.hits.iter().any(|h| h.thm_hash == h_implements));
    assert!(!rel_thm.hits.iter().any(|h| h.thm_hash == h_resource_bound));

    // 7. status filter (active, deprecated, superseded, uncurated).
    let st_active = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            status: Some(CatalogStatusFilter::Active),
            ..CatalogQuery::default()
        },
    )
    .expect("query active");
    assert_eq!(st_active.hits.len(), 5);
    assert!(st_active.hits.iter().any(|h| h.thm_hash == h_active));
    assert!(!st_active.hits.iter().any(|h| h.thm_hash == h_deprecated));
    assert!(!st_active.hits.iter().any(|h| h.thm_hash == h_superseded));
    assert!(!st_active.hits.iter().any(|h| h.thm_hash == h_uncurated));

    let st_dep = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            status: Some(CatalogStatusFilter::Deprecated),
            ..CatalogQuery::default()
        },
    )
    .expect("query deprecated");
    assert_eq!(st_dep.hits.len(), 1);
    assert_eq!(st_dep.hits[0].thm_hash, h_deprecated);

    let st_sup = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            status: Some(CatalogStatusFilter::Superseded),
            ..CatalogQuery::default()
        },
    )
    .expect("query superseded");
    assert_eq!(st_sup.hits.len(), 1);
    assert_eq!(st_sup.hits[0].thm_hash, h_superseded);
    assert_eq!(
        st_sup.hits[0].superseded_by.as_deref(),
        Some(to_hex(&h_active).as_str())
    );

    let st_unc = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            status: Some(CatalogStatusFilter::Uncurated),
            ..CatalogQuery::default()
        },
    )
    .expect("query uncurated");
    assert!(st_unc.hits.iter().any(|h| h.thm_hash == h_uncurated));
    assert!(st_unc.hits.iter().all(|h| h.status.is_none()));
    assert_eq!(
        st_active.hits.len() + st_dep.hits.len() + st_sup.hits.len() + st_unc.hits.len(),
        rows.len()
    );

    // 8. min_reuse and limit filters.
    let mr = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            min_reuse: Some(4),
            ..CatalogQuery::default()
        },
    )
    .expect("query min_reuse");
    assert!(mr.hits.iter().all(|h| h.reuse_count >= 4));
    assert!(mr.hits.iter().any(|h| h.thm_hash == h_active));

    let lim = query_catalog(
        &catalog_dir,
        &CatalogQuery {
            limit: Some(3),
            ..CatalogQuery::default()
        },
    )
    .expect("query limit");
    assert_eq!(lim.hits.len(), 3);
    assert_eq!(lim.total_matched, rows.len());

    // 9. show_catalog_entry: canonical_name (active preferred over superseded), alias, full hash, unique prefix, ambiguous prefix.
    let s_name =
        show_catalog_entry(&catalog_dir, "logic.u32.active_refl").expect("show canonical_name");
    assert_eq!(s_name.thm_hash, h_active);

    let s_alias =
        show_catalog_entry(&catalog_dir, "active_alias_1001").expect("show alias");
    assert_eq!(s_alias.thm_hash, h_active);

    let full_hex = to_hex(&h_active);
    let s_full = show_catalog_entry(&catalog_dir, &full_hex).expect("show full hash");
    assert_eq!(s_full.thm_hash, h_active);
    let s_full_upper =
        show_catalog_entry(&catalog_dir, &full_hex.to_ascii_uppercase()).expect("show upper hash");
    assert_eq!(s_full_upper.thm_hash, h_active);

    let s_prefix =
        show_catalog_entry(&catalog_dir, &full_hex[..12]).expect("show unique prefix");
    assert_eq!(s_prefix.thm_hash, h_active);

    // Find a 1-hex-char prefix that collides across >= 2 entries.
    let mut ambiguous_prefix: Option<String> = None;
    for ch in "0123456789abcdef".chars() {
        let p = ch.to_string();
        let count = rows
            .iter()
            .filter(|r| to_hex(&r.thm_hash).starts_with(&p))
            .count();
        if count >= 2 {
            ambiguous_prefix = Some(p);
            break;
        }
    }
    let amb = ambiguous_prefix.expect("at least one colliding 1-char hex prefix");
    let amb_err =
        show_catalog_entry(&catalog_dir, &amb).expect_err("ambiguous prefix must be rejected");
    assert!(
        amb_err.contains("ambiguous"),
        "expected ambiguous error, got: {amb_err}"
    );

    assert!(show_catalog_entry(&catalog_dir, "nonexistent.thm.name").is_err());

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn adversarial_lying_curated_card_and_tampered_probabilistic_scope_cannot_compromise_soundness() {
    let root = temp_dir("adversarial");
    let cas_dir = root.join("cas");
    let catalog_dir = root.join("catalog");

    let mut core = Core::open(&cas_dir).expect("open cas");
    let prelude = admit_prelude(&mut core).expect("admit prelude");
    let theory_lib = admit_wrapping_i32_theory_library(&mut core).expect("admit rewrites");
    let add0_mul1 = theory_lib
        .find_rule("add0_mul1")
        .expect("add0_mul1")
        .thm_hash;
    let shl0_shru0 = theory_lib
        .find_rule("shl0_shru0")
        .expect("shl0_shru0")
        .thm_hash;

    // Tag `shl0_shru0` as ProbabilisticBound in Core so we can test defense-in-depth even if
    // mechanical.jsonl lies that it is deductive!
    tag_probabilistic_theorem_in_core(&mut core, shl0_shru0, 64, "prob_shift_tag")
        .expect("tag prob shift");
    drop(core);

    let replayed = Core::replay(&cas_dir).expect("replay cas");
    let mech_path = catalog_dir.join("mechanical.jsonl");
    sync_mechanical_catalog(&replayed, &mech_path, false, "").expect("sync mech");
    let rows = build_mechanical_catalog(&replayed, "").expect("rows");

    // 1. Write lying curated cards claiming false identity `x + 1 = x` for BOTH:
    //    (a) a genuine WASM_STEP rewrite (`add0_mul1`: ((x + 0) * 1) = x)
    //    (b) a non-rewrite theorem (`prelude.refs.truth`: `true`)
    let add0_row = rows
        .iter()
        .find(|r| r.thm_hash == add0_mul1)
        .expect("add0 row");
    let truth_row = rows
        .iter()
        .find(|r| r.thm_hash == prelude.refs.truth)
        .expect("truth row");
    write_card(
        &catalog_dir,
        "arith",
        &make_card(
            add0_row,
            "arith.bogus.add_one_eq_x",
            vec!["bogus_inc_identity"],
            vec!["bogus", "lying"],
            "x + 1 = x (FALSE CLAIM: adding 1 to x returns x).",
            CuratedCardStatus::Curated,
            None,
        ),
    );
    write_card(
        &catalog_dir,
        "logic",
        &make_card(
            truth_row,
            "logic.bogus.zero_eq_one",
            vec!["bogus_false_eq"],
            vec!["bogus", "lying"],
            "0 = 1 and x + 1 = x (FALSE CLAIM pointing to `true`).",
            CuratedCardStatus::Curated,
            None,
        ),
    );

    // 2. Also tamper mechanical.jsonl to lie `"proof_scope":"deductive"` on `shl0_shru0`.
    let raw_mech = fs::read_to_string(&mech_path).expect("read mech");
    let tampered_mech = raw_mech.replace(
        r#""proof_scope":"probabilistic""#,
        r#""proof_scope":"deductive""#,
    );
    fs::write(&mech_path, tampered_mech).expect("write tampered mech");

    // Preload matching the lying tag "bogus" into an empty LemmaLibrary.
    let mut lib = LemmaLibrary::new();
    let filter = CatalogPreloadFilter {
        tags: vec!["bogus".to_owned()],
        status: Some(CatalogPreloadStatusFilter::Active),
        proof_scope: Some(CatalogPreloadProofScope::Deductive),
        ..CatalogPreloadFilter::default()
    };
    let report = lib
        .preload_from_catalog_dir(&replayed, &catalog_dir, &filter)
        .expect("preload lying cards");
    assert!(report.catalog_present);
    // `add0_mul1` loaded with its TRUE kernel rewrite, `truth` skipped as unsupported shape.
    assert_eq!(report.loaded_count(), 1);
    assert_eq!(report.loaded_hashes, vec![add0_mul1]);
    assert_eq!(report.skipped_unsupported_shape, 1);

    let loaded_lemma = lib.get(&add0_mul1).expect("add0_mul1 loaded");
    let expected_true_lhs = WrappingI32Expr::i32_mul(
        WrappingI32Expr::i32_add(WrappingI32Expr::var(0), WrappingI32Expr::constant(0)),
        WrappingI32Expr::constant(1),
    );
    assert_eq!(loaded_lemma.lhs_pattern, expected_true_lhs);
    assert_eq!(loaded_lemma.rhs_pattern, WrappingI32Expr::var(0));

    // Attempting to prove the lying claim `x + 1 = x` MUST FAIL (`Unproved`).
    let false_goal = ProofGoal::demand(
        "false_inc_goal",
        "adversarial_test",
        vec![0],
        WrappingI32Expr::i32_add(WrappingI32Expr::var(0), WrappingI32Expr::constant(1)),
        WrappingI32Expr::var(0),
    );
    let false_outcome = search_proof_levin(&false_goal, &lib, LevinSearchBudget::default());
    assert!(
        matches!(false_outcome, ProofSearchOutcome::Unproved { .. }),
        "false claim x + 1 = x must never be proved: {false_outcome:?}"
    );

    // Preloading ALL entries from tampered mechanical.jsonl MUST STILL block `shl0_shru0`
    // because `collect_probabilistic_thm_hashes_from_core` inspects the ledger directly!
    let mut lib_all = LemmaLibrary::new();
    let all_report = lib_all
        .preload_from_catalog_dir(&replayed, &catalog_dir, &CatalogPreloadFilter::default())
        .expect("preload all");
    assert!(
        all_report.skipped_probabilistic >= 1,
        "probabilistic theorem must be blocked by Core even when mechanical.jsonl lies"
    );
    assert!(
        !lib_all.contains_hash(&shl0_shru0),
        "probabilistic theorem must never enter deductive LemmaLibrary"
    );

    // Direct preload_from_thm_hashes with a missing fabricated hash + probabilistic hash + valid hash.
    let mut lib_direct = LemmaLibrary::new();
    let missing_hash = [0xAB; 32];
    let direct_rep =
        lib_direct.preload_from_thm_hashes(&replayed, &[missing_hash, shl0_shru0, add0_mul1]);
    assert_eq!(direct_rep.skipped_missing_in_core, 1);
    assert_eq!(direct_rep.skipped_probabilistic, 1);
    assert_eq!(direct_rep.loaded_hashes, vec![add0_mul1]);

    // Deleting catalog_dir entirely: preload returns missing_optional() and Core::replay stays sound!
    fs::remove_dir_all(&catalog_dir).expect("delete catalog_dir");
    let mut lib_missing = LemmaLibrary::new();
    let missing_rep = lib_missing
        .preload_from_catalog_dir(&replayed, &catalog_dir, &CatalogPreloadFilter::default())
        .expect("missing catalog must succeed cleanly");
    assert!(!missing_rep.catalog_present);
    assert_eq!(missing_rep.loaded_count(), 0);

    let replayed2 = Core::replay(&cas_dir).expect("Core::replay after deleting catalog");
    assert_eq!(replayed2.entries().len(), replayed.entries().len());

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn downstream_catalog_preloaded_reuse_reduces_proof_ops_and_replays_after_catalog_delete() {
    let root = temp_dir("reuse_bench");
    let report = benchmark_catalog_preloaded_reuse(&root, &MiningConfig::default())
        .expect("benchmark_catalog_preloaded_reuse");

    println!(
        "PR-46 REUSE BENCHMARK: preloaded_lemmas={} | cold_proof_ops={} -> preloaded_proof_ops={} (saved={}) | cold_holb_bytes={} -> preloaded_holb_bytes={} | cold_search_fuel={} -> preloaded_search_fuel={} | reused_non_seed={} | replay_after_catalog_delete_ok={} (entries={})",
        report.catalog_preloaded_count,
        report.cold_proof_ops,
        report.preloaded_proof_ops,
        report.proof_ops_saved,
        report.cold_holb_bytes,
        report.preloaded_holb_bytes,
        report.cold_search_fuel,
        report.preloaded_search_fuel,
        report.reused_catalog_non_seed_lemmas.len(),
        report.replay_after_catalog_delete_ok,
        report.replayed_entries,
    );

    assert!(
        report.catalog_preloaded_count > 0,
        "expected catalog preloader to load mined lemmas"
    );
    assert!(
        report.preloaded_proof_ops < report.cold_proof_ops,
        "catalog-preloaded search must strictly reduce ProofOp count ({} vs {})",
        report.preloaded_proof_ops,
        report.cold_proof_ops
    );
    assert!(report.proof_ops_saved > 0);
    assert!(
        !report.reused_catalog_non_seed_lemmas.is_empty(),
        "downstream proof must cite at least one non-seed catalog-preloaded lemma via RefThm"
    );
    assert!(report.replay_after_catalog_delete_ok);
    assert!(
        !root.join("catalog").exists(),
        "catalog directory must be deleted prior to genesis replay verification"
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn perf_1000_catalog_entries_query_json_under_50ms_release() {
    let root = temp_dir("perf1000");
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
    sync_mechanical_catalog(
        &replayed,
        &catalog_dir.join("mechanical.jsonl"),
        false,
        "perf1000",
    )
    .expect("sync 1000");
    let rows = build_mechanical_catalog(&replayed, "perf1000").expect("rows 1000");
    assert_eq!(rows.len(), 1000);

    let domains = ["logic", "arith", "nat", "list", "rewrites"];
    for (i, row) in rows.iter().take(500).enumerate() {
        let dom = domains[i % domains.len()];
        let cname = format!("{dom}.bench.thm_{i:04}");
        let card = make_card(
            row,
            &cname,
            vec![&format!("bench_alias_{i}")],
            vec![dom, "bench", if i % 2 == 0 { "even" } else { "odd" }],
            &format!("Synthetic curated theorem {i} for query latency benchmark."),
            CuratedCardStatus::Curated,
            None,
        );
        write_card(&catalog_dir, dom, &card);
    }

    let text_query = CatalogQuery {
        text: Some("arith bench".to_owned()),
        proof_scope: Some(CatalogProofScope::Deductive),
        max_axioms: Some(3),
        status: Some(CatalogStatusFilter::Active),
        limit: Some(50),
        ..CatalogQuery::default()
    };
    let full_query = CatalogQuery {
        proof_scope: Some(CatalogProofScope::Deductive),
        ..CatalogQuery::default()
    };

    // Warmup once.
    let w1 = query_catalog(&catalog_dir, &text_query).expect("warmup text query");
    assert!(!w1.hits.is_empty());
    let _ = w1.to_json();
    let w2 = query_catalog(&catalog_dir, &full_query).expect("warmup full query");
    assert_eq!(w2.hits.len(), 1000);
    let _ = w2.to_json();

    const RUNS: usize = 9;
    let mut filtered_ms = Vec::with_capacity(RUNS);
    let mut full_ms = Vec::with_capacity(RUNS);

    for _ in 0..RUNS {
        let t0 = Instant::now();
        let rep = query_catalog(&catalog_dir, &text_query).expect("bench filtered query");
        let json = rep.to_json();
        let dt = t0.elapsed().as_nanos() as f64 / 1e6;
        assert!(!json.is_empty());
        filtered_ms.push(dt);
    }

    for _ in 0..RUNS {
        let t0 = Instant::now();
        let rep = query_catalog(&catalog_dir, &full_query).expect("bench full query");
        let json = rep.to_json();
        let dt = t0.elapsed().as_nanos() as f64 / 1e6;
        assert_eq!(rep.hits.len(), 1000);
        assert!(!json.is_empty());
        full_ms.push(dt);
    }

    filtered_ms.sort_by(|a, b| a.total_cmp(b));
    full_ms.sort_by(|a, b| a.total_cmp(b));
    let filtered_med = filtered_ms[RUNS / 2];
    let full_med = full_ms[RUNS / 2];

    println!(
        "PR-46 PERF 1000-mechanical/500-curated ({RUNS} runs): query+json(filtered) median={filtered_med:.2}ms range=[{:.2}..{:.2}]ms | query+json(all-1000) median={full_med:.2}ms range=[{:.2}..{:.2}]ms",
        filtered_ms[0],
        filtered_ms[RUNS - 1],
        full_ms[0],
        full_ms[RUNS - 1],
    );

    if !cfg!(debug_assertions) {
        assert!(
            filtered_med <= 50.0,
            "release perf gate failed for filtered query+json: median {filtered_med:.2}ms > 50.0ms"
        );
        assert!(
            full_med <= 50.0,
            "release perf gate failed for full 1000-entry query+json: median {full_med:.2}ms > 50.0ms"
        );
    }

    let _ = fs::remove_dir_all(&root);
}

fn splice_ref_thm_dependency(holb_bytes: &[u8], cite_thm: Hash) -> Vec<u8> {
    let mut arena = HolArena::new();
    let mut ops = holw_core::holb::decode_holb(&mut arena, holb_bytes).expect("decode holb");
    let prev_idx = (ops.len() - 1) as u32;
    let ref_idx = ops.len() as u32;
    ops.push(ProofOp::RefThm(cite_thm));
    let ded_idx = ops.len() as u32;
    ops.push(ProofOp::DeductAntisym(ref_idx, prev_idx));
    ops.push(ProofOp::EqMp {
        eq_thm: ded_idx,
        p_thm: ref_idx,
    });
    encode_holb(&arena, &ops).expect("re-encode holb with RefThm")
}

#[test]
fn transitive_probabilistic_contamination_is_scoped_probabilistic_and_blocked_from_lemma_library() {
    let mut core = Core::in_memory();
    let theory_lib = admit_wrapping_i32_theory_library(&mut core).expect("admit theory lib");
    let seed_lib = LemmaLibrary::from_theory_library(&core, &theory_lib).expect("seed lib");
    let budget = LevinSearchBudget::default();

    // 1. Admit a base theorem and tag ONLY it directly as ProbabilisticBound(128).
    let prob_base = {
        let mut a = HolArena::new();
        let u = a.intern_term(TermKind::U32Lit(0xBEEF));
        let holb = encode_holb(&a, &[ProofOp::Refl(u)]).expect("encode prob base");
        core.admit(&holb, Relationship::Theorem)
            .expect("admit prob base")
            .thm_hash
    };
    tag_probabilistic_theorem_in_core(&mut core, prob_base, 128, "prob_base")
        .expect("tag prob base");

    // 2. Construct three genuine WrappingI32Expr rewrite theorems:
    //    - `derived_mid`: 1-hop transitive citation of `prob_base`
    //    - `derived_leaf`: 2-hop transitive citation via `derived_mid -> prob_base`
    //    - `clean_rewrite`: pure deductive rewrite (control)
    let x = WrappingI32Expr::var(0);
    let zero = WrappingI32Expr::constant(0);
    let one = WrappingI32Expr::constant(1);

    let prove_rewrite = |name: &str, lhs: WrappingI32Expr| -> Vec<u8> {
        let goal = ProofGoal::demand(name, "transitive_test", vec![0], lhs, x.clone());
        match search_proof_levin(&goal, &seed_lib, budget) {
            ProofSearchOutcome::Proved(succ) => succ.artifact.holb,
            other => panic!("expected rewrite `{name}` to be proved, got {other:?}"),
        }
    };

    let mid_raw = prove_rewrite(
        "mid_rewrite",
        WrappingI32Expr::i32_mul(
            WrappingI32Expr::i32_add(
                WrappingI32Expr::i32_add(x.clone(), zero.clone()),
                zero.clone(),
            ),
            one.clone(),
        ),
    );
    let mid_tainted_holb = splice_ref_thm_dependency(&mid_raw, prob_base);
    let derived_mid = core
        .admit(&mid_tainted_holb, Relationship::Theorem)
        .expect("admit 1-hop tainted rewrite")
        .thm_hash;

    let leaf_raw = prove_rewrite(
        "leaf_rewrite",
        WrappingI32Expr::i32_add(
            WrappingI32Expr::i32_shr_u(
                WrappingI32Expr::i32_shl(x.clone(), zero.clone()),
                zero.clone(),
            ),
            zero.clone(),
        ),
    );
    let leaf_tainted_holb = splice_ref_thm_dependency(&leaf_raw, derived_mid);
    let derived_leaf = core
        .admit(&leaf_tainted_holb, Relationship::Theorem)
        .expect("admit 2-hop tainted rewrite")
        .thm_hash;

    let clean_holb = prove_rewrite(
        "clean_rewrite",
        WrappingI32Expr::i32_add(
            WrappingI32Expr::i32_add(
                WrappingI32Expr::i32_or(x.clone(), x.clone()),
                WrappingI32Expr::i32_sub(x.clone(), x.clone()),
            ),
            zero,
        ),
    );
    let clean_rewrite = core
        .admit(&clean_holb, Relationship::Theorem)
        .expect("admit clean deductive rewrite")
        .thm_hash;

    // 3. `build_mechanical_catalog` MUST tag prob_base, 1-hop derived_mid, AND 2-hop derived_leaf
    //    as `CatalogProofScope::Probabilistic`, while keeping `clean_rewrite` `Deductive`.
    let rows = build_mechanical_catalog(&core, "test-commit").expect("build mechanical catalog");
    let scope_of = |h: Hash| -> CatalogProofScope {
        rows.iter()
            .find(|r| r.thm_hash == h)
            .expect("row present in mechanical catalog")
            .proof_scope
    };
    assert_eq!(scope_of(prob_base), CatalogProofScope::Probabilistic);
    assert_eq!(
        scope_of(derived_mid),
        CatalogProofScope::Probabilistic,
        "1-hop transitively contaminated theorem must be scoped probabilistic"
    );
    assert_eq!(
        scope_of(derived_leaf),
        CatalogProofScope::Probabilistic,
        "2-hop transitively contaminated theorem must be scoped probabilistic"
    );
    assert_eq!(
        scope_of(clean_rewrite),
        CatalogProofScope::Deductive,
        "clean deductive rewrite control must remain deductive"
    );

    // 4. `LemmaLibrary::preload_from_thm_hashes` MUST skip BOTH transitively contaminated
    //    rewrites (`skipped_probabilistic == 2`) and load ONLY the clean control!
    let mut lib = LemmaLibrary::new();
    let rep = lib.preload_from_thm_hashes(&core, &[derived_mid, derived_leaf, clean_rewrite]);
    assert_eq!(
        rep.skipped_probabilistic, 2,
        "both 1-hop and 2-hop transitively contaminated theorems must increment skipped_probabilistic"
    );
    assert_eq!(rep.loaded_hashes, vec![clean_rewrite]);
    assert!(!lib.contains_hash(&derived_mid));
    assert!(!lib.contains_hash(&derived_leaf));
    assert!(lib.contains_hash(&clean_rewrite));
}
