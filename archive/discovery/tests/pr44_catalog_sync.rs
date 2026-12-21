#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use archive_discovery::{
    build_mechanical_catalog, build_seeded_catalog_cas, compute_statement_digest,
    count_term_nodes, format_canonical_term, format_canonical_type, parse_mechanical_jsonl,
    serialize_mechanical_jsonl, sync_mechanical_catalog, CatalogProofScope,
    CATALOG_SCHEMA_VERSION, DEFAULT_DIGEST_ALG,
};
use archive_policy::obligation::{tag_probabilistic_theorem_in_core, PROBABILISTIC_THM_TAG_SPLIT};
use archive_prelude::admit_prelude;
use holw_core::core::Core;
use holw_core::hol::{HolArena, ProofOp, TermKind, CONST_WASM_STEP};
use holw_core::holb::encode_holb;
use holw_core::relation::{Relationship, ScoreRecord};
use holw_core::sha256::Hash;
use holw_sdk::detwasm::{Trap, Val, VmOutcome};
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true, ProofBuilder};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_pr44_catalog_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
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
    // Conjoin dep_thm with (n = n) using DeductAntisym + conj so dep_thm is genuinely cited
    let dep_eq_t = pb.deduct(th_dep, th_truth);
    let th_dep_true = pb.eq_mp(dep_eq_t, th_dep);
    let _ = pb.conj(th_dep_true, c_true, th_n, eq_n, th_truth, th_and_def);
    let holb = pb.encode_holb().expect("encode ref conj");
    core.admit(&holb, Relationship::Theorem)
        .expect("admit ref conj")
        .thm_hash
}

#[test]
fn deterministic_bit_identical_output_and_roundtrip_on_seeded_cas() {
    let root = temp_dir("det");
    let cas_dir = root.join("cas");
    let core = build_seeded_catalog_cas(&cas_dir).expect("build seeded cas");
    assert!(
        core.entries().len() >= 100,
        "seeded CAS should contain prelude + logic + nat_list + rewrites (got {})",
        core.entries().len()
    );

    let rows1 = build_mechanical_catalog(&core, "0000000000000000").expect("build catalog 1");
    let rows2 = build_mechanical_catalog(&core, "0000000000000000").expect("build catalog 2");
    assert_eq!(rows1, rows2, "repeated in-memory builds must match");

    let jsonl1 = serialize_mechanical_jsonl(&rows1);
    let jsonl2 = serialize_mechanical_jsonl(&rows2);
    assert_eq!(
        jsonl1.as_bytes(),
        jsonl2.as_bytes(),
        "repeated serializations must be bit-identical"
    );

    // Replaying the CAS from disk in a fresh Core instance must yield bit-identical output.
    let replayed = Core::replay(&cas_dir).expect("replay seeded cas");
    let rows_replayed =
        build_mechanical_catalog(&replayed, "0000000000000000").expect("build replayed catalog");
    let jsonl_replayed = serialize_mechanical_jsonl(&rows_replayed);
    assert_eq!(
        jsonl1.as_bytes(),
        jsonl_replayed.as_bytes(),
        "replayed CAS must yield bit-identical mechanical.jsonl"
    );

    // Parse back and verify exact round-trip and invariants.
    let parsed = parse_mechanical_jsonl(&jsonl1).expect("parse mechanical jsonl");
    assert_eq!(parsed, rows1);
    assert_eq!(serialize_mechanical_jsonl(&parsed), jsonl1);

    let mut prev_entry_id: Option<u64> = None;
    for row in &parsed {
        assert_eq!(row.schema_version, CATALOG_SCHEMA_VERSION);
        assert_eq!(row.digest_alg, DEFAULT_DIGEST_ALG);
        assert_eq!(row.proof_scope, CatalogProofScope::Deductive);
        assert!(!row.canonical_statement.is_empty());
        assert!(!row.type_signature.is_empty());
        assert!(row.term_nodes >= 1);
        assert_eq!(
            row.statement_digest,
            compute_statement_digest(&row.canonical_statement)
        );
        if let Some(prev) = prev_entry_id {
            assert!(row.entry_id > prev, "rows must be sorted strictly by entry_id");
        }
        prev_entry_id = Some(row.entry_id);
        let mut sorted_syms = row.head_symbols.clone();
        sorted_syms.sort();
        sorted_syms.dedup();
        assert_eq!(
            row.head_symbols, sorted_syms,
            "head_symbols must be sorted and deduplicated"
        );
    }

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn reuse_count_matches_ref_thm_dependents() {
    let mut core = Core::in_memory();
    let prelude = admit_prelude(&mut core).expect("admit prelude");

    let base_thm = admit_u32_refl(&mut core, 7);
    assert_eq!(core.dependents_of(&base_thm).len(), 0);

    let rows0 = build_mechanical_catalog(&core, "").expect("catalog before dependents");
    let base_row0 = rows0
        .iter()
        .find(|r| r.thm_hash == base_thm)
        .expect("base row present");
    assert_eq!(base_row0.reuse_count, 0);

    // Admit 3 distinct theorems that cite `base_thm` via `ProofOp::RefThm`.
    for n in 100u32..103u32 {
        let _ = admit_ref_conj(
            &mut core,
            prelude.refs.truth,
            prelude.refs.and_def,
            base_thm,
            n,
        );
    }
    assert_eq!(core.dependents_of(&base_thm).len(), 3);

    let rows3 = build_mechanical_catalog(&core, "").expect("catalog after dependents");
    for row in &rows3 {
        assert_eq!(
            row.reuse_count,
            core.dependents_of(&row.thm_hash).len(),
            "reuse_count must match Core::dependents_of(&thm_hash).len() for entry {}",
            row.entry_id
        );
    }
    let base_row3 = rows3
        .iter()
        .find(|r| r.thm_hash == base_thm)
        .expect("base row present");
    assert_eq!(base_row3.reuse_count, 3);
}

#[test]
fn probabilistic_tagged_theorems_carry_probabilistic_proof_scope() {
    let root = temp_dir("prob");
    let cas_dir = root.join("cas");
    let mut core = Core::open(&cas_dir).expect("open cas");
    let _prelude = admit_prelude(&mut core).expect("admit prelude");

    let normal_thm = admit_u32_refl(&mut core, 11);
    let prob_thm_direct = admit_u32_refl(&mut core, 22);
    let prob_thm_score = admit_u32_refl(&mut core, 33);

    tag_probabilistic_theorem_in_core(&mut core, prob_thm_direct, 128, "sz_identity")
        .expect("tag probabilistic theorem");

    // Also test raw score record with PROBABILISTIC_THM_TAG_SPLIT directly.
    core.record_score(ScoreRecord {
        module_hash: prob_thm_score,
        split: PROBABILISTIC_THM_TAG_SPLIT.to_owned(),
        solved: 64,
        total: 0,
        note: "scope=ProbabilisticBound(64);label=raw_tag".to_owned(),
        ..ScoreRecord::default()
    })
    .expect("record raw probabilistic score");

    let replayed = Core::replay(&cas_dir).expect("replay cas");
    let rows = build_mechanical_catalog(&replayed, "").expect("build catalog");
    let jsonl = serialize_mechanical_jsonl(&rows);

    let find_row = |h: Hash| {
        rows.iter()
            .find(|r| r.thm_hash == h)
            .expect("expected theorem row")
    };
    assert_eq!(find_row(normal_thm).proof_scope, CatalogProofScope::Deductive);
    assert_eq!(
        find_row(prob_thm_direct).proof_scope,
        CatalogProofScope::Probabilistic
    );
    assert_eq!(
        find_row(prob_thm_score).proof_scope,
        CatalogProofScope::Probabilistic
    );

    // Check exact JSON wire strings and round-trip parsing.
    assert!(jsonl.contains(r#""proof_scope":"deductive""#));
    assert!(jsonl.contains(r#""proof_scope":"probabilistic""#));
    let parsed = parse_mechanical_jsonl(&jsonl).expect("parse prob jsonl");
    assert_eq!(parsed, rows);

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn sync_check_passes_on_exact_file_and_fails_on_single_char_drift() {
    let root = temp_dir("check_drift");
    let cas_dir = root.join("cas");
    let out_path = root.join("mechanical.jsonl");

    let mut core = Core::open(&cas_dir).expect("open cas");
    let _prelude = admit_prelude(&mut core).expect("admit prelude");
    let _ = admit_u32_refl(&mut core, 42);
    drop(core);

    let replayed = Core::replay(&cas_dir).expect("replay cas");

    // Missing file must fail `--check`.
    assert!(
        sync_mechanical_catalog(&replayed, &out_path, true, "").is_err(),
        "--check must fail when output file does not exist"
    );

    // Write file.
    let write_report =
        sync_mechanical_catalog(&replayed, &out_path, false, "").expect("sync write");
    assert!(write_report.changed);
    assert!(!write_report.check_only);

    // Second write is a no-op (`changed == false`).
    let write_report2 =
        sync_mechanical_catalog(&replayed, &out_path, false, "").expect("sync rewrite");
    assert!(!write_report2.changed);
    assert_eq!(write_report.file_sha256, write_report2.file_sha256);

    // Exact file passes `--check`.
    let check_report =
        sync_mechanical_catalog(&replayed, &out_path, true, "").expect("sync check exact");
    assert!(check_report.check_only);
    assert!(!check_report.changed);
    assert_eq!(check_report.file_sha256, write_report.file_sha256);

    // Single-character mutation anywhere in the file must fail `--check`.
    let original = fs::read(&out_path).expect("read written catalog");
    assert!(original.len() > 20);
    let mut mutated = original.clone();
    let idx = mutated.len() / 2;
    mutated[idx] = if mutated[idx] == b'a' { b'b' } else { b'a' };
    fs::write(&out_path, &mutated).expect("write mutated catalog");

    let err = sync_mechanical_catalog(&replayed, &out_path, true, "")
        .expect_err("--check must fail on single-char drift");
    assert!(
        err.contains("drift"),
        "expected drift diagnostic, got: {err}"
    );

    // Extra trailing space must also fail `--check`.
    let mut extra_space = original.clone();
    extra_space.push(b' ');
    fs::write(&out_path, &extra_space).expect("write extra-space catalog");
    assert!(
        sync_mechanical_catalog(&replayed, &out_path, true, "").is_err(),
        "--check must fail on trailing byte drift"
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn canonical_printer_handles_all_variants_unknown_consts_and_shared_dags() {
    let mut arena = HolArena::new();
    let b = arena.ty_bool();
    let u32_ty = arena.ty_u32();
    let tv0 = arena.ty_var(0);
    let unknown_ty = arena.ty_app(0xDEAD_BEEF, vec![u32_ty, tv0]);
    let u32_to_b = arena.ty_fun(u32_ty, b);
    let fun_ty = arena.ty_fun(u32_to_b, unknown_ty);

    assert_eq!(
        format_canonical_type(&arena, fun_ty).expect("format type"),
        "(u32 -> bool) -> t_deadbeef<u32, 'a>"
    );

    // Unknown constant renders as `c_<hex>`.
    let unk_const = arena.mk_const(0x00AB_CDEF, vec![u32_ty]);
    assert_eq!(
        format_canonical_term(&arena, unk_const).expect("format unknown const"),
        "c_00abcdef[u32]"
    );

    // Literals: HashLit, short & long BytesLit, U32Lit, U64Lit, OutcomeLit variants.
    let h_term = arena.intern_term(TermKind::HashLit([0xAB; 32]));
    let b_short = arena.intern_bytes(&[0x01, 0x23, 0xFF]);
    let b_long = arena.intern_bytes(&[0x55; 64]);
    let u64_term = arena.intern_term(TermKind::U64Lit(99));
    let out_ok = holw_sdk::intern_outcome_lit(&mut arena, VmOutcome::Ok(Some(Val::I32(1))));
    let out_trap = holw_sdk::intern_outcome_lit(&mut arena, VmOutcome::Trap(Trap::OutOfFuel));
    let fvar = arena.mk_fvar(3, u32_ty);

    assert!(format_canonical_term(&arena, h_term)
        .expect("hash")
        .starts_with("hash[abababab"));
    assert_eq!(
        format_canonical_term(&arena, b_short).expect("short bytes"),
        "bytes[0123ff]"
    );
    assert!(format_canonical_term(&arena, b_long)
        .expect("long bytes")
        .starts_with("bytes[len=64,sha256="));
    assert_eq!(
        format_canonical_term(&arena, u64_term).expect("u64"),
        "99u64"
    );
    assert_eq!(
        format_canonical_term(&arena, out_ok).expect("out ok"),
        "ok_i32(1)"
    );
    assert_eq!(
        format_canonical_term(&arena, out_trap).expect("out trap"),
        "trap(OutOfFuel)"
    );
    assert_eq!(
        format_canonical_term(&arena, fvar).expect("fvar"),
        "v3:u32"
    );

    // Deep shared DAG (depth 200) must count unique nodes iteratively without blowing stack.
    let step = arena.mk_const0(CONST_WASM_STEP);
    let op = arena.intern_term(TermKind::U32Lit(9));
    let add = arena.mk_app(step, op);
    let mut cur = arena.mk_bvar(0, u32_ty);
    for _ in 0..200 {
        let f = arena.mk_app(add, cur);
        cur = arena.mk_app(f, cur);
    }
    let lam = arena.mk_abs(u32_ty, cur);
    let nodes = count_term_nodes(&arena, lam).expect("count shared DAG nodes");
    // 1 lam + 200*2 app nodes + 1 bvar + 3 (add, step, op) = 405 unique DAG nodes
    assert_eq!(nodes, 405);
}

#[test]
fn perf_1000_entry_cas_catalog_sync_under_250ms_release() {
    let root = temp_dir("perf1000");
    let cas_dir = root.join("cas");
    let _seeded = build_seeded_catalog_cas(&cas_dir).expect("seed base cas");

    let mut core = Core::open(&cas_dir).expect("reopen cas");
    let prelude = admit_prelude(&mut core).expect("prelude");
    let base_count = core.entries().len();
    assert!(base_count < 1000, "unexpectedly large base count {base_count}");

    // Populate up to exactly 1,000 distinct admitted theorems with varied structures & RefThm links.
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
            let lit = arena.intern_term(TermKind::U32Lit(10_000 + idx));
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
            let lit = arena.intern_term(TermKind::U64Lit(u64::from(idx) * 17));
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

    // Warmup once, then measure 7 runs.
    let warm_rows = build_mechanical_catalog(&replayed, "").expect("warmup build");
    assert_eq!(warm_rows.len(), 1000);
    let warm_jsonl = serialize_mechanical_jsonl(&warm_rows);

    const RUNS: usize = 7;
    let mut times_ms = Vec::with_capacity(RUNS);
    for _ in 0..RUNS {
        let t0 = Instant::now();
        let rows = build_mechanical_catalog(&replayed, "").expect("build 1000");
        let jsonl = serialize_mechanical_jsonl(&rows);
        let dt_ms = t0.elapsed().as_nanos() as f64 / 1e6;
        assert_eq!(rows.len(), 1000);
        assert_eq!(jsonl.len(), warm_jsonl.len());
        times_ms.push(dt_ms);
    }

    times_ms.sort_by(|a, b| a.total_cmp(b));
    let median_ms = times_ms[RUNS / 2];
    let min_ms = times_ms[0];
    let max_ms = times_ms[RUNS - 1];
    println!(
        "PR-44 PERF 1000-entry CAS (build_mechanical_catalog + serialize_mechanical_jsonl, {RUNS} runs): median={median_ms:.2}ms range=[{min_ms:.2}..{max_ms:.2}]ms bytes={}",
        warm_jsonl.len()
    );

    if !cfg!(debug_assertions) {
        assert!(
            median_ms <= 250.0,
            "release perf gate failed: median {median_ms:.2}ms > 250.0ms"
        );
    }

    let _ = fs::remove_dir_all(&root);
}
