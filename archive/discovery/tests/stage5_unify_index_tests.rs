#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use archive_discovery::unify_index::{
    compute_index_key, decode_uix2, encode_uix2, save_uix2_atomic, uix2_cache_path,
    unify_entry_from_term, MatchMode, UnifyEntry, UnifyIndex,
};
use archive_provers::holes::{mk_imp, HType, HTerm};
use archive_provers::proof_sketch::{
    compile_sketch, LemmaOracle, MatchKind, ProofSketch, SketchCtx, SketchFormat, SketchJust,
    SketchStep,
};
use holw_sdk::v2::{sha512, Digest128, ALLOWED_AXIOMS_V2};

static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        let n = SEQ.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!(
            "wrela_s5_unify_{tag}_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).expect("mkdir");
        Self(p)
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn unify_index_exact_instance_rewrite_backchain_and_rigidity() {
    let b = HType::bool_ty();
    let tv0 = HType::Var(0);
    let c_f = 0x3029_0100u32;
    let c_g = 0x3029_0101u32;
    let c_p = 0x3029_0102u32;
    let c_q = 0x3029_0103u32;

    let f_of = |t: HTerm| HTerm::app(HTerm::Const(c_f, vec![]), t);
    let g_of = |t: HTerm| HTerm::app(HTerm::Const(c_g, vec![]), t);
    let p_of = |t: HTerm| HTerm::app(HTerm::Const(c_p, vec![]), t);
    let q_of = |t: HTerm| HTerm::app(HTerm::Const(c_q, vec![]), t);

    // 1. Exact theorem: P(Const(c_g))
    let exact_tm = p_of(HTerm::Const(c_g, vec![]));
    // 2. Polymorphic/schematic instance: fvar 0 '0 = fvar 0 '0
    let poly_refl = HTerm::eq_typed(tv0.clone(), HTerm::FVar(0, tv0.clone()), HTerm::FVar(0, tv0));
    // 3. Rewrite rule: f(x) = g(x)
    let x = HTerm::FVar(0, b.clone());
    let rw_tm = HTerm::eq_typed(b.clone(), f_of(x.clone()), g_of(x.clone()));
    // 4. Backchain rule: P(x) => Q(x)
    let bc_tm = mk_imp(p_of(x.clone()), q_of(x));

    let entries = vec![
        unify_entry_from_term(&exact_tm, 1, 0, 10, Some("exact.p_g".to_string())).expect("e1"),
        unify_entry_from_term(&poly_refl, 2, 0, 50, Some("core.refl".to_string())).expect("e2"),
        unify_entry_from_term(&rw_tm, 3, 0, 20, Some("rw.f_to_g".to_string())).expect("e3"),
        unify_entry_from_term(&bc_tm, 4, 0, 15, Some("bc.p_to_q".to_string())).expect("e4"),
    ];

    let idx = UnifyIndex::build(&entries, "0".repeat(64)).expect("build index");

    // Exact match ranks tier 0!
    let hits_exact = idx.query(&exact_tm, MatchMode::All, ALLOWED_AXIOMS_V2, 10);
    assert_eq!(hits_exact.len(), 1);
    assert_eq!(hits_exact[0].kind, MatchKind::Exact);
    assert_eq!(hits_exact[0].canonical_name.as_deref(), Some("exact.p_g"));

    // Instance match on concrete rigid goal `FVar(99, bool) = FVar(99, bool)`
    let rigid_v = HTerm::FVar(99, b.clone());
    let goal_eq = HTerm::eq_typed(b.clone(), rigid_v.clone(), rigid_v.clone());
    let hits_inst = idx.query(&goal_eq, MatchMode::Instance, ALLOWED_AXIOMS_V2, 10);
    assert_eq!(hits_inst.len(), 1);
    assert_eq!(hits_inst[0].kind, MatchKind::Instance);
    assert_eq!(hits_inst[0].inst_type, vec![(0, b.clone())]);
    assert_eq!(hits_inst[0].inst_term, vec![(0, b.clone(), rigid_v.clone())]);

    // Rewrite LTR on `f(v99)` and RTL on `g(v99)`
    let hits_ltr = idx.query(&f_of(rigid_v.clone()), MatchMode::Rewrite, ALLOWED_AXIOMS_V2, 10);
    assert_eq!(hits_ltr.len(), 1);
    assert_eq!(hits_ltr[0].kind, MatchKind::Rewrite { rtl: false });

    let hits_rtl = idx.query(&g_of(rigid_v.clone()), MatchMode::Rewrite, ALLOWED_AXIOMS_V2, 10);
    assert_eq!(hits_rtl.len(), 1);
    assert_eq!(hits_rtl[0].kind, MatchKind::Rewrite { rtl: true });

    // Backchain on `Q(v99)` yields subgoal `[P(v99)]`
    let hits_bc = idx.query(&q_of(rigid_v.clone()), MatchMode::Backchain, ALLOWED_AXIOMS_V2, 10);
    assert_eq!(hits_bc.len(), 1);
    assert_eq!(hits_bc[0].kind, MatchKind::Backchain);
    assert_eq!(hits_bc[0].subgoals, vec![p_of(rigid_v.clone())]);

    // Rigidity check: goal `P(v99)` MUST NOT match ground `exact_tm = P(c_g)`!
    let hits_rigid = idx.query(&p_of(rigid_v), MatchMode::Exact, ALLOWED_AXIOMS_V2, 10);
    assert!(hits_rigid.is_empty(), "rigid goal FVar must not unify with pattern Const");

    // Capture-avoidance check: pattern `Abs(bool, f(FVar(0, bool)))` must NOT bind `BVar(0, bool)`!
    let pat_abs = HTerm::abs(b.clone(), f_of(HTerm::FVar(0, b.clone())));
    let goal_abs = HTerm::abs(b.clone(), f_of(HTerm::BVar(0, b.clone())));
    let cap_idx = UnifyIndex::build(
        &[unify_entry_from_term(&pat_abs, 10, 0, 1, None).expect("cap")],
        "0".repeat(64),
    )
    .expect("cap idx");
    assert!(
        cap_idx
            .query(&goal_abs, MatchMode::All, ALLOWED_AXIOMS_V2, 10)
            .is_empty(),
        "pattern FVar must never capture BVar bound above match position"
    );

    // LemmaOracle integration with `archive_provers::proof_sketch::compile_sketch`!
    let mut ctx = SketchCtx::new();
    ctx.env.thms.insert(entries[1].thm, poly_refl);
    let sketch = ProofSketch {
        schema_version: 1,
        name: "oracle_auto".to_string(),
        assumptions: vec![],
        goal: goal_eq,
        body: SketchStep::Exact(SketchJust::AutoMatch),
    };
    let compiled =
        compile_sketch(&sketch, &ctx, Some(&idx as &dyn LemmaOracle)).expect("auto compile");
    assert_eq!(compiled.format, SketchFormat::Holb);
    assert_eq!(compiled.hole_count, 0);
}

#[test]
fn perf_gate_1000_entry_warm_uix2_query_under_10ms() {
    let dir = TempDir::new("perf1000");
    let b = HType::bool_ty();
    let tv0 = HType::Var(0);

    // Build 1,000 distinct theorems in the corpus.
    let mut entries: Vec<UnifyEntry> = Vec::with_capacity(1000);
    for i in 0..999u32 {
        let c = HTerm::Const(0x3029_1000 + i, vec![]);
        let x = HTerm::FVar(0, b.clone());
        let lhs = HTerm::app(c, x.clone());
        let eq = HTerm::eq_typed(b.clone(), lhs, x);
        let e = unify_entry_from_term(&eq, u64::from(i + 1), i % 4, i, Some(format!("th.k{i}")))
            .expect("entry");
        entries.push(e);
    }
    // Add the target polymorphic refl theorem as entry #1000
    let poly_refl = HTerm::eq_typed(tv0.clone(), HTerm::FVar(0, tv0.clone()), HTerm::FVar(0, tv0));
    entries.push(
        unify_entry_from_term(&poly_refl, 1000, 0, 999, Some("core.refl".to_string()))
            .expect("entry 1000"),
    );

    let tip = Digest128([0x42u8; 128]);
    let mech_sha = sha512(b"mechanical_1000_entries");
    let cache_path = uix2_cache_path(&dir.0, &tip);
    save_uix2_atomic(&cache_path, &tip, &mech_sha, &entries).expect("save UIX2");

    // Verify encode/decode roundtrip
    let raw = fs::read(&cache_path).expect("read UIX2");
    let dec = decode_uix2(&raw).expect("decode UIX2");
    assert_eq!(dec.entries.len(), 1000);
    assert_eq!(encode_uix2(&tip, &mech_sha, &dec.entries), raw);

    // Measure warm load + query over 1,000 entries!
    let mut curated = BTreeMap::new();
    curated.insert(
        holw_sdk::v2::bytes_to_hex(&entries[999].thm),
        "core.refl".to_string(),
    );
    let goal_target = HTerm::eq_typed(
        b.clone(),
        HTerm::app(HTerm::Const(0x3029_1000 + 500, vec![]), HTerm::FVar(7, b.clone())),
        HTerm::FVar(7, b),
    );

    let t0 = Instant::now();
    let warm_bytes = fs::read(&cache_path).expect("warm read");
    let index = UnifyIndex::from_uix2_bytes(&warm_bytes, &curated).expect("warm load");
    let hits = index.query(&goal_target, MatchMode::All, ALLOWED_AXIOMS_V2, 10);
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let t_q = Instant::now();
    let hits2 = index.query(&goal_target, MatchMode::All, ALLOWED_AXIOMS_V2, 10);
    let query_only_ms = t_q.elapsed().as_secs_f64() * 1000.0;

    println!(
        "PERF_GATE_UNIFY_INDEX: corpus={} warm_load_plus_query_ms={:.3} query_only_ms={:.3} hits={}",
        index.corpus_size(),
        elapsed_ms,
        query_only_ms,
        hits.len()
    );

    assert_eq!(index.corpus_size(), 1000);
    assert_eq!(index.index_key(), compute_index_key(&tip, &mech_sha));
    assert_eq!(hits, hits2);
    assert!(!hits.is_empty());
    assert_eq!(hits[0].kind, MatchKind::Instance);
    assert!(
        elapsed_ms <= 10.0,
        "unify_index warm perf gate failed: {elapsed_ms:.3} ms > 10 ms"
    );
}
