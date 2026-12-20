//! PR-28 integration, negative-control, and performance verification tests:
//! - Conservative `DefConst` anti-unification & `.holb` proof-corpus compression
//! - Witnessed `DefType` representation (`RepFreeMask`) + homomorphism +
//!   observation-preservation + bidirectional live migration over `Seats`
//! - Canonical RHS deduplication across alpha-equivalent abstractions
//! - Negative controls 1–4 (unwitnessed `DefType`, cyclic `DefConst`,
//!   open-term/free-type-var `DefConst`, lossy `Seats` representations)
//! - Clean-slate disk `Core::replay` and release-mode perf measurements.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use archive_discovery::{
    anti_unify_exprs, benchmark_pr28_corpus_compression, check_seats_representation_candidate,
    discover_and_admit_seats_representation, pr28_wasm_step_benchmark_corpus,
    run_full_definition_invention, run_wasm_step_def_const_invention, DefConstInventionConfig,
    SeatsRepCandidateKind,
};
use archive_prelude::admit_prelude;
use archive_provers::{
    admit_expect_core_err, admit_invented_def_const, build_def_type_missing_witness_holb,
    build_def_type_non_app_witness_holb, build_def_type_open_hyp_witness_holb,
    build_def_type_open_pred_witness_holb, build_free_tyvar_def_const_holb,
    build_open_fvar_def_const_holb, build_self_cyclic_def_const_holb, DefConstRegistry,
    WrappingI32Expr,
};
use archive_theories::inventions::{
    validate_def_const_batch_acyclic, validate_def_const_rhs, validate_def_type_witness,
    InventionRejection, C_ABS_REP_FREE_MASK, C_REP_REP_FREE_MASK, TY_REP_FREE_MASK,
};
use archive_theories::rewrites::admit_rewrite_theory_package;
use archive_theories::seats::seats_spec_step_rust;
use holw_core::core::{Core, CoreError};
use holw_core::hol::{FoundationalAxiomKind, HolArena, HolError, TermKind};
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::to_hex;
use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind};
use holw_sdk::ProofBuilder;

static NEXT_TMP_ID: AtomicU64 = AtomicU64::new(1);

fn fresh_temp_dir(label: &str) -> PathBuf {
    let id = NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_pr28_{label}_{}_{}",
        std::process::id(),
        id
    ));
    if dir.exists() {
        let _ = fs::remove_dir_all(&dir);
    }
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn assert_all_ledger_entries_clean(core: &Core) {
    assert!(!core.entries().is_empty());
    for entry in core.entries() {
        assert_eq!(
            entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS,
            0,
            "entry {} used forbidden axiom bits 0x{:x}",
            entry.entry_id,
            entry.used_axioms
        );
        let thm = core
            .kernel()
            .get_thm(&entry.thm_hash)
            .expect("entry theorem present in kernel");
        assert!(
            thm.hyps.is_empty(),
            "entry {} has {} open hypotheses",
            entry.entry_id,
            thm.hyps.len()
        );
    }
}

#[test]
fn pr28_anti_unification_generalizes_recurring_motifs() {
    let x = WrappingI32Expr::var(0);
    let y = WrappingI32Expr::var(1);
    let mk_motif = |u: WrappingI32Expr, v: WrappingI32Expr| {
        WrappingI32Expr::i32_mul(
            WrappingI32Expr::i32_add(u.clone(), WrappingI32Expr::i32_sub(v.clone(), v.clone())),
            WrappingI32Expr::i32_ge_u(v.clone(), v),
        )
    };
    let inst_a = mk_motif(
        WrappingI32Expr::i32_add(x.clone(), y.clone()),
        WrappingI32Expr::i32_xor(y.clone(), WrappingI32Expr::constant(1)),
    );
    let inst_b = mk_motif(
        WrappingI32Expr::i32_or(x.clone(), WrappingI32Expr::constant(7)),
        WrappingI32Expr::i32_and(x, y),
    );

    let au = anti_unify_exprs(&inst_a, &inst_b);
    assert_eq!(au.binders, vec![0, 1]);
    assert_eq!(au.pattern.substitute(&au.subst_a), inst_a);
    assert_eq!(au.pattern.substitute(&au.subst_b), inst_b);
    assert_eq!(
        au.pattern,
        mk_motif(WrappingI32Expr::var(0), WrappingI32Expr::var(1))
    );
}

#[test]
fn pr28_wasm_step_defconst_invention_compresses_corpus_and_replays() {
    let dir = fresh_temp_dir("wasm_step_defconst");
    let corpus = pr28_wasm_step_benchmark_corpus();
    let cfg = DefConstInventionConfig::default();

    let report = {
        let mut core = Core::open(&dir).expect("open cas");
        admit_prelude(&mut core).expect("admit prelude");
        admit_rewrite_theory_package(&mut core).expect("admit rewrites");
        let rep = run_wasm_step_def_const_invention(&mut core, &corpus, &cfg)
            .expect("run DefConst invention");
        assert_all_ledger_entries_clean(&core);
        rep
    };

    assert_eq!(report.scanned_corpus_theorems, corpus.len());
    assert!(
        report.invented_defs.len() >= 3,
        "expected >= 3 invented DefConst abstractions, got {}",
        report.invented_defs.len()
    );
    assert!(report.dedup_check_reused_existing);
    assert!(
        report.after_corpus_holb_bytes < report.before_corpus_holb_bytes,
        "corpus .holb bytes must strictly decrease: {} vs {}",
        report.after_corpus_holb_bytes,
        report.before_corpus_holb_bytes
    );
    assert!(
        report.after_net_holb_bytes < report.before_corpus_holb_bytes,
        "net .holb bytes including DefConst + fold + simp overhead must strictly decrease: {} vs {}",
        report.after_net_holb_bytes,
        report.before_corpus_holb_bytes
    );
    assert!(
        report.after_net_proof_ops < report.before_corpus_proof_ops,
        "net ProofOp count must strictly decrease: {} vs {}",
        report.after_net_proof_ops,
        report.before_corpus_proof_ops
    );
    for row in &report.corpus_rows {
        assert!(
            !row.used_def_consts.is_empty(),
            "corpus theorem `{}` did not cite any invented DefConst",
            row.label
        );
        assert!(
            row.after_holb_bytes < row.before_holb_bytes,
            "corpus theorem `{}` did not shrink ({} >= {})",
            row.label,
            row.after_holb_bytes,
            row.before_holb_bytes
        );
    }

    // Clean-slate disk replay from genesis!
    let replayed = Core::replay(&dir).expect("Core::replay compressed corpus");
    assert_all_ledger_entries_clean(&replayed);
    for def in &report.invented_defs {
        assert!(replayed.kernel().arena().has_const(def.const_id));
        assert!(replayed.by_thm(&def.def_thm_hash).is_some());
        let fold_entry = replayed
            .by_thm(&def.fold_thm_hash)
            .expect("fold/simp theorem present");
        assert!(
            fold_entry.used_thms.contains(&def.def_thm_hash),
            "fold/simp theorem must transitively cite DefConst theorem"
        );
    }
    for row in &report.corpus_rows {
        let entry = replayed
            .by_thm(&row.thm_hash)
            .expect("replayed corpus theorem present");
        for &cid in &row.used_def_consts {
            let def = report
                .invented_defs
                .iter()
                .find(|d| d.const_id == cid)
                .expect("used_def_const present in report");
            assert!(
                entry.used_thms.contains(&def.def_thm_hash),
                "corpus theorem `{}` must transitively depend on invented DefConst 0x{:08x}",
                row.label,
                cid
            );
        }
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pr28_seats_deftype_representation_homomorphism_and_migration_replays() {
    let dir = fresh_temp_dir("seats_deftype");

    let report = {
        let mut core = Core::open(&dir).expect("open cas");
        let rep = discover_and_admit_seats_representation(&mut core)
            .expect("discover & admit Seats RepFreeMask");
        assert_all_ledger_entries_clean(&core);
        rep
    };

    assert_eq!(report.evaluated_candidates, 4);
    assert_eq!(report.rejected_lossy_candidates.len(), 3);
    assert_eq!(
        report.accepted_candidate,
        SeatsRepCandidateKind::RepFreeMaskWithAnyFreeStat
    );
    assert_eq!(report.ty_id, TY_REP_FREE_MASK);
    assert_eq!(report.abs_id, C_ABS_REP_FREE_MASK);
    assert_eq!(report.rep_id, C_REP_REP_FREE_MASK);
    assert_eq!(report.union_used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);

    // Clean-slate disk replay from genesis!
    let replayed = Core::replay(&dir).expect("Core::replay Seats RepFreeMask");
    assert_all_ledger_entries_clean(&replayed);
    assert!(replayed.kernel().arena().has_type(TY_REP_FREE_MASK));
    assert!(replayed.kernel().arena().has_const(C_ABS_REP_FREE_MASK));
    assert!(replayed.kernel().arena().has_const(C_REP_REP_FREE_MASK));
    let sh = &report.hashes;
    for thm_h in [
        sh.nonemptiness_witness,
        sh.rep_free_mask_bij.abs_rep,
        sh.rep_free_mask_bij.rep_abs,
        sh.abs_rep_free_mask_cancel,
        sh.rep_abs_free_mask_cancel,
        sh.seats_free_mask_step_128,
        sh.seats_free_mask_forward_sim,
        sh.seats_free_mask_trace_refines,
        sh.seats_bitset_free_rel_sim,
        sh.seats_bitset_free_trace_obs_eq,
        sh.seats_migrate_bitset_to_free_16,
        sh.seats_migrate_free_to_bitset_16,
        sh.seats_migrate_bitset_to_free_preserves_abs,
        sh.seats_migrate_free_to_bitset_preserves_abs,
        sh.seats_live_migration_to_free_refines,
        sh.seats_live_migration_from_free_refines,
        sh.seats_migrate_roundtrip_bitset,
        sh.seats_migrate_roundtrip_free_mask,
        sh.seats_live_migration_to_free_obs_eq,
        sh.seats_live_migration_from_free_obs_eq,
        sh.lossy_1bit_cannot_preserve_seats_obs,
        sh.lossy_2bit_cannot_preserve_seats_obs,
    ] {
        assert!(
            replayed.by_thm(&thm_h).is_some(),
            "missing replayed Seats invention theorem {}",
            to_hex(&thm_h)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pr28_canonical_rhs_deduplication_across_alpha_variants() {
    let mut core = Core::in_memory();
    let mut reg = DefConstRegistry::default();
    let x = WrappingI32Expr::var(0);
    let y = WrappingI32Expr::var(1);
    let pat_xy = WrappingI32Expr::i32_mul(
        WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::i32_sub(y.clone(), y.clone())),
        WrappingI32Expr::i32_ge_u(y.clone(), y),
    );

    let first = admit_invented_def_const(&mut core, &mut reg, "abs_first", &[0, 1], &pat_xy, &x)
        .expect("first DefConst");
    assert!(!first.reused_existing);
    let entries_after_first = core.entries().len();

    // Alpha-renamed variables `(42, 99)` -> identical de Bruijn RHS hash!
    let mut env = BTreeMap::new();
    env.insert(0, WrappingI32Expr::var(42));
    env.insert(1, WrappingI32Expr::var(99));
    let pat_alpha = pat_xy.substitute(&env);

    // 1. Re-proposal in the SAME registry reuses existing ID & hashes with zero new ledger entries.
    let dup_same_reg = admit_invented_def_const(
        &mut core,
        &mut reg,
        "abs_alpha_dup",
        &[42, 99],
        &pat_alpha,
        &WrappingI32Expr::var(42),
    )
    .expect("dedup in same registry");
    assert!(dup_same_reg.reused_existing);
    assert_eq!(dup_same_reg.const_id, first.const_id);
    assert_eq!(dup_same_reg.def_thm_hash, first.def_thm_hash);
    assert_eq!(dup_same_reg.fold_thm_hash, first.fold_thm_hash);
    assert_eq!(core.entries().len(), entries_after_first);

    // 2. Re-proposal in a FRESH registry against the SAME Core also reuses existing ID & hashes!
    let mut fresh_reg = DefConstRegistry::default();
    let dup_fresh_reg = admit_invented_def_const(
        &mut core,
        &mut fresh_reg,
        "abs_alpha_fresh_reg",
        &[42, 99],
        &pat_alpha,
        &WrappingI32Expr::var(42),
    )
    .expect("dedup across fresh registry");
    assert!(dup_fresh_reg.reused_existing);
    assert_eq!(dup_fresh_reg.const_id, first.const_id);
    assert_eq!(dup_fresh_reg.def_thm_hash, first.def_thm_hash);
    assert_eq!(core.entries().len(), entries_after_first);
}

#[test]
fn pr28_negative_1_unwitnessed_deftype_rejected_by_guard_and_core() {
    let mut core = Core::in_memory();
    let prelude = admit_prelude(&mut core).expect("admit prelude");
    let entries_before = core.entries().len();

    // 1a. Missing witness proof `None` -> rejected by guard AND `Core::admit`!
    let guard_missing = validate_def_type_witness(&core, 0x3008_0001, 0, None, None);
    assert!(matches!(
        guard_missing,
        Err(InventionRejection::UnwitnessedDefType {
            ty_id: 0x3008_0001,
            ..
        })
    ));
    let missing_holb =
        build_def_type_missing_witness_holb(0x3008_0001, 0x3008_0002, 0x3008_0003)
            .expect("build missing-witness holb");
    let core_err_missing =
        admit_expect_core_err(&mut core, &missing_holb).expect("Core must reject missing witness");
    assert!(matches!(
        core_err_missing,
        CoreError::Hol(HolError::InvalidThmRef(0))
    ));

    // 1b. Open-hypothesis witness `Assume(P 0)` -> rejected by guard AND `Core::admit`!
    let open_hyp_holb =
        build_def_type_open_hyp_witness_holb(0x3008_0011, 0x3008_0012, 0x3008_0013)
            .expect("build open-hyp witness holb");
    let guard_open =
        validate_def_type_witness(&core, 0x3008_0011, 0, None, Some(&open_hyp_holb));
    assert!(matches!(
        guard_open,
        Err(InventionRejection::OpenHypothesesInWitness {
            ty_id: 0x3008_0011,
            ..
        })
    ));
    let core_err_open =
        admit_expect_core_err(&mut core, &open_hyp_holb).expect("Core must reject open-hyp witness");
    assert!(matches!(
        core_err_open,
        CoreError::Hol(HolError::UnclosedHypotheses)
    ));

    // 1c. Non-application witness (`⊢ C_TRUE`) -> rejected by guard AND `Core::admit`!
    let guard_non_app =
        validate_def_type_witness(&core, 0x3008_0021, 0, Some(prelude.refs.truth), None);
    assert!(matches!(
        guard_non_app,
        Err(InventionRejection::InvalidWitnessPredicate {
            ty_id: 0x3008_0021,
            ..
        })
    ));
    let non_app_holb = build_def_type_non_app_witness_holb(
        0x3008_0021,
        0x3008_0022,
        0x3008_0023,
        prelude.refs.truth,
    )
    .expect("build non-app witness holb");
    let core_err_non_app = admit_expect_core_err(&mut core, &non_app_holb)
        .expect("Core must reject non-app witness");
    assert!(matches!(
        core_err_non_app,
        CoreError::Hol(HolError::NotApplication)
    ));

    // 1d. Open-predicate witness (`AluIdentity` with `FVar(0)` inside predicate) -> rejected by guard AND `Core::admit`!
    let alu_id_thm = {
        let mut a = HolArena::new();
        let mut pb = ProofBuilder::new(&mut a);
        pb.foundational_axiom(FoundationalAxiomKind::Wasm(WasmAxiomKind::AluIdentity(
            SymbolicAluOp::I32Add,
        )));
        let holb = pb.encode_holb().expect("encode alu_id");
        core.admit(&holb, Relationship::Theorem)
            .expect("admit alu_id")
            .thm_hash
    };
    let guard_open_pred =
        validate_def_type_witness(&core, 0x3008_0031, 0, Some(alu_id_thm), None);
    assert!(matches!(
        guard_open_pred,
        Err(InventionRejection::InvalidWitnessPredicate {
            ty_id: 0x3008_0031,
            ..
        })
    ));
    let open_pred_holb =
        build_def_type_open_pred_witness_holb(0x3008_0031, 0x3008_0032, 0x3008_0033)
            .expect("build open-pred witness holb");
    let core_err_open_pred = admit_expect_core_err(&mut core, &open_pred_holb)
        .expect("Core must reject open-pred witness");
    assert!(matches!(
        core_err_open_pred,
        CoreError::Hol(HolError::NonClosedDef)
    ));

    // Zero invalid DefTypes entered Core!
    for bad_ty in [0x3008_0001, 0x3008_0011, 0x3008_0021, 0x3008_0031] {
        assert!(!core.kernel().arena().has_type(bad_ty));
    }
    assert_eq!(core.entries().len(), entries_before + 1); // Only the valid `alu_id_thm` entered
}

#[test]
fn pr28_negative_2_cyclic_defconst_rejected() {
    let mut core = Core::in_memory();
    let c1 = 0x3008_0100;
    let c2 = 0x3008_0101;
    let c3 = 0x3008_0102;

    // 2a. Self-cycle `C1 -> C1` rejected by both RHS validator, batch validator, AND `Core::admit`!
    {
        let mut arena = HolArena::new();
        let self_ref = arena.mk_const0(c1);
        assert!(matches!(
            validate_def_const_rhs(&mut arena, c1, 0, self_ref),
            Err(InventionRejection::CyclicDefConst { ref cycle }) if cycle == &vec![c1, c1]
        ));
    }
    assert!(matches!(
        validate_def_const_batch_acyclic(&[(c1, BTreeSet::from([c1]))]),
        Err(InventionRejection::CyclicDefConst { ref cycle }) if cycle == &vec![c1, c1]
    ));
    let self_cycle_holb = build_self_cyclic_def_const_holb(c1).expect("build self-cycle holb");
    let core_err =
        admit_expect_core_err(&mut core, &self_cycle_holb).expect("Core rejects self-cycle");
    assert!(matches!(
        core_err,
        CoreError::Hol(HolError::UnknownConst(id)) if id == c1
    ));

    // 2b. 2-cycle `C1 -> C2 -> C1` rejected cleanly with explicit cycle!
    let err2 = validate_def_const_batch_acyclic(&[
        (c1, BTreeSet::from([c2])),
        (c2, BTreeSet::from([c1])),
    ]);
    assert!(matches!(
        err2,
        Err(InventionRejection::CyclicDefConst { ref cycle }) if cycle.len() == 3 && cycle[0] == cycle[2]
    ));

    // 2c. 3-cycle `C1 -> C2 -> C3 -> C1` rejected cleanly!
    let err3 = validate_def_const_batch_acyclic(&[
        (c1, BTreeSet::from([c2])),
        (c2, BTreeSet::from([c3])),
        (c3, BTreeSet::from([c1])),
    ]);
    assert!(matches!(
        err3,
        Err(InventionRejection::CyclicDefConst { ref cycle }) if cycle.len() == 4 && cycle[0] == cycle[3]
    ));
    assert_eq!(core.entries().len(), 0);
}

#[test]
fn pr28_negative_3_open_var_and_free_tyvar_defconst_rejected_by_guard_and_core() {
    let mut core = Core::in_memory();
    let c_open = 0x3008_0200;
    let c_free_tv = 0x3008_0201;

    // 3a. Free term variable `FVar(0, U32)` in RHS -> rejected by guard AND `Core::admit` (`NonClosedDef`)!
    {
        let mut arena = HolArena::new();
        let u = arena.ty_u32();
        let fx = arena.mk_fvar(0, u);
        assert!(matches!(
            validate_def_const_rhs(&mut arena, c_open, 0, fx),
            Err(InventionRejection::OpenTermVariableInDefConst { const_id }) if const_id == c_open
        ));
    }
    let open_holb = build_open_fvar_def_const_holb(c_open).expect("build open-fvar holb");
    let core_err_open =
        admit_expect_core_err(&mut core, &open_holb).expect("Core must reject open FVar DefConst");
    assert!(matches!(
        core_err_open,
        CoreError::Hol(HolError::NonClosedDef)
    ));

    // 3b. Free type variable `TyVar(0)` with `ty_arity = 0` -> rejected by guard AND `Core::admit` (`FreeTypeVarInDef`)!
    {
        let mut arena = HolArena::new();
        let tv0 = arena.ty_var(0);
        let b0 = arena.mk_bvar(0, tv0);
        let rhs = arena.mk_abs(tv0, b0);
        assert!(matches!(
            validate_def_const_rhs(&mut arena, c_free_tv, 0, rhs),
            Err(InventionRejection::FreeTypeVariableInDefConst {
                const_id,
                ty_arity: 0,
                max_tyvar: 0
            }) if const_id == c_free_tv
        ));
    }
    let free_tv_holb =
        build_free_tyvar_def_const_holb(c_free_tv).expect("build free-tyvar holb");
    let core_err_tv = admit_expect_core_err(&mut core, &free_tv_holb)
        .expect("Core must reject free-tyvar DefConst");
    assert!(matches!(
        core_err_tv,
        CoreError::Hol(HolError::FreeTypeVarInDef)
    ));

    // Zero invalid constants admitted!
    assert!(!core.kernel().arena().has_const(c_open));
    assert!(!core.kernel().arena().has_const(c_free_tv));
    assert_eq!(core.entries().len(), 0);
}

#[test]
fn pr28_negative_4_lossy_seats_representations_rejected_with_counterexample_and_holw_proof() {
    // 4a. Check every lossy candidate yields a concrete, verified distinguishing counterexample!
    for lossy in [
        SeatsRepCandidateKind::LossyOneBitAnyFree,
        SeatsRepCandidateKind::LossyTwoBitSeatCollapse,
        SeatsRepCandidateKind::LossyThreeBitDropSeat3,
    ] {
        let err = check_seats_representation_candidate(lossy)
            .expect_err("lossy Seats representation must be rejected");
        match err {
            InventionRejection::LossyRepresentation {
                name,
                mask_a,
                mask_b,
                distinguishing_event,
                obs_a,
                obs_b,
            } => {
                assert_eq!(name, lossy.name());
                assert_ne!(mask_a, mask_b);
                assert_eq!(
                    lossy.encode_mask(mask_a),
                    lossy.encode_mask(mask_b),
                    "counterexample masks must actually collide under `{name}`"
                );
                // Independently verify observation divergence on the distinguishing event!
                let (is_rel, seat) = if let Some(s) = distinguishing_event.strip_prefix("Release(Seat") {
                    (true, s.trim_end_matches(')').parse::<u8>().unwrap())
                } else {
                    let s = distinguishing_event
                        .strip_prefix("Reserve(Seat")
                        .expect("valid event label");
                    (false, s.trim_end_matches(')').parse::<u8>().unwrap())
                };
                let (_, ra, fa) = seats_spec_step_rust(mask_a, is_rel, seat);
                let (_, rb, fb) = seats_spec_step_rust(mask_b, is_rel, seat);
                assert!(
                    ra != rb || fa != fb,
                    "distinguishing event must produce distinct observations ({obs_a} vs {obs_b})"
                );
            }
            other => panic!("expected LossyRepresentation, got {other:?}"),
        }
    }

    // 4b. Verify the lossless RepFreeMask passes the sufficient-statistic filter cleanly!
    check_seats_representation_candidate(SeatsRepCandidateKind::RepFreeMaskWithAnyFreeStat)
        .expect("RepFreeMask must pass sufficient-statistic check");

    // 4c. Verify both HOL-W impossibility proofs replay cleanly in Core!
    let mut core = Core::in_memory();
    let rep = discover_and_admit_seats_representation(&mut core)
        .expect("admit Seats invention + lossy refutations");
    let th1 = core
        .kernel()
        .get_thm(&rep.hashes.lossy_1bit_cannot_preserve_seats_obs)
        .expect("1-bit impossibility theorem present");
    let th2 = core
        .kernel()
        .get_thm(&rep.hashes.lossy_2bit_cannot_preserve_seats_obs)
        .expect("2-bit impossibility theorem present");
    assert!(th1.hyps.is_empty());
    assert!(th2.hyps.is_empty());
    assert_eq!(th1.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
    assert_eq!(th2.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
}

#[test]
fn pr28_full_pipeline_and_perf_corpus_compression_gate() {
    let dir = fresh_temp_dir("perf_bench");
    let corpus = pr28_wasm_step_benchmark_corpus();
    let cfg = DefConstInventionConfig::default();

    let perf = benchmark_pr28_corpus_compression(&dir, &corpus, &cfg, 7)
        .expect("PR-28 corpus compression perf benchmark must pass fail gate");

    let inv = &perf.invention;
    assert!(inv.after_corpus_holb_bytes < inv.before_corpus_holb_bytes);
    assert!(inv.after_net_holb_bytes < inv.before_corpus_holb_bytes);
    assert!(inv.after_corpus_proof_ops < inv.before_corpus_proof_ops);
    assert!(inv.after_net_proof_ops < inv.before_corpus_proof_ops);
    assert!(perf.runs >= 5);

    println!(
        "PR28_PERF_SUMMARY corpus_theorems={} invented_defconsts={} before_corpus_bytes={} after_corpus_bytes={} def_overhead_bytes={} after_net_bytes={} before_corpus_ops={} after_corpus_ops={} def_overhead_ops={} after_net_ops={} before_replay_median_ms={:.3} (range {:.3}..{:.3}) after_replay_median_ms={:.3} (range {:.3}..{:.3})",
        inv.scanned_corpus_theorems,
        inv.invented_defs.len(),
        inv.before_corpus_holb_bytes,
        inv.after_corpus_holb_bytes,
        inv.def_overhead_holb_bytes,
        inv.after_net_holb_bytes,
        inv.before_corpus_proof_ops,
        inv.after_corpus_proof_ops,
        inv.def_overhead_proof_ops,
        inv.after_net_proof_ops,
        perf.before_replay_median_ms,
        perf.before_replay_min_ms,
        perf.before_replay_max_ms,
        perf.after_replay_median_ms,
        perf.after_replay_min_ms,
        perf.after_replay_max_ms,
    );

    // Also run the combined full invention pipeline in one fresh CAS store and replay it!
    let full_dir = dir.join("cas_full_invent");
    {
        let mut core = Core::open(&full_dir).expect("open full cas");
        let full = run_full_definition_invention(&mut core, &cfg)
            .expect("run_full_definition_invention");
        assert!(full.wasm_step.after_net_holb_bytes < full.wasm_step.before_corpus_holb_bytes);
        assert_eq!(full.seats.rejected_lossy_candidates.len(), 3);
        assert_all_ledger_entries_clean(&core);
    }
    let replayed = Core::replay(&full_dir).expect("Core::replay full invention store");
    assert_all_ledger_entries_clean(&replayed);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pr28_sanity_check_no_unclosed_fvars_in_invented_defconst_terms() {
    // Double check `TermKind::FVar` never slips into any invented DefConst RHS inside Core.
    let mut core = Core::in_memory();
    let full = run_full_definition_invention(&mut core, &DefConstInventionConfig::default())
        .expect("run_full_definition_invention");
    let arena = core.kernel().arena();
    for def in &full.wasm_step.invented_defs {
        let rhs = core
            .kernel()
            .const_def(def.const_id)
            .expect("invented const_def present");
        assert!(!arena.terms.has_fvar(rhs));
        assert!(arena.terms.max_tyvar(rhs) < 0);
        assert!(!matches!(arena.terms.get(rhs), Ok(TermKind::FVar(_, _))));
    }
}
