#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use archive_discovery::{
    check_equivalence_probes, discover_minimal_separating_set,
    discover_small_domain_separating_sets, ensure_outside_cas_ledger, falling_product_expr,
    find_separating_collision, is_separating_set, parse_wrapping_expr, read_conjectures_jsonl,
    run_discovery, separating_set_canonical_thm_hash, write_conjectures_jsonl, CandidateFilter,
    CanonicalEquation, ConjectureKind, ConjectureRecord, ExplorationBudget, FilterDecision,
    ProbeCheck, ProbeSuite, BOUNDARY_WORDS,
};
use archive_prelude::admit_prelude;
use archive_provers::{
    expected_symbolic_rewrite_thm_hash, wrapping_i32_from_theory_expr, WrappingI32Expr,
};
use archive_theories::rewrites::{
    add0_mul1_lhs, admit_rewrite_theory_package, eqz_clean_lhs, falling_product_33_expr,
    indicator_eq_34_expr, one_unit_lhs, shl0_shru0_lhs, wrap_identity_5_lhs, zero_noise_lhs,
};
use holw_core::core::Core;
use holw_core::hol::{FoundationalAxiomKind, HolArena};
use holw_core::relation::{Relationship, ScoreRecord};
use holw_core::sha256::sha256;
use holw_core::wasm_axioms::{SymbolicAluOp, WasmAxiomKind};
use holw_sdk::ProofBuilder;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "archive_discovery_test_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn boundary_words_cover_all_required_critical_values() {
    let suite = ProbeSuite::new(42, 18);
    let x0_vals: BTreeSet<u32> = suite.column(0).expect("col 0").iter().copied().collect();
    for expected in [
        0u32,
        1,
        2,
        31,
        32,
        33,
        34,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_fffe,
        0xffff_ffff,
    ] {
        assert!(
            BOUNDARY_WORDS.contains(&expected),
            "BOUNDARY_WORDS missing {expected:#x}"
        );
        assert!(
            x0_vals.contains(&expected),
            "ProbeSuite col0 missing boundary word {expected:#x}"
        );
    }
    assert_eq!(suite.random_count(), 18);
    assert_eq!(suite.len(), suite.boundary_count() + 18);
}

#[test]
fn determinism_identical_seed_and_budget_produces_bit_identical_queue_and_jsonl() {
    let mut core = Core::in_memory();
    admit_prelude(&mut core).expect("admit prelude");
    admit_rewrite_theory_package(&mut core).expect("admit theories");

    let budget = ExplorationBudget::for_candidates(2_000);
    let r1 = run_discovery(&core, 1337, budget).expect("run 1");
    let r2 = run_discovery(&core, 1337, budget).expect("run 2");

    assert_eq!(r1.stats, r2.stats, "discovery stats must be deterministic");
    assert_eq!(
        r1.conjectures, r2.conjectures,
        "ranked conjecture queue must be bit-identical across runs"
    );
    assert!(!r1.conjectures.is_empty());

    let dir = temp_dir("determinism");
    let f1 = dir.join("c1.jsonl");
    let f2 = dir.join("c2.jsonl");
    write_conjectures_jsonl(&f1, None, &r1.conjectures).expect("write f1");
    write_conjectures_jsonl(&f2, None, &r2.conjectures).expect("write f2");
    assert_eq!(
        fs::read(&f1).expect("read f1"),
        fs::read(&f2).expect("read f2"),
        "serialized conjectures.jsonl must be byte-for-byte identical"
    );

    let reloaded = read_conjectures_jsonl(&f1).expect("reload f1");
    assert_eq!(reloaded, r1.conjectures);
    for rec in &reloaded {
        assert!(!rec.proved, "all discovery records must have proved=false");
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn near_miss_impostor_indicator_eq_34_vs_zero_is_falsified() {
    let suite = ProbeSuite::new(42, 18);
    let lhs = wrapping_i32_from_theory_expr(&indicator_eq_34_expr());
    let rhs = WrappingI32Expr::constant(0);

    let check = check_equivalence_probes(&lhs, &rhs, &suite).expect("probe check");
    match check {
        ProbeCheck::Falsified(ce) => {
            assert_eq!(ce.inputs[0], 34, "x == 34 impostor must fail at x = 34");
            assert_eq!(ce.lhs_val, 1);
            assert_eq!(ce.rhs_val, 0);
        }
        ProbeCheck::Survived { .. } => {
            panic!("IMPOSTOR ESCAPED: `x == 34` vs `0` was not falsified!");
        }
    }
}

#[test]
fn near_miss_impostor_falling_product_33_vs_zero_is_falsified_at_33() {
    let suite = ProbeSuite::new(42, 18);
    let f33_theory = wrapping_i32_from_theory_expr(&falling_product_33_expr());
    let f33_helper = falling_product_expr(33);
    assert_eq!(f33_theory, f33_helper);

    let zero = WrappingI32Expr::constant(0);
    let check = check_equivalence_probes(&f33_theory, &zero, &suite).expect("probe check");
    match check {
        ProbeCheck::Falsified(ce) => {
            assert_eq!(ce.inputs[0], 33, "F_33(x) must fail at x = 33");
            assert_eq!(ce.lhs_val, 0x8000_0000);
            assert_eq!(ce.rhs_val, 0);
        }
        ProbeCheck::Survived { .. } => {
            panic!("IMPOSTOR ESCAPED: 33-factor falling product F_33(x) = 0 was not falsified!");
        }
    }

    // Positive control: F_34(x) is genuinely identically 0 mod 2^32 (since 2^32 | 34!).
    let f34 = falling_product_expr(34);
    assert!(matches!(
        check_equivalence_probes(&f34, &zero, &suite).expect("probe check f34"),
        ProbeCheck::Survived { .. }
    ));
}

#[test]
fn near_miss_impostor_shift_mask_wraparound_x_shl_32_vs_zero_is_falsified() {
    let suite = ProbeSuite::new(42, 18);
    let x = WrappingI32Expr::var(0);
    let shl32 = WrappingI32Expr::i32_shl(x.clone(), WrappingI32Expr::constant(32));
    let shru32 = WrappingI32Expr::i32_shr_u(x.clone(), WrappingI32Expr::constant(32));
    let zero = WrappingI32Expr::constant(0);

    // False: `x << 32 = 0` (Wasm masks shift count by `& 31`, so `x << 32 == x`).
    match check_equivalence_probes(&shl32, &zero, &suite).expect("check shl32 vs 0") {
        ProbeCheck::Falsified(ce) => {
            assert_eq!(ce.lhs_val, ce.inputs[0]);
            assert_eq!(ce.rhs_val, 0);
            assert_ne!(ce.lhs_val, 0);
        }
        ProbeCheck::Survived { .. } => {
            panic!("IMPOSTOR ESCAPED: `x << 32 = 0` was not falsified!");
        }
    }

    // False: `x >>u 32 = 0`.
    assert!(matches!(
        check_equivalence_probes(&shru32, &zero, &suite).expect("check shru32 vs 0"),
        ProbeCheck::Falsified(_)
    ));

    // Positive control: `x << 32 = x` and `x >>u 32 = x` survive all probes.
    assert!(matches!(
        check_equivalence_probes(&shl32, &x, &suite).expect("check shl32 vs x"),
        ProbeCheck::Survived { .. }
    ));
    assert!(matches!(
        check_equivalence_probes(&shru32, &x, &suite).expect("check shru32 vs x"),
        ProbeCheck::Survived { .. }
    ));
}

#[test]
fn near_miss_impostor_signed_overflow_is_falsified_at_i32_max() {
    let suite = ProbeSuite::new(42, 18);
    let x = WrappingI32Expr::var(0);
    let x_plus_1 = WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::constant(1));
    let one = WrappingI32Expr::constant(1);

    // Variant 1: `x <=s (x + 1)` vs `1` fails at `x = i32::MAX = 0x7fff_ffff`.
    let le_s = WrappingI32Expr::i32_le_s(x.clone(), x_plus_1.clone());
    match check_equivalence_probes(&le_s, &one, &suite).expect("check x <=s x+1") {
        ProbeCheck::Falsified(ce) => {
            assert_eq!(
                ce.inputs[0], 0x7fff_ffff,
                "signed overflow `x <=s (x + 1)` must fail at i32::MAX"
            );
            assert_eq!(ce.lhs_val, 0);
            assert_eq!(ce.rhs_val, 1);
        }
        ProbeCheck::Survived { .. } => {
            panic!("IMPOSTOR ESCAPED: `x <=s (x + 1) = 1` was not falsified!");
        }
    }

    // Variant 2: `(x + 1) >s x` expressed as `eqz((x + 1) <=s x)` vs `1` also fails at `i32::MAX`.
    let gt_s = WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_le_s(x_plus_1, x));
    match check_equivalence_probes(&gt_s, &one, &suite).expect("check (x+1) >s x") {
        ProbeCheck::Falsified(ce) => {
            assert_eq!(
                ce.inputs[0], 0x7fff_ffff,
                "signed overflow `(x + 1) >s x` must fail at i32::MAX"
            );
            assert_eq!(ce.lhs_val, 0);
            assert_eq!(ce.rhs_val, 1);
        }
        ProbeCheck::Survived { .. } => {
            panic!("IMPOSTOR ESCAPED: `(x + 1) >s x = 1` was not falsified!");
        }
    }
}

#[test]
fn zero_writes_to_cas_ledger_scores_and_blobs_byte_for_byte() {
    let cas_dir = temp_dir("cas_immut");
    let out_dir = temp_dir("cas_immut_out");
    let out_file = out_dir.join("conjectures.jsonl");

    // Seed prelude, theories, and a ScoreRecord so both ledger.jsonl and scores.jsonl are non-empty.
    {
        let mut core = Core::open(&cas_dir).expect("open cas");
        admit_prelude(&mut core).expect("admit prelude");
        admit_rewrite_theory_package(&mut core).expect("admit theories");
        core.record_score(ScoreRecord {
            module_hash: [0x11; 32],
            split: "baseline".to_owned(),
            solved: 1,
            total: 1,
            search_fuel: 10,
            cert_prod_fuel: 20,
            check_fuel: 30,
            archive_fuel: 40,
            install_fuel: 50,
            wall_ns: 1000,
            note: "pre-discovery".to_owned(),
        })
        .expect("record score");
    }

    let ledger_path = cas_dir.join("ledger.jsonl");
    let scores_path = cas_dir.join("scores.jsonl");
    let blobs_dir = cas_dir.join("blobs");

    let ledger_before = fs::read(&ledger_path).expect("read ledger before");
    let scores_before = fs::read(&scores_path).expect("read scores before");
    let blobs_before: BTreeSet<String> = fs::read_dir(&blobs_dir)
        .expect("read blobs dir")
        .map(|e| e.expect("entry").file_name().to_string_lossy().into_owned())
        .collect();
    assert!(!ledger_before.is_empty());
    assert!(!scores_before.is_empty());

    // Open read-only via Core::replay and run discovery on `&Core`.
    let core = Core::replay(&cas_dir).expect("replay before discovery");
    let entries_before = core.entries().len();
    let report = run_discovery(&core, 42, ExplorationBudget::for_candidates(4_000))
        .expect("run discovery");
    write_conjectures_jsonl(&out_file, Some(&cas_dir), &report.conjectures)
        .expect("write conjectures");

    // Verify CAS files are byte-for-byte identical.
    let ledger_after = fs::read(&ledger_path).expect("read ledger after");
    let scores_after = fs::read(&scores_path).expect("read scores after");
    let blobs_after: BTreeSet<String> = fs::read_dir(&blobs_dir)
        .expect("read blobs dir after")
        .map(|e| e.expect("entry").file_name().to_string_lossy().into_owned())
        .collect();

    assert_eq!(
        sha256(&ledger_before),
        sha256(&ledger_after),
        "ledger.jsonl SHA-256 changed!"
    );
    assert_eq!(ledger_before, ledger_after, "ledger.jsonl bytes changed!");
    assert_eq!(scores_before, scores_after, "scores.jsonl bytes changed!");
    assert_eq!(blobs_before, blobs_after, "blobs/ directory changed!");

    // Replaying CAS confirms zero new ledger entries.
    let replayed = Core::replay(&cas_dir).expect("replay after discovery");
    assert_eq!(replayed.entries().len(), entries_before);

    // Attempting to write conjectures into CAS ledger/scores/blobs must be rejected!
    assert!(ensure_outside_cas_ledger(&ledger_path, Some(&cas_dir)).is_err());
    assert!(ensure_outside_cas_ledger(&scores_path, Some(&cas_dir)).is_err());
    assert!(ensure_outside_cas_ledger(&blobs_dir.join("evil.jsonl"), Some(&cas_dir)).is_err());
    assert!(write_conjectures_jsonl(&ledger_path, Some(&cas_dir), &report.conjectures).is_err());

    let _ = fs::remove_dir_all(&cas_dir);
    let _ = fs::remove_dir_all(&out_dir);
}

#[test]
fn deduplication_alpha_symmetry_reflexive_and_core_subsumption() {
    let mut core = Core::in_memory();
    admit_prelude(&mut core).expect("admit prelude");
    let theory_hashes = admit_rewrite_theory_package(&mut core).expect("admit theories");

    // Also admit a custom closed-lambda theorem `(\x. x + 0) = (\x. x)` into Core.
    let add0_thm_hash = {
        let mut arena = HolArena::new();
        let u = arena.ty_u32();
        let mut pb = ProofBuilder::new(&mut arena);
        let ax = pb.foundational_axiom(FoundationalAxiomKind::Wasm(WasmAxiomKind::AluIdentity(
            SymbolicAluOp::I32Add,
        )));
        pb.abs(0, u, ax);
        let holb = pb.encode_holb().expect("encode add0 holb");
        core.admit(&holb, Relationship::Theorem)
            .expect("admit add0")
            .thm_hash
    };

    let suite = ProbeSuite::new(42, 18);
    let mut filter = CandidateFilter::new(&core, &suite, 1_000, 100_000, 0);

    // 1. Reflexive tautology `a = a` is filtered.
    let expr_a = WrappingI32Expr::i32_xor(WrappingI32Expr::var(0), WrappingI32Expr::constant(1));
    assert_eq!(
        filter
            .evaluate_expr_candidate(
                ConjectureKind::AlgebraicIdentity,
                "test",
                &expr_a,
                &expr_a,
                2
            )
            .expect("eval reflexive"),
        FilterDecision::Reflexive
    );

    // 2. Alpha-renamings & symmetry: `(x << 1) = (x + x)` vs `(y + y) = (y << 1)`.
    let x_shl1 = WrappingI32Expr::i32_shl(WrappingI32Expr::var(0), WrappingI32Expr::constant(1));
    let x_add_x = WrappingI32Expr::i32_add(WrappingI32Expr::var(0), WrappingI32Expr::var(0));
    let y_shl1 = WrappingI32Expr::i32_shl(WrappingI32Expr::var(7), WrappingI32Expr::constant(1));
    let y_add_y = WrappingI32Expr::i32_add(WrappingI32Expr::var(7), WrappingI32Expr::var(7));

    assert_eq!(
        CanonicalEquation::from_pair(&x_shl1, &x_add_x),
        CanonicalEquation::from_pair(&y_add_y, &y_shl1)
    );
    assert_eq!(
        filter
            .evaluate_expr_candidate(
                ConjectureKind::AlgebraicIdentity,
                "alpha_sym_1",
                &x_shl1,
                &x_add_x,
                2
            )
            .expect("first"),
        FilterDecision::Accepted
    );
    assert_eq!(
        filter
            .evaluate_expr_candidate(
                ConjectureKind::AlgebraicIdentity,
                "alpha_sym_2",
                &y_shl1,
                &y_add_y,
                2
            )
            .expect("alpha dup"),
        FilterDecision::Duplicate
    );
    assert_eq!(
        filter
            .evaluate_expr_candidate(
                ConjectureKind::AlgebraicIdentity,
                "alpha_sym_3",
                &x_add_x,
                &x_shl1,
                2
            )
            .expect("sym dup"),
        FilterDecision::Duplicate
    );

    // 3. 2-variable alpha-renaming + symmetry: `(x3 + x9) = (x9 + x3)` vs `(x0 + x1) = (x1 + x0)`.
    let comm1_l = WrappingI32Expr::i32_add(WrappingI32Expr::var(0), WrappingI32Expr::var(1));
    let comm1_r = WrappingI32Expr::i32_add(WrappingI32Expr::var(1), WrappingI32Expr::var(0));
    let comm2_l = WrappingI32Expr::i32_add(WrappingI32Expr::var(3), WrappingI32Expr::var(9));
    let comm2_r = WrappingI32Expr::i32_add(WrappingI32Expr::var(9), WrappingI32Expr::var(3));
    assert_eq!(
        filter
            .evaluate_expr_candidate(ConjectureKind::Invariant, "comm1", &comm1_l, &comm1_r, 2)
            .expect("comm1"),
        FilterDecision::Accepted
    );
    assert_eq!(
        filter
            .evaluate_expr_candidate(ConjectureKind::Invariant, "comm2", &comm2_l, &comm2_r, 2)
            .expect("comm2"),
        FilterDecision::Duplicate
    );

    // 4. Subsumption by already-admitted theorems in Core (both custom `x + 0 = x` with alpha
    //    renaming `(y + 0) = y` AND all PR-19 rewrite rules in both forward & reversed directions!).
    let y_add_0 = WrappingI32Expr::i32_add(WrappingI32Expr::var(5), WrappingI32Expr::constant(0));
    let y = WrappingI32Expr::var(5);
    assert_eq!(
        filter
            .evaluate_expr_candidate(ConjectureKind::CanonicalForm, "add0_alpha", &y_add_0, &y, 2)
            .expect("subsumed add0"),
        FilterDecision::SubsumedByCore(add0_thm_hash)
    );

    for (lhs, rhs, expected_hash) in [
        (
            wrapping_i32_from_theory_expr(&add0_mul1_lhs()),
            WrappingI32Expr::var(0),
            theory_hashes.add0_mul1,
        ),
        (
            WrappingI32Expr::var(0),
            wrapping_i32_from_theory_expr(&shl0_shru0_lhs()),
            theory_hashes.shl0_shru0,
        ),
        (
            wrapping_i32_from_theory_expr(&wrap_identity_5_lhs()),
            WrappingI32Expr::var(0),
            theory_hashes.wrap_identity_5,
        ),
        (
            wrapping_i32_from_theory_expr(&zero_noise_lhs()),
            WrappingI32Expr::constant(0),
            theory_hashes.zero_noise_elim,
        ),
        (
            wrapping_i32_from_theory_expr(&one_unit_lhs()),
            WrappingI32Expr::constant(1),
            theory_hashes.one_unit_elim,
        ),
        (
            wrapping_i32_from_theory_expr(&eqz_clean_lhs()),
            WrappingI32Expr::i32_eqz(WrappingI32Expr::var(0)),
            theory_hashes.eqz_clean,
        ),
    ] {
        assert_eq!(
            filter
                .evaluate_expr_candidate(ConjectureKind::CanonicalForm, "theory", &lhs, &rhs, 2)
                .expect("theory subsumed"),
            FilterDecision::SubsumedByCore(expected_hash)
        );
    }

    let (records, stats) = filter.finalize_ranked(0);
    assert_eq!(records.len(), 2, "only the 2 novel unique conjectures should survive");
    assert_eq!(stats.reflexive_filtered, 1);
    assert_eq!(stats.deduplicated, 3);
    assert_eq!(stats.subsumed_by_core, 7);

    // Verify canonical_thm_hash matches archive_provers::expected_symbolic_rewrite_thm_hash!
    for rec in &records {
        let lhs = rec.lhs_expr.as_ref().expect("lhs_expr");
        let rhs = rec.rhs_expr.as_ref().expect("rhs_expr");
        let expected =
            expected_symbolic_rewrite_thm_hash(lhs, rhs, &rec.binders).expect("expected hash");
        assert_eq!(rec.canonical_thm_hash, expected);
    }
}

#[test]
fn small_domain_separating_sets_are_minimal_and_core_subsumption_works() {
    let evals = discover_small_domain_separating_sets(8);
    assert_eq!(evals.len(), 8);

    for ev in &evals {
        assert!(
            ev.minimal,
            "discovered separating set for {} must be strictly minimal",
            ev.spec.fragment_id
        );
        assert!(
            !ev.spec.probes.is_empty(),
            "separating set for {} must be non-empty",
            ev.spec.fragment_id
        );
    }

    let by_id = |id: &str| {
        evals
            .iter()
            .find(|e| e.spec.fragment_id == id)
            .expect(id)
            .spec
            .clone()
    };

    assert_eq!(by_id("const_u32_fragment").probes, vec![0]);
    assert_eq!(by_id("linear_poly_mod16").probes.len(), 2);
    assert_eq!(by_id("quad_poly_mod16").probes.len(), 3);
    assert_eq!(by_id("poly_all_mod8").probes, vec![0, 1, 2, 3]);
    assert_eq!(by_id("xor_affine_4bit").probes.len(), 5);
    assert_eq!(by_id("bitwise_mask_and_4bit").probes, vec![0, 15]);
    assert_eq!(by_id("bitwise_mask_or_4bit").probes, vec![0, 15]);

    // Verify const_u32_fragment matches archive/theories `const_u32_sep_0` hash exactly!
    let mut core = Core::in_memory();
    admit_prelude(&mut core).expect("admit prelude");
    let hashes = admit_rewrite_theory_package(&mut core).expect("admit theories");
    let const_hash =
        separating_set_canonical_thm_hash(&by_id("const_u32_fragment")).expect("const sep hash");
    assert_eq!(const_hash, hashes.const_u32_sep_0);
    assert!(core.kernel().get_thm(&const_hash).is_some());

    // Negative control: removing any single element from `poly_all_mod8`'s [0, 1, 2, 3] fails!
    let poly8_tables = archive_discovery::separating::fragment_all_poly_mod8();
    assert!(is_separating_set(&poly8_tables, &[0, 1, 2, 3]));
    assert!(find_separating_collision(&poly8_tables, &[0, 1, 2]).is_some());
    assert!(discover_minimal_separating_set(&poly8_tables, 8).is_some());
}

#[test]
fn full_seeded_run_covers_all_four_discovery_families_and_respects_budget() {
    let mut core = Core::in_memory();
    admit_prelude(&mut core).expect("admit prelude");
    admit_rewrite_theory_package(&mut core).expect("admit theories");

    let budget = ExplorationBudget::for_candidates(10_000);
    let report = run_discovery(&core, 42, budget).expect("run discovery");

    assert_eq!(report.stats.candidates_evaluated, 10_000);
    assert!(report.stats.candidates_falsified > 5_000);
    assert!(
        report.stats.subsumed_by_core >= 7,
        "expected >= 7 subsumed theorems (6 PR-19 rewrites + const_u32_sep_0), got {}",
        report.stats.subsumed_by_core
    );
    assert!(report.stats.emitted_algebraic_identity > 0);
    assert!(report.stats.emitted_invariant > 0);
    assert!(report.stats.emitted_canonical_form > 0);
    assert!(report.stats.emitted_separating_set > 0);
    assert!(report.stats.fuel_spent <= budget.exploration_fuel);
    assert_eq!(report.stats.admitted_theory_rules_detected, 6);

    // Every emitted conjecture has unique conjecture_id, unique canonical_thm_hash, and proved == false.
    let mut ids = BTreeSet::new();
    let mut thms = BTreeSet::new();
    for rec in &report.conjectures {
        assert!(!rec.proved);
        assert!(ids.insert(rec.conjecture_id), "duplicate conjecture_id");
        assert!(
            thms.insert(rec.canonical_thm_hash),
            "duplicate canonical_thm_hash"
        );
        assert!(
            core.kernel().get_thm(&rec.canonical_thm_hash).is_none(),
            "emitted conjecture was already admitted in Core!"
        );
    }
}

#[test]
fn expr_parser_round_trips_all_14_symbolic_alu_ops_and_store_rejects_proved_true() {
    let x = WrappingI32Expr::var(0);
    let y = WrappingI32Expr::var(1);
    for op in SymbolicAluOp::ALL {
        let e = if op == SymbolicAluOp::I32Eqz {
            WrappingI32Expr::i32_eqz(WrappingI32Expr::i32_xor(x.clone(), y.clone()))
        } else {
            WrappingI32Expr::bin(op, x.clone(), y.clone())
        };
        let rendered = e.to_string();
        let parsed = parse_wrapping_expr(&rendered).expect("parse rendered expr");
        assert_eq!(parsed, e, "round-trip failed for {op:?} (`{rendered}`)");
    }

    // Store must reject any record claiming `proved: true`.
    let core = Core::in_memory();
    let report = run_discovery(&core, 7, ExplorationBudget::for_candidates(500)).expect("run");
    let first = report.conjectures.first().expect("at least one conjecture");
    let tampered = first
        .to_json_line()
        .replace(r#""proved":false"#, r#""proved":true"#);
    assert!(
        ConjectureRecord::from_json_line(&tampered).is_err(),
        "ConjectureRecord::from_json_line must reject proved:true"
    );
}

#[test]
fn exploration_budget_caps_and_seed_variation_are_strictly_enforced() {
    let core = Core::in_memory();

    // Tight candidate, expression, depth, and fuel limits must never be exceeded.
    let tight = ExplorationBudget {
        max_candidates: 250,
        max_expressions: 64,
        max_ast_depth: 1,
        exploration_fuel: 2_000,
        random_probe_vectors: 8,
        max_arity: 2,
        max_emitted: 15,
    };
    let report = run_discovery(&core, 99, tight).expect("tight budget run");
    assert!(report.stats.candidates_evaluated <= tight.max_candidates);
    assert!(report.stats.expressions_enumerated <= tight.max_expressions);
    assert!(report.stats.fuel_spent <= tight.exploration_fuel);
    assert!(report.conjectures.len() <= tight.max_emitted);

    // Different seeds yield distinct SplitMix64 random probe vectors while keeping boundary words fixed.
    let s1 = ProbeSuite::new(42, 18);
    let s2 = ProbeSuite::new(43, 18);
    assert_eq!(
        &s1.vectors()[..s1.boundary_count()],
        &s2.vectors()[..s2.boundary_count()],
        "boundary probes must remain identical across seeds"
    );
    assert_ne!(
        &s1.vectors()[s1.boundary_count()..],
        &s2.vectors()[s2.boundary_count()..],
        "seeded SplitMix64 random probes must vary with seed"
    );
}

#[test]
fn subsumption_matches_open_fvar_alu_identity_and_empty_store_discovers_theory_rules() {
    // 1. Empty store has none of the PR-19 rewrite rules admitted -> subsumed == 0.
    let empty_core = Core::in_memory();
    let empty_report =
        run_discovery(&empty_core, 42, ExplorationBudget::for_candidates(2_000)).expect("empty");
    assert_eq!(empty_report.stats.subsumed_by_core, 0);
    assert_eq!(empty_report.stats.admitted_theory_rules_detected, 0);

    // 2. Admitting an unabstracted open-FVar foundational `AluIdentity(I32Xor)` directly into Core
    //    must subsume `(x ^ x) = 0` AND its reversed orientation `0 = (x ^ x)`.
    let mut core = Core::in_memory();
    let open_xor_hash = {
        let mut arena = HolArena::new();
        let mut pb = ProofBuilder::new(&mut arena);
        pb.foundational_axiom(FoundationalAxiomKind::Wasm(WasmAxiomKind::AluIdentity(
            SymbolicAluOp::I32Xor,
        )));
        let holb = pb.encode_holb().expect("encode open xor");
        core.admit(&holb, Relationship::Theorem)
            .expect("admit open xor")
            .thm_hash
    };

    let suite = ProbeSuite::new(42, 18);
    let mut filter = CandidateFilter::new(&core, &suite, 100, 10_000, 0);
    let xx = WrappingI32Expr::i32_xor(WrappingI32Expr::var(4), WrappingI32Expr::var(4));
    let zero = WrappingI32Expr::constant(0);
    assert_eq!(
        filter
            .evaluate_expr_candidate(ConjectureKind::Invariant, "open_fvar_xor", &zero, &xx, 2)
            .expect("eval open fvar"),
        FilterDecision::SubsumedByCore(open_xor_hash)
    );

    // 3. Stage-2 Cartesian boundary + complement confirmation falsifies subtle 2-variable
    //    near-miss coincidences like `(x ^ x1) >=u (0xffff_ffff + (x1 & 1)) = (x1 & 1)`
    //    (which fails when x1 is even and x = !x1) and `((x | 2) >=u (x - x1)) = (x >=u x1)`
    //    (which fails at x = 1, x1 = 0xffff_ffff).
    let x = WrappingI32Expr::var(0);
    let y = WrappingI32Expr::var(1);
    let subtle1_l = WrappingI32Expr::i32_ge_u(
        WrappingI32Expr::i32_xor(x.clone(), y.clone()),
        WrappingI32Expr::i32_add(
            WrappingI32Expr::constant(0xffff_ffff),
            WrappingI32Expr::i32_and(y.clone(), WrappingI32Expr::constant(1)),
        ),
    );
    let subtle1_r = WrappingI32Expr::i32_and(y.clone(), WrappingI32Expr::constant(1));
    assert!(matches!(
        filter
            .evaluate_expr_candidate(
                ConjectureKind::AlgebraicIdentity,
                "subtle1",
                &subtle1_l,
                &subtle1_r,
                2
            )
            .expect("eval subtle1"),
        FilterDecision::Falsified(_)
    ));

    let subtle2_l = WrappingI32Expr::i32_ge_u(
        WrappingI32Expr::i32_or(x.clone(), WrappingI32Expr::constant(2)),
        WrappingI32Expr::i32_sub(x.clone(), y.clone()),
    );
    let subtle2_r = WrappingI32Expr::i32_ge_u(x, y);
    assert!(matches!(
        filter
            .evaluate_expr_candidate(
                ConjectureKind::AlgebraicIdentity,
                "subtle2",
                &subtle2_l,
                &subtle2_r,
                2
            )
            .expect("eval subtle2"),
        FilterDecision::Falsified(_)
    ));
}
