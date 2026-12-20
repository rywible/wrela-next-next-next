#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use archive_discovery::{
    benchmark_mining_before_vs_after, conjecture_to_proof_goal, run_autonomous_lemma_mining,
    run_discovery, seed_fresh_store_with_theories, ConjectureKind, ExplorationBudget, MiningConfig,
};
use archive_policy::{
    LemmaArchive, LemmaEntry, LemmaMetrics, LemmaNiche, LemmaStructuralClass,
};
use archive_provers::{
    admit_proved_batch, admit_proved_theorem, expected_symbolic_rewrite_thm_hash,
    reject_unproved_empirical_conjecture, search_proof_levin, validate_admission_invariants,
    validate_batch_ref_thm_acyclic, AdmissionRejection, LemmaLibrary, LevinSearchBudget,
    ProofSearchOutcome, WrappingI32Expr,
};
use holw_core::core::Core;
use holw_core::hol::{FoundationalAxiomKind, HolArena, ProofOp};
use holw_core::holb::encode_holb;
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::to_hex;
use holw_sdk::ProofBuilder;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "pr27_mining_test_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn summarize(samples: &[f64]) -> (f64, f64, f64) {
    let mut s = samples.to_vec();
    s.sort_by(|a, b| a.total_cmp(b));
    (s[s.len() / 2], s[0], *s.last().expect("non-empty"))
}

#[test]
fn positive_end_to_end_autonomous_mining_admits_non_seed_lemma_and_reduces_downstream_proof_ops() {
    let cas_dir = temp_dir("e2e_positive");

    let (mined_hashes, downstream_hash, entries_after) = {
        let mut core = Core::open(&cas_dir).expect("open fresh cas");
        seed_fresh_store_with_theories(&mut core).expect("seed prelude + 6 seed rules");
        let entries_before = core.entries().len();

        let cfg = MiningConfig::default();
        let report = run_autonomous_lemma_mining(&mut core, &cfg).expect("autonomous mining");

        assert_eq!(
            report.seed_rule_hashes.len(),
            6,
            "expected exactly 6 hand-authored seed rewrite rules"
        );
        assert!(
            report.round1_lemmas_mined >= 10,
            "expected Round-1 PR-26 + Levin search to prove >= 10 non-seed lemmas, got {}",
            report.round1_lemmas_mined
        );
        assert!(
            report.round2_lemmas_mined >= 2,
            "expected Round-2 stepping-stone composition to prove >= 2 composite lemmas, got {}",
            report.round2_lemmas_mined
        );

        let seed_set: BTreeSet<_> = report.seed_rule_hashes.iter().copied().collect();
        for mined in &report.mined_lemmas {
            assert!(
                !seed_set.contains(&mined.thm_hash),
                "mined lemma `{}` = `{}` collided with hand-authored seed rule",
                mined.lhs,
                mined.rhs
            );
            let thm = core
                .kernel()
                .get_thm(&mined.thm_hash)
                .expect("mined lemma admitted in kernel");
            assert!(
                thm.hyps.is_empty(),
                "mined lemma must have zero open hypotheses"
            );
            assert_eq!(
                thm.used_axioms.0 & !ALLOWED_FOUNDATIONAL_AXIOMS,
                0,
                "mined lemma must use only ALLOWED_FOUNDATIONAL_AXIOMS"
            );
        }

        let downstream = report
            .downstream_reuse
            .as_ref()
            .expect("downstream benchmark result");
        assert!(
            !downstream.reused_mined_lemmas.is_empty(),
            "downstream benchmark MUST reuse at least one newly mined (non-seed) lemma via RefThm"
        );
        assert!(
            downstream.after_proof_ops < downstream.before_proof_ops,
            "newly mined lemma reuse ({} ProofOps) MUST strictly reduce ProofOp count vs before mining ({} ProofOps)",
            downstream.after_proof_ops,
            downstream.before_proof_ops
        );
        assert!(
            downstream.after_holb_bytes < downstream.before_holb_bytes,
            "newly mined lemma reuse ({} bytes) should also shrink .holb proof bytes vs before ({} bytes)",
            downstream.after_holb_bytes,
            downstream.before_holb_bytes
        );

        // Verify reused mined lemmas were credited with downstream proof_ops_saved & ref_thm_reuse_count!
        for &h in &downstream.reused_mined_lemmas {
            assert!(!seed_set.contains(&h));
            let entry = report
                .lemma_archive
                .get(&h)
                .expect("reused mined lemma must be indexed in LemmaArchive");
            assert!(entry.metrics.ref_thm_reuse_count >= 1);
            assert!(entry.metrics.proof_ops_saved > 0);
            assert!(report.lemma_archive.contains_retained(&h));
        }

        // Verify MAP-Elites retained stepping-stone lemmas with 0 immediate utility in distinct niches!
        let retained = report.lemma_archive.retained_lemmas();
        assert!(
            retained
                .iter()
                .any(|e| !e.is_seed && e.metrics.proof_ops_saved == 0),
            "MAP-Elites should retain zero-utility stepping-stone mined lemmas in their niches"
        );

        assert!(core.entries().len() > entries_before);

        println!(
            "PR-27 E2E MINING: round1={} round2={} total_mined={} | downstream ProofOps: {} -> {} (saved {}, -{:.1}%) | .holb bytes: {} -> {} | reused_mined={}",
            report.round1_lemmas_mined,
            report.round2_lemmas_mined,
            report.mined_lemmas.len(),
            downstream.before_proof_ops,
            downstream.after_proof_ops,
            downstream.proof_ops_saved,
            100.0 * (downstream.proof_ops_saved as f64) / (downstream.before_proof_ops as f64),
            downstream.before_holb_bytes,
            downstream.after_holb_bytes,
            downstream.reused_mined_lemmas.len(),
        );
        for &h in &downstream.reused_mined_lemmas {
            let rec = report
                .mined_lemmas
                .iter()
                .find(|m| m.thm_hash == h)
                .expect("mined rec");
            println!(
                "  REUSED NON-SEED LEMMA (round {}): {} = {}  [thm={} ops={} inline_ops={}]",
                rec.round,
                rec.lhs,
                rec.rhs,
                &to_hex(&h)[..16],
                rec.proof_op_count,
                rec.inline_proof_ops
            );
        }

        let hashes: Vec<_> = report.mined_lemmas.iter().map(|m| m.thm_hash).collect();
        (hashes, downstream.goal_thm_hash, core.entries().len())
    };

    // Independent from-genesis replay via Core::replay(&cas_dir) (zero discovery state!).
    let replayed = Core::replay(&cas_dir).expect("Core::replay from genesis must succeed");
    assert_eq!(replayed.entries().len(), entries_after);
    for h in &mined_hashes {
        assert!(
            replayed.kernel().get_thm(h).is_some(),
            "replayed CAS missing mined lemma {}",
            to_hex(h)
        );
    }
    assert!(
        replayed.kernel().get_thm(&downstream_hash).is_some(),
        "replayed CAS missing downstream benchmark theorem"
    );

    let _ = fs::remove_dir_all(&cas_dir);
}

#[test]
fn negative_controls_open_hyps_forbidden_axioms_cycles_and_unproved_conjectures() {
    let mut core = Core::in_memory();
    seed_fresh_store_with_theories(&mut core).expect("seed theories");
    let baseline_entries = core.entries().len();

    // Negative 1: Reject open hypotheses (Assume(p) without discharge).
    {
        let mut arena = HolArena::new();
        let b = arena.ty_bool();
        let p = arena.mk_fvar(0, b);
        let mut pb = ProofBuilder::new(&mut arena);
        pb.assume(p);
        let open_holb = pb.encode_holb().expect("encode Assume(p)");
        let err = admit_proved_theorem(&mut core, &open_holb, None)
            .expect_err("open hypothesis must be rejected");
        assert!(matches!(err, AdmissionRejection::OpenHypotheses { .. }));
    }

    // Negative 2: Reject forbidden axiom bits (outside ALLOWED_FOUNDATIONAL_AXIOMS).
    {
        let forbidden = 1u32 << 6;
        assert_eq!(forbidden & ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        let err_mask = validate_admission_invariants(ALLOWED_FOUNDATIONAL_AXIOMS | forbidden, 0)
            .expect_err("forbidden axiom bit must be rejected");
        assert!(matches!(
            err_mask,
            AdmissionRejection::ForbiddenAxioms { forbidden_bits, .. } if forbidden_bits == forbidden
        ));

        let mut arena = HolArena::new();
        let mut pb = ProofBuilder::new(&mut arena);
        pb.foundational_axiom(FoundationalAxiomKind::HolEta);
        let mut bad_holb = pb.encode_holb().expect("encode axiom");
        let last = bad_holb.len() - 1;
        bad_holb[last] = 77; // Unknown/forbidden axiom tag
        let err_holb = admit_proved_theorem(&mut core, &bad_holb, None)
            .expect_err("forbidden axiom tag in .holb must be rejected");
        assert!(matches!(err_holb, AdmissionRejection::ForbiddenAxioms { .. }));
    }

    // Negative 3: Reject circular RefThm dependencies (self-loop, 2-cycle, 3-cycle).
    {
        let arena = HolArena::new();
        let h1 = [0x11; 32];
        let h2 = [0x22; 32];
        let h3 = [0x33; 32];

        let self_holb = encode_holb(&arena, &[ProofOp::RefThm(h1)]).expect("encode self");
        assert!(matches!(
            admit_proved_theorem(&mut core, &self_holb, Some(h1)),
            Err(AdmissionRejection::CircularRefThmDependency { .. })
        ));

        let h1_to_h2 = encode_holb(&arena, &[ProofOp::RefThm(h2)]).expect("encode 1->2");
        let h2_to_h1 = encode_holb(&arena, &[ProofOp::RefThm(h1)]).expect("encode 2->1");
        assert!(matches!(
            admit_proved_batch(&mut core, &[(h1, h1_to_h2), (h2, h2_to_h1)]),
            Err(AdmissionRejection::CircularRefThmDependency { .. })
        ));

        assert!(matches!(
            validate_batch_ref_thm_acyclic(&core, &[(h1, vec![h2]), (h2, vec![h3]), (h3, vec![h1])]),
            Err(AdmissionRejection::CircularRefThmDependency { .. })
        ));
    }

    // Negative 4: Reject real PR-26 unproved empirical conjectures (`proved: false`) from
    // both admission AND `RefThm` citation!
    {
        let disc = run_discovery(&core, 42, ExplorationBudget::for_candidates(2_000))
            .expect("PR-26 discovery");
        // Find a real unproved PR-26 conjecture (e.g., commutativity / xor_from_or_sub_and)
        // that survived empirical probes (`proved == false`) and is NOT provable from AluIdentity.
        let unproved_rec = disc
            .conjectures
            .iter()
            .find(|c| {
                c.kind != ConjectureKind::SeparatingSet
                    && !c.proved
                    && c.family_tag == "commutativity"
            })
            .or_else(|| {
                disc.conjectures
                    .iter()
                    .find(|c| c.kind != ConjectureKind::SeparatingSet && !c.proved)
            })
            .expect("PR-26 emits unproved expression conjectures");

        assert!(!unproved_rec.proved);
        assert!(matches!(
            reject_unproved_empirical_conjecture(
                unproved_rec.conjecture_id,
                unproved_rec.canonical_thm_hash,
                unproved_rec.proved,
                &core,
            ),
            Err(AdmissionRejection::UnprovedConjecture { .. })
        ));

        // Cannot register into RefThm LemmaLibrary (neither as proved=false nor forged proved=true!).
        let mut lib = LemmaLibrary::new();
        let lhs = unproved_rec.lhs_expr.clone().expect("lhs");
        let rhs = unproved_rec.rhs_expr.clone().expect("rhs");
        assert!(matches!(
            lib.try_register_conjecture_as_lemma(
                &core,
                unproved_rec.conjecture_id,
                unproved_rec.canonical_thm_hash,
                false,
                lhs.clone(),
                rhs.clone(),
                unproved_rec.binders.clone(),
            ),
            Err(AdmissionRejection::UnprovedConjecture { .. })
        ));
        assert!(matches!(
            lib.try_register_conjecture_as_lemma(
                &core,
                unproved_rec.conjecture_id,
                unproved_rec.canonical_thm_hash,
                true,
                lhs,
                rhs,
                unproved_rec.binders.clone(),
            ),
            Err(AdmissionRejection::UnprovedConjecture { .. })
        ));
        assert!(lib.is_empty());

        // Cannot cite unproved conjecture hash via ProofOp::RefThm!
        let arena = HolArena::new();
        let cite_holb = encode_holb(&arena, &[ProofOp::RefThm(unproved_rec.canonical_thm_hash)])
            .expect("encode cite");
        assert!(matches!(
            admit_proved_theorem(&mut core, &cite_holb, None),
            Err(AdmissionRejection::UnprovedRefThmCitation { .. })
        ));
        assert!(core.admit(&cite_holb, Relationship::Theorem).is_err());

        // Also check falsified/unproved conjecture `x == 34 = 0` cannot be proved or admitted.
        let impostor_lhs = WrappingI32Expr::i32_eq(
            WrappingI32Expr::var(0),
            WrappingI32Expr::constant(34),
        );
        let impostor_rhs = WrappingI32Expr::constant(0);
        let impostor_hash =
            expected_symbolic_rewrite_thm_hash(&impostor_lhs, &impostor_rhs, &[0]).expect("hash");
        let impostor_rec = archive_discovery::ConjectureRecord::new_expr(
            ConjectureKind::Invariant,
            "impostor_eq34",
            vec![0],
            impostor_lhs,
            impostor_rhs,
            impostor_hash,
            34,
            100,
            4,
        );
        let impostor_goal = conjecture_to_proof_goal(&impostor_rec).expect("goal");
        let outcome = search_proof_levin(&impostor_goal, &lib, LevinSearchBudget::default());
        assert!(!matches!(outcome, ProofSearchOutcome::Proved(_)));
    }

    assert_eq!(
        core.entries().len(),
        baseline_entries,
        "all 4 negative controls must leave Core ledger strictly unchanged"
    );
}

#[test]
fn stepping_stone_retention_preserves_zero_utility_lemma_in_unpopulated_niche() {
    let mut archive = LemmaArchive::new();

    for i in 1..=20u32 {
        let mut h = [0u8; 32];
        h[0..4].copy_from_slice(&i.to_be_bytes());
        archive.insert(LemmaEntry {
            thm_hash: h,
            label: format!("high_util_{i}"),
            lhs: format!("lhs_{i}"),
            rhs: "x".to_owned(),
            binders: vec![0, 1],
            proof_op_count: 14,
            holb_bytes: 200,
            metrics: LemmaMetrics {
                proof_ops_saved: 200 + u64::from(i) * 25,
                ref_thm_reuse_count: 10 + u64::from(i),
                generality: 2,
                description_length: 4,
                novelty_niche: LemmaNiche {
                    op_profile: (1u16 << (i % 5)) | 0b11,
                    arity: 2,
                    theory_signature: 0,
                    structural_class: LemmaStructuralClass::CanonicalForm,
                },
            },
            is_seed: false,
        });
    }

    let stepping_hash = [0xFE; 32];
    let stepping_niche = LemmaNiche {
        op_profile: 0b0010_0000_0000_1000,
        arity: 1,
        theory_signature: 3,
        structural_class: LemmaStructuralClass::CaseSplitLaw,
    };
    archive.insert(LemmaEntry {
        thm_hash: stepping_hash,
        label: "stepping_stone_zero_util".to_owned(),
        lhs: "eqz((x != x))".to_owned(),
        rhs: "1".to_owned(),
        binders: vec![0],
        proof_op_count: 11,
        holb_bytes: 140,
        metrics: LemmaMetrics {
            proof_ops_saved: 0,
            ref_thm_reuse_count: 0,
            generality: 1,
            description_length: 8,
            novelty_niche: stepping_niche,
        },
        is_seed: false,
    });

    assert!(
        !archive
            .pareto_frontier()
            .iter()
            .any(|e| e.thm_hash == stepping_hash),
        "stepping stone is strictly Pareto-dominated by higher-utility lemmas"
    );
    assert!(archive.contains_retained(&stepping_hash));
    assert_eq!(
        archive
            .map_elites_grid()
            .get(&stepping_niche)
            .map(|e| e.thm_hash),
        Some(stepping_hash)
    );
    let _ = archive.prune_to_retained();
    assert!(
        archive.contains_retained(&stepping_hash),
        "MAP-Elites must retain the 0-utility stepping stone even after pruning"
    );
}

#[test]
fn perf_before_vs_after_mining_and_1000_lemma_archive_maintenance() {
    let dir = temp_dir("perf_bench");
    let cfg = MiningConfig::default();
    let perf = benchmark_mining_before_vs_after(&dir, &cfg, 7).expect("mining perf benchmark");

    assert!(
        perf.downstream.after_proof_ops < perf.downstream.before_proof_ops,
        "FAIL GATE: mined lemma did not strictly reduce ProofOp count ({} vs {})",
        perf.downstream.after_proof_ops,
        perf.downstream.before_proof_ops
    );
    assert!(!perf.downstream.reused_mined_lemmas.is_empty());

    let (bv_med, bv_min, bv_max) = summarize(&perf.before_verify_samples_ms);
    let (av_med, av_min, av_max) = summarize(&perf.after_verify_samples_ms);
    let (br_med, br_min, br_max) = summarize(&perf.before_cas_replay_samples_ms);
    let (ar_med, ar_min, ar_max) = summarize(&perf.after_cas_replay_samples_ms);

    println!(
        "PR-27 BENCHMARK ({} runs): ProofOps BEFORE={} -> AFTER={} (saved {}, -{:.1}%) | .holb bytes BEFORE={} -> AFTER={}",
        perf.runs,
        perf.downstream.before_proof_ops,
        perf.downstream.after_proof_ops,
        perf.downstream.proof_ops_saved,
        100.0 * (perf.downstream.proof_ops_saved as f64)
            / (perf.downstream.before_proof_ops as f64),
        perf.downstream.before_holb_bytes,
        perf.downstream.after_holb_bytes,
    );
    println!(
        "PR-27 BENCHMARK proof-verify ms: BEFORE median={bv_med:.3}ms [{bv_min:.3}..{bv_max:.3}] | AFTER median={av_med:.3}ms [{av_min:.3}..{av_max:.3}]"
    );
    println!(
        "PR-27 BENCHMARK full Core::replay ms: BEFORE median={br_med:.3}ms [{br_min:.3}..{br_max:.3}] | AFTER median={ar_med:.3}ms [{ar_min:.3}..{ar_max:.3}]"
    );
    for (h, lhs, rhs) in &perf.reused_mined_lemma_equations {
        println!(
            "PR-27 REUSED NON-SEED LEMMA: {} = {} (thm={})",
            lhs,
            rhs,
            &to_hex(h)[..16]
        );
    }

    // Also measure 1,000-lemma Pareto + MAP-Elites maintenance over 7 runs (pre-built entries
    // + pure maintenance pass, matching the <= 5 ms release perf gate).
    let classes = [
        LemmaStructuralClass::AlgebraicIdentity,
        LemmaStructuralClass::Invariant,
        LemmaStructuralClass::CanonicalForm,
        LemmaStructuralClass::ConstantCollapse,
        LemmaStructuralClass::CompositionalBridge,
        LemmaStructuralClass::CaseSplitLaw,
    ];
    let entries_1000: Vec<LemmaEntry> = (0..1_000u32)
        .map(|i| {
            let mut h = [0u8; 32];
            h[0..4].copy_from_slice(&i.to_be_bytes());
            h[31] = (i as u8).wrapping_mul(41).wrapping_add(3);
            let generality = (i % 3) + 1;
            LemmaEntry {
                thm_hash: h,
                label: format!("mined_{i}"),
                lhs: format!("e_l_{i}"),
                rhs: format!("e_r_{i}"),
                binders: (0..generality).collect(),
                proof_op_count: 14 + (i as usize % 20),
                holb_bytes: 180 + (i as usize % 200),
                metrics: LemmaMetrics {
                    proof_ops_saved: u64::from((i.wrapping_mul(53)) % 300),
                    ref_thm_reuse_count: u64::from((i.wrapping_mul(17)) % 50),
                    generality,
                    description_length: 3 + (i % 16),
                    novelty_niche: LemmaNiche {
                        op_profile: ((i * 29) & 0x3fff) as u16,
                        arity: generality as u8,
                        theory_signature: (i % 4) as u8,
                        structural_class: classes[(i as usize) % classes.len()],
                    },
                },
                is_seed: false,
            }
        })
        .collect();

    let mut maint_samples_ms = Vec::with_capacity(7);
    for _ in 0..7 {
        let batch = entries_1000.clone();
        let t0 = Instant::now();
        let mut archive = LemmaArchive::with_capacity(1_000);
        for entry in batch {
            archive.insert(entry);
        }
        let frontier = archive.pareto_frontier();
        let grid = archive.map_elites_grid();
        let retained = archive.retained_lemmas();
        let dt_ms = t0.elapsed().as_secs_f64() * 1_000.0;
        assert_eq!(archive.len(), 1_000);
        assert!(!frontier.is_empty());
        assert!(!grid.is_empty());
        assert!(retained.len() >= frontier.len());
        maint_samples_ms.push(dt_ms);
    }

    let (m_med, m_min, m_max) = summarize(&maint_samples_ms);
    println!(
        "PR-27 1000-LEMMA PARETO+MAP-ELITES (7 runs): median={m_med:.3}ms range=[{m_min:.3}..{m_max:.3}]ms"
    );
    if !cfg!(debug_assertions) {
        assert!(
            m_med <= 5.0,
            "FAIL GATE: 1,000-lemma Pareto+MAP-Elites maintenance median {m_med:.3}ms exceeded 5.0ms"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
