//! Comprehensive integration test suite for Stage 5 M2 `PR-57`
//! (`wrela-self-search`, `archive/compilers/wrela_self/search/`, ID block `0x3026_xxxx`).

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use holw_core::seed::{SeedCore, SeedError};
use holw_sdk::detwasm::parse_det_wasm;
use holw_sdk::v2::{decode_reg_v2, hv2_thm, canon_term, Digest128, V2Term, V2Type, ALLOWED_AXIOMS_V2};
use wrela_self_search::{
    admit_and_verify_part_search_proofs, build_part_search_detwasm_module, compile_explain_plan,
    compile_sketch, diff_plans, forge_checker, parse_proof_sketch_dsl, run_chkisa, sr_run_par,
    sr_run_seq, unified_compile_fuel, BinOpKind, BuildSubmitBody, CatalogEntry, CatalogIndex,
    CheckIr, CompileJointBody, CompileProfile, ForgeCheckerBody, FrozenWeights, HintItem,
    LowerSketchBody, MemWidth, Mir2Summary, MirEventSummary, MirStateField, Operand,
    PartSearchWasmRunner, PolicyState, Proposal, ProveGoalBody, ReturnCode, SearchOp,
    SearchRequest, SketchCtx, SuiteFamilyScore, VarId, WeightQuant, DEFAULT_SEARCH_SEED,
    DOSSIER_MAX_LINES, EFFECT_TAG_EMIT_JSON, PART_ABI_VERSION, PART_ID_SEARCH, PART_MASK_SEARCH,
    STATUS_OK, STATUS_OUT_OF_FUEL, UNIFIED_COMPILE_FUEL_BUDGET,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../..")
        .canonicalize()
        .expect("canonicalize repo root")
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("wrela_pr57_search_{tag}_{pid}_{n}"));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn sample_mir2(name: &str, has_gpu: bool, fuel_limit: Option<u64>) -> Vec<u8> {
    let summary = Mir2Summary {
        machine_name: name.to_owned(),
        strength: 0,
        defaults_name: "SafeDefaultsV1".to_owned(),
        defaults_digest: Digest128([0u8; 128]),
        state_fields: vec![
            MirStateField {
                name: "records".to_owned(),
                type_tag: 0x08, // Map
                flags: 0x02,    // durable
                cap: Some(4096),
                evict: 0,
            },
            MirStateField {
                name: "frame_buf".to_owned(),
                type_tag: 0x04, // Bytes
                flags: 0,
                cap: Some(65536),
                evict: 0,
            },
        ],
        events: vec![
            MirEventSummary {
                name: "apply_tx".to_owned(),
                auth_kind: 2,
                fuel_bound: 50_000,
                alloc_bound: 16_384,
                guard_count: 3,
                emit_count: 2,
            },
            MirEventSummary {
                name: "query_state".to_owned(),
                auth_kind: 1,
                fuel_bound: 10_000,
                alloc_bound: 4_096,
                guard_count: 1,
                emit_count: 0,
            },
        ],
        has_gpu_buffers: has_gpu,
        deploy_fuel_limit: fuel_limit,
        deploy_mem_limit: Some(16_777_216),
        unsatisfiable_clauses: Vec::new(),
        degenerate_events: Vec::new(),
        raw_digest: Digest128([0u8; 128]),
    };
    summary.encode_compact_mir2()
}

fn sample_catalog() -> CatalogIndex {
    let t0 = V2Type::Var(0);
    let x = V2Term::FVar(1, t0.clone());
    let refl_concl = V2Term::eq_typed(t0, x.clone(), x);
    let thm_hash = hv2_thm(&canon_term(&refl_concl).expect("canon"));
    let y = V2Term::FVar(9, V2Type::bool_ty());
    let bool_eq = V2Term::eq_typed(V2Type::bool_ty(), y.clone(), y);
    let thm_hash2 = hv2_thm(&canon_term(&bool_eq).expect("canon"));
    CatalogIndex {
        entries: vec![
            CatalogEntry {
                thm_hash,
                canonical_name: "core.eq_refl_poly".to_owned(),
                domain: "logic".to_owned(),
                used_axioms: 0,
                reuse_count: 42,
                concl: refl_concl,
            },
            CatalogEntry {
                thm_hash: thm_hash2,
                canonical_name: "core.bool_refl".to_owned(),
                domain: "logic".to_owned(),
                used_axioms: 0,
                reuse_count: 12,
                concl: bool_eq,
            },
        ],
    }
}

fn sample_check_ir() -> CheckIr {
    // Loads byte at offset 0 of env_ro; accepts iff byte == 0x42, else rejects.
    let base = VarId(0);
    let loaded = VarId(1);
    let is_ok = VarId(2);
    CheckIr::Seq(vec![
        CheckIr::Let {
            dst: base,
            val: Operand::Const(0),
        },
        CheckIr::Load {
            dst: loaded,
            width: MemWidth::U8,
            base,
            off: 0,
        },
        CheckIr::BinOp {
            dst: is_ok,
            op: BinOpKind::Eq,
            lhs: Operand::Var(loaded),
            rhs: Operand::Const(0x42),
        },
        CheckIr::Guard {
            cond: is_ok,
            on_zero: ReturnCode::Reject,
        },
        CheckIr::Return(ReturnCode::Accept),
    ])
}

#[test]
fn test_all_five_sr5r_ops_and_lanes_1_to_8_bit_identical() {
    let catalog = sample_catalog();
    let weights = FrozenWeights::default_i32().encode();
    let mir = sample_mir2("LedgerEngine", false, None);

    // 0x01 COMPILE_JOINT
    let req_compile = SearchRequest {
        op: SearchOp::CompileJoint,
        fuel_budget: UNIFIED_COMPILE_FUEL_BUDGET,
        seed: DEFAULT_SEARCH_SEED,
        body: CompileJointBody {
            mir2: mir.clone(),
            weights: weights.clone(),
            hints: vec![HintItem::rep("FlatRing")],
        }
        .encode(),
    };

    // 0x02 LOWER_SKETCH
    let sketch_src = fs::read_to_string(
        repo_root().join("tests/fixtures/stage5/search/calc_20_steps.sketch"),
    )
    .expect("read calc_20_steps.sketch");
    let req_sketch = SearchRequest {
        op: SearchOp::LowerSketch,
        fuel_budget: UNIFIED_COMPILE_FUEL_BUDGET,
        seed: DEFAULT_SEARCH_SEED,
        body: LowerSketchBody {
            sketch_dsl: sketch_src,
            catalog_entries_bytes: Vec::new(),
        }
        .encode(),
    };

    // 0x03 FORGE_CHECKER
    let req_forge = SearchRequest {
        op: SearchOp::ForgeChecker,
        fuel_budget: UNIFIED_COMPILE_FUEL_BUDGET,
        seed: DEFAULT_SEARCH_SEED,
        body: ForgeCheckerBody {
            check_ir: sample_check_ir().encode(),
            sound_sketch: String::new(),
            witness: Vec::new(),
        }
        .encode(),
    };

    // 0x04 PROVE_GOAL
    let req_prove = SearchRequest {
        op: SearchOp::ProveGoal,
        fuel_budget: UNIFIED_COMPILE_FUEL_BUDGET,
        seed: DEFAULT_SEARCH_SEED,
        body: ProveGoalBody {
            goal_sexp: "(eq bool (fvar 7 bool) (fvar 7 bool))".to_owned(),
            weights: weights.clone(),
            hints: Vec::new(),
        }
        .encode(),
    };

    // 0x05 BUILD_SUBMIT
    let compile_seq = sr_run_seq(&req_compile, &catalog, CompileProfile::Release);
    let req_submit = SearchRequest {
        op: SearchOp::BuildSubmit,
        fuel_budget: UNIFIED_COMPILE_FUEL_BUDGET,
        seed: DEFAULT_SEARCH_SEED,
        body: BuildSubmitBody {
            proposal: compile_seq.response.body.clone(),
            family_scores: vec![
                SuiteFamilyScore {
                    family: "Compile".to_owned(),
                    baseline_cost: 1000,
                    candidate_cost: 840,
                },
                SuiteFamilyScore {
                    family: "Prove".to_owned(),
                    baseline_cost: 500,
                    candidate_cost: 480,
                },
                SuiteFamilyScore {
                    family: "Runtime".to_owned(),
                    baseline_cost: 900,
                    candidate_cost: 760,
                },
            ],
            policy: PolicyState {
                h_pol: Digest128([0x11; 128]),
                h_con: Digest128([0x22; 128]),
                s_cur: Digest128([0x33; 128]),
                ledger_tip: Digest128([0x44; 128]),
                entries: 7,
                k_policy_hash: Digest128([0x55; 128]),
            },
            weights: weights.clone(),
        }
        .encode(),
    };

    let all_reqs = [
        ("0x01 COMPILE_JOINT", &req_compile, 0x01u8),
        ("0x02 LOWER_SKETCH", &req_sketch, 0x02u8),
        ("0x03 FORGE_CHECKER", &req_forge, 0x03u8),
        ("0x04 PROVE_GOAL", &req_prove, 0x02u8),
        ("0x05 BUILD_SUBMIT", &req_submit, 0x04u8),
    ];

    for (label, req, expected_kind) in all_reqs {
        let seq = sr_run_seq(req, &catalog, CompileProfile::Release);
        assert_eq!(seq.response.status, STATUS_OK, "{label} failed");
        let seq_wire = seq.response.encode().expect("encode seq SR5O");
        let prop = Proposal::decode(&seq.response.body).expect("decode Proposal");
        assert_eq!(prop.kind(), expected_kind, "{label} proposal kind mismatch");
        assert!(Proposal::is_valid_encoded(&seq.response.body));

        // Verify mask = 0x0080 (only EmitJson 0x07, part_id = 3)
        for ef in &seq.effects {
            ef.validate_mask().expect("valid mask 0x0080");
            assert_eq!(ef.tag, EFFECT_TAG_EMIT_JSON);
            assert_eq!(ef.part_id, PART_ID_SEARCH);
            assert_eq!(PART_MASK_SEARCH & (1u16 << ef.tag), PART_MASK_SEARCH);
        }

        // Verify bit-identical parity across lanes ∈ {1, 2, 4, 8}!
        for lanes in [1usize, 2, 4, 8] {
            let par = sr_run_par(req, &catalog, CompileProfile::Release, lanes);
            let par_wire = par.response.encode().expect("encode par SR5O");
            assert_eq!(
                par_wire, seq_wire,
                "{label}: DetParVm lanes={lanes} diverged from sequential!"
            );
            assert_eq!(
                par.effects, seq.effects,
                "{label}: DetParVm lanes={lanes} effects diverged!"
            );
            assert_eq!(
                par.plan, seq.plan,
                "{label}: DetParVm lanes={lanes} execution plan diverged!"
            );
        }
        println!("PARITY PASS: {label} lanes={{1,2,4,8}} bit-identical (proposal kind 0x{expected_kind:02x})");
    }
}

#[test]
fn test_unified_compile_fuel_across_dev_ci_release() {
    let catalog = sample_catalog();
    let weights = FrozenWeights::default_i32().encode();
    let mir = sample_mir2("UnifiedFuelMachine", false, None);
    let req = SearchRequest {
        op: SearchOp::CompileJoint,
        fuel_budget: 0, // resolves to unified budget
        seed: DEFAULT_SEARCH_SEED,
        body: CompileJointBody {
            mir2: mir,
            weights,
            hints: Vec::new(),
        }
        .encode(),
    };

    assert_eq!(
        unified_compile_fuel(CompileProfile::Dev, 0),
        UNIFIED_COMPILE_FUEL_BUDGET
    );
    assert_eq!(
        unified_compile_fuel(CompileProfile::Ci, 0),
        UNIFIED_COMPILE_FUEL_BUDGET
    );
    assert_eq!(
        unified_compile_fuel(CompileProfile::Release, 0),
        UNIFIED_COMPILE_FUEL_BUDGET
    );

    let out_dev = sr_run_par(&req, &catalog, CompileProfile::Dev, 4);
    let out_ci = sr_run_par(&req, &catalog, CompileProfile::Ci, 2);
    let out_rel = sr_run_par(&req, &catalog, CompileProfile::Release, 8);

    assert_eq!(out_dev.response, out_ci.response);
    assert_eq!(out_ci.response, out_rel.response);
    assert_eq!(out_dev.plan, out_rel.plan);

    // Verify emitted DetWasm binary parses cleanly with zero imports and matches plan digest!
    let Proposal::CompiledMachine { wasm, .. } =
        Proposal::decode(&out_rel.response.body).expect("decode CompiledMachine")
    else {
        panic!("expected CompiledMachine");
    };
    parse_det_wasm(&wasm).expect("emitted machine DetWasm valid");
    let plan = out_rel.plan.as_ref().expect("execution plan present");
    assert_eq!(
        plan.module_digest,
        wrela_self_search::digest_module(&wasm).to_hex(),
        "explain --plan module_digest must match emitted binary bit-for-bit!"
    );
}

#[test]
fn test_untrusted_hints_good_and_bad_fail_closed() {
    let catalog = sample_catalog();
    let weights = FrozenWeights::default_i32().encode();
    let mir = sample_mir2("HintTestMachine", false, None);

    // 1. Valid Rep hint steers representation cleanly while remaining verified.
    let req_good_rep = SearchRequest {
        op: SearchOp::CompileJoint,
        fuel_budget: UNIFIED_COMPILE_FUEL_BUDGET,
        seed: DEFAULT_SEARCH_SEED,
        body: CompileJointBody {
            mir2: mir.clone(),
            weights: weights.clone(),
            hints: vec![HintItem::rep("BitSet")],
        }
        .encode(),
    };
    let out_good = sr_run_par(&req_good_rep, &catalog, CompileProfile::Release, 4);
    let plan_good = out_good.plan.expect("plan");
    assert_eq!(plan_good.rep_lowering[0].chosen_rep, "BitSet");
    assert!(plan_good.rep_lowering[0].hint_prior_applied);

    // 2. Bad / forged / unprovable hints fail closed cleanly without weakening contracts
    //    or admitting unproved goals!
    let req_bad_goal = SearchRequest {
        op: SearchOp::ProveGoal,
        fuel_budget: UNIFIED_COMPILE_FUEL_BUDGET,
        seed: DEFAULT_SEARCH_SEED,
        body: ProveGoalBody {
            goal_sexp: "(eq bool (fvar 1 bool) (fvar 2 bool))".to_owned(), // UNPROVABLE!
            weights: weights.clone(),
            hints: vec![
                HintItem::rep("NONEXISTENT_UNSAFE_REP"),
                HintItem::sketch("sketch bad { goal (eq bool (fvar 1 bool) (fvar 2 bool)); exact refl; }"),
                HintItem::def_hash(Digest128([0xEE; 128])),
            ],
        }
        .encode(),
    };
    let out_bad = sr_run_par(&req_bad_goal, &catalog, CompileProfile::Release, 4);
    let prop_bad = Proposal::decode(&out_bad.response.body).expect("decode proposal");
    match prop_bad {
        Proposal::RejectedDossier { json } => {
            assert!(json.contains("\"SearchBudgetExhausted\""));
            assert!(json.contains("proof_sketch_skeleton"));
            assert!(json.contains("wrela goals "));
            assert!(json.lines().count() <= DOSSIER_MAX_LINES);
        }
        other => panic!("unprovable goal with bad hints must fail closed, got {other:?}"),
    }

    // 3. Valid sketch hint discharges a non-trivial beta goal!
    let req_good_sketch_hint = SearchRequest {
        op: SearchOp::ProveGoal,
        fuel_budget: UNIFIED_COMPILE_FUEL_BUDGET,
        seed: DEFAULT_SEARCH_SEED,
        body: ProveGoalBody {
            goal_sexp: "(eq bool (app (lam bool (bvar 0 bool)) (fvar 5 bool)) (fvar 5 bool))".to_owned(),
            weights,
            hints: vec![HintItem::sketch(
                "sketch h { goal (eq bool (app (lam bool (bvar 0 bool)) (fvar 5 bool)) (fvar 5 bool)); exact beta; }",
            )],
        }
        .encode(),
    };
    let out_hint_ok = sr_run_par(&req_good_sketch_hint, &catalog, CompileProfile::Release, 4);
    let prop_ok = Proposal::decode(&out_hint_ok.response.body).expect("decode");
    assert!(matches!(prop_ok, Proposal::ProofArtifact { .. }));
}

#[test]
fn test_explain_plan_json_prose_diff_and_dry_run() {
    let catalog = sample_catalog();
    let weights = FrozenWeights::default_i32().encode();

    let req_cpu = SearchRequest {
        op: SearchOp::CompileJoint,
        fuel_budget: UNIFIED_COMPILE_FUEL_BUDGET,
        seed: DEFAULT_SEARCH_SEED,
        body: CompileJointBody {
            mir2: sample_mir2("PhysicsSim", false, None),
            weights: weights.clone(),
            hints: vec![HintItem::rep("FlatRing")],
        }
        .encode(),
    };
    let req_gpu = SearchRequest {
        op: SearchOp::CompileJoint,
        fuel_budget: UNIFIED_COMPILE_FUEL_BUDGET,
        seed: DEFAULT_SEARCH_SEED,
        body: CompileJointBody {
            mir2: sample_mir2("PhysicsSim", true, None),
            weights,
            hints: vec![HintItem::rep("GpuBuf")],
        }
        .encode(),
    };

    let res_cpu = compile_explain_plan(&req_cpu, &catalog, CompileProfile::Release, 4, true);
    let res_gpu = compile_explain_plan(&req_gpu, &catalog, CompileProfile::Release, 4, true);
    let plan_cpu = res_cpu.plan.expect("cpu plan");
    let plan_gpu = res_gpu.plan.expect("gpu plan");

    // Dry-run guarantees zero ACTIVATE / ledger writes
    assert!(plan_gpu.dry_run);
    assert!(!plan_gpu.activate_emitted);
    assert_eq!(plan_gpu.ledger_writes, 0);
    assert!(plan_gpu.provenance.curated_advisory);
    assert!(plan_gpu.pareto_runners_up.len() <= 5);
    assert!(plan_gpu.hot_bottlenecks.len() <= 5);

    // GPU execution tree includes explicit SubmitComputeBatch & ReadbackBuf
    assert!(plan_gpu.exec_tree.iter().any(|n| n.kind == "SubmitComputeBatch"));
    assert!(plan_gpu.exec_tree.iter().any(|n| n.kind == "ReadbackBuf"));

    let json = plan_gpu.to_json();
    let prose = plan_gpu.to_prose();
    assert!(json.contains("\"rep_lowering\":"));
    assert!(json.contains("\"exec_tree\":"));
    assert!(json.contains("\"curated_advisory\":true"));
    assert!(json.contains("\"pareto_runners_up\":"));
    assert!(json.contains("\"hot_bottlenecks\":"));
    assert!(prose.contains("## 1. Representation Lowering"));
    assert!(prose.contains("SubmitComputeBatch"));
    assert!(prose.contains("ReadbackBuf"));

    // Diff old vs new plan (`wrela explain --plan --diff <old-manifest>`)
    let diff = diff_plans(&plan_cpu, &plan_gpu);
    assert!(diff.module_changed);
    assert!(diff.fuel_delta < 0, "GPU batch should reduce est fuel");
    assert!(!diff.rep_changes.is_empty());
    let diff_json = diff.to_json();
    let diff_prose = diff.to_prose();
    assert!(diff_json.contains("\"fuel_delta\":"));
    assert!(diff_prose.contains("# Execution Plan Diff: PhysicsSim"));
}

#[test]
fn test_failure_dossiers_all_four_kinds_under_50_lines() {
    let catalog = sample_catalog();
    let weights = FrozenWeights::default_i32().encode();

    // 1. UnsatisfiableSpec
    let mut unsat_mir = Mir2Summary::decode(&sample_mir2("UnsatSpec", false, None)).expect("decode");
    unsat_mir.unsatisfiable_clauses = vec!["inv_a: x > 10".to_owned(), "inv_b: x < 5".to_owned()];
    let out_unsat = sr_run_seq(
        &SearchRequest {
            op: SearchOp::CompileJoint,
            fuel_budget: UNIFIED_COMPILE_FUEL_BUDGET,
            seed: DEFAULT_SEARCH_SEED,
            body: CompileJointBody {
                mir2: unsat_mir.encode_compact_mir2(),
                weights: weights.clone(),
                hints: Vec::new(),
            }
            .encode(),
        },
        &catalog,
        CompileProfile::Release,
    );
    let Proposal::RejectedDossier { json: j_unsat } =
        Proposal::decode(&out_unsat.response.body).expect("decode")
    else {
        panic!("expected UnsatisfiableSpec dossier");
    };
    assert!(j_unsat.contains("\"UnsatisfiableSpec\""));
    assert!(j_unsat.lines().count() <= DOSSIER_MAX_LINES);

    // 2. BudgetMissedWithVerifiedFallback
    let out_budget = sr_run_seq(
        &SearchRequest {
            op: SearchOp::CompileJoint,
            fuel_budget: UNIFIED_COMPILE_FUEL_BUDGET,
            seed: DEFAULT_SEARCH_SEED,
            body: CompileJointBody {
                mir2: sample_mir2("TightBudget", false, Some(10)), // impossible 10 fuel limit
                weights: weights.clone(),
                hints: Vec::new(),
            }
            .encode(),
        },
        &catalog,
        CompileProfile::Release,
    );
    let Proposal::RejectedDossier { json: j_budget } =
        Proposal::decode(&out_budget.response.body).expect("decode")
    else {
        panic!("expected BudgetMissedWithVerifiedFallback dossier");
    };
    assert!(j_budget.contains("\"BudgetMissedWithVerifiedFallback\""));
    assert!(j_budget.contains("verified_fallback_hash"));
    assert!(j_budget.contains("cost_delta_by_family"));
    assert!(j_budget.lines().count() <= DOSSIER_MAX_LINES);

    // 3. DegenerateSpecWarning
    let mut degen_mir = Mir2Summary::decode(&sample_mir2("DegenSpec", false, None)).expect("decode");
    degen_mir.degenerate_events = vec!["on dead_branch".to_owned()];
    let out_degen = sr_run_seq(
        &SearchRequest {
            op: SearchOp::CompileJoint,
            fuel_budget: UNIFIED_COMPILE_FUEL_BUDGET,
            seed: DEFAULT_SEARCH_SEED,
            body: CompileJointBody {
                mir2: degen_mir.encode_compact_mir2(),
                weights: weights.clone(),
                hints: Vec::new(),
            }
            .encode(),
        },
        &catalog,
        CompileProfile::Release,
    );
    let Proposal::RejectedDossier { json: j_degen } =
        Proposal::decode(&out_degen.response.body).expect("decode")
    else {
        panic!("expected DegenerateSpecWarning dossier");
    };
    assert!(j_degen.contains("\"DegenerateSpecWarning\""));
    assert!(j_degen.lines().count() <= DOSSIER_MAX_LINES);

    // 4. BUILD_SUBMIT Pareto regression -> RejectedDossier with cost_delta_by_family
    let out_reg = sr_run_seq(
        &SearchRequest {
            op: SearchOp::BuildSubmit,
            fuel_budget: UNIFIED_COMPILE_FUEL_BUDGET,
            seed: DEFAULT_SEARCH_SEED,
            body: BuildSubmitBody {
                proposal: Proposal::ProofArtifact { blob: vec![1, 2, 3, 4] }.encode(),
                family_scores: vec![
                    SuiteFamilyScore {
                        family: "Seats".to_owned(),
                        baseline_cost: 100,
                        candidate_cost: 125, // +25 regression!
                    },
                    SuiteFamilyScore {
                        family: "Compile".to_owned(),
                        baseline_cost: 200,
                        candidate_cost: 180,
                    },
                ],
                policy: PolicyState {
                    h_pol: Digest128([1; 128]),
                    h_con: Digest128([2; 128]),
                    s_cur: Digest128([3; 128]),
                    ledger_tip: Digest128([4; 128]),
                    entries: 1,
                    k_policy_hash: Digest128([5; 128]),
                },
                weights,
            }
            .encode(),
        },
        &catalog,
        CompileProfile::Release,
    );
    let Proposal::RejectedDossier { json: j_reg } =
        Proposal::decode(&out_reg.response.body).expect("decode")
    else {
        panic!("expected RejectedDossier on regression");
    };
    assert!(j_reg.contains("[\"Seats\",25]"));
    assert!(j_reg.lines().count() <= DOSSIER_MAX_LINES);
}

#[test]
fn test_proof_sketch_20_step_calc_under_100ms_and_seed_admitted() {
    let root = repo_root();
    let calc_src = fs::read_to_string(root.join("tests/fixtures/stage5/search/calc_20_steps.sketch"))
        .expect("read calc_20_steps.sketch");
    let hole_src = fs::read_to_string(root.join("tests/fixtures/stage5/search/hole_draft_demo.sketch"))
        .expect("read hole_draft_demo.sketch");

    let t0 = Instant::now();
    let sketch = parse_proof_sketch_dsl(&calc_src).expect("parse 20-step calc");
    let out = compile_sketch(&sketch, &SketchCtx::default(), None).expect("compile 20-step calc");
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    println!(
        "20-STEP CALC SKETCH: steps={}, emitted_ops={}, bytes={}, elapsed_ms={:.3}",
        out.steps_compiled,
        out.emitted_ops,
        out.bytes.len(),
        elapsed_ms
    );
    assert_eq!(out.steps_compiled, 20);
    assert!(!out.is_hld2);
    assert_eq!(out.hole_count, 0);
    assert!(
        elapsed_ms <= 100.0,
        "20-step calc sketch exceeded 100 ms gate: {elapsed_ms:.3} ms"
    );

    // Admit the compiled 20-step calc `.holb` LIVE in `core/seed/build/holw-seed`!
    let mut seed = SeedCore::spawn().expect("spawn holw-seed");
    let (thm_d, _rec) = seed.admit_holb(&out.bytes).expect("SeedCore admit 20-step calc .holb");
    let (ax, _) = seed.thm_canon(&thm_d).expect("thm_canon");
    assert_eq!(ax, 0, "expected 0 axioms for 20-step beta/refl calc");

    // Verify hole draft produces `.hld2` and is rejected at byte 0 by `SeedCore` (`ERR_DECODE = -1`)!
    let hole_sk = parse_proof_sketch_dsl(&hole_src).expect("parse hole sketch");
    let hole_out = compile_sketch(&hole_sk, &SketchCtx::default(), None).expect("compile hole sketch");
    assert!(hole_out.is_hld2);
    assert_eq!(hole_out.hole_count, 1);
    assert!(hole_out.bytes.starts_with(b"HLD2"));
    assert_eq!(seed.admit_holb(&hole_out.bytes), Err(SeedError::Kernel(-1)));
    seed.close().expect("close SeedCore");
}

#[test]
fn test_checkir_forge_checker_and_chkisa_execution() {
    let forged = forge_checker(&sample_check_ir(), None).expect("forge CheckIR checker");
    assert!(forged.n_instrs >= 4);
    let reg = decode_reg_v2(&forged.reg_blob).expect("decode CHKR .reg");
    assert_eq!(reg.code, forged.code);

    // Dry-run ChkISA VM: env_ro[0] == 0x42 -> ACCEPT (1), env_ro[0] == 0x00 -> REJECT (0)
    let res_ok = run_chkisa(&forged.code, &[0x42, 0x00, 0x00, 0x00], 10_000);
    assert_eq!(res_ok.status, 1, "expected ACCEPT on 0x42");
    let res_rej = run_chkisa(&forged.code, &[0x00, 0x00, 0x00, 0x00], 10_000);
    assert_eq!(res_rej.status, 0, "expected REJECT on 0x00");

    // Verify soundness witness `.holb` admits cleanly in SeedCore!
    let mut seed = SeedCore::spawn().expect("spawn holw-seed");
    let (d, _) = seed.admit_holb(&forged.sound_holb).expect("admit forged sound_holb");
    let (ax, _) = seed.thm_canon(&d).expect("thm_canon");
    assert_eq!(ax & !ALLOWED_AXIOMS_V2, 0);
    seed.close().expect("close SeedCore");
}

#[test]
fn test_standalone_zero_import_detwasm_module() {
    let wasm = build_part_search_detwasm_module();
    let parsed = parse_det_wasm(&wasm).expect("standalone DetWasm module parses cleanly");
    assert!(parsed.func_count() == 3);

    let mut runner = PartSearchWasmRunner::from_bytes(&wasm).expect("instantiate DetWasm");
    assert_eq!(runner.abi_version().expect("abi"), PART_ABI_VERSION);

    // 8-byte aligned allocator & OOM checks
    let p1 = runner.alloc(13).expect("alloc 13");
    assert!(p1 > 0 && p1 % 8 == 0);
    let p2 = runner.alloc(16).expect("alloc 16");
    assert!(p2 > p1 && p2 % 8 == 0);
    assert_eq!(runner.alloc(-1).expect("alloc -1"), 0);
    assert_eq!(runner.alloc(32 * 1024 * 1024).expect("alloc oom"), 0);

    // Run all 5 locked SR5R ops through the standalone DetWasm module (seed with bit0=1 emits W5EF EmitJson + SR5O!)
    for (op, expected_kind) in [
        (SearchOp::CompileJoint, 1u8),
        (SearchOp::LowerSketch, 2u8),
        (SearchOp::ForgeChecker, 3u8),
        (SearchOp::ProveGoal, 2u8),
        (SearchOp::BuildSubmit, 4u8),
    ] {
        let req = SearchRequest {
            op,
            fuel_budget: 100_000,
            seed: DEFAULT_SEARCH_SEED, // odd -> emits W5EF EmitJson first, then SR5O
            body: vec![0xAA, 0xBB, 0xCC, 0xDD],
        };
        let res = runner.execute_request(&req).expect("execute_request in DetWasm");
        assert_eq!(res.effects.len(), 1);
        assert_eq!(res.effects[0].tag, EFFECT_TAG_EMIT_JSON);
        assert_eq!(res.effects[0].part_id, PART_ID_SEARCH);
        assert_eq!(res.response.status, STATUS_OK);
        assert!(Proposal::is_valid_encoded(&res.response.body));
        assert_eq!(res.response.body[0], expected_kind);
    }

    // Out-of-fuel check (status = 2)
    let oof_req = SearchRequest {
        op: SearchOp::CompileJoint,
        fuel_budget: 10,
        seed: 0,
        body: Vec::new(),
    };
    let oof_res = runner.execute_request(&oof_req).expect("oof request");
    assert_eq!(oof_res.response.status, STATUS_OUT_OF_FUEL);

    // Fail-closed negative return codes: -1 bad magic, -2 out_cap too small
    let (rc_bad, _) = runner.raw_step(b"BAD!", None).expect("raw bad");
    assert_eq!(rc_bad, -1);
    let valid_wire = SearchRequest {
        op: SearchOp::CompileJoint,
        fuel_budget: 100_000,
        seed: 0,
        body: Vec::new(),
    }
    .encode()
    .expect("encode");
    let (rc_small, _) = runner.raw_step(&valid_wire, Some(16)).expect("raw small cap");
    assert_eq!(rc_small, -2);
}

#[test]
fn test_w5wt_all_quant_modes_deterministic() {
    let w_i32 = FrozenWeights::default_i32();
    let w_i16 = FrozenWeights {
        quant: WeightQuant::I16,
        payload: vec![10, 0, 20, 0, 0xFE, 0xFF],
    };
    let w_tri = FrozenWeights {
        quant: WeightQuant::TernaryI2,
        payload: vec![0b00_10_01_01], // +1, +1, -1, 0
    };
    for w in [&w_i32, &w_i16, &w_tri] {
        let enc = w.encode();
        let dec = FrozenWeights::decode(&enc).expect("decode W5WT");
        assert_eq!(&dec, w);
        assert_eq!(dec.digest(), w.digest());
    }
    assert_eq!(w_tri.as_i32_weights(), vec![1, 1, -1, 0]);
}

#[test]
fn test_live_seedcore_0x07_c_part_search_spec_and_cold_replay() {
    let root = repo_root();
    let seed_bin = root.join("core/seed/build/holw-seed");
    assert!(
        seed_bin.is_file(),
        "expected compiled holw-seed at {}",
        seed_bin.display()
    );
    let tmp = TempDir::new("live_0x07_proofs");
    let report = admit_and_verify_part_search_proofs(&root, &seed_bin, tmp.path())
        .expect("admit and verify live 0x07 C_PART_SEARCH_SPEC proofs");

    assert_eq!(
        report.max_used_axioms & !ALLOWED_AXIOMS_V2,
        0,
        "axioms exceeded 0x07: 0x{:x}",
        report.max_used_axioms
    );
    assert!(report.cold_replay_passed);
    assert!(report.total_admitted_entries > 0);

    println!("=== LIVE SEEDCORE 0x07 C_PART_SEARCH_SPEC PROOFS ===");
    println!("max_used_axioms        = 0x{:02x} (<= 0x07, hyps=0, conditional_bridges=0)", report.max_used_axioms);
    println!("total_admitted_entries = {}", report.total_admitted_entries);
    println!("cold_replay_passed     = {}", report.cold_replay_passed);
    println!("ledger_tip             = {}", report.ledger_tip.to_hex());
    println!("thm_detpar_lanes       = {}", report.thm_detpar_lane_invariance.to_hex());
    println!("thm_fuel_bounded       = {}", report.thm_fuel_bounded.to_hex());
    println!("thm_mem_bounded        = {}", report.thm_mem_bounded.to_hex());
    println!("thm_mask_0x0080        = {}", report.thm_mask_0x0080_allowed.to_hex());
    for (i, d) in report.thm_valid_proposals.iter().enumerate() {
        println!("thm_valid_proposal_k{}  = {}", i + 1, d.to_hex());
    }
    println!("thm_c_part_search_spec = {}", report.thm_c_part_search_spec.to_hex());
}
