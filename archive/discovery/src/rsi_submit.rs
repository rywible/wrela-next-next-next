use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use archive_policy::obligation::collect_probabilistic_thm_hashes_from_core;
use archive_policy::{
    collect_deductive_niches, default_calibrated_band_for, emit_unrolled_sep3_wasm,
    evaluate_checker_on_corpus, evaluate_submit_verdict, held_out_pairs, parse_json_value,
    registered_wasm_checkers, resolve_checker_by_hash, resolve_checker_hash_by_id,
    score_module_bytes, verify_upgrade_godel_switch_opt, CalibratedErrorBand, CostModel,
    FamilyMeasurement, GenesisReplayStatus, GodelSwitchVerdict, JsonVal, MapElitesNiche,
    ResolvedCheckerSummary, SubmitBaselineSnapshot, SubmitEvaluationInput, SubmitMetrics,
    SubmitMode, SubmitVerdictReport, CHECKER_FUEL, DEFAULT_SUBMIT_HORIZON_FUEL, SEP_BASES,
};
use archive_provers::{
    build_checker_vm_input, build_poly34_wchk, discover_admitted_theory_library,
    encode_poly34_cert, poly34_claim_bytes_and_hash, prove_poly34_agrees_k0_holb,
    run_checker_wasm, search_proof_levin, LemmaLibrary, LevinSearchBudget, Poly34Expr, ProofGoal,
    ProofSearchOutcome, WrappingI32Expr, K1_POLY34_DEFAULT_FUEL,
};
use archive_theories::prov_holw::admit_prov_holw;
use holw_core::core::Core;
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{from_hex, sha256, Hash};
use holw_core::wasm::{Val, VmOutcome};

use crate::mining::downstream_benchmark_wrapping_i32_expr;
use crate::probes::SplitMix64;

pub const DEFAULT_RSI_SUITE_NAME: &str = "heldout-v1";
const HELDOUT_ARITH_SEED: u64 = 0x5752_454C_4148_4642;
const HELDOUT_POLY_SEED: u64 = 0x5752_454C_4148_4643;
const DEFAULT_POLY_CLAIMS: usize = 6;

#[derive(Debug, Clone)]
pub struct RsiSuiteSpec {
    pub name: String,
    pub arith_seed: u64,
    pub poly_seed: u64,
    pub poly_claim_count: usize,
    pub cost_model: CostModel,
    pub horizon_fuel: u64,
}

impl RsiSuiteSpec {
    pub fn default_heldout() -> Self {
        Self {
            name: DEFAULT_RSI_SUITE_NAME.to_owned(),
            arith_seed: HELDOUT_ARITH_SEED,
            poly_seed: HELDOUT_POLY_SEED,
            poly_claim_count: DEFAULT_POLY_CLAIMS,
            cost_model: CostModel::throughput_x86(),
            horizon_fuel: DEFAULT_SUBMIT_HORIZON_FUEL,
        }
    }

    pub fn load(suite_arg: &str) -> Result<Self, String> {
        let trimmed = suite_arg.trim();
        if trimmed.eq_ignore_ascii_case("default") || trimmed.eq_ignore_ascii_case("heldout-v1") {
            return Ok(Self::default_heldout());
        }
        let path = Path::new(trimmed);
        if path.is_file() {
            let raw = fs::read_to_string(path)
                .map_err(|e| format!("failed to read suite file {}: {e}", path.display()))?;
            let val = parse_json_value(&raw)
                .map_err(|e| format!("invalid suite JSON {}: {e}", path.display()))?;
            let obj = val
                .as_obj()
                .ok_or_else(|| "suite JSON must be an object".to_owned())?;
            let mut spec = Self::default_heldout();
            if let Some(name) = obj.get("suite").or_else(|| obj.get("name")).and_then(JsonVal::as_str) {
                spec.name = name.to_owned();
            } else {
                spec.name = path
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .unwrap_or("custom")
                    .to_owned();
            }
            if let Some(s) = obj.get("seed").and_then(JsonVal::as_u64) {
                spec.arith_seed = s;
                spec.poly_seed = s.wrapping_add(1);
            }
            if let Some(s) = obj.get("arith_seed").and_then(JsonVal::as_u64) {
                spec.arith_seed = s;
            }
            if let Some(s) = obj.get("poly_seed").and_then(JsonVal::as_u64) {
                spec.poly_seed = s;
            }
            if let Some(n) = obj.get("poly_claims").and_then(JsonVal::as_u64) {
                spec.poly_claim_count = (n as usize).clamp(1, 24);
            }
            if let Some(cm) = obj.get("cost_model").and_then(JsonVal::as_str) {
                spec.cost_model = CostModel::from_preset_name(cm)?;
            }
            if let Some(h) = obj.get("horizon_fuel").and_then(JsonVal::as_u64) {
                spec.horizon_fuel = h.max(10_000);
            }
            return Ok(spec);
        }
        Err(format!(
            "unknown suite `{suite_arg}` (expected default, heldout-v1, or path to suite JSON file)"
        ))
    }
}

#[derive(Debug, Clone)]
pub struct RsiSubmitConfig {
    pub cas_dir: PathBuf,
    pub suite: String,
    pub baseline_path: Option<PathBuf>,
    pub mode: SubmitMode,
}

struct SuiteEvalOutcome {
    families: Vec<FamilyMeasurement>,
    metrics: SubmitMetrics,
    resolved_checkers: Vec<ResolvedCheckerSummary>,
    active_checker: Option<(u32, Hash, u64, u64)>,
    active_worker: Option<(Option<Hash>, Hash, Vec<u8>, u64)>,
    thm_hashes: Vec<Hash>,
    checker_hashes: Vec<Hash>,
    niches: Vec<MapElitesNiche>,
}

fn generate_heldout_arith_goals(seed: u64) -> Vec<ProofGoal> {
    let mut rng = SplitMix64::new(seed);
    let _salt = rng.next_u64();
    let x = WrappingI32Expr::var(0);
    let zero = WrappingI32Expr::constant(0);
    let one = WrappingI32Expr::constant(1);

    let g1 = WrappingI32Expr::i32_add(
        x.clone(),
        WrappingI32Expr::i32_xor(x.clone(), x.clone()),
    );
    let g2 = WrappingI32Expr::i32_shl(
        WrappingI32Expr::i32_mul(WrappingI32Expr::i32_add(x.clone(), zero.clone()), one),
        zero.clone(),
    );
    let g3 = WrappingI32Expr::i32_shr_u(
        WrappingI32Expr::i32_add(
            WrappingI32Expr::i32_and(x.clone(), x.clone()),
            WrappingI32Expr::i32_sub(x.clone(), x.clone()),
        ),
        zero,
    );
    let g4 = WrappingI32Expr::i32_add(
        WrappingI32Expr::i32_mul(
            WrappingI32Expr::i32_or(x.clone(), x.clone()),
            WrappingI32Expr::i32_eq(x.clone(), x.clone()),
        ),
        WrappingI32Expr::i32_lt_u(x.clone(), x.clone()),
    );

    vec![
        ProofGoal::demand("heldout_arith_1", "rsi_submit", vec![0], g1, x.clone()),
        ProofGoal::demand("heldout_arith_2", "rsi_submit", vec![0], g2, x.clone()),
        ProofGoal::demand("heldout_arith_3", "rsi_submit", vec![0], g3, x.clone()),
        ProofGoal::demand("heldout_arith_4", "rsi_submit", vec![0], g4, x),
    ]
}

type Poly34Pair = (Poly34Expr, Poly34Expr);

struct WorkerCandidateScore {
    parent: Option<Hash>,
    hash: Hash,
    wasm: Vec<u8>,
    cost: u64,
    correct: usize,
    total: usize,
}

fn generate_heldout_poly34_cases(seed: u64, count: usize) -> (Vec<Poly34Pair>, Vec<Poly34Pair>) {
    let mut rng = SplitMix64::new(seed);
    let mut pos = Vec::with_capacity(count);
    for idx in 0..count {
        let deg = 3 + (idx % 2);
        let mut coeffs = Vec::with_capacity(deg + 1);
        for _ in 0..=deg {
            coeffs.push((rng.next_u64() as u32) | 1);
        }
        let p = Poly34Expr::horner(&coeffs);
        let q = Poly34Expr::split_horner_sum(&coeffs, (rng.next_u64() as u32).wrapping_add(idx as u32 + 1));
        pos.push((p, q));
    }

    let neg1 = (
        Poly34Expr::horner(&[3, 5, 7, 11]),
        Poly34Expr::horner(&[3, 5, 7, 13]),
    );
    let neg2 = (
        Poly34Expr::horner(&[1, 2, 3, 4]),
        Poly34Expr::horner(&[1, 2, 3, 5]),
    );
    (pos, vec![neg1, neg2])
}

fn preload_lemma_library(core: &Core, prob_thms: &BTreeSet<Hash>) -> LemmaLibrary {
    let mut lib = match discover_admitted_theory_library(core) {
        Ok(theory_lib) => LemmaLibrary::from_theory_library(core, &theory_lib)
            .unwrap_or_else(|_| LemmaLibrary::new()),
        Err(_) => LemmaLibrary::new(),
    };
    let deductive_hashes: Vec<Hash> = core
        .entries()
        .iter()
        .filter(|e| {
            matches!(e.relationship, Relationship::Theorem)
                && (e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) == 0
                && !prob_thms.contains(&e.thm_hash)
        })
        .map(|e| e.thm_hash)
        .collect();
    if !deductive_hashes.is_empty() {
        let _ = lib.preload_from_thm_hashes(core, &deductive_hashes);
    }
    lib
}

fn score_prog2_wasm_on_heldout(wasm: &[u8], cost_model: &CostModel) -> Result<(usize, usize, u64, bool), String> {
    let pairs = held_out_pairs();
    let eval = evaluate_checker_on_corpus(wasm, &pairs, CHECKER_FUEL)?;
    let mut total_cost = 0u64;
    for pair in &pairs {
        let scored = score_module_bytes(wasm, &pair.packed16().to_le_bytes(), CHECKER_FUEL, cost_model)
            .map_err(|e| format!("score_module_bytes failed: {e}"))?;
        total_cost = total_cost.saturating_add(scored.breakdown.total_cost);
    }
    let sound = eval.is_perfect();
    Ok((eval.correct, pairs.len(), total_cost, sound))
}

fn cold_baseline_prog2_wasm() -> Result<Vec<u8>, String> {
    emit_unrolled_sep3_wasm(SEP_BASES[0], false)
}

fn evaluate_suite_on_core(core: &Core, suite: &RsiSuiteSpec) -> Result<SuiteEvalOutcome, String> {
    let prob_thms = collect_probabilistic_thm_hashes_from_core(core);
    let lib = preload_lemma_library(core, &prob_thms);
    let budget = LevinSearchBudget::default();

    let arith_goals = generate_heldout_arith_goals(suite.arith_seed);
    let mut arith_solved = 0usize;
    let mut arith_ops = 0u64;
    for goal in &arith_goals {
        if let ProofSearchOutcome::Proved(succ) = search_proof_levin(goal, &lib, budget) {
            arith_solved += 1;
            arith_ops = arith_ops.saturating_add(succ.artifact.proof_op_count as u64);
        }
    }
    let arith_score = if arith_goals.is_empty() {
        1.0
    } else {
        arith_solved as f64 / arith_goals.len() as f64
    };
    let fam_arith = FamilyMeasurement {
        family: "arith_simplify".to_owned(),
        score: arith_score,
        solved: arith_solved,
        total: arith_goals.len(),
        sound: true,
    };

    let mut refines_parent_by_cand: Vec<(Hash, Hash)> = Vec::new();
    let mut candidate_prog2_hashes: Vec<Hash> = Vec::new();
    let mut seen_cand: BTreeSet<Hash> = BTreeSet::new();
    for entry in core.entries() {
        match entry.relationship {
            Relationship::Refines {
                old_module_hash,
                new_module_hash,
                ..
            } => {
                refines_parent_by_cand.push((old_module_hash, new_module_hash));
                if seen_cand.insert(new_module_hash) {
                    candidate_prog2_hashes.push(new_module_hash);
                }
            }
            Relationship::SoundChecker { checker_hash, .. }
                if seen_cand.insert(checker_hash) =>
            {
                candidate_prog2_hashes.push(checker_hash);
            }
            _ => {}
        }
    }

    let mut wasm_sound = true;
    let mut best_worker: Option<WorkerCandidateScore> = None;
    for cand_hash in candidate_prog2_hashes {
        let Ok(wasm) = core.get_wasm(&cand_hash) else {
            continue;
        };
        if let Ok((correct, total, cost, sound)) =
            score_prog2_wasm_on_heldout(&wasm, &suite.cost_model)
        {
            if !sound {
                wasm_sound = false;
                let parent = refines_parent_by_cand
                    .iter()
                    .rev()
                    .find(|(_, n)| *n == cand_hash)
                    .map(|(o, _)| *o);
                best_worker = Some(WorkerCandidateScore {
                    parent,
                    hash: cand_hash,
                    wasm,
                    cost,
                    correct,
                    total,
                });
                break;
            }
            let parent = refines_parent_by_cand
                .iter()
                .rev()
                .find(|(_, n)| *n == cand_hash)
                .map(|(o, _)| *o);
            if best_worker.as_ref().is_none_or(|b| cost < b.cost) {
                best_worker = Some(WorkerCandidateScore {
                    parent,
                    hash: cand_hash,
                    wasm,
                    cost,
                    correct,
                    total,
                });
            }
        }
    }

    let (wasm_correct, wasm_total, wasm_exec_fuel, wasm_code_size, active_worker) =
        if let Some(best) = best_worker {
            let sz = best.wasm.len() as u64;
            (
                best.correct,
                best.total,
                best.cost,
                sz,
                Some((best.parent, best.hash, best.wasm, best.cost)),
            )
        } else {
            let base_wasm = cold_baseline_prog2_wasm()?;
            let (correct, total, cost, sound) =
                score_prog2_wasm_on_heldout(&base_wasm, &suite.cost_model)?;
            wasm_sound &= sound;
            let sz = base_wasm.len() as u64;
            let base_hash = sha256(&base_wasm);
            (
                correct,
                total,
                cost,
                sz,
                Some((None, base_hash, base_wasm, cost)),
            )
        };
    let fam_wasm = FamilyMeasurement {
        family: "wasm_rewrite".to_owned(),
        score: if wasm_total > 0 {
            wasm_correct as f64 / wasm_total as f64
        } else {
            1.0
        },
        solved: wasm_correct,
        total: wasm_total,
        sound: wasm_sound,
    };

    let (poly_pos, poly_neg) =
        generate_heldout_poly34_cases(suite.poly_seed, suite.poly_claim_count);
    let mut pos_inputs = Vec::with_capacity(poly_pos.len());
    for (p, q) in &poly_pos {
        let (claim_bytes, claim_hash) =
            poly34_claim_bytes_and_hash(p, q).map_err(|e| format!("poly34 claim: {e:?}"))?;
        let cert = encode_poly34_cert(&p.eval_34_probes());
        let vm_input = build_checker_vm_input(&claim_hash, &claim_bytes, &cert);
        pos_inputs.push(vm_input);
    }
    let mut neg_inputs = Vec::with_capacity(poly_neg.len());
    for (p, q) in &poly_neg {
        let (claim_bytes, claim_hash) =
            poly34_claim_bytes_and_hash(p, q).map_err(|e| format!("poly34 neg claim: {e:?}"))?;
        let cert = encode_poly34_cert(&p.eval_34_probes());
        let vm_input = build_checker_vm_input(&claim_hash, &claim_bytes, &cert);
        neg_inputs.push(vm_input);
    }

    let mut resolved_checkers = Vec::new();
    let mut checker_hashes = Vec::new();
    let mut checker_sound = true;
    let mut best_checker: Option<(u32, Hash, u64, u64)> = None;

    for reg in registered_wasm_checkers(core) {
        if let Some(resolved) = resolve_checker_by_hash(core, &reg.checker_hash) {
            resolved_checkers.push(ResolvedCheckerSummary {
                checker_id: resolved.checker_id,
                checker_hash: resolved.checker_hash,
                conditional_bridge: resolved.conditional_bridge,
            });
            checker_hashes.push(resolved.checker_hash);

            let Ok(wasm) = core.get_wasm(&resolved.checker_hash) else {
                continue;
            };
            let mut neg_fp = false;
            for neg_inp in &neg_inputs {
                if let Ok((VmOutcome::Ok(Some(Val::I32(1))), _)) =
                    run_checker_wasm(&wasm, neg_inp, K1_POLY34_DEFAULT_FUEL)
                {
                    neg_fp = true;
                    break;
                }
            }
            if neg_fp {
                checker_sound = false;
                continue;
            }
            let mut all_accept = true;
            let mut total_fuel = 0u64;
            for pos_inp in &pos_inputs {
                match run_checker_wasm(&wasm, pos_inp, K1_POLY34_DEFAULT_FUEL) {
                    Ok((VmOutcome::Ok(Some(Val::I32(1))), used)) => {
                        total_fuel = total_fuel.saturating_add(used);
                    }
                    _ => {
                        all_accept = false;
                        break;
                    }
                }
            }
            if all_accept {
                let mut wchk_total_bytes = wasm.len() as u64;
                for (p, q) in &poly_pos {
                    if let Ok((wchk, _)) =
                        build_poly34_wchk(resolved.checker_id, K1_POLY34_DEFAULT_FUEL, p, q)
                    {
                        wchk_total_bytes = wchk_total_bytes.saturating_add(wchk.len() as u64);
                    }
                }
                if best_checker.as_ref().is_none_or(|b| total_fuel < b.2) {
                    best_checker = Some((
                        resolved.checker_id,
                        resolved.checker_hash,
                        total_fuel,
                        wchk_total_bytes,
                    ));
                }
            }
        }
    }

    let (checker_solved, checker_check_fuel, checker_proof_ops, checker_code_bytes) =
        if let Some((_, _, total_fuel, total_bytes)) = best_checker {
            (poly_pos.len(), total_fuel, poly_pos.len() as u64, total_bytes)
        } else {
            let mut k0_core = Core::in_memory();
            let h = admit_prov_holw(&mut k0_core)
                .map_err(|e| format!("admit_prov_holw baseline: {e}"))?;
            let mut k0_ops = 0u64;
            let mut k0_bytes = 0u64;
            let mut solved = 0usize;
            for (p, q) in &poly_pos {
                let (holb, _, ops) = prove_poly34_agrees_k0_holb(&h, p, q)?;
                k0_ops = k0_ops.saturating_add(ops as u64);
                k0_bytes = k0_bytes.saturating_add(holb.len() as u64);
                solved += 1;
            }
            (solved, k0_ops.saturating_mul(64), k0_ops, k0_bytes)
        };

    let fam_checker = FamilyMeasurement {
        family: "checker_verify".to_owned(),
        score: if !checker_sound {
            0.0
        } else if poly_pos.is_empty() {
            1.0
        } else {
            checker_solved as f64 / poly_pos.len() as f64
        },
        solved: if checker_sound { checker_solved } else { 0 },
        total: poly_pos.len(),
        sound: checker_sound,
    };

    let reuse_goals = vec![
        ProofGoal::demand(
            "heldout_reuse_downstream",
            "rsi_submit",
            vec![0],
            downstream_benchmark_wrapping_i32_expr(),
            WrappingI32Expr::var(0),
        ),
        ProofGoal::demand(
            "heldout_reuse_nested",
            "rsi_submit",
            vec![0],
            WrappingI32Expr::i32_add(
                WrappingI32Expr::i32_mul(
                    WrappingI32Expr::i32_add(
                        WrappingI32Expr::var(0),
                        WrappingI32Expr::i32_xor(WrappingI32Expr::var(0), WrappingI32Expr::var(0)),
                    ),
                    WrappingI32Expr::constant(1),
                ),
                WrappingI32Expr::i32_sub(WrappingI32Expr::var(0), WrappingI32Expr::var(0)),
            ),
            WrappingI32Expr::var(0),
        ),
    ];
    let mut reuse_solved = 0usize;
    let mut reuse_ops = 0u64;
    for goal in &reuse_goals {
        if let ProofSearchOutcome::Proved(succ) = search_proof_levin(goal, &lib, budget) {
            reuse_solved += 1;
            reuse_ops = reuse_ops.saturating_add(succ.artifact.proof_op_count as u64);
        }
    }
    let fam_reuse = FamilyMeasurement {
        family: "proof_reuse".to_owned(),
        score: if reuse_goals.is_empty() {
            1.0
        } else {
            reuse_solved as f64 / reuse_goals.len() as f64
        },
        solved: reuse_solved,
        total: reuse_goals.len(),
        sound: true,
    };

    let metrics = SubmitMetrics {
        exec_fuel: wasm_exec_fuel,
        check_fuel: checker_check_fuel,
        proof_ops: arith_ops
            .saturating_add(reuse_ops)
            .saturating_add(checker_proof_ops),
        code_size: wasm_code_size.saturating_add(checker_code_bytes),
    };

    let mut thm_hashes: Vec<Hash> = core.entries().iter().map(|e| e.thm_hash).collect();
    thm_hashes.sort_unstable();
    thm_hashes.dedup();
    checker_hashes.sort_unstable();
    checker_hashes.dedup();
    let niches = collect_deductive_niches(core, &prob_thms);

    Ok(SuiteEvalOutcome {
        families: vec![fam_arith, fam_wasm, fam_checker, fam_reuse],
        metrics,
        resolved_checkers,
        active_checker: best_checker,
        active_worker,
        thm_hashes,
        checker_hashes,
        niches,
    })
}

fn find_novel_niche(
    niches: &[MapElitesNiche],
    baseline_niches: &BTreeSet<String>,
    new_thm_set: &BTreeSet<Hash>,
) -> Option<MapElitesNiche> {
    let mut candidates: Vec<MapElitesNiche> = niches
        .iter()
        .filter(|n| n.thm_hash.is_some_and(|h| new_thm_set.contains(&h)))
        .cloned()
        .collect();
    candidates.sort_by(|a, b| {
        a.head_symbol
            .cmp(&b.head_symbol)
            .then_with(|| a.term_depth_bucket.cmp(&b.term_depth_bucket))
            .then_with(|| a.binder_arity.cmp(&b.binder_arity))
            .then_with(|| a.thm_hash.cmp(&b.thm_hash))
    });
    for mut cand in candidates {
        if !baseline_niches.contains(&cand.key_string()) {
            cand.novel = true;
            return Some(cand);
        }
    }
    niches
        .iter()
        .find(|n| n.thm_hash.is_some_and(|h| new_thm_set.contains(&h)))
        .cloned()
}

pub fn run_rsi_submit(cfg: &RsiSubmitConfig) -> Result<SubmitVerdictReport, String> {
    let suite = RsiSuiteSpec::load(&cfg.suite)?;
    let band = default_calibrated_band_for(&suite.cost_model);

    let baseline = match &cfg.baseline_path {
        Some(path) => {
            let raw = fs::read_to_string(path)
                .map_err(|e| format!("failed to read baseline {}: {e}", path.display()))?;
            Some(SubmitBaselineSnapshot::from_json(&raw)?)
        }
        None => None,
    };

    let replayed = match Core::replay(&cfg.cas_dir) {
        Ok(c) => c,
        Err(e) => {
            let empty_core = Core::in_memory();
            let cold = evaluate_suite_on_core(&empty_core, &suite)?;
            let before = baseline.unwrap_or_else(|| SubmitBaselineSnapshot {
                suite: suite.name.clone(),
                per_family: cold.families.clone(),
                metrics: cold.metrics,
                thm_hashes: Vec::new(),
                checker_hashes: Vec::new(),
                niches: BTreeSet::new(),
                active_worker_hash: None,
            });
            let after_snap = SubmitBaselineSnapshot {
                suite: suite.name.clone(),
                per_family: Vec::new(),
                metrics: SubmitMetrics::default(),
                thm_hashes: Vec::new(),
                checker_hashes: Vec::new(),
                niches: BTreeSet::new(),
                active_worker_hash: None,
            };
            return Ok(evaluate_submit_verdict(SubmitEvaluationInput {
                suite: suite.name,
                cas_dir: cfg.cas_dir.clone(),
                requested_mode: cfg.mode,
                effective_mode: cfg.mode,
                genesis_replay: GenesisReplayStatus {
                    ok: false,
                    entries: 0,
                    wasm_modules: 0,
                    conditional_bridges: 0,
                    error: Some(format!("{e}")),
                },
                before_families: before.per_family,
                after_families: Vec::new(),
                before_metrics: before.metrics,
                after_metrics: SubmitMetrics::default(),
                map_elites_niche: None,
                godel_switch: GodelSwitchVerdict::skipped(
                    "skipped: genesis replay failed",
                    band.alpha_bps,
                ),
                new_thm_hashes: Vec::new(),
                cost_model: suite.cost_model.name,
                alpha_bps: band.alpha_bps,
                resolved_checkers: Vec::new(),
                after_snapshot: after_snap,
            }));
        }
    };

    run_rsi_submit_on_core(
        &replayed,
        cfg.cas_dir.clone(),
        &suite,
        baseline,
        cfg.mode,
        &band,
    )
}

pub fn run_rsi_submit_on_core(
    core: &Core,
    cas_dir: PathBuf,
    suite: &RsiSuiteSpec,
    baseline_opt: Option<SubmitBaselineSnapshot>,
    requested_mode: SubmitMode,
    band: &CalibratedErrorBand,
) -> Result<SubmitVerdictReport, String> {
    let conditional_bridges = core.conditional_checker_bridges().len();
    let genesis_replay = GenesisReplayStatus {
        ok: true,
        entries: core.entries().len(),
        wasm_modules: core.wasm_count(),
        conditional_bridges,
        error: None,
    };

    let before = match baseline_opt {
        Some(b) => b,
        None => {
            let cold_core = Core::in_memory();
            let cold = evaluate_suite_on_core(&cold_core, suite)?;
            SubmitBaselineSnapshot {
                suite: suite.name.clone(),
                per_family: cold.families,
                metrics: cold.metrics,
                thm_hashes: cold.thm_hashes,
                checker_hashes: cold.checker_hashes,
                niches: cold.niches.iter().map(MapElitesNiche::key_string).collect(),
                active_worker_hash: cold.active_worker.as_ref().map(|w| w.1),
            }
        }
    };

    let after = evaluate_suite_on_core(core, suite)?;

    let before_thms: BTreeSet<Hash> = before.thm_hashes.iter().copied().collect();
    let mut new_thm_hashes: Vec<Hash> = after
        .thm_hashes
        .iter()
        .copied()
        .filter(|h| !before_thms.contains(h))
        .collect();
    new_thm_hashes.sort_unstable();
    let new_thm_set: BTreeSet<Hash> = new_thm_hashes.iter().copied().collect();

    let before_checkers: BTreeSet<Hash> = before.checker_hashes.iter().copied().collect();
    let has_new_checker = after
        .checker_hashes
        .iter()
        .any(|h| !before_checkers.contains(h));
    let has_worker_upgrade = after
        .active_worker
        .as_ref()
        .is_some_and(|(parent, chash, _, _)| {
            parent.is_some()
                || before
                    .active_worker_hash
                    .is_some_and(|bh| bh != *chash)
        });
    let has_upgrade_artifact = has_new_checker || has_worker_upgrade;

    let effective_mode = match requested_mode {
        SubmitMode::Auto => {
            if has_upgrade_artifact {
                SubmitMode::Upgrade
            } else {
                SubmitMode::Lemma
            }
        }
        other => other,
    };

    let map_elites_niche = find_novel_niche(&after.niches, &before.niches, &new_thm_set);

    let godel_switch = if effective_mode == SubmitMode::Upgrade {
        run_real_godel_switch_check(core, suite, band, &before, &after, has_new_checker)
    } else {
        GodelSwitchVerdict::skipped(
            "not required for pure lemma/DefConst submission",
            band.alpha_bps,
        )
    };

    let after_snapshot = SubmitBaselineSnapshot {
        suite: suite.name.clone(),
        per_family: after.families.clone(),
        metrics: after.metrics,
        thm_hashes: after.thm_hashes,
        checker_hashes: after.checker_hashes,
        niches: after.niches.iter().map(MapElitesNiche::key_string).collect(),
        active_worker_hash: after.active_worker.as_ref().map(|w| w.1),
    };

    Ok(evaluate_submit_verdict(SubmitEvaluationInput {
        suite: suite.name.clone(),
        cas_dir,
        requested_mode,
        effective_mode,
        genesis_replay,
        before_families: before.per_family,
        after_families: after.families,
        before_metrics: before.metrics,
        after_metrics: after.metrics,
        map_elites_niche,
        godel_switch,
        new_thm_hashes,
        cost_model: suite.cost_model.name.clone(),
        alpha_bps: band.alpha_bps,
        resolved_checkers: after.resolved_checkers,
        after_snapshot,
    }))
}

fn run_real_godel_switch_check(
    core: &Core,
    suite: &RsiSuiteSpec,
    band: &CalibratedErrorBand,
    before: &SubmitBaselineSnapshot,
    after: &SuiteEvalOutcome,
    has_new_checker: bool,
) -> GodelSwitchVerdict {
    if has_new_checker {
        if let Some((cid, chash, cand_fuel, _)) = after.active_checker {
            let reg = resolve_checker_by_hash(core, &chash);
            let Ok(cand_wasm) = core.get_wasm(&chash) else {
                return GodelSwitchVerdict {
                    checked: true,
                    verified: false,
                    activated: false,
                    install_lower_bound: 0,
                    continue_upper_bound: 0,
                    alpha_bps: band.alpha_bps,
                    detail: "active checker wasm missing from CAS".to_owned(),
                };
            };
            let incumbent_wasm = reg
                .filter(|r| r.parent_checker_id != 0)
                .and_then(|r| resolve_checker_hash_by_id(core, r.parent_checker_id))
                .and_then(|ph| core.get_wasm(&ph).ok());

            let inc_fuel = if let Some(ref inc_bytes) = incumbent_wasm {
                let (poly_pos, _) =
                    generate_heldout_poly34_cases(suite.poly_seed, suite.poly_claim_count);
                let mut f_sum = 0u64;
                for (p, q) in &poly_pos {
                    if let Ok((cb, ch)) = poly34_claim_bytes_and_hash(p, q) {
                        let inp =
                            build_checker_vm_input(&ch, &cb, &encode_poly34_cert(&p.eval_34_probes()));
                        if let Ok((_, used)) =
                            run_checker_wasm(inc_bytes, &inp, K1_POLY34_DEFAULT_FUEL)
                        {
                            f_sum = f_sum.saturating_add(used);
                        }
                    }
                }
                f_sum.max(before.metrics.check_fuel).max(1)
            } else {
                before.metrics.check_fuel.max(1)
            };

            return verify_upgrade_godel_switch_opt(
                incumbent_wasm.as_deref(),
                &cand_wasm,
                inc_fuel,
                cand_fuel.max(1),
                suite.poly_claim_count as u64,
                1_000,
                500,
                suite.horizon_fuel.max(inc_fuel.saturating_mul(64)),
                &suite.cost_model,
                band,
                &format!("checker_k{cid}"),
            );
        }
    }

    if let Some((parent_hash, _cand_hash, cand_wasm, cand_cost)) = &after.active_worker {
        let inc_wasm = parent_hash
            .and_then(|ph| core.get_wasm(&ph).ok())
            .or_else(|| {
                before
                    .active_worker_hash
                    .and_then(|bh| core.get_wasm(&bh).ok())
            })
            .or_else(|| cold_baseline_prog2_wasm().ok());

        if let Some(ref inc_bytes) = inc_wasm {
            if let Ok((_, _, inc_cost, _)) = score_prog2_wasm_on_heldout(inc_bytes, &suite.cost_model)
            {
                return verify_upgrade_godel_switch_opt(
                    Some(inc_bytes),
                    cand_wasm,
                    inc_cost.max(1),
                    (*cand_cost).max(1),
                    held_out_pairs().len() as u64,
                    500,
                    250,
                    suite.horizon_fuel.max(inc_cost.saturating_mul(64)),
                    &suite.cost_model,
                    band,
                    "worker_upgrade",
                );
            }
        }
    }

    GodelSwitchVerdict {
        checked: true,
        verified: false,
        activated: false,
        install_lower_bound: 0,
        continue_upper_bound: 0,
        alpha_bps: band.alpha_bps,
        detail: "no upgraded checker or worker module found in CAS for GodelSwitch verification"
            .to_owned(),
    }
}

pub fn parse_hex_hash_arg(hex: &str, flag: &str) -> Result<Hash, String> {
    from_hex(hex.trim()).ok_or_else(|| format!("invalid 64-hex SHA-256 for {flag}: `{hex}`"))
}
