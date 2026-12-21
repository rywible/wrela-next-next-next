//! Second, non-e-graph archive producer: deterministic algebraic term-rewriting
//! normalizer that reuses admitted `archive/theories` theorems via `ProofOp::RefThm`
//! alongside the PR-18 e-graph producer (PR-19).
//!
//! Contains zero e-graph, union-find, or hash-consing structures.

use std::collections::BTreeMap;
use std::time::Instant;

use archive_policy::{
    CandidateFamily, ExecutionFuelCost, ProofGenCost, ProofReplayCost, ProofReuseDelta,
    ProofVsExecutionAccounting,
};
use archive_provers::{
    admit_wrapping_i32_theory_library, benchmark_composite_wrapping_i32_expr,
    AdmittedTheoryLibrary,
};
use holw_core::core::Core;
use holw_core::hol::HolArena;
use holw_core::holb::decode_holb;
use holw_core::relation::Relationship;
use holw_core::sha256::Hash;
use holw_core::wasm_axioms::SymbolicAluOp;
use wrela_lower::{
    extract_wrapping_i32_machine_spec, lower_wrapping_i32_expr,
    validate_emitted_wrapping_i32_bytes, DEFAULT_WRAPPING_I32_FUEL, DEFAULT_WRAPPING_I32_PROBES,
};

use crate::producer::{OptimizerProducer, ProducedPlan, ProducerContext, ProducerOutput};
use crate::strategy::{RecipeId, RecipeVersion, RECIPE_SEMVER};
use crate::wrapping_i32::{
    optimize_wrapping_i32, prove_extracted_rewrite, ArithDomain, ExprChild, ExtractedRewrite,
    PriorLemmaSpec, ProverBudget, ProverOutcome, RewriteDirection, RewriteRule, RewriteStep,
    WrappingI32CostModel, WrappingI32Expr,
};

/// Converts an `AdmittedTheoryLibrary` into `PriorLemmaSpec`s consumable by BOTH
/// the PR-18 e-graph producer and the PR-19 algebraic normalizer producer.
pub fn prior_lemmas_from_theory_library(lib: &AdmittedTheoryLibrary) -> Vec<PriorLemmaSpec> {
    lib.rules
        .iter()
        .map(|r| PriorLemmaSpec {
            thm_hash: r.thm_hash,
            lhs_pattern: r.lhs_pattern.clone(),
            rhs_pattern: r.rhs_pattern.clone(),
            binders: r.binders.clone(),
        })
        .collect()
}

/// Non-e-graph deterministic algebraic normalizer producer for exact wrapping-`i32`
/// expressions.
///
/// Strategy:
/// 1. Outermost-first theory-lemma matching (preferring larger admitted theory rule
///    patterns so composite subtrees collapse in a single `ProofOp::RefThm` step).
/// 2. Bottom-up primitive `AluIdentity` and `AluConstFold` reduction whenever no
///    registered theory lemma applies, looping back to step 1 until normal form.
#[derive(Debug, Clone)]
pub struct AlgebraicNormalizerProducer {
    pub prior_lemmas: Vec<PriorLemmaSpec>,
    pub max_steps: usize,
}

impl Default for AlgebraicNormalizerProducer {
    fn default() -> Self {
        Self {
            prior_lemmas: Vec::new(),
            max_steps: 256,
        }
    }
}

impl AlgebraicNormalizerProducer {
    pub fn new(prior_lemmas: Vec<PriorLemmaSpec>) -> Self {
        let mut sorted = prior_lemmas;
        // Prefer larger composite theory rules first so multi-op patterns collapse via one RefThm.
        sorted.sort_by(|a, b| {
            b.lhs_pattern
                .node_count()
                .cmp(&a.lhs_pattern.node_count())
                .then_with(|| a.thm_hash.cmp(&b.thm_hash))
        });
        Self {
            prior_lemmas: sorted,
            max_steps: 256,
        }
    }

    pub fn from_theory_library(lib: &AdmittedTheoryLibrary) -> Self {
        Self::new(prior_lemmas_from_theory_library(lib))
    }

    pub fn with_max_steps(mut self, max_steps: usize) -> Self {
        self.max_steps = max_steps;
        self
    }

    /// Normalizes a wrapping-`i32` expression without any e-graph, returning an
    /// explicit step-by-step `ExtractedRewrite` verifiable by `prove_extracted_rewrite`.
    pub fn normalize_wrapping_i32(
        &self,
        expr: &WrappingI32Expr,
        binders: &[u32],
        domain: ArithDomain,
    ) -> Result<ExtractedRewrite, String> {
        if domain != ArithDomain::ExactWrappingI32 {
            return Err(format!(
                "AlgebraicNormalizerProducer refuses non-exact domain {:?} (Q16/epsilon-approx contracts are strictly separated)",
                domain
            ));
        }
        expr.check_well_formed(binders)?;

        let mut cur = expr.clone();
        let mut steps: Vec<RewriteStep> = Vec::new();

        for _ in 0..self.max_steps {
            // Phase 1: Outermost-first match against admitted theory lemmas (`RefThm`).
            if let Some((path, rule, replacement)) =
                find_outermost_lemma_step(&cur, &self.prior_lemmas)
            {
                let next = cur.replace_at(&path, &replacement)?;
                if next != cur {
                    steps.push(RewriteStep {
                        path,
                        rule,
                        after: next.clone(),
                    });
                    cur = next;
                    continue;
                }
            }

            // Phase 2: Bottom-up primitive `AluIdentity` / `AluConstFold` step.
            if let Some((path, rule, replacement)) = find_bottom_up_primitive_step(&cur) {
                let next = cur.replace_at(&path, &replacement)?;
                if next != cur {
                    steps.push(RewriteStep {
                        path,
                        rule,
                        after: next.clone(),
                    });
                    cur = next;
                    continue;
                }
            }

            break;
        }

        Ok(ExtractedRewrite {
            domain,
            binders: binders.to_vec(),
            original: expr.clone(),
            extracted: cur,
            steps,
        })
    }
}

fn match_pattern_exact(
    pat: &WrappingI32Expr,
    target: &WrappingI32Expr,
    env: &mut BTreeMap<u32, WrappingI32Expr>,
) -> bool {
    match pat {
        WrappingI32Expr::Var(v) => match env.get(v) {
            Some(prev) => prev == target,
            None => {
                env.insert(*v, target.clone());
                true
            }
        },
        WrappingI32Expr::Const(c) => matches!(target, WrappingI32Expr::Const(tc) if tc == c),
        WrappingI32Expr::BinOp { op, lhs, rhs } => match target {
            WrappingI32Expr::BinOp {
                op: top,
                lhs: tl,
                rhs: tr,
            } if top == op => {
                match_pattern_exact(lhs, tl, env) && match_pattern_exact(rhs, tr, env)
            }
            _ => false,
        },
        WrappingI32Expr::UnaryEqz(a) => match target {
            WrappingI32Expr::UnaryEqz(ta) => match_pattern_exact(a, ta, env),
            _ => false,
        },
    }
}

fn find_outermost_lemma_step(
    root: &WrappingI32Expr,
    lemmas: &[PriorLemmaSpec],
) -> Option<(Vec<ExprChild>, RewriteRule, WrappingI32Expr)> {
    fn rec(
        node: &WrappingI32Expr,
        lemmas: &[PriorLemmaSpec],
        path: &mut Vec<ExprChild>,
    ) -> Option<(Vec<ExprChild>, RewriteRule, WrappingI32Expr)> {
        for lemma in lemmas {
            let mut env = BTreeMap::new();
            if match_pattern_exact(&lemma.lhs_pattern, node, &mut env) {
                let replacement = lemma.rhs_pattern.substitute(&env);
                if &replacement != node {
                    return Some((
                        path.clone(),
                        RewriteRule::PriorLemma {
                            thm_hash: lemma.thm_hash,
                            lhs_pattern: lemma.lhs_pattern.clone(),
                            rhs_pattern: lemma.rhs_pattern.clone(),
                            binders: lemma.binders.clone(),
                            direction: RewriteDirection::Forward,
                        },
                        replacement,
                    ));
                }
            }
        }
        match node {
            WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => None,
            WrappingI32Expr::UnaryEqz(arg) => {
                path.push(ExprChild::UnaryArg);
                let res = rec(arg, lemmas, path);
                path.pop();
                res
            }
            WrappingI32Expr::BinOp { lhs, rhs, .. } => {
                path.push(ExprChild::Lhs);
                if let Some(hit) = rec(lhs, lemmas, path) {
                    path.pop();
                    return Some(hit);
                }
                path.pop();
                path.push(ExprChild::Rhs);
                let res = rec(rhs, lemmas, path);
                path.pop();
                res
            }
        }
    }

    let mut path = Vec::new();
    rec(root, lemmas, &mut path)
}

fn match_primitive_node(node: &WrappingI32Expr) -> Option<(RewriteRule, WrappingI32Expr)> {
    match node {
        WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => None,
        WrappingI32Expr::UnaryEqz(arg) => match arg.as_ref() {
            WrappingI32Expr::Const(v) => Some((
                RewriteRule::AluConstFold {
                    op: SymbolicAluOp::I32Eqz,
                    a: *v,
                    b: 0,
                    direction: RewriteDirection::Forward,
                },
                WrappingI32Expr::Const(SymbolicAluOp::I32Eqz.eval(*v, 0)),
            )),
            _ => None,
        },
        WrappingI32Expr::BinOp { op, lhs, rhs } => {
            // 1. Exact constant folding
            if let (WrappingI32Expr::Const(a), WrappingI32Expr::Const(b)) =
                (lhs.as_ref(), rhs.as_ref())
            {
                return Some((
                    RewriteRule::AluConstFold {
                        op: *op,
                        a: *a,
                        b: *b,
                        direction: RewriteDirection::Forward,
                    },
                    WrappingI32Expr::Const(op.eval(*a, *b)),
                ));
            }
            // 2. Foundational `AluIdentity` reductions
            match op {
                SymbolicAluOp::I32Add | SymbolicAluOp::I32Shl | SymbolicAluOp::I32ShrU => {
                    if matches!(rhs.as_ref(), WrappingI32Expr::Const(0)) {
                        return Some((
                            RewriteRule::AluIdentity {
                                op: *op,
                                direction: RewriteDirection::Forward,
                            },
                            (**lhs).clone(),
                        ));
                    }
                }
                SymbolicAluOp::I32Mul => {
                    if matches!(rhs.as_ref(), WrappingI32Expr::Const(1)) {
                        return Some((
                            RewriteRule::AluIdentity {
                                op: SymbolicAluOp::I32Mul,
                                direction: RewriteDirection::Forward,
                            },
                            (**lhs).clone(),
                        ));
                    }
                }
                SymbolicAluOp::I32Sub | SymbolicAluOp::I32Xor => {
                    if lhs == rhs {
                        return Some((
                            RewriteRule::AluIdentity {
                                op: *op,
                                direction: RewriteDirection::Forward,
                            },
                            WrappingI32Expr::Const(0),
                        ));
                    }
                }
                SymbolicAluOp::I32And | SymbolicAluOp::I32Or => {
                    if lhs == rhs {
                        return Some((
                            RewriteRule::AluIdentity {
                                op: *op,
                                direction: RewriteDirection::Forward,
                            },
                            (**lhs).clone(),
                        ));
                    }
                }
                SymbolicAluOp::I32Eq => {
                    if lhs == rhs {
                        return Some((
                            RewriteRule::AluIdentity {
                                op: SymbolicAluOp::I32Eq,
                                direction: RewriteDirection::Forward,
                            },
                            WrappingI32Expr::Const(1),
                        ));
                    }
                    if matches!(rhs.as_ref(), WrappingI32Expr::Const(0)) {
                        return Some((
                            RewriteRule::AluIdentity {
                                op: SymbolicAluOp::I32Eqz,
                                direction: RewriteDirection::Backward,
                            },
                            WrappingI32Expr::i32_eqz((**lhs).clone()),
                        ));
                    }
                }
                SymbolicAluOp::I32LeS | SymbolicAluOp::I32GeU => {
                    if lhs == rhs {
                        return Some((
                            RewriteRule::AluIdentity {
                                op: *op,
                                direction: RewriteDirection::Forward,
                            },
                            WrappingI32Expr::Const(1),
                        ));
                    }
                }
                SymbolicAluOp::I32Ne | SymbolicAluOp::I32LtU => {
                    if lhs == rhs {
                        return Some((
                            RewriteRule::AluIdentity {
                                op: *op,
                                direction: RewriteDirection::Forward,
                            },
                            WrappingI32Expr::Const(0),
                        ));
                    }
                }
                SymbolicAluOp::I32Eqz => {}
            }
            None
        }
    }
}

fn find_bottom_up_primitive_step(
    root: &WrappingI32Expr,
) -> Option<(Vec<ExprChild>, RewriteRule, WrappingI32Expr)> {
    fn rec(
        node: &WrappingI32Expr,
        path: &mut Vec<ExprChild>,
    ) -> Option<(Vec<ExprChild>, RewriteRule, WrappingI32Expr)> {
        match node {
            WrappingI32Expr::Var(_) | WrappingI32Expr::Const(_) => return None,
            WrappingI32Expr::UnaryEqz(arg) => {
                path.push(ExprChild::UnaryArg);
                if let Some(hit) = rec(arg, path) {
                    path.pop();
                    return Some(hit);
                }
                path.pop();
            }
            WrappingI32Expr::BinOp { lhs, rhs, .. } => {
                path.push(ExprChild::Lhs);
                if let Some(hit) = rec(lhs, path) {
                    path.pop();
                    return Some(hit);
                }
                path.pop();
                path.push(ExprChild::Rhs);
                if let Some(hit) = rec(rhs, path) {
                    path.pop();
                    return Some(hit);
                }
                path.pop();
            }
        }
        match_primitive_node(node).map(|(rule, repl)| (path.clone(), rule, repl))
    }

    let mut path = Vec::new();
    rec(root, &mut path)
}

impl OptimizerProducer for AlgebraicNormalizerProducer {
    fn name(&self) -> &'static str {
        "algebraic_normalizer"
    }

    fn recipe_version(&self) -> RecipeVersion {
        RecipeVersion {
            recipe_id: RecipeId::EGraphExact,
            producer_name: "algebraic_normalizer".to_owned(),
            semver: RECIPE_SEMVER.to_owned(),
            strategy_module_hash: None,
        }
    }

    fn produce(&self, ctx: &ProducerContext<'_>) -> Result<ProducerOutput, String> {
        let machine = ctx.machine;
        let Ok(spec) = extract_wrapping_i32_machine_spec(machine) else {
            return Ok(ProducerOutput::default());
        };
        let base_plan = lower_wrapping_i32_expr(
            format!("{}_baseline", machine.name.to_lowercase()),
            &spec.expr,
            &spec.binders,
        )
        .map_err(|e| e.to_string())?;
        let norm_name = format!("{}_normalized", machine.name.to_lowercase());
        let rw =
            self.normalize_wrapping_i32(&spec.expr, &spec.binders, ArithDomain::ExactWrappingI32)?;
        let mut plans = Vec::new();
        let mut rejected = Vec::new();

        match prove_extracted_rewrite(&rw, ProverBudget::default()) {
            ProverOutcome::Proved(_) => {
                let norm_plan = lower_wrapping_i32_expr(&norm_name, &rw.extracted, &rw.binders)
                    .map_err(|e| e.to_string())?;
                match validate_emitted_wrapping_i32_bytes(
                    &base_plan.wasm,
                    &norm_plan.wasm,
                    &rw.original,
                    &rw.extracted,
                    &DEFAULT_WRAPPING_I32_PROBES,
                    DEFAULT_WRAPPING_I32_FUEL,
                ) {
                    Ok(_) => {
                        let inputs: Vec<Vec<u8>> = DEFAULT_WRAPPING_I32_PROBES
                            .iter()
                            .map(|x| x.to_le_bytes().to_vec())
                            .collect();
                        plans.push(ProducedPlan {
                            id: norm_name,
                            family: CandidateFamily::AlgebraicRules,
                            recipe: self.recipe_version(),
                            wasm: norm_plan.wasm,
                            inputs,
                        });
                    }
                    Err(err) => rejected.push((norm_name, err.to_string())),
                }
            }
            ProverOutcome::Unknown(reason) => {
                rejected.push((norm_name, format!("symbolic prover unknown: {reason}")));
            }
            ProverOutcome::Timeout => {
                rejected.push((norm_name, "symbolic prover timeout".to_owned()));
            }
        }

        Ok(ProducerOutput {
            fuel_cap: DEFAULT_WRAPPING_I32_FUEL,
            plans,
            rewrites: Vec::new(),
            rejected,
        })
    }
}

// ============================================================================
// PR-19 Inline vs `RefThm` Benchmark (ProofOp Count, `.holb` Bytes, Replay ms)
// ============================================================================

/// Timing and size metrics for one mode (inline or `RefThm`-reusing) of the PR-19 benchmark.
#[derive(Debug, Clone)]
pub struct RewriteBenchMetrics {
    pub producer: String,
    pub thm_hash: Hash,
    pub proof_op_count: usize,
    pub holb_bytes: usize,
    pub ref_thm_count: usize,
    pub replay_samples_ms: Vec<f64>,
    pub replay_median_ms: f64,
    pub replay_min_ms: f64,
    pub replay_max_ms: f64,
    pub accounting: ProofVsExecutionAccounting,
}

/// Complete comparison of inline derivation versus `RefThm` reuse across both
/// distinct archive producers on the PR-19 composite wrapping-`i32` benchmark.
#[derive(Debug, Clone)]
pub struct RefThmBenchmarkReport {
    pub runs: usize,
    pub original_nodes: usize,
    pub extracted_nodes: usize,
    pub baseline_detvm_fuel: u64,
    pub extracted_detvm_fuel: u64,
    pub inline: RewriteBenchMetrics,
    pub normalizer_ref_thm: RewriteBenchMetrics,
    pub egraph_ref_thm: RewriteBenchMetrics,
    pub normalizer_delta: ProofReuseDelta,
    pub egraph_delta: ProofReuseDelta,
}

fn summarize_samples(samples: &[f64]) -> (f64, f64, f64) {
    let mut sorted = samples.to_vec();
    sorted.sort_by(|a, b| a.total_cmp(b));
    let median = sorted[sorted.len() / 2];
    let min = sorted[0];
    let max = *sorted.last().expect("non-empty samples");
    (median, min, max)
}

fn bench_verify_holb_in_prepared_core(
    base_with_theory: bool,
    holb: &[u8],
    runs: usize,
) -> Result<(Hash, usize, Vec<f64>), String> {
    let mut samples = Vec::with_capacity(runs);
    let mut last_hash = [0u8; 32];
    // Decode once to verify exact ProofOp count.
    let decoded_ops = {
        let mut a = HolArena::new();
        let ops = decode_holb(&mut a, holb).map_err(|e| format!("decode_holb: {e:?}"))?;
        ops.len()
    };

    for _ in 0..runs {
        let mut core = Core::in_memory();
        if base_with_theory {
            let _ = admit_wrapping_i32_theory_library(&mut core)
                .map_err(|e| format!("admit theory: {e}"))?;
        }
        let t0 = Instant::now();
        let entry = core
            .admit(holb, Relationship::Theorem)
            .map_err(|e| format!("Core::admit benchmark proof: {e}"))?;
        let dt_ms = t0.elapsed().as_secs_f64() * 1000.0;
        last_hash = entry.thm_hash;
        samples.push(dt_ms);
    }

    Ok((last_hash, decoded_ops, samples))
}

/// Runs the PR-19 `RefThm`-vs-inline benchmark over `runs` iterations (minimum 5).
///
/// Fails if `RefThm` reuse does not strictly reduce BOTH replay `ProofOp` count
/// AND `.holb` byte size compared to inlining on the same benchmark goal theorem.
pub fn run_ref_thm_vs_inline_benchmark(runs: usize) -> Result<RefThmBenchmarkReport, String> {
    let runs = runs.max(5);
    let expr = benchmark_composite_wrapping_i32_expr();
    let binders = [0u32];

    // Measure DetVm execution fuel separately on baseline vs lowered extracted `.wasm`.
    let base_plan = lower_wrapping_i32_expr("pr19_bench_base", &expr, &binders)
        .map_err(|e| e.to_string())?;
    let opt_plan = lower_wrapping_i32_expr("pr19_bench_opt", &WrappingI32Expr::var(0), &binders)
        .map_err(|e| e.to_string())?;
    let validation = validate_emitted_wrapping_i32_bytes(
        &base_plan.wasm,
        &opt_plan.wasm,
        &expr,
        &WrappingI32Expr::var(0),
        &DEFAULT_WRAPPING_I32_PROBES,
        DEFAULT_WRAPPING_I32_FUEL,
    )
    .map_err(|e| e.to_string())?;
    let exec_cost = ExecutionFuelCost {
        detvm_exec_fuel: validation.extracted_max_fuel,
        peak_exec_fuel: validation.extracted_max_fuel,
        wasm_bytes: opt_plan.code_size as u64,
    };

    // Admit theory library once to obtain canonical theorem hashes.
    let mut setup_core = Core::in_memory();
    let lib = admit_wrapping_i32_theory_library(&mut setup_core)
        .map_err(|e| format!("admit theory lib: {e}"))?;
    let lemmas = prior_lemmas_from_theory_library(&lib);

    // 1. Inline derivation (no prior theory lemmas!)
    let t_in = Instant::now();
    let inline_rw = AlgebraicNormalizerProducer::default().normalize_wrapping_i32(
        &expr,
        &binders,
        ArithDomain::ExactWrappingI32,
    )?;
    let ProverOutcome::Proved(inline_art) =
        prove_extracted_rewrite(&inline_rw, ProverBudget::default())
    else {
        return Err("inline benchmark rewrite failed to prove".to_owned());
    };
    let inline_gen_ns = t_in.elapsed().as_nanos().min(u64::MAX as u128) as u64;
    let (inline_hash, inline_ops, inline_samples) =
        bench_verify_holb_in_prepared_core(false, &inline_art.holb, runs)?;
    assert_eq!(inline_hash, inline_art.expected_thm_hash);
    assert_eq!(inline_ops, inline_art.proof_op_count);
    let (in_med, in_min, in_max) = summarize_samples(&inline_samples);
    let inline_acc = ProofVsExecutionAccounting {
        producer: "normalizer_inline".to_owned(),
        subject_hash: inline_hash,
        proof_gen: ProofGenCost {
            cert_prod_ops: inline_ops as u64,
            cert_prod_ns: inline_gen_ns,
            ref_thm_count: 0,
        },
        proof_replay: ProofReplayCost {
            replay_proof_ops: inline_ops as u64,
            holb_bytes: inline_art.holb.len() as u64,
            replay_ns: (in_med * 1_000_000.0) as u64,
            reused_existing_entry: false,
        },
        execution: exec_cost,
    };

    // 2. Non-e-graph AlgebraicNormalizerProducer reusing admitted theory via `RefThm`
    let t_norm = Instant::now();
    let norm_rw = AlgebraicNormalizerProducer::from_theory_library(&lib).normalize_wrapping_i32(
        &expr,
        &binders,
        ArithDomain::ExactWrappingI32,
    )?;
    let ProverOutcome::Proved(norm_art) =
        prove_extracted_rewrite(&norm_rw, ProverBudget::default())
    else {
        return Err("normalizer RefThm benchmark rewrite failed to prove".to_owned());
    };
    let norm_gen_ns = t_norm.elapsed().as_nanos().min(u64::MAX as u128) as u64;
    let (norm_hash, norm_ops, norm_samples) =
        bench_verify_holb_in_prepared_core(true, &norm_art.holb, runs)?;
    if norm_hash != inline_hash {
        return Err("normalizer RefThm theorem hash diverged from inline theorem hash".to_owned());
    }
    let (norm_med, norm_min, norm_max) = summarize_samples(&norm_samples);
    let norm_acc = ProofVsExecutionAccounting {
        producer: "algebraic_normalizer_ref_thm".to_owned(),
        subject_hash: norm_hash,
        proof_gen: ProofGenCost {
            cert_prod_ops: norm_ops as u64,
            cert_prod_ns: norm_gen_ns,
            ref_thm_count: norm_art.used_prior_lemmas.len() as u64,
        },
        proof_replay: ProofReplayCost {
            replay_proof_ops: norm_ops as u64,
            holb_bytes: norm_art.holb.len() as u64,
            replay_ns: (norm_med * 1_000_000.0) as u64,
            reused_existing_entry: false,
        },
        execution: exec_cost,
    };

    // 3. E-graph producer (`WrappingI32EGraph`) reusing the SAME admitted theory via `RefThm`
    let t_eg = Instant::now();
    let eg_rw = optimize_wrapping_i32(
        &expr,
        &binders,
        ArithDomain::ExactWrappingI32,
        &lemmas,
        &WrappingI32CostModel::default(),
        16,
        8_000,
    )?;
    let ProverOutcome::Proved(eg_art) = prove_extracted_rewrite(&eg_rw, ProverBudget::default())
    else {
        return Err("e-graph RefThm benchmark rewrite failed to prove".to_owned());
    };
    let eg_gen_ns = t_eg.elapsed().as_nanos().min(u64::MAX as u128) as u64;
    let (eg_hash, eg_ops, eg_samples) =
        bench_verify_holb_in_prepared_core(true, &eg_art.holb, runs)?;
    if eg_hash != inline_hash {
        return Err("e-graph RefThm theorem hash diverged from inline theorem hash".to_owned());
    }
    let (eg_med, eg_min, eg_max) = summarize_samples(&eg_samples);
    let eg_acc = ProofVsExecutionAccounting {
        producer: "egraph_ref_thm".to_owned(),
        subject_hash: eg_hash,
        proof_gen: ProofGenCost {
            cert_prod_ops: eg_ops as u64,
            cert_prod_ns: eg_gen_ns,
            ref_thm_count: eg_art.used_prior_lemmas.len() as u64,
        },
        proof_replay: ProofReplayCost {
            replay_proof_ops: eg_ops as u64,
            holb_bytes: eg_art.holb.len() as u64,
            replay_ns: (eg_med * 1_000_000.0) as u64,
            reused_existing_entry: false,
        },
        execution: exec_cost,
    };

    let normalizer_delta = ProofReuseDelta::compare(&inline_acc, &norm_acc);
    let egraph_delta = ProofReuseDelta::compare(&inline_acc, &eg_acc);

    if !normalizer_delta.strictly_reduces_replay_ops()
        || !normalizer_delta.strictly_reduces_holb_bytes()
    {
        return Err(format!(
            "FAIL GATE: normalizer RefThm reuse did not strictly reduce ProofOps ({norm_ops} vs {inline_ops}) and .holb bytes ({} vs {})",
            norm_art.holb.len(),
            inline_art.holb.len()
        ));
    }
    if !egraph_delta.strictly_reduces_replay_ops() || !egraph_delta.strictly_reduces_holb_bytes() {
        return Err(format!(
            "FAIL GATE: e-graph RefThm reuse did not strictly reduce ProofOps ({eg_ops} vs {inline_ops}) and .holb bytes ({} vs {})",
            eg_art.holb.len(),
            inline_art.holb.len()
        ));
    }

    Ok(RefThmBenchmarkReport {
        runs,
        original_nodes: expr.node_count(),
        extracted_nodes: norm_rw.extracted.node_count(),
        baseline_detvm_fuel: validation.baseline_max_fuel,
        extracted_detvm_fuel: validation.extracted_max_fuel,
        inline: RewriteBenchMetrics {
            producer: "normalizer_inline".to_owned(),
            thm_hash: inline_hash,
            proof_op_count: inline_ops,
            holb_bytes: inline_art.holb.len(),
            ref_thm_count: 0,
            replay_samples_ms: inline_samples,
            replay_median_ms: in_med,
            replay_min_ms: in_min,
            replay_max_ms: in_max,
            accounting: inline_acc,
        },
        normalizer_ref_thm: RewriteBenchMetrics {
            producer: "algebraic_normalizer_ref_thm".to_owned(),
            thm_hash: norm_hash,
            proof_op_count: norm_ops,
            holb_bytes: norm_art.holb.len(),
            ref_thm_count: norm_art.used_prior_lemmas.len(),
            replay_samples_ms: norm_samples,
            replay_median_ms: norm_med,
            replay_min_ms: norm_min,
            replay_max_ms: norm_max,
            accounting: norm_acc,
        },
        egraph_ref_thm: RewriteBenchMetrics {
            producer: "egraph_ref_thm".to_owned(),
            thm_hash: eg_hash,
            proof_op_count: eg_ops,
            holb_bytes: eg_art.holb.len(),
            ref_thm_count: eg_art.used_prior_lemmas.len(),
            replay_samples_ms: eg_samples,
            replay_median_ms: eg_med,
            replay_min_ms: eg_min,
            replay_max_ms: eg_max,
            accounting: eg_acc,
        },
        normalizer_delta,
        egraph_delta,
    })
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use archive_policy::{CostModel, ExecutionFuelCost};
    use archive_provers::{
        admit_wrapping_i32_theory_library, benchmark_composite_wrapping_i32_expr,
        discover_admitted_theory_library, prove_and_admit_rewrite_with_reuse,
    };
    use holw_core::core::{Core, CoreError};
    use holw_core::hol::{HolArena, ProofOp};
    use holw_core::holb::decode_holb;
    use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
    use holw_core::sha256::Hash;
    use wrela_ir::compile_wrela_file;

    use crate::producer::{OptimizerProducer, ProducerContext};
    use crate::wrapping_i32::{
        optimize_wrapping_i32, ArithDomain, ProverBudget, WrappingI32CostModel, WrappingI32Expr,
    };

    use super::{
        prior_lemmas_from_theory_library, run_ref_thm_vs_inline_benchmark,
        AlgebraicNormalizerProducer,
    };

    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_cas(tag: &str) -> PathBuf {
        let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_opt_pr19_{tag}_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        dir
    }

    #[test]
    fn two_distinct_producers_reuse_admitted_theory_via_ref_thm_in_separate_and_shared_stores() {
        let goal_expr = benchmark_composite_wrapping_i32_expr();
        let binders = [0u32];
        let exec_cost = ExecutionFuelCost {
            detvm_exec_fuel: 2,
            peak_exec_fuel: 2,
            wasm_bytes: 34,
        };

        // ---- Part A: Separate clean CAS stores ----
        let dir_egraph = temp_cas("separate_egraph");
        let dir_norm = temp_cas("separate_normalizer");

        let mut core_egraph = Core::open(&dir_egraph).expect("open egraph cas");
        let lib_egraph = admit_wrapping_i32_theory_library(&mut core_egraph)
            .expect("admit theory in egraph cas");
        let lemmas_egraph = prior_lemmas_from_theory_library(&lib_egraph);

        let mut core_norm = Core::open(&dir_norm).expect("open normalizer cas");
        let lib_norm = admit_wrapping_i32_theory_library(&mut core_norm)
            .expect("admit theory in normalizer cas");
        assert_eq!(lib_egraph.rule_hashes(), lib_norm.rule_hashes());

        // Producer 1: PR-18 e-graph producer
        let rw_egraph = optimize_wrapping_i32(
            &goal_expr,
            &binders,
            ArithDomain::ExactWrappingI32,
            &lemmas_egraph,
            &WrappingI32CostModel::default(),
            16,
            8_000,
        )
        .expect("egraph optimize");
        assert_eq!(rw_egraph.extracted, WrappingI32Expr::var(0));
        let res_egraph = prove_and_admit_rewrite_with_reuse(
            &mut core_egraph,
            "egraph_producer",
            &rw_egraph,
            ProverBudget::default(),
            exec_cost,
        )
        .expect("egraph prove & admit");
        assert!(!res_egraph.reused_existing_entry);

        // Producer 2: PR-19 non-e-graph algebraic normalizer producer
        let normalizer = AlgebraicNormalizerProducer::from_theory_library(&lib_norm);
        let rw_norm = normalizer
            .normalize_wrapping_i32(&goal_expr, &binders, ArithDomain::ExactWrappingI32)
            .expect("normalizer optimize");
        assert_eq!(rw_norm.extracted, WrappingI32Expr::var(0));
        let res_norm = prove_and_admit_rewrite_with_reuse(
            &mut core_norm,
            "algebraic_normalizer_producer",
            &rw_norm,
            ProverBudget::default(),
            exec_cost,
        )
        .expect("normalizer prove & admit");
        assert!(!res_norm.reused_existing_entry);

        // Both producers prove the EXACT SAME canonical theorem hash!
        assert_eq!(res_egraph.entry.thm_hash, res_norm.entry.thm_hash);
        // Both reuse the SAME admitted theory theorems via `ProofOp::RefThm`!
        let wrap_hash = lib_egraph.find_rule("wrap_identity_5").unwrap().thm_hash;
        let zero_hash = lib_egraph.find_rule("zero_noise_elim").unwrap().thm_hash;
        let one_hash = lib_egraph.find_rule("one_unit_elim").unwrap().thm_hash;
        for h in [wrap_hash, zero_hash, one_hash] {
            assert!(
                res_egraph.entry.used_thms.contains(&h),
                "egraph proof must cite theory theorem via RefThm"
            );
            assert!(
                res_norm.entry.used_thms.contains(&h),
                "normalizer proof must cite the SAME theory theorem via RefThm"
            );
        }
        // Inspect decoded `.holb` ProofOps directly to confirm `ProofOp::RefThm` presence!
        for holb in [&res_egraph.artifact.holb, &res_norm.artifact.holb] {
            let mut arena = HolArena::new();
            let ops = decode_holb(&mut arena, holb).expect("decode holb");
            let ref_hashes: Vec<Hash> = ops
                .iter()
                .filter_map(|op| match op {
                    ProofOp::RefThm(h) => Some(*h),
                    _ => None,
                })
                .collect();
            assert!(ref_hashes.contains(&wrap_hash));
            assert!(ref_hashes.contains(&zero_hash));
            assert!(ref_hashes.contains(&one_hash));
        }
        // Zero forbidden axioms!
        assert_eq!(res_egraph.entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        assert_eq!(res_norm.entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
        // Both separate clean stores replay cleanly from disk!
        let rep_eg = Core::replay(&dir_egraph).expect("replay egraph cas");
        let rep_nm = Core::replay(&dir_norm).expect("replay normalizer cas");
        assert_eq!(rep_eg.entries().len(), core_egraph.entries().len());
        assert_eq!(rep_nm.entries().len(), core_norm.entries().len());

        // ---- Part B: Shared store — second producer reuses existing ledger entry ----
        let dir_shared = temp_cas("shared_store");
        let mut core_shared = Core::open(&dir_shared).expect("open shared cas");
        let _ = admit_wrapping_i32_theory_library(&mut core_shared).expect("admit theory");
        // Discover library from Core just like a separate process would!
        let discovered = discover_admitted_theory_library(&core_shared).expect("discover");
        let discovered_lemmas = prior_lemmas_from_theory_library(&discovered);

        // First producer admits the goal into the shared store.
        let rw_p1 = optimize_wrapping_i32(
            &goal_expr,
            &binders,
            ArithDomain::ExactWrappingI32,
            &discovered_lemmas,
            &WrappingI32CostModel::default(),
            16,
            8_000,
        )
        .expect("p1 optimize");
        let p1 = prove_and_admit_rewrite_with_reuse(
            &mut core_shared,
            "egraph_producer",
            &rw_p1,
            ProverBudget::default(),
            exec_cost,
        )
        .expect("p1 admit");
        assert!(!p1.reused_existing_entry);
        let ledger_len_after_p1 = core_shared.entries().len();

        // Second (non-e-graph) producer proves the SAME goal and reuses the existing ledger entry!
        let rw_p2 = AlgebraicNormalizerProducer::from_theory_library(&discovered)
            .normalize_wrapping_i32(&goal_expr, &binders, ArithDomain::ExactWrappingI32)
            .expect("p2 optimize");
        let p2 = prove_and_admit_rewrite_with_reuse(
            &mut core_shared,
            "algebraic_normalizer_producer",
            &rw_p2,
            ProverBudget::default(),
            exec_cost,
        )
        .expect("p2 reuse");
        assert!(
            p2.reused_existing_entry,
            "second producer must reuse existing ledger entry instead of appending competing proof"
        );
        assert_eq!(p2.entry.entry_id, p1.entry.entry_id);
        assert_eq!(p2.entry.thm_hash, p1.entry.thm_hash);
        assert_eq!(
            core_shared.entries().len(),
            ledger_len_after_p1,
            "shared store ledger must not grow when goal theorem is already admitted"
        );
        assert_eq!(p2.accounting.proof_replay.replay_proof_ops, 0);
        assert_eq!(p2.accounting.proof_replay.holb_bytes, 0);
        assert!(p2.used_theory_lemmas.contains(&wrap_hash));

        // Negative check: bypassing reuse and trying to append a competing inline proof for the
        // same already-admitted `thm_hash` is rejected by `Core::admit` with `DuplicateEntry`!
        let inline_rw = AlgebraicNormalizerProducer::default()
            .normalize_wrapping_i32(&goal_expr, &binders, ArithDomain::ExactWrappingI32)
            .expect("inline normalize");
        let crate::wrapping_i32::ProverOutcome::Proved(inline_art) =
            crate::wrapping_i32::prove_extracted_rewrite(&inline_rw, ProverBudget::default())
        else {
            panic!("inline prove");
        };
        assert_eq!(inline_art.expected_thm_hash, p1.entry.thm_hash);
        assert_ne!(inline_art.holb, p1.artifact.holb);
        assert!(matches!(
            core_shared.admit(&inline_art.holb, Relationship::Theorem),
            Err(CoreError::DuplicateEntry(h)) if h == p1.entry.thm_hash
        ));
        assert_eq!(core_shared.entries().len(), ledger_len_after_p1);

        // Shared store replays cleanly from disk!
        let rep_shared = Core::replay(&dir_shared).expect("replay shared cas");
        assert_eq!(rep_shared.entries().len(), ledger_len_after_p1);

        let _ = fs::remove_dir_all(&dir_egraph);
        let _ = fs::remove_dir_all(&dir_norm);
        let _ = fs::remove_dir_all(&dir_shared);
    }

    #[test]
    fn ref_thm_strictly_reduces_proof_ops_and_holb_bytes_versus_inline() {
        let report = run_ref_thm_vs_inline_benchmark(5).expect("benchmark");
        assert_eq!(report.inline.thm_hash, report.normalizer_ref_thm.thm_hash);
        assert_eq!(report.inline.thm_hash, report.egraph_ref_thm.thm_hash);
        assert!(report.normalizer_delta.strictly_reduces_replay_ops());
        assert!(report.normalizer_delta.strictly_reduces_holb_bytes());
        assert!(report.normalizer_delta.execution_fuel_unchanged());
        assert!(report.egraph_delta.strictly_reduces_replay_ops());
        assert!(report.egraph_delta.strictly_reduces_holb_bytes());
        assert!(report.egraph_delta.execution_fuel_unchanged());
        assert!(report.extracted_detvm_fuel < report.baseline_detvm_fuel);
    }

    #[test]
    fn normalizer_producer_works_on_wrapping_i32_machine_and_rejects_q16() {
        let machine_path =
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../specs/contracts/wrapping_i32.wrela");
        let prog = compile_wrela_file(&machine_path).expect("compile wrapping_i32.wrela");
        let machine = prog.machines.values().next().expect("machine");
        let cm = CostModel::throughput_x86();
        let ctx = ProducerContext {
            machine,
            cost_model: &cm,
            allow_approx_contract: false,
        };
        let mut core = Core::in_memory();
        let lib = admit_wrapping_i32_theory_library(&mut core).expect("admit theory");
        let producer = AlgebraicNormalizerProducer::from_theory_library(&lib);
        let out = producer.produce(&ctx).expect("produce");
        assert_eq!(out.plans.len(), 1);
        assert!(out.rejected.is_empty());

        // Reject Q16 approximate domain
        let x = WrappingI32Expr::var(0);
        assert!(producer
            .normalize_wrapping_i32(
                &WrappingI32Expr::i32_add(x, WrappingI32Expr::constant(0)),
                &[0],
                ArithDomain::Q16Approx { max_abs_error: 256 },
            )
            .is_err());
    }
}
