use std::collections::BTreeMap;

use archive_policy::{CandidateFamily, CostModel};
use wrela_ir::{IrExpr, MachineIr, TransitionUpdate};
use wrela_lower::{
    encode_store_trace, encode_universe_trace, extract_wrapping_i32_machine_spec,
    lower_seats_bitset, lower_seats_reference, lower_store_full_scan, lower_store_ivm_indexed,
    lower_universe_aos, lower_universe_approx_symplectic, lower_universe_fused_soa,
    lower_wrapping_i32_expr, particle_batch_trace, prove_extracted_rewrite,
    read_heavy_store_trace, run_store_plan_wasm, validate_emitted_wrapping_i32_bytes,
    validate_universe_plan, verify_seats_plan_exhaustive, ArithDomain, ProverBudget,
    ProverOutcome, SeatsPlanKind, StoreRefModel, UniverseAccuracyContract, DEFAULT_STEP_FUEL,
    DEFAULT_WRAPPING_I32_FUEL, DEFAULT_WRAPPING_I32_PROBES,
};

use crate::egraph::{extract_best, EGraph, ExprCostModel, OptExpr, RewriteConfig};
use crate::search::{build_seats_trace_inputs, EGraphRewriteSummary};
use crate::strategy::RecipeVersion;
use crate::wrapping_i32::{optimize_wrapping_i32, WrappingI32CostModel};

/// Read-only context supplied to each archive optimizer or baseline lowerer producer.
#[derive(Debug, Clone, Copy)]
pub struct ProducerContext<'a> {
    pub machine: &'a MachineIr,
    pub cost_model: &'a CostModel,
    pub allow_approx_contract: bool,
}

/// A single candidate plan emitted by an archive producer.
#[derive(Debug, Clone)]
pub struct ProducedPlan {
    pub id: String,
    pub family: CandidateFamily,
    pub recipe: RecipeVersion,
    pub wasm: Vec<u8>,
    pub inputs: Vec<Vec<u8>>,
}

/// Read-only output of an optimizer or lowerer producer invocation.
///
/// Only candidate bytes, trace inputs, summary metrics, and rejection diagnostics cross
/// the boundary; live e-graph structures remain ephemeral inside the producer.
#[derive(Debug, Clone, Default)]
pub struct ProducerOutput {
    pub fuel_cap: u64,
    pub plans: Vec<ProducedPlan>,
    pub rewrites: Vec<EGraphRewriteSummary>,
    pub rejected: Vec<(String, String)>,
}

/// Replaceable archive optimizer/lowerer producer interface.
pub trait OptimizerProducer {
    fn name(&self) -> &'static str;
    fn recipe_version(&self) -> RecipeVersion;
    fn produce(&self, ctx: &ProducerContext<'_>) -> Result<ProducerOutput, String>;
}

/// Competing baseline producer backed by the reference lowerers.
#[derive(Debug, Clone, Copy, Default)]
pub struct ReferenceLowererProducer;

impl OptimizerProducer for ReferenceLowererProducer {
    fn name(&self) -> &'static str {
        "reference_lowerer"
    }

    fn recipe_version(&self) -> RecipeVersion {
        RecipeVersion::baseline(None)
    }

    fn produce(&self, ctx: &ProducerContext<'_>) -> Result<ProducerOutput, String> {
        let machine = ctx.machine;
        let recipe = self.recipe_version();
        match machine.name.as_str() {
            "Seats" => {
                let ref_plan = lower_seats_reference(machine).map_err(|e| e.to_string())?;
                verify_seats_plan_exhaustive(
                    machine,
                    SeatsPlanKind::Reference,
                    &ref_plan.wasm,
                    DEFAULT_STEP_FUEL,
                )
                .map_err(|e| e.to_string())?;
                let ref_inputs = build_seats_trace_inputs(machine, SeatsPlanKind::Reference)?;
                Ok(ProducerOutput {
                    fuel_cap: DEFAULT_STEP_FUEL,
                    plans: vec![ProducedPlan {
                        id: "seats_reference".to_owned(),
                        family: CandidateFamily::BaselineV0,
                        recipe,
                        wasm: ref_plan.wasm,
                        inputs: ref_inputs,
                    }],
                    rewrites: Vec::new(),
                    rejected: Vec::new(),
                })
            }
            "Store" => {
                let scan_plan = lower_store_full_scan(machine).map_err(|e| e.to_string())?;
                let trace = read_heavy_store_trace();
                let mut ref_model = StoreRefModel::new();
                let (ref_outs, ref_digest) = ref_model.run_trace(&trace);
                let fuel_cap = 10_000_000u64;
                let res =
                    run_store_plan_wasm(&scan_plan, &trace, fuel_cap).map_err(|e| e.to_string())?;
                if res.digest != ref_digest || res.outputs != ref_outs {
                    return Err(format!(
                        "store plan `{}` failed reference validation",
                        scan_plan.name
                    ));
                }
                let encoded = vec![encode_store_trace(&trace)];
                Ok(ProducerOutput {
                    fuel_cap,
                    plans: vec![ProducedPlan {
                        id: scan_plan.name,
                        family: CandidateFamily::BaselineV0,
                        recipe,
                        wasm: scan_plan.wasm,
                        inputs: encoded,
                    }],
                    rewrites: Vec::new(),
                    rejected: Vec::new(),
                })
            }
            "Universe" => {
                let aos_plan = lower_universe_aos(machine).map_err(|e| e.to_string())?;
                let trace = particle_batch_trace();
                let fuel_cap = 10_000_000u64;
                validate_universe_plan(&aos_plan, &trace, None, fuel_cap)
                    .map_err(|e| e.to_string())?;
                let encoded = vec![encode_universe_trace(&trace)];
                Ok(ProducerOutput {
                    fuel_cap,
                    plans: vec![ProducedPlan {
                        id: aos_plan.name,
                        family: CandidateFamily::BaselineV0,
                        recipe,
                        wasm: aos_plan.wasm,
                        inputs: encoded,
                    }],
                    rewrites: Vec::new(),
                    rejected: Vec::new(),
                })
            }
            other => {
                if let Ok(spec) = extract_wrapping_i32_machine_spec(machine) {
                    let plan_name = format!("{}_baseline", machine.name.to_lowercase());
                    let base_plan = lower_wrapping_i32_expr(&plan_name, &spec.expr, &spec.binders)
                        .map_err(|e| e.to_string())?;
                    validate_emitted_wrapping_i32_bytes(
                        &base_plan.wasm,
                        &base_plan.wasm,
                        &spec.expr,
                        &spec.expr,
                        &DEFAULT_WRAPPING_I32_PROBES,
                        DEFAULT_WRAPPING_I32_FUEL,
                    )
                    .map_err(|e| e.to_string())?;
                    let inputs: Vec<Vec<u8>> = DEFAULT_WRAPPING_I32_PROBES
                        .iter()
                        .map(|x| x.to_le_bytes().to_vec())
                        .collect();
                    Ok(ProducerOutput {
                        fuel_cap: DEFAULT_WRAPPING_I32_FUEL,
                        plans: vec![ProducedPlan {
                            id: plan_name,
                            family: CandidateFamily::BaselineV0,
                            recipe,
                            wasm: base_plan.wasm,
                            inputs,
                        }],
                        rewrites: Vec::new(),
                        rejected: Vec::new(),
                    })
                } else {
                    Err(format!(
                        "generalized lowering currently supports Seats, Store, Universe, and pure wrapping-i32 machines (got `{other}`)"
                    ))
                }
            }
        }
    }
}

/// No-op optimizer producer used when disabling or replacing the e-graph optimizer.
///
/// Pairing `NoOpProducer` with `ReferenceLowererProducer` compiles cleanly via the
/// baseline without running equality saturation or emitting speculative candidates.
#[derive(Debug, Clone, Copy, Default)]
pub struct NoOpProducer;

/// Alias clarifying that pairing with `ReferenceLowererProducer` runs baseline-only compilation.
pub type ReferenceOnlyProducer = NoOpProducer;

impl OptimizerProducer for NoOpProducer {
    fn name(&self) -> &'static str {
        "noop_optimizer"
    }

    fn recipe_version(&self) -> RecipeVersion {
        RecipeVersion::noop(None)
    }

    fn produce(&self, _ctx: &ProducerContext<'_>) -> Result<ProducerOutput, String> {
        Ok(ProducerOutput::default())
    }
}

/// Replaceable e-graph equality-saturation and optimized-plan producer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EGraphProducer {
    pub allow_approx_q16: bool,
    pub max_iters: usize,
    pub max_nodes: usize,
}

impl Default for EGraphProducer {
    fn default() -> Self {
        Self::exact()
    }
}

impl EGraphProducer {
    pub const fn exact() -> Self {
        Self {
            allow_approx_q16: false,
            max_iters: 16,
            max_nodes: 2000,
        }
    }

    pub const fn with_approx_q16() -> Self {
        Self {
            allow_approx_q16: true,
            max_iters: 16,
            max_nodes: 2000,
        }
    }

    pub const fn for_contract_flag(allow_approx_contract: bool) -> Self {
        if allow_approx_contract {
            Self::with_approx_q16()
        } else {
            Self::exact()
        }
    }
}

fn expr_cost_model_for(cost_model: &CostModel) -> ExprCostModel {
    if cost_model.code_size_weight_per_byte > 0 {
        ExprCostModel::code_size_compact()
    } else if cost_model.alu_mul_weight <= cost_model.alu_cheap_weight {
        ExprCostModel::mul_friendly()
    } else {
        ExprCostModel::latency_shift_friendly()
    }
}

fn run_egraph_over_machine(
    machine: &MachineIr,
    cost_model: &CostModel,
    allow_approx_q16: bool,
    max_iters: usize,
    max_nodes: usize,
) -> Vec<EGraphRewriteSummary> {
    let mut views: BTreeMap<String, IrExpr> = BTreeMap::new();
    for v in &machine.views {
        if v.params.is_empty() {
            views.insert(v.name.clone(), v.body.clone());
        }
    }
    let cfg = RewriteConfig {
        allow_approx_q16: allow_approx_q16 && !machine.contracts.is_empty(),
        enable_associativity: true,
    };
    let expr_cm = expr_cost_model_for(cost_model);
    let mut summaries = Vec::new();

    for ev in &machine.events {
        for (gi, g) in ev.guards.iter().enumerate() {
            if let Ok(opt) = OptExpr::from_ir_expr(&g.cond, &views) {
                let mut eg = EGraph::new();
                let root = eg.add_expr(&opt);
                let sat = eg.saturate(cfg, max_iters, max_nodes);
                if let Ok((_, best)) = extract_best(&eg, root, &expr_cm) {
                    summaries.push(EGraphRewriteSummary {
                        location: format!("{}.on_{}.guard_{gi}", machine.name, ev.name),
                        original: opt.to_string(),
                        extracted: best.to_string(),
                        original_nodes: opt.node_count(),
                        extracted_nodes: best.node_count(),
                        eclasses: sat.eclass_count,
                        enodes: sat.enode_count,
                        saturated: sat.saturated,
                    });
                }
            }
        }
        for tr in &ev.transitions {
            if let TransitionUpdate::Assign(rhs) = &tr.update {
                if let Ok(opt) = OptExpr::from_ir_expr(rhs, &views) {
                    let mut eg = EGraph::new();
                    let root = eg.add_expr(&opt);
                    let sat = eg.saturate(cfg, max_iters, max_nodes);
                    if let Ok((_, best)) = extract_best(&eg, root, &expr_cm) {
                        summaries.push(EGraphRewriteSummary {
                            location: format!("{}.on_{}.next_{}", machine.name, ev.name, tr.field),
                            original: opt.to_string(),
                            extracted: best.to_string(),
                            original_nodes: opt.node_count(),
                            extracted_nodes: best.node_count(),
                            eclasses: sat.eclass_count,
                            enodes: sat.enode_count,
                            saturated: sat.saturated,
                        });
                    }
                }
            }
        }
    }
    summaries
}

impl OptimizerProducer for EGraphProducer {
    fn name(&self) -> &'static str {
        "egraph_optimizer"
    }

    fn recipe_version(&self) -> RecipeVersion {
        if self.allow_approx_q16 {
            RecipeVersion::egraph_approx_contract(None)
        } else {
            RecipeVersion::egraph_exact(None)
        }
    }

    fn produce(&self, ctx: &ProducerContext<'_>) -> Result<ProducerOutput, String> {
        let machine = ctx.machine;
        let allow_approx = self.allow_approx_q16 || ctx.allow_approx_contract;
        let recipe = if allow_approx {
            RecipeVersion::egraph_approx_contract(None)
        } else {
            RecipeVersion::egraph_exact(None)
        };
        let rewrites = run_egraph_over_machine(
            machine,
            ctx.cost_model,
            allow_approx,
            self.max_iters,
            self.max_nodes,
        );
        let mut rejected = Vec::new();

        match machine.name.as_str() {
            "Seats" => {
                let bit_plan = lower_seats_bitset(machine).map_err(|e| e.to_string())?;
                verify_seats_plan_exhaustive(
                    machine,
                    SeatsPlanKind::Bitset,
                    &bit_plan.wasm,
                    DEFAULT_STEP_FUEL,
                )
                .map_err(|e| e.to_string())?;
                let bit_inputs = build_seats_trace_inputs(machine, SeatsPlanKind::Bitset)?;
                Ok(ProducerOutput {
                    fuel_cap: DEFAULT_STEP_FUEL,
                    plans: vec![ProducedPlan {
                        id: "seats_bitset".to_owned(),
                        family: CandidateFamily::Swar3Lane,
                        recipe,
                        wasm: bit_plan.wasm,
                        inputs: bit_inputs,
                    }],
                    rewrites,
                    rejected,
                })
            }
            "Store" => {
                let ivm_plan = lower_store_ivm_indexed(machine).map_err(|e| e.to_string())?;
                let trace = read_heavy_store_trace();
                let mut ref_model = StoreRefModel::new();
                let (ref_outs, ref_digest) = ref_model.run_trace(&trace);
                let fuel_cap = 10_000_000u64;
                let res =
                    run_store_plan_wasm(&ivm_plan, &trace, fuel_cap).map_err(|e| e.to_string())?;
                if res.digest != ref_digest || res.outputs != ref_outs {
                    return Err(format!(
                        "store plan `{}` failed reference validation",
                        ivm_plan.name
                    ));
                }
                let encoded = vec![encode_store_trace(&trace)];
                Ok(ProducerOutput {
                    fuel_cap,
                    plans: vec![ProducedPlan {
                        id: ivm_plan.name,
                        family: CandidateFamily::ClassLut64,
                        recipe,
                        wasm: ivm_plan.wasm,
                        inputs: encoded,
                    }],
                    rewrites,
                    rejected,
                })
            }
            "Universe" => {
                let soa_plan = lower_universe_fused_soa(machine).map_err(|e| e.to_string())?;
                let approx_plan =
                    lower_universe_approx_symplectic(machine).map_err(|e| e.to_string())?;
                let trace = particle_batch_trace();
                let fuel_cap = 10_000_000u64;
                validate_universe_plan(&soa_plan, &trace, None, fuel_cap)
                    .map_err(|e| e.to_string())?;
                let encoded = vec![encode_universe_trace(&trace)];

                let mut plans = vec![ProducedPlan {
                    id: soa_plan.name,
                    family: CandidateFamily::UnrolledSep3,
                    recipe: recipe.clone(),
                    wasm: soa_plan.wasm,
                    inputs: encoded.clone(),
                }];

                let explicit_contract = if allow_approx && !machine.contracts.is_empty() {
                    Some(UniverseAccuracyContract {
                        name: "euler_accuracy",
                        max_pos_error_q16: 256,
                        max_vel_error_q16: 256,
                    })
                } else {
                    None
                };
                match validate_universe_plan(
                    &approx_plan,
                    &trace,
                    explicit_contract.as_ref(),
                    fuel_cap,
                ) {
                    Ok(_) => plans.push(ProducedPlan {
                        id: approx_plan.name,
                        family: CandidateFamily::CompositionalRecipe,
                        recipe,
                        wasm: approx_plan.wasm,
                        inputs: encoded,
                    }),
                    Err(err) => {
                        rejected.push((approx_plan.name, err.to_string()));
                    }
                }
                Ok(ProducerOutput {
                    fuel_cap,
                    plans,
                    rewrites,
                    rejected,
                })
            }
            other => {
                if let Ok(spec) = extract_wrapping_i32_machine_spec(machine) {
                    let base_plan = lower_wrapping_i32_expr(
                        format!("{}_baseline", machine.name.to_lowercase()),
                        &spec.expr,
                        &spec.binders,
                    )
                    .map_err(|e| e.to_string())?;
                    let ext_name = format!("{}_extracted", machine.name.to_lowercase());
                    let rw = optimize_wrapping_i32(
                        &spec.expr,
                        &spec.binders,
                        ArithDomain::ExactWrappingI32,
                        &[],
                        &WrappingI32CostModel::default(),
                        self.max_iters,
                        self.max_nodes,
                    )?;
                    let mut plans = Vec::new();
                    match prove_extracted_rewrite(&rw, ProverBudget::default()) {
                        ProverOutcome::Proved(_) => {
                            let ext_plan =
                                lower_wrapping_i32_expr(&ext_name, &rw.extracted, &rw.binders)
                                    .map_err(|e| e.to_string())?;
                            match validate_emitted_wrapping_i32_bytes(
                                &base_plan.wasm,
                                &ext_plan.wasm,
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
                                        id: ext_name,
                                        family: CandidateFamily::AlgebraicRules,
                                        recipe,
                                        wasm: ext_plan.wasm,
                                        inputs,
                                    });
                                }
                                Err(err) => {
                                    rejected.push((ext_name, err.to_string()));
                                }
                            }
                        }
                        ProverOutcome::Unknown(reason) => {
                            rejected.push((ext_name, format!("symbolic prover unknown: {reason}")));
                        }
                        ProverOutcome::Timeout => {
                            rejected.push((ext_name, "symbolic prover timeout".to_owned()));
                        }
                    }
                    Ok(ProducerOutput {
                        fuel_cap: DEFAULT_WRAPPING_I32_FUEL,
                        plans,
                        rewrites,
                        rejected,
                    })
                } else {
                    Err(format!(
                        "generalized lowering currently supports Seats, Store, Universe, and pure wrapping-i32 machines (got `{other}`)"
                    ))
                }
            }
        }
    }
}
