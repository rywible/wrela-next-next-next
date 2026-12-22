#![forbid(unsafe_code)]

pub mod accel_cli;
pub mod cas_admit;
pub mod catalog_cli;
pub mod effects_host;
pub mod explain_hol;
pub mod explain_json;
pub mod rsi_cli;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use archive_discovery::{
    benchmark_recursive_policy_perf, check_wrela_file, profile_wrela_constraints,
    run_recursive_policy_evolution, ConstraintProfilerBudget, MachineCheckConfig,
    RecursiveEvolutionConfig,
};
use archive_policy::{
    calibrate_cost_model_native, calibrate_cost_model_native_with_mode,
    calibrate_cost_model_with_options, certify_and_admit_checker, default_calibrated_band_for,
    default_prog2_calibration_cases, held_out_pairs, mine_all_families,
    prepare_verification_domain, reconstruct_risk_ledger_summary, run_levin_search,
    score_module_trace, select_for_deployment_checked, training_pairs,
    verify_activation_audit_log, ActivationError, ActivationMode, ActivationPatch,
    ActivationRecord, ActivationSnapshot, Activator, ArchivePlanEntry, ArchivePrimitiveIndex,
    CacheMode, CalibrationBandManifest, CalibrationCase, CalibrationJit, CalibrationReport,
    CandidateFamily, CertContext, ContinuationRollout, CoreAdmitObligation, CostModel,
    DeploymentSelection, DeploymentUtility, DyadicRisk, EmitterKind, ExecutionFuelCost,
    GoodhartSanityCheck, LevinSearchConfig, MigrationObligation, MigrationProofStatus, Obligation,
    ParetoArchive, PatchKind, PlanMetrics, ProofCostWeights, ProofScope, RiskLedgerReplaySummary,
    RolloutDeployment, SeatsObligationSpec, SwitchCertificate, VerifiedObligation, WasmAbi,
    DEFAULT_DRIFT_THRESHOLD_BPS, DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS, DEFAULT_IQR_CUTOFF_BPS,
};
use archive_optimizers::{
    build_seats_trace_inputs, decoupled_compile, default_bv8_fragment_workload,
    default_demand_mining_wrapping_i32_workload, default_quad_z32_fragment_workload,
    emit_baseline_only_strategy_wasm, emit_default_egraph_strategy_wasm, evaluate_cas_strategy,
    joint_compile, optimize_wrapping_i32, prior_lemmas_from_theory_library,
    run_ref_thm_vs_inline_benchmark, search_machine_plans,
    search_machine_plans_with_cas_strategy, search_machine_plans_with_optimizer,
    AlgebraicNormalizerProducer, CandidateRecipeRecord, CompileSpec, JointCompileArchive,
    NoOpProducer, RecipeId, RecipeVersion, StrategyInput, TotalCompileBudget, WrappingI32CostModel,
    DEFAULT_STRATEGY_FUEL,
};
use archive_prelude::admit_prelude;
use archive_provers::{
    admit_wrapping_i32_theory_library, benchmark_composite_wrapping_i32_expr, compress_cas_corpus,
    discover_admitted_theory_library, pr10_lean_only_inventory,
    prove_and_admit_rewrite_with_reuse, prove_seats_refines, CompressionContext,
};
use holw_sdk::core::Core;
use holw_sdk::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_sdk::sha256::{sha256, to_hex, Hash};
use mini_rust_to_wasm::{admit_eq_checker_spec, load_eq_checker_spec};
use wrela_ir::{compile_wrela_file, explain_program, DeploySpec, DeployTarget, MachineIr, ProgramIr};
use wrela_lower::cas_proofs::admit_seats_reference_baseline;
use wrela_lower::{
    admit_seats_refinement_and_migration, admit_wrapping_i32_rewrite, all_128_cases,
    all_16_migration_cases, box_office_trace, encode_store_trace, encode_universe_trace,
    eval_universe_reference, extract_wrapping_i32_machine_spec, is_pure_wrapping_i32_machine,
    lower_seats_bitset, lower_seats_reference, lower_store_full_scan, lower_store_ivm_indexed,
    lower_universe_aos, lower_universe_fused_soa, lower_wrapping_i32_expr, particle_batch_trace,
    prove_extracted_rewrite, read_heavy_store_trace, run_store_plan_wasm, run_universe_plan_wasm,
    validate_emitted_wrapping_i32_bytes, validate_universe_plan, verify_seats_plan_exhaustive,
    ArithDomain, ExtractedRewrite, ProverBudget, ProverOutcome, SeatsPlanKind, StoreRefModel,
    SymbolicProofOutcome, C_WRAPPING_I32_IO_SPEC, DEFAULT_STEP_FUEL, DEFAULT_WRAPPING_I32_FUEL,
    DEFAULT_WRAPPING_I32_PROBES,
};

use crate::cas_admit::{
    admit_trace_pair_proofs, admit_trace_single_proof, build_trace_pair_obligations,
    build_trace_single_obligation, C_STORE_TRACE_SPEC, C_UNIVERSE_TRACE_SPEC,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptimizerMode {
    EGraph,
    NoOp,
}

impl OptimizerMode {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "egraph" => Ok(Self::EGraph),
            "noop" | "baseline" => Ok(Self::NoOp),
            other => Err(format!("unknown --optimizer `{other}` (expected egraph|noop)")),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PlanSelection {
    Ref,
    Opt,
    All,
}

impl PlanSelection {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "ref" => Ok(Self::Ref),
            "opt" => Ok(Self::Opt),
            "all" => Ok(Self::All),
            other => Err(format!("unknown --plan `{other}` (expected ref|opt|all)")),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TheoryProducerMode {
    EGraph,
    Normalizer,
    Both,
}

impl TheoryProducerMode {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "egraph" => Ok(Self::EGraph),
            "normalizer" => Ok(Self::Normalizer),
            "both" => Ok(Self::Both),
            other => Err(format!(
                "unknown --producer `{other}` (expected egraph|normalizer|both)"
            )),
        }
    }
}

#[derive(Debug, Clone)]
pub enum TheoryAction {
    Admit {
        cas_dir: PathBuf,
    },
    Reuse {
        cas_dir: PathBuf,
        producer: TheoryProducerMode,
    },
    Bench {
        runs: usize,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum JointWorkloadKind {
    Machine,
    Bv8,
    Quad32,
    DemandMine,
}

impl JointWorkloadKind {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "machine" => Ok(Self::Machine),
            "bv8" => Ok(Self::Bv8),
            "quad32" => Ok(Self::Quad32),
            "demand-mine" | "demand_mine" => Ok(Self::DemandMine),
            other => Err(format!(
                "unknown --workload `{other}` (expected machine|bv8|quad32|demand-mine)"
            )),
        }
    }
}

#[derive(Debug, Clone)]
pub enum CliCommand {
    Check {
        machine_path: PathBuf,
        json: bool,
        max_depth: Option<usize>,
    },
    Compile {
        machine_path: PathBuf,
        plan: PlanSelection,
        out_dir: Option<PathBuf>,
        joint: bool,
        budget: Option<u64>,
        cas_dir: Option<PathBuf>,
        workload: JointWorkloadKind,
    },
    Mine {
        machine: String,
        cas_dir: Option<PathBuf>,
    },
    Search {
        machine_path: PathBuf,
        cost_model: CostModel,
        max_code_size: Option<usize>,
        cas_dir: Option<PathBuf>,
        optimizer: OptimizerMode,
    },
    Explain {
        machine_path: PathBuf,
        cost_model: CostModel,
        max_code_size: Option<usize>,
        cas_dir: Option<PathBuf>,
        optimizer: OptimizerMode,
        band_path: Option<PathBuf>,
        json: bool,
        profile_constraints: bool,
        profile_max_fuel: Option<u64>,
        profile_max_wall_ms: Option<u64>,
        hol: bool,
        check_pinned: bool,
        pinned_path: Option<PathBuf>,
    },
    Deploy {
        machine_path: PathBuf,
        cas_dir: PathBuf,
        cost_model: CostModel,
        max_code_size: Option<usize>,
        optimizer: OptimizerMode,
        band_path: Option<PathBuf>,
    },
    Replay {
        cas_dir: PathBuf,
        max_mem_pages: u32,
    },
    RunEffects {
        machine_path: PathBuf,
        plan: PlanSelection,
        cas_dir: Option<PathBuf>,
    },
    Calibrate {
        cost_model: CostModel,
        rounds: usize,
        cache_mode: CacheMode,
        jit: CalibrationJit,
        retries: usize,
        iqr_cutoff_bps: u32,
        cpu: Option<String>,
        core_only: bool,
        json_out: Option<PathBuf>,
    },
    CalibrateBand {
        inputs: Vec<PathBuf>,
        out_path: Option<PathBuf>,
        iqr_cutoff_bps: u32,
        goodhart_min_predicted_gain_bps: u32,
        expected_cells: Option<usize>,
        strict_cells: bool,
        drift_baseline: Option<PathBuf>,
        drift_threshold_bps: u32,
        write_only_on_drift: bool,
    },
    Theory(TheoryAction),
    Catalog(catalog_cli::CatalogAction),
    Rsi(rsi_cli::RsiCommand),
    Accel(accel_cli::AccelCommand),
    Evolve {
        cas_dir: PathBuf,
        generations: u32,
        bench_runs: Option<usize>,
    },
}

pub fn parse_cli_args(args: &[String]) -> Result<CliCommand, String> {
    let sub = args.get(1).map(String::as_str).ok_or_else(|| {
        "usage: wrela <check|compile|mine|search|explain|deploy|replay|run-effects|calibrate|calibrate-band|theory|catalog|evolve|submit|profile-archive|diagnose-proof|checker-bench|falsify|goals|stitch|sketch> [options]"
            .to_owned()
    })?;

    match sub {
        "check" => {
            let machine_path = PathBuf::from(args.get(2).ok_or(
                "usage: wrela check <machine.wrela> [--json] [--max-depth <usize>]",
            )?);
            let mut json = false;
            let mut max_depth = None;
            let mut i = 3;
            while i < args.len() {
                match args[i].as_str() {
                    "--json" => {
                        json = true;
                        i += 1;
                    }
                    "--max-depth" => {
                        let v = args.get(i + 1).ok_or("missing value for --max-depth")?;
                        max_depth = Some(
                            v.parse::<usize>()
                                .map_err(|_| format!("invalid --max-depth `{v}`"))?,
                        );
                        i += 2;
                    }
                    other => return Err(format!("unexpected argument `{other}` for check")),
                }
            }
            Ok(CliCommand::Check {
                machine_path,
                json,
                max_depth,
            })
        }
        "compile" => {
            let mut machine_path: Option<PathBuf> = None;
            let mut plan = PlanSelection::All;
            let mut out_dir = None;
            let mut joint = false;
            let mut budget = None;
            let mut cas_dir = None;
            let mut workload = JointWorkloadKind::Machine;
            let mut i = 2;
            if let Some(first) = args.get(2) {
                if !first.starts_with("--") {
                    machine_path = Some(PathBuf::from(first));
                    i = 3;
                }
            }
            while i < args.len() {
                match args[i].as_str() {
                    "--plan" => {
                        let v = args.get(i + 1).ok_or("missing value for --plan")?;
                        plan = PlanSelection::parse(v)?;
                        i += 2;
                    }
                    "--out" => {
                        let v = args.get(i + 1).ok_or("missing value for --out")?;
                        out_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--joint" => {
                        joint = true;
                        i += 1;
                    }
                    "--budget" => {
                        let v = args.get(i + 1).ok_or("missing value for --budget")?;
                        budget = Some(
                            v.parse::<u64>()
                                .map_err(|_| format!("invalid --budget `{v}`"))?,
                        );
                        i += 2;
                    }
                    "--cas" => {
                        let v = args.get(i + 1).ok_or("missing value for --cas")?;
                        cas_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--workload" => {
                        let v = args.get(i + 1).ok_or("missing value for --workload")?;
                        workload = JointWorkloadKind::parse(v)?;
                        i += 2;
                    }
                    other => return Err(format!("unexpected argument `{other}` for compile")),
                }
            }
            let machine_path = match machine_path {
                Some(p) => p,
                None if joint && workload != JointWorkloadKind::Machine => PathBuf::new(),
                None => {
                    return Err(
                        "usage: wrela compile <machine.wrela> [--plan <ref|opt|all>] [--out <dir>] [--joint] [--budget <fuel>] [--cas <dir>] [--workload <machine|bv8|quad32|demand-mine>]"
                            .to_owned(),
                    );
                }
            };
            Ok(CliCommand::Compile {
                machine_path,
                plan,
                out_dir,
                joint,
                budget,
                cas_dir,
                workload,
            })
        }
        "mine" => {
            let mut machine = None;
            let mut cas_dir = None;
            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--machine" => {
                        let v = args.get(i + 1).ok_or("missing value for --machine")?;
                        machine = Some(v.to_lowercase());
                        i += 2;
                    }
                    "--cas" => {
                        let v = args.get(i + 1).ok_or("missing value for --cas")?;
                        cas_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    other => return Err(format!("unexpected argument `{other}` for mine")),
                }
            }
            let machine = machine.ok_or(
                "usage: wrela mine --machine <seats|store|universe|prog2|discovery> [--cas <dir>]",
            )?;
            Ok(CliCommand::Mine { machine, cas_dir })
        }
        "search" => {
            let machine_path = PathBuf::from(args.get(2).ok_or(
                "usage: wrela search <machine.wrela> [--cost-model <unit|throughput|locality|simd|compact>] [--max-code-size <bytes>] [--cas <dir>] [--optimizer <egraph|noop>]",
            )?);
            let mut cost_model = CostModel::throughput_x86();
            let mut max_code_size = None;
            let mut cas_dir = None;
            let mut optimizer = OptimizerMode::EGraph;
            let mut i = 3;
            while i < args.len() {
                match args[i].as_str() {
                    "--cost-model" => {
                        let v = args.get(i + 1).ok_or("missing value for --cost-model")?;
                        cost_model = CostModel::from_preset_name(v)?;
                        i += 2;
                    }
                    "--max-code-size" => {
                        let v = args.get(i + 1).ok_or("missing value for --max-code-size")?;
                        max_code_size = Some(
                            v.parse()
                                .map_err(|_| format!("invalid --max-code-size `{v}`"))?,
                        );
                        i += 2;
                    }
                    "--cas" => {
                        let v = args.get(i + 1).ok_or("missing value for --cas")?;
                        cas_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--optimizer" => {
                        let v = args.get(i + 1).ok_or("missing value for --optimizer")?;
                        optimizer = OptimizerMode::parse(v)?;
                        i += 2;
                    }
                    other => return Err(format!("unexpected argument `{other}` for search")),
                }
            }
            Ok(CliCommand::Search {
                machine_path,
                cost_model,
                max_code_size,
                cas_dir,
                optimizer,
            })
        }
        "explain" => {
            const USAGE: &str = "usage: wrela explain [<machine.wrela|dir>] [--hol] [--check-pinned] [--pinned <file.hol>] [--json] [--profile-constraints] [--max-fuel <u64>] [--max-wall-ms <u64>] [--cost-model <unit|throughput|locality|simd|compact>] [--max-code-size <bytes>] [--cas <dir>] [--optimizer <egraph|noop>] [--band <manifest.json>]";
            let (machine_path, mut i) = match args.get(2) {
                Some(first) if !first.starts_with("--") => (PathBuf::from(first), 3),
                Some(_) => (PathBuf::from("specs/contracts"), 2),
                None => return Err(USAGE.to_owned()),
            };
            let mut cost_model = CostModel::throughput_x86();
            let mut max_code_size = None;
            let mut cas_dir = None;
            let mut optimizer = OptimizerMode::EGraph;
            let mut band_path = None;
            let mut json = false;
            let mut profile_constraints = false;
            let mut profile_max_fuel = None;
            let mut profile_max_wall_ms = None;
            let mut hol = false;
            let mut check_pinned = false;
            let mut pinned_path = None;
            while i < args.len() {
                match args[i].as_str() {
                    "--hol" => {
                        hol = true;
                        i += 1;
                    }
                    "--check-pinned" => {
                        hol = true;
                        check_pinned = true;
                        i += 1;
                    }
                    "--pinned" => {
                        let v = args.get(i + 1).ok_or("missing value for --pinned")?;
                        hol = true;
                        check_pinned = true;
                        pinned_path = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--json" => {
                        json = true;
                        i += 1;
                    }
                    "--profile-constraints" => {
                        profile_constraints = true;
                        i += 1;
                    }
                    "--max-fuel" => {
                        let v = args.get(i + 1).ok_or("missing value for --max-fuel")?;
                        profile_max_fuel = Some(
                            v.parse::<u64>()
                                .map_err(|_| format!("invalid --max-fuel `{v}`"))?,
                        );
                        i += 2;
                    }
                    "--max-wall-ms" => {
                        let v = args.get(i + 1).ok_or("missing value for --max-wall-ms")?;
                        profile_max_wall_ms = Some(
                            v.parse::<u64>()
                                .map_err(|_| format!("invalid --max-wall-ms `{v}`"))?,
                        );
                        i += 2;
                    }
                    "--cost-model" => {
                        let v = args.get(i + 1).ok_or("missing value for --cost-model")?;
                        cost_model = CostModel::from_preset_name(v)?;
                        i += 2;
                    }
                    "--max-code-size" => {
                        let v = args.get(i + 1).ok_or("missing value for --max-code-size")?;
                        max_code_size = Some(
                            v.parse()
                                .map_err(|_| format!("invalid --max-code-size `{v}`"))?,
                        );
                        i += 2;
                    }
                    "--cas" => {
                        let v = args.get(i + 1).ok_or("missing value for --cas")?;
                        cas_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--optimizer" => {
                        let v = args.get(i + 1).ok_or("missing value for --optimizer")?;
                        optimizer = OptimizerMode::parse(v)?;
                        i += 2;
                    }
                    "--band" => {
                        let v = args.get(i + 1).ok_or("missing value for --band")?;
                        band_path = Some(PathBuf::from(v));
                        i += 2;
                    }
                    other => return Err(format!("unexpected argument `{other}` for explain")),
                }
            }
            Ok(CliCommand::Explain {
                machine_path,
                cost_model,
                max_code_size,
                cas_dir,
                optimizer,
                band_path,
                json,
                profile_constraints,
                profile_max_fuel,
                profile_max_wall_ms,
                hol,
                check_pinned,
                pinned_path,
            })
        }
        "deploy" => {
            let machine_path = PathBuf::from(args.get(2).ok_or(
                "usage: wrela deploy <machine.wrela> --cas <dir> [--cost-model <...>] [--max-code-size <bytes>] [--optimizer <egraph|noop>] [--band <manifest.json>]",
            )?);
            let mut cas_dir = None;
            let mut cost_model = CostModel::throughput_x86();
            let mut max_code_size = None;
            let mut optimizer = OptimizerMode::EGraph;
            let mut band_path = None;
            let mut i = 3;
            while i < args.len() {
                match args[i].as_str() {
                    "--cas" => {
                        let v = args.get(i + 1).ok_or("missing value for --cas")?;
                        cas_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--cost-model" => {
                        let v = args.get(i + 1).ok_or("missing value for --cost-model")?;
                        cost_model = CostModel::from_preset_name(v)?;
                        i += 2;
                    }
                    "--max-code-size" => {
                        let v = args.get(i + 1).ok_or("missing value for --max-code-size")?;
                        max_code_size = Some(
                            v.parse()
                                .map_err(|_| format!("invalid --max-code-size `{v}`"))?,
                        );
                        i += 2;
                    }
                    "--optimizer" => {
                        let v = args.get(i + 1).ok_or("missing value for --optimizer")?;
                        optimizer = OptimizerMode::parse(v)?;
                        i += 2;
                    }
                    "--band" => {
                        let v = args.get(i + 1).ok_or("missing value for --band")?;
                        band_path = Some(PathBuf::from(v));
                        i += 2;
                    }
                    other => return Err(format!("unexpected argument `{other}` for deploy")),
                }
            }
            let cas_dir = cas_dir.ok_or("deploy requires --cas <dir>")?;
            Ok(CliCommand::Deploy {
                machine_path,
                cas_dir,
                cost_model,
                max_code_size,
                optimizer,
                band_path,
            })
        }
        "replay" => {
            let mut cas_dir = None;
            let mut max_mem_pages = holw_sdk::detwasm::DEFAULT_MAX_MEM_PAGES;
            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--cas" => {
                        let v = args.get(i + 1).ok_or("missing value for --cas")?;
                        cas_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--max-mem-pages" => {
                        let v = args.get(i + 1).ok_or("missing value for --max-mem-pages")?;
                        max_mem_pages = v
                            .parse()
                            .map_err(|_| format!("invalid --max-mem-pages `{v}`"))?;
                        i += 2;
                    }
                    other => return Err(format!("unexpected argument `{other}` for replay")),
                }
            }
            let cas_dir = cas_dir.ok_or("usage: wrela replay --cas <dir> [--max-mem-pages <u32>]")?;
            Ok(CliCommand::Replay {
                cas_dir,
                max_mem_pages,
            })
        }
        "run-effects" => {
            let machine_path = PathBuf::from(args.get(2).ok_or(
                "usage: wrela run-effects <machine.wrela> [--plan <ref|opt|all>] [--cas <dir>]",
            )?);
            let mut plan = PlanSelection::Opt;
            let mut cas_dir = None;
            let mut i = 3;
            while i < args.len() {
                match args[i].as_str() {
                    "--plan" => {
                        let v = args.get(i + 1).ok_or("missing value for --plan")?;
                        plan = PlanSelection::parse(v)?;
                        i += 2;
                    }
                    "--cas" => {
                        let v = args.get(i + 1).ok_or("missing value for --cas")?;
                        cas_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    other => return Err(format!("unexpected argument `{other}` for run-effects")),
                }
            }
            Ok(CliCommand::RunEffects {
                machine_path,
                plan,
                cas_dir,
            })
        }
        "calibrate" => {
            let mut cost_model = CostModel::throughput_x86();
            let mut rounds = 7usize;
            let mut cache_mode = CacheMode::Warm;
            let mut jit = CalibrationJit::Auto;
            let mut retries = 0usize;
            let mut iqr_cutoff_bps = DEFAULT_IQR_CUTOFF_BPS;
            let mut cpu = None;
            let mut core_only = false;
            let mut json_out = None;
            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--cost-model" => {
                        let v = args.get(i + 1).ok_or("missing value for --cost-model")?;
                        cost_model = CostModel::from_preset_name(v)?;
                        i += 2;
                    }
                    "--rounds" => {
                        let v = args.get(i + 1).ok_or("missing value for --rounds")?;
                        rounds = v.parse().map_err(|_| format!("invalid --rounds `{v}`"))?;
                        i += 2;
                    }
                    "--cache-mode" => {
                        let v = args.get(i + 1).ok_or("missing value for --cache-mode")?;
                        cache_mode = CacheMode::parse(v)?;
                        i += 2;
                    }
                    "--jit" => {
                        let v = args.get(i + 1).ok_or("missing value for --jit")?;
                        jit = CalibrationJit::parse(v)?;
                        i += 2;
                    }
                    "--retries" => {
                        let v = args.get(i + 1).ok_or("missing value for --retries")?;
                        retries = v.parse().map_err(|_| format!("invalid --retries `{v}`"))?;
                        i += 2;
                    }
                    "--iqr-cutoff-bps" => {
                        let v = args
                            .get(i + 1)
                            .ok_or("missing value for --iqr-cutoff-bps")?;
                        iqr_cutoff_bps = v
                            .parse()
                            .map_err(|_| format!("invalid --iqr-cutoff-bps `{v}`"))?;
                        i += 2;
                    }
                    "--cpu" => {
                        let v = args.get(i + 1).ok_or("missing value for --cpu")?;
                        cpu = Some(v.clone());
                        i += 2;
                    }
                    "--machines" => {
                        let v = args.get(i + 1).ok_or("missing value for --machines")?;
                        core_only = match v.as_str() {
                            "core" => true,
                            "all" => false,
                            other => {
                                return Err(format!(
                                    "unknown --machines `{other}` (expected core|all)"
                                ));
                            }
                        };
                        i += 2;
                    }
                    "--json-out" => {
                        let v = args.get(i + 1).ok_or("missing value for --json-out")?;
                        json_out = Some(PathBuf::from(v));
                        i += 2;
                    }
                    other => return Err(format!("unexpected argument `{other}` for calibrate")),
                }
            }
            Ok(CliCommand::Calibrate {
                cost_model,
                rounds,
                cache_mode,
                jit,
                retries,
                iqr_cutoff_bps,
                cpu,
                core_only,
                json_out,
            })
        }
        "calibrate-band" => {
            let mut inputs = Vec::new();
            let mut out_path = None;
            let mut iqr_cutoff_bps = DEFAULT_IQR_CUTOFF_BPS;
            let mut goodhart_min_predicted_gain_bps = DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS;
            let mut expected_cells: Option<usize> = None;
            let mut strict_cells = false;
            let mut drift_baseline = None;
            let mut drift_threshold_bps = DEFAULT_DRIFT_THRESHOLD_BPS;
            let mut write_only_on_drift = false;
            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--in" => {
                        let v = args.get(i + 1).ok_or("missing value for --in")?;
                        inputs.push(PathBuf::from(v));
                        i += 2;
                    }
                    "--out" => {
                        let v = args.get(i + 1).ok_or("missing value for --out")?;
                        out_path = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--iqr-cutoff-bps" => {
                        let v = args
                            .get(i + 1)
                            .ok_or("missing value for --iqr-cutoff-bps")?;
                        iqr_cutoff_bps = v
                            .parse()
                            .map_err(|_| format!("invalid --iqr-cutoff-bps `{v}`"))?;
                        i += 2;
                    }
                    "--goodhart-gain-bps" => {
                        let v = args
                            .get(i + 1)
                            .ok_or("missing value for --goodhart-gain-bps")?;
                        goodhart_min_predicted_gain_bps = v
                            .parse()
                            .map_err(|_| format!("invalid --goodhart-gain-bps `{v}`"))?;
                        i += 2;
                    }
                    "--expected-cells" | "--min-cells" => {
                        let flag = args[i].as_str();
                        let v = args
                            .get(i + 1)
                            .ok_or_else(|| format!("missing value for {flag}"))?;
                        let n: usize = v
                            .parse()
                            .map_err(|_| format!("invalid {flag} `{v}`"))?;
                        expected_cells = Some(expected_cells.map_or(n, |prev| prev.max(n)));
                        i += 2;
                    }
                    "--strict-cells" => {
                        strict_cells = true;
                        i += 1;
                    }
                    "--drift-baseline" => {
                        let v = args
                            .get(i + 1)
                            .ok_or("missing value for --drift-baseline")?;
                        drift_baseline = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--drift-threshold-bps" => {
                        let v = args
                            .get(i + 1)
                            .ok_or("missing value for --drift-threshold-bps")?;
                        drift_threshold_bps = v
                            .parse()
                            .map_err(|_| format!("invalid --drift-threshold-bps `{v}`"))?;
                        i += 2;
                    }
                    "--write-only-on-drift" => {
                        write_only_on_drift = true;
                        i += 1;
                    }
                    other => {
                        return Err(format!(
                            "unexpected argument `{other}` for calibrate-band"
                        ));
                    }
                }
            }
            if inputs.is_empty() {
                return Err(
                    "usage: wrela calibrate-band --in <json_or_dir>... [--out <manifest.json>] [--iqr-cutoff-bps <u32>] [--goodhart-gain-bps <u32>] [--expected-cells <N>|--min-cells <N>] [--strict-cells] [--drift-baseline <manifest.json>] [--drift-threshold-bps <u32>] [--write-only-on-drift]"
                        .to_owned(),
                );
            }
            Ok(CliCommand::CalibrateBand {
                inputs,
                out_path,
                iqr_cutoff_bps,
                goodhart_min_predicted_gain_bps,
                expected_cells,
                strict_cells,
                drift_baseline,
                drift_threshold_bps,
                write_only_on_drift,
            })
        }
        "theory" => {
            let action = args
                .get(2)
                .map(String::as_str)
                .ok_or("usage: wrela theory <admit|reuse|bench> [options]")?;
            match action {
                "admit" => {
                    let mut cas_dir = None;
                    let mut i = 3;
                    while i < args.len() {
                        match args[i].as_str() {
                            "--cas" => {
                                let v = args.get(i + 1).ok_or("missing value for --cas")?;
                                cas_dir = Some(PathBuf::from(v));
                                i += 2;
                            }
                            other => {
                                return Err(format!("unexpected argument `{other}` for theory admit"));
                            }
                        }
                    }
                    let cas_dir = cas_dir.ok_or("usage: wrela theory admit --cas <dir>")?;
                    Ok(CliCommand::Theory(TheoryAction::Admit { cas_dir }))
                }
                "reuse" => {
                    let mut cas_dir = None;
                    let mut producer = TheoryProducerMode::Both;
                    let mut i = 3;
                    while i < args.len() {
                        match args[i].as_str() {
                            "--cas" => {
                                let v = args.get(i + 1).ok_or("missing value for --cas")?;
                                cas_dir = Some(PathBuf::from(v));
                                i += 2;
                            }
                            "--producer" => {
                                let v = args.get(i + 1).ok_or("missing value for --producer")?;
                                producer = TheoryProducerMode::parse(v)?;
                                i += 2;
                            }
                            other => {
                                return Err(format!("unexpected argument `{other}` for theory reuse"));
                            }
                        }
                    }
                    let cas_dir = cas_dir.ok_or(
                        "usage: wrela theory reuse --cas <dir> [--producer <egraph|normalizer|both>]",
                    )?;
                    Ok(CliCommand::Theory(TheoryAction::Reuse { cas_dir, producer }))
                }
                "bench" => {
                    let mut runs = 9usize;
                    let mut i = 3;
                    while i < args.len() {
                        match args[i].as_str() {
                            "--runs" => {
                                let v = args.get(i + 1).ok_or("missing value for --runs")?;
                                runs = v.parse().map_err(|_| format!("invalid --runs `{v}`"))?;
                                i += 2;
                            }
                            other => {
                                return Err(format!("unexpected argument `{other}` for theory bench"));
                            }
                        }
                    }
                    Ok(CliCommand::Theory(TheoryAction::Bench { runs }))
                }
                other => Err(format!(
                    "unknown theory subcommand `{other}` (expected admit|reuse|bench)"
                )),
            }
        }
        "catalog" => Ok(CliCommand::Catalog(catalog_cli::parse_catalog_args(
            &args[2..],
        )?)),
        "submit" => Ok(CliCommand::Rsi(rsi_cli::parse_submit_args(&args[2..])?)),
        "profile-archive" => Ok(CliCommand::Rsi(rsi_cli::parse_profile_archive_args(
            &args[2..],
        )?)),
        "diagnose-proof" => Ok(CliCommand::Rsi(rsi_cli::parse_diagnose_proof_args(
            &args[2..],
        )?)),
        "checker-bench" => Ok(CliCommand::Rsi(rsi_cli::parse_checker_bench_args(
            &args[2..],
        )?)),
        "falsify" => Ok(CliCommand::Accel(accel_cli::AccelCommand::Falsify(
            accel_cli::falsify_cli::parse_falsify_args(&args[2..])?,
        ))),
        "goals" => Ok(CliCommand::Accel(accel_cli::AccelCommand::Goals(
            accel_cli::holes_cli::parse_goals_args(&args[2..])?,
        ))),
        "stitch" => Ok(CliCommand::Accel(accel_cli::AccelCommand::Stitch(
            accel_cli::holes_cli::parse_stitch_args(&args[2..])?,
        ))),
        "sketch" => Ok(CliCommand::Accel(accel_cli::AccelCommand::Sketch(
            accel_cli::sketch_cli::parse_sketch_args(&args[2..])?,
        ))),
        "evolve" => {
            let mut cas_dir = None;
            let mut generations = 2u32;
            let mut bench_runs = None;
            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--cas" => {
                        let v = args.get(i + 1).ok_or("missing value for --cas")?;
                        cas_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--generations" => {
                        let v = args.get(i + 1).ok_or("missing value for --generations")?;
                        generations = v
                            .parse()
                            .map_err(|_| format!("invalid --generations `{v}`"))?;
                        i += 2;
                    }
                    "--bench-runs" => {
                        let v = args.get(i + 1).ok_or("missing value for --bench-runs")?;
                        bench_runs = Some(
                            v.parse()
                                .map_err(|_| format!("invalid --bench-runs `{v}`"))?,
                        );
                        i += 2;
                    }
                    other => return Err(format!("unexpected argument `{other}` for evolve")),
                }
            }
            let cas_dir = cas_dir
                .ok_or("usage: wrela evolve --cas <dir> [--generations <1|2>] [--bench-runs <usize>]")?;
            Ok(CliCommand::Evolve {
                cas_dir,
                generations,
                bench_runs,
            })
        }
        other => Err(format!("unknown subcommand `{other}`")),
    }
}

pub(crate) fn primary_machine(prog: &ProgramIr) -> Result<(&MachineIr, Option<&DeploySpec>), String> {
    if let Some(d) = prog.deploys.first() {
        let m = prog
            .machines
            .get(&d.machine)
            .ok_or_else(|| format!("deploy references unknown machine `{}`", d.machine))?;
        return Ok((m, Some(d)));
    }
    let m = prog
        .machines
        .values()
        .next()
        .ok_or_else(|| "wrela source contains no machine declarations".to_owned())?;
    Ok((m, None))
}

fn abi_from_deploy(deploy: Option<&DeploySpec>, default_abi: WasmAbi) -> Result<WasmAbi, String> {
    match deploy.map(|d| &d.target) {
        None => Ok(default_abi),
        Some(DeployTarget::WasmNarrow) => Ok(WasmAbi::Narrow),
        Some(DeployTarget::WasmMem) => Ok(WasmAbi::Mem),
        Some(DeployTarget::WasmSimd) => Ok(WasmAbi::Simd),
        Some(DeployTarget::Custom(other)) => WasmAbi::parse(other),
    }
}

pub(crate) fn utility_from_deploy(
    machine: &MachineIr,
    deploy: Option<&DeploySpec>,
    override_max_code_size: Option<usize>,
) -> DeploymentUtility {
    let deploy_size_cap = deploy.and_then(|d| {
        d.limits
            .iter()
            .find(|l| l.metric == "code_size")
            .map(|l| l.normalized_value as usize)
    });
    let max_code_size = override_max_code_size.or(deploy_size_cap);
    let horizon_budget = deploy
        .and_then(|d| d.objective.as_ref())
        .and_then(|o| o.budget_fuel)
        .unwrap_or(10_000_000);
    let jobs_per_workload = match machine.name.as_str() {
        "Seats" => box_office_trace().len() as u64,
        "Store" => read_heavy_store_trace().len() as u64,
        "Universe" => {
            let t = particle_batch_trace();
            (t.init_x.len() * t.ticks.len()) as u64
        }
        _ if is_pure_wrapping_i32_machine(machine) => DEFAULT_WRAPPING_I32_PROBES.len() as u64,
        _ => 1,
    };
    let mut u = match max_code_size {
        Some(cap) => DeploymentUtility::compact(cap, horizon_budget, jobs_per_workload),
        None => DeploymentUtility::throughput(horizon_budget, jobs_per_workload),
    };
    u.name = format!("{}_deploy", machine.name.to_lowercase());
    match machine.name.as_str() {
        "Seats" => u.with_required_scope(ProofScope::FiniteDomain),
        "Store" | "Universe" => u.with_trace_only_scope(),
        _ if is_pure_wrapping_i32_machine(machine) => {
            u.with_required_scope(ProofScope::FiniteDomain)
        }
        _ => u,
    }
}

fn resolve_repo_machine(name: &str) -> Result<PathBuf, String> {
    let fname = format!("{name}.wrela");
    let cwd_rel = PathBuf::from("specs/contracts").join(&fname);
    if cwd_rel.is_file() {
        return Ok(cwd_rel);
    }
    let manifest_rel = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../specs/contracts")
        .join(&fname);
    if manifest_rel.is_file() {
        return Ok(manifest_rel);
    }
    Err(format!("could not locate machine file `{fname}`"))
}

fn repo_eq_checker_spec_path() -> PathBuf {
    let cwd_rel = PathBuf::from("specs/contracts/eq_checker.rs");
    if cwd_rel.is_file() {
        cwd_rel
    } else {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../specs/contracts/eq_checker.rs")
    }
}

pub fn execute_command_with_status(cmd: &CliCommand) -> Result<(String, i32), String> {
    if let CliCommand::Rsi(rsi_cmd) = cmd {
        return rsi_cli::execute_rsi_command_with_status(rsi_cmd);
    }
    if let CliCommand::Accel(accel_cmd) = cmd {
        return accel_cli::execute_accel_command_with_status(accel_cmd);
    }
    if let CliCommand::Check {
        machine_path,
        json,
        max_depth,
    } = cmd
    {
        let mut cfg = MachineCheckConfig::default();
        if let Some(d) = max_depth {
            cfg.max_depth = *d;
        }
        let report = check_wrela_file(machine_path, cfg)?;
        let out = if *json {
            report.to_json()
        } else {
            report.to_text()
        };
        let exit_code = if report.ok { 0 } else { EXIT_CODE_ERROR };
        return Ok((out, exit_code));
    }
    if let CliCommand::Explain {
        machine_path,
        json,
        hol: true,
        check_pinned,
        pinned_path,
        ..
    } = cmd
    {
        return explain_hol::cmd_explain_hol_with_status(
            machine_path,
            *check_pinned,
            pinned_path.as_deref(),
            *json,
        );
    }
    let out = execute_command(cmd)?;
    Ok((out, 0))
}

pub fn execute_command(cmd: &CliCommand) -> Result<String, String> {
    match cmd {
        CliCommand::Check {
            machine_path,
            json,
            max_depth,
        } => {
            let mut cfg = MachineCheckConfig::default();
            if let Some(d) = max_depth {
                cfg.max_depth = *d;
            }
            let report = check_wrela_file(machine_path, cfg)?;
            Ok(if *json {
                report.to_json()
            } else {
                report.to_text()
            })
        }
        CliCommand::Compile {
            machine_path,
            plan,
            out_dir,
            joint,
            budget,
            cas_dir,
            workload,
        } => {
            if *joint {
                cmd_compile_joint(
                    machine_path,
                    *workload,
                    *budget,
                    cas_dir.as_deref(),
                    out_dir.as_deref(),
                )
            } else {
                cmd_compile(machine_path, *plan, out_dir.as_deref())
            }
        }
        CliCommand::Mine { machine, cas_dir } => cmd_mine(machine, cas_dir.as_deref()),
        CliCommand::Search {
            machine_path,
            cost_model,
            max_code_size,
            cas_dir,
            optimizer,
        } => cmd_search(
            machine_path,
            cost_model,
            *max_code_size,
            cas_dir.as_deref(),
            *optimizer,
        ),
        CliCommand::Explain {
            machine_path,
            cost_model,
            max_code_size,
            cas_dir,
            optimizer,
            band_path,
            json,
            profile_constraints,
            profile_max_fuel,
            profile_max_wall_ms,
            hol,
            check_pinned,
            pinned_path,
        } => {
            if *hol {
                let (out, code) = explain_hol::cmd_explain_hol_with_status(
                    machine_path,
                    *check_pinned,
                    pinned_path.as_deref(),
                    *json,
                )?;
                if code != 0 {
                    return Err(out);
                }
                return Ok(out);
            }
            let mut budget = ConstraintProfilerBudget::default();
            if let Some(f) = profile_max_fuel {
                budget.max_fuel = *f;
            }
            if let Some(ms) = profile_max_wall_ms {
                budget.max_wall_ms = *ms;
            }
            if *json {
                explain_json::cmd_explain_json(
                    machine_path,
                    cost_model,
                    *max_code_size,
                    cas_dir.as_deref(),
                    *optimizer,
                    band_path.as_deref(),
                    budget,
                )
            } else {
                let mut text = cmd_explain(
                    machine_path,
                    cost_model,
                    *max_code_size,
                    cas_dir.as_deref(),
                    *optimizer,
                    band_path.as_deref(),
                )?;
                if *profile_constraints {
                    let src = fs::read_to_string(machine_path)
                        .map_err(|e| format!("read {}: {e}", machine_path.display()))?;
                    let band = match band_path {
                        Some(path) => CalibrationBandManifest::load_from_file(path)?.band(),
                        None => default_calibrated_band_for(cost_model),
                    };
                    let prof = profile_wrela_constraints(
                        &machine_path.to_string_lossy(),
                        &src,
                        &band,
                        budget,
                    )?;
                    let _ = writeln!(text, "\n=== Counterfactual Constraint Profiler (Diagnostic Only) ===");
                    let _ = writeln!(
                        text,
                        "diagnostic_only={} ledger_mutated={} activator_invoked={} used_fuel={}/{} used_ms={:.3}/{} within_budget={}",
                        prof.boundary.diagnostic_only,
                        prof.boundary.ledger_mutated,
                        prof.boundary.activator_invoked,
                        prof.budget.used_fuel,
                        prof.budget.max_fuel,
                        prof.budget.used_ms,
                        prof.budget.max_wall_ms,
                        prof.budget.within_budget,
                    );
                    for rel in &prof.relaxations {
                        let _ = writeln!(
                            text,
                            "  relaxation {}: {} ==> {} | reduction={:.2}x | gen_thm={} | safety_thm={}",
                            rel.id,
                            rel.strict_clause,
                            rel.weak_clause,
                            rel.effect_reduction_ratio,
                            &to_hex(&rel.generalization_thm_hash)[..16],
                            &to_hex(&rel.safety_thm_hash)[..16],
                        );
                    }
                }
                Ok(text)
            }
        }
        CliCommand::Deploy {
            machine_path,
            cas_dir,
            cost_model,
            max_code_size,
            optimizer,
            band_path,
        } => cmd_deploy(
            machine_path,
            cas_dir,
            cost_model,
            *max_code_size,
            *optimizer,
            band_path.as_deref(),
        ),
        CliCommand::Replay {
            cas_dir,
            max_mem_pages,
        } => cmd_replay(cas_dir, *max_mem_pages),
        CliCommand::RunEffects {
            machine_path,
            plan,
            cas_dir,
        } => effects_host::cmd_run_effects(machine_path, *plan, cas_dir.as_deref()),
        CliCommand::Calibrate {
            cost_model,
            rounds,
            cache_mode,
            jit,
            retries,
            iqr_cutoff_bps,
            cpu,
            core_only,
            json_out,
        } => {
            let report = run_calibration_with_options_cli(
                cost_model,
                *rounds,
                *cache_mode,
                *jit,
                *retries,
                *iqr_cutoff_bps,
                cpu.as_deref(),
                *core_only,
            )?;
            let mut out = report.format_table();
            if let Some(path) = json_out {
                if let Some(parent) = path.parent() {
                    if !parent.as_os_str().is_empty() {
                        fs::create_dir_all(parent)
                            .map_err(|e| format!("create dir {}: {e}", parent.display()))?;
                    }
                }
                fs::write(path, report.to_json())
                    .map_err(|e| format!("write calibration JSON {}: {e}", path.display()))?;
                let _ = writeln!(out, "wrote_calibration_json={}", path.display());
            }
            Ok(out)
        }
        CliCommand::CalibrateBand {
            inputs,
            out_path,
            iqr_cutoff_bps,
            goodhart_min_predicted_gain_bps,
            expected_cells,
            strict_cells,
            drift_baseline,
            drift_threshold_bps,
            write_only_on_drift,
        } => cmd_calibrate_band(
            inputs,
            out_path.as_deref(),
            *iqr_cutoff_bps,
            *goodhart_min_predicted_gain_bps,
            *expected_cells,
            *strict_cells,
            drift_baseline.as_deref(),
            *drift_threshold_bps,
            *write_only_on_drift,
        ),
        CliCommand::Theory(action) => cmd_theory(action),
        CliCommand::Catalog(action) => catalog_cli::execute_catalog_action(action),
        CliCommand::Rsi(rsi_cmd) => rsi_cli::execute_rsi_command_with_status(rsi_cmd).map(|(out, _)| out),
        CliCommand::Accel(accel_cmd) => {
            accel_cli::execute_accel_command_with_status(accel_cmd).map(|(out, _)| out)
        }
        CliCommand::Evolve {
            cas_dir,
            generations,
            bench_runs,
        } => cmd_evolve(cas_dir, *generations, *bench_runs),
    }
}

fn cmd_compile(
    machine_path: &Path,
    plan: PlanSelection,
    out_dir: Option<&Path>,
) -> Result<String, String> {
    let prog = compile_wrela_file(machine_path).map_err(|e| e.to_string())?;
    let (machine, deploy) = primary_machine(&prog)?;
    let target_str = deploy.map_or_else(|| "wasm.narrow".to_owned(), |d| d.target.to_string());

    let mut artifacts: Vec<(String, Vec<u8>, String)> = Vec::new();
    match machine.name.as_str() {
        "DurableStore" | "Renderer" => {
            artifacts.extend(effects_host::compile_effect_machine_plans(
                machine, &prog, plan,
            )?);
        }
        "Seats" => {
            if matches!(plan, PlanSelection::Ref | PlanSelection::All) {
                let p = lower_seats_reference(machine).map_err(|e| e.to_string())?;
                let rep = verify_seats_plan_exhaustive(
                    machine,
                    SeatsPlanKind::Reference,
                    &p.wasm,
                    DEFAULT_STEP_FUEL,
                )
                .map_err(|e| e.to_string())?;
                artifacts.push((
                    "seats_reference".to_owned(),
                    p.wasm,
                    format!(
                        "verified {}/128 cases, max_fuel={}",
                        rep.cases_checked, rep.max_fuel
                    ),
                ));
            }
            if matches!(plan, PlanSelection::Opt | PlanSelection::All) {
                let p = lower_seats_bitset(machine).map_err(|e| e.to_string())?;
                let rep = verify_seats_plan_exhaustive(
                    machine,
                    SeatsPlanKind::Bitset,
                    &p.wasm,
                    DEFAULT_STEP_FUEL,
                )
                .map_err(|e| e.to_string())?;
                artifacts.push((
                    "seats_bitset".to_owned(),
                    p.wasm,
                    format!(
                        "verified {}/128 cases, max_fuel={}",
                        rep.cases_checked, rep.max_fuel
                    ),
                ));
            }
        }
        "Store" => {
            let trace = read_heavy_store_trace();
            let mut ref_model = StoreRefModel::new();
            let (ref_outs, ref_digest) = ref_model.run_trace(&trace);
            if matches!(plan, PlanSelection::Ref | PlanSelection::All) {
                let p = lower_store_full_scan(machine).map_err(|e| e.to_string())?;
                let res = run_store_plan_wasm(&p, &trace, 10_000_000).map_err(|e| e.to_string())?;
                if res.digest != ref_digest || res.outputs != ref_outs {
                    return Err("store_full_scan validation mismatch".to_owned());
                }
                artifacts.push((
                    p.name,
                    p.wasm,
                    format!(
                        "validated {} events, digest=0x{:08x}, fuel={}",
                        trace.len(),
                        res.digest,
                        res.fuel_used
                    ),
                ));
            }
            if matches!(plan, PlanSelection::Opt | PlanSelection::All) {
                let p = lower_store_ivm_indexed(machine).map_err(|e| e.to_string())?;
                let res = run_store_plan_wasm(&p, &trace, 10_000_000).map_err(|e| e.to_string())?;
                if res.digest != ref_digest || res.outputs != ref_outs {
                    return Err("store_ivm_indexed validation mismatch".to_owned());
                }
                artifacts.push((
                    p.name,
                    p.wasm,
                    format!(
                        "validated {} events, digest=0x{:08x}, fuel={}",
                        trace.len(),
                        res.digest,
                        res.fuel_used
                    ),
                ));
            }
        }
        "Universe" => {
            let trace = particle_batch_trace();
            if matches!(plan, PlanSelection::Ref | PlanSelection::All) {
                let p = lower_universe_aos(machine).map_err(|e| e.to_string())?;
                let rep = validate_universe_plan(&p, &trace, None, 10_000_000)
                    .map_err(|e| e.to_string())?;
                artifacts.push((
                    p.name,
                    p.wasm,
                    format!(
                        "exact_match={} max_err=({},{}) fuel={}",
                        rep.exact_match, rep.max_pos_error_q16, rep.max_vel_error_q16, rep.fuel_used
                    ),
                ));
            }
            if matches!(plan, PlanSelection::Opt | PlanSelection::All) {
                let p = lower_universe_fused_soa(machine).map_err(|e| e.to_string())?;
                let rep = validate_universe_plan(&p, &trace, None, 10_000_000)
                    .map_err(|e| e.to_string())?;
                artifacts.push((
                    p.name,
                    p.wasm,
                    format!(
                        "exact_match={} max_err=({},{}) fuel={}",
                        rep.exact_match, rep.max_pos_error_q16, rep.max_vel_error_q16, rep.fuel_used
                    ),
                ));
            }
        }
        other => {
            if let Ok(spec) = extract_wrapping_i32_machine_spec(machine) {
                let base_name = format!("{}_baseline", machine.name.to_lowercase());
                let base_plan = lower_wrapping_i32_expr(&base_name, &spec.expr, &spec.binders)
                    .map_err(|e| e.to_string())?;
                if matches!(plan, PlanSelection::Ref | PlanSelection::All) {
                    let rep = validate_emitted_wrapping_i32_bytes(
                        &base_plan.wasm,
                        &base_plan.wasm,
                        &spec.expr,
                        &spec.expr,
                        &DEFAULT_WRAPPING_I32_PROBES,
                        DEFAULT_WRAPPING_I32_FUEL,
                    )
                    .map_err(|e| e.to_string())?;
                    artifacts.push((
                        base_name,
                        base_plan.wasm.clone(),
                        format!(
                            "validated {} probes, max_fuel={}, instrs={}, asm=[{}]",
                            rep.probe_cases.len(),
                            rep.baseline_max_fuel,
                            base_plan.instructions.len(),
                            base_plan.disassembly()
                        ),
                    ));
                }
                if matches!(plan, PlanSelection::Opt | PlanSelection::All) {
                    let ext_name = format!("{}_extracted", machine.name.to_lowercase());
                    let rw = optimize_wrapping_i32(
                        &spec.expr,
                        &spec.binders,
                        ArithDomain::ExactWrappingI32,
                        &[],
                        &WrappingI32CostModel::default(),
                        16,
                        2000,
                    )?;
                    match prove_extracted_rewrite(&rw, ProverBudget::default()) {
                        ProverOutcome::Proved(art) => {
                            let ext_plan =
                                lower_wrapping_i32_expr(&ext_name, &rw.extracted, &rw.binders)
                                    .map_err(|e| e.to_string())?;
                            let rep = validate_emitted_wrapping_i32_bytes(
                                &base_plan.wasm,
                                &ext_plan.wasm,
                                &rw.original,
                                &rw.extracted,
                                &DEFAULT_WRAPPING_I32_PROBES,
                                DEFAULT_WRAPPING_I32_FUEL,
                            )
                            .map_err(|e| e.to_string())?;
                            artifacts.push((
                                ext_name,
                                ext_plan.wasm.clone(),
                                format!(
                                    "rewrite={} => {}, symbolic_thm={} ({} ops), validated {} probes, max_fuel={} (was {}), instrs={} (was {}), asm=[{}]",
                                    rw.original,
                                    rw.extracted,
                                    &to_hex(&art.expected_thm_hash)[..16],
                                    art.proof_op_count,
                                    rep.probe_cases.len(),
                                    rep.extracted_max_fuel,
                                    rep.baseline_max_fuel,
                                    ext_plan.instructions.len(),
                                    base_plan.instructions.len(),
                                    ext_plan.disassembly()
                                ),
                            ));
                        }
                        ProverOutcome::Unknown(reason) => {
                            artifacts.push((
                                format!("{ext_name}_fallback_baseline"),
                                base_plan.wasm.clone(),
                                format!(
                                    "fallback_baseline (prover unknown: {reason}), asm=[{}]",
                                    base_plan.disassembly()
                                ),
                            ));
                        }
                        ProverOutcome::Timeout => {
                            artifacts.push((
                                format!("{ext_name}_fallback_baseline"),
                                base_plan.wasm.clone(),
                                format!(
                                    "fallback_baseline (prover timeout), asm=[{}]",
                                    base_plan.disassembly()
                                ),
                            ));
                        }
                    }
                }
            } else {
                return Err(format!(
                    "elaborated `{other}` IR successfully, but no Wasm lowering backend is registered for `{other}`"
                ));
            }
        }
    }

    if let Some(dir) = out_dir {
        fs::create_dir_all(dir).map_err(|e| format!("create out dir: {e}"))?;
        for (name, wasm, _) in &artifacts {
            let p = dir.join(format!("{name}.wasm"));
            fs::write(&p, wasm).map_err(|e| format!("write {}: {e}", p.display()))?;
        }
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "COMPILED machine={} target={} plans={}",
        machine.name,
        target_str,
        artifacts.len()
    );
    for (name, wasm, status) in &artifacts {
        let hash = sha256(wasm);
        let _ = writeln!(
            out,
            "  - {name}: {}B | sha256={} | {status}",
            wasm.len(),
            &to_hex(&hash)[..16]
        );
    }
    if let Some(dir) = out_dir {
        let _ = writeln!(out, "wrote artifacts to {}", dir.display());
    }
    Ok(out)
}

fn cmd_compile_joint(
    machine_path: &Path,
    workload: JointWorkloadKind,
    budget_opt: Option<u64>,
    cas_dir: Option<&Path>,
    out_dir: Option<&Path>,
) -> Result<String, String> {
    let (spec, deployment, init_deciders, default_budget) = match workload {
        JointWorkloadKind::Machine => {
            let prog = compile_wrela_file(machine_path).map_err(|e| e.to_string())?;
            let (machine, deploy) = primary_machine(&prog)?;
            let w32_spec = extract_wrapping_i32_machine_spec(machine).map_err(|e| {
                format!(
                    "--joint machine mode currently supports pure wrapping-i32 machines (`{}`): {e}",
                    machine.name
                )
            })?;
            let util = utility_from_deploy(machine, deploy, None)
                .with_proof_cost_weights(ProofCostWeights::balanced());
            (
                CompileSpec::from_wrapping_i32_machine(
                    machine.name.clone(),
                    w32_spec.expr,
                    w32_spec.binders,
                ),
                util,
                false,
                20_000u64,
            )
        }
        JointWorkloadKind::Bv8 => (
            default_bv8_fragment_workload()?,
            DeploymentUtility::throughput(1_000_000, 10)
                .with_required_scope(ProofScope::UniversalFunction)
                .with_proof_cost_weights(ProofCostWeights::balanced()),
            true,
            10_000u64,
        ),
        JointWorkloadKind::Quad32 => (
            default_quad_z32_fragment_workload()?,
            DeploymentUtility::throughput(1_000_000, 6)
                .with_required_scope(ProofScope::UniversalFunction)
                .with_proof_cost_weights(ProofCostWeights::balanced()),
            true,
            6_000u64,
        ),
        JointWorkloadKind::DemandMine => (
            default_demand_mining_wrapping_i32_workload(),
            DeploymentUtility::throughput(1_000_000, 8)
                .with_required_scope(ProofScope::UniversalFunction)
                .with_proof_cost_weights(ProofCostWeights::balanced()),
            false,
            1_500u64,
        ),
    };

    let total_budget = budget_opt.unwrap_or(default_budget);
    let budget = TotalCompileBudget::from_total(total_budget);

    let mut core_joint = match cas_dir {
        Some(dir) => Core::open(dir).map_err(|e| format!("open cas: {e}"))?,
        None => Core::in_memory(),
    };
    let mut arch_joint = if init_deciders {
        JointCompileArchive::with_deciders(&mut core_joint)?
    } else {
        JointCompileArchive::new()
    };

    let joint_res = joint_compile(&mut core_joint, &spec, &deployment, &mut arch_joint, budget);

    let mut core_dec = Core::in_memory();
    let mut arch_dec = if init_deciders {
        JointCompileArchive::with_deciders(&mut core_dec)?
    } else {
        JointCompileArchive::new()
    };
    let dec_res = decoupled_compile(&mut core_dec, &spec, &deployment, &mut arch_dec, budget);

    let joint_rep = joint_res.map_err(|e| format!("joint compile failed: {e}"))?;

    if let Some(dir) = out_dir {
        fs::create_dir_all(dir).map_err(|e| format!("create out dir: {e}"))?;
        let p = dir.join(format!("{}.wasm", joint_rep.champion_id));
        fs::write(&p, &joint_rep.champion_wasm)
            .map_err(|e| format!("write {}: {e}", p.display()))?;
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "JOINT_COMPILE spec={} budget={} mode=joint_vs_decoupled",
        spec.name(),
        total_budget
    );
    let _ = writeln!(
        out,
        "  joint:     status=OK champion={} runtime_fuel={} peak={} size={}B U_D={} strategy={} fragment={} mined_lemmas={} scope={}",
        joint_rep.champion_id,
        joint_rep.runtime_fuel,
        joint_rep.peak_cost,
        joint_rep.code_size,
        joint_rep.utility_score,
        joint_rep.proof_strategy,
        joint_rep
            .used_certified_fragment
            .map_or("none", |f| f.as_str()),
        joint_rep.mined_lemmas.len(),
        joint_rep.verified_scope,
    );
    let _ = writeln!(
        out,
        "             budget_spent: compile_total={} (search={} cert_prod={} check={} rollout={}) holb_bytes={} replay_proof_ops={}",
        joint_rep.spent.compile_total(),
        joint_rep.spent.search_fuel,
        joint_rep.spent.cert_prod_fuel,
        joint_rep.spent.check_fuel,
        joint_rep.spent.rollout_fuel,
        joint_rep.proof_cost.holb_bytes,
        joint_rep.proof_cost.replay_proof_ops,
    );
    let _ = writeln!(
        out,
        "             primary_thm={} implements_thm={} resource_bound_thm={}",
        &to_hex(&joint_rep.primary_thm_hash)[..16],
        joint_rep
            .implements_thm_hash
            .as_ref()
            .map_or_else(|| "none".to_owned(), |h| to_hex(h)[..16].to_owned()),
        joint_rep
            .resource_bound_thm_hash
            .as_ref()
            .map_or_else(|| "none".to_owned(), |h| to_hex(h)[..16].to_owned()),
    );

    match dec_res {
        Ok(dec_rep) => {
            let _ = writeln!(
                out,
                "  decoupled: status=OK champion={} runtime_fuel={} size={}B strategy={} compile_total={} (search={} cert_prod={} check={} rollout={}) holb_bytes={} replay_proof_ops={}",
                dec_rep.champion_id,
                dec_rep.runtime_fuel,
                dec_rep.code_size,
                dec_rep.proof_strategy,
                dec_rep.spent.compile_total(),
                dec_rep.spent.search_fuel,
                dec_rep.spent.cert_prod_fuel,
                dec_rep.spent.check_fuel,
                dec_rep.spent.rollout_fuel,
                dec_rep.proof_cost.holb_bytes,
                dec_rep.proof_cost.replay_proof_ops,
            );
            let saved = dec_rep
                .spent
                .compile_total()
                .saturating_sub(joint_rep.spent.compile_total());
            let _ = writeln!(
                out,
                "  comparison: joint_compile_total={} vs decoupled_compile_total={} (saved={} budget units, {:.2}x)",
                joint_rep.spent.compile_total(),
                dec_rep.spent.compile_total(),
                saved,
                dec_rep.spent.compile_total() as f64 / joint_rep.spent.compile_total().max(1) as f64,
            );
        }
        Err(err) => {
            let _ = writeln!(out, "  decoupled: status=STALLED reason={err}");
            let _ = writeln!(
                out,
                "  comparison: joint SUCCEEDED within budget={total_budget} (compile_total={}) where decoupled STALLED",
                joint_rep.spent.compile_total()
            );
        }
    }

    if let Some(dir) = cas_dir {
        let ctx = CompressionContext {
            lemma_library: arch_joint.lemma_library.clone(),
            decider_hashes: arch_joint.decider_hashes,
            decider_procs: arch_joint.decider_procs.clone(),
            ..CompressionContext::default()
        };
        let comp = compress_cas_corpus(dir, &ctx)
            .map_err(|e| format!("post-hoc proof compression failed: {e}"))?;
        let replayed = Core::replay(dir).map_err(|e| format!("CAS replay after compression failed: {e}"))?;
        let _ = writeln!(
            out,
            "  post_hoc_compress: compressed={}/{} proof_ops={}->{} (-{}) holb_bytes={}B->{}B (-{}B) thm_hashes_identical={} ledger_unchanged={}",
            comp.compressed_entries,
            comp.total_entries,
            comp.original_total_proof_ops,
            comp.compressed_total_proof_ops,
            comp.proof_ops_saved(),
            comp.original_total_holb_bytes,
            comp.compressed_total_holb_bytes,
            comp.holb_bytes_saved(),
            comp.all_thm_hashes_bit_identical,
            comp.ledger_unchanged,
        );
        let _ = writeln!(
            out,
            "  cas_replay: OK entries={} wasm_modules={} non_foundational_axioms={}",
            replayed.entries().len(),
            replayed.wasm_count(),
            replayed
                .entries()
                .iter()
                .filter(|e| (e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS) != 0)
                .count(),
        );
    }

    Ok(out)
}

fn cmd_evolve(cas_dir: &Path, generations: u32, bench_runs: Option<usize>) -> Result<String, String> {
    let cfg = RecursiveEvolutionConfig {
        generations,
        ..RecursiveEvolutionConfig::default()
    };
    let report = run_recursive_policy_evolution(cas_dir, cfg)?;
    let inc = &report.held_out_incumbent_horizon;
    let g1 = &report.held_out_gen1_horizon;
    let fin = &report.held_out_final_horizon;
    let mut out = String::new();
    let _ = writeln!(
        out,
        "EVOLVE_OK cas={} generations={} initial_policy={} final_policy={} util_anchor={} wasm_modules={} ledger_entries={} activations_verified={} non_foundational_axioms={} elapsed_ms={:.3}",
        cas_dir.display(),
        report.upgrades.len(),
        &to_hex(&report.initial_policy_hash)[..16],
        &to_hex(&report.final_policy_hash)[..16],
        &to_hex(&report.pinned_anchor.anchor_digest)[..16],
        report.cas_wasm_modules,
        report.cas_ledger_entries,
        report.replayed_activations,
        report.non_foundational_axioms,
        report.elapsed_ms,
    );
    for up in &report.upgrades {
        let _ = writeln!(
            out,
            "  policy_upgrade: gen={} label={} from={} to={} install_now={} > continue={} switch_thm={} upfront_fuel={}",
            up.generation,
            up.label,
            &to_hex(&up.from_policy_hash)[..16],
            &to_hex(&up.to_policy_hash)[..16],
            up.rollout_outcome.install_now,
            up.rollout_outcome.continue_current,
            &to_hex(&up.switch_thm_hash)[..16],
            up.overhead.total(),
        );
    }
    let _ = writeln!(
        out,
        "  held_out_horizon: horizon={} | incumbent_v0: utility={} eff={:.3}/1M sweep_fuel={} | gen1_v1: utility={} eff={:.3}/1M upfront={} sweep_fuel={} | final: utility={} eff={:.3}/1M upfront={} sweep_fuel={} | gain={:.2}x",
        inc.horizon_fuel,
        inc.total_horizon_utility,
        inc.certified_plus_obligations_per_million_fuel,
        report.held_out_incumbent_sweep.total_sweep_fuel,
        g1.total_horizon_utility,
        g1.certified_plus_obligations_per_million_fuel,
        g1.upfront_overhead.total(),
        report.held_out_gen1_sweep.total_sweep_fuel,
        fin.total_horizon_utility,
        fin.certified_plus_obligations_per_million_fuel,
        fin.upfront_overhead.total(),
        report.held_out_final_sweep.total_sweep_fuel,
        fin.total_horizon_utility as f64 / inc.total_horizon_utility.max(1) as f64,
    );
    if let Some(runs) = bench_runs {
        let perf_root = std::env::temp_dir().join(format!("wrela_cli_pr31_perf_{}", std::process::id()));
        let _ = fs::remove_dir_all(&perf_root);
        fs::create_dir_all(&perf_root)
            .map_err(|e| format!("create perf temp dir {}: {e}", perf_root.display()))?;
        let perf = benchmark_recursive_policy_perf(&perf_root, runs, cfg)?;
        let _ = fs::remove_dir_all(&perf_root);
        let range = |v: &[f64]| -> (f64, f64) {
            let min = v.iter().copied().fold(f64::INFINITY, f64::min);
            let max = v.iter().copied().fold(f64::NEG_INFINITY, f64::max);
            (min, max)
        };
        let (i_lo, i_hi) = range(&perf.incumbent_wall_ms);
        let (g2_lo, g2_hi) = range(&perf.gen2_wall_ms);
        let _ = writeln!(
            out,
            "  perf: runs={} incumbent_ms={:.3}[{:.3}..{:.3}] upgraded_ms={:.3}[{:.3}..{:.3}] wall_speedup={:.2}x",
            perf.runs,
            perf.incumbent_median_ms,
            i_lo,
            i_hi,
            perf.gen2_median_ms,
            g2_lo,
            g2_hi,
            perf.incumbent_median_ms / perf.gen2_median_ms.max(0.001),
        );
    }
    Ok(out)
}

fn cmd_mine(machine: &str, cas_dir: Option<&Path>) -> Result<String, String> {
    if machine == "discovery" {
        let dir = cas_dir.ok_or(
            "wrela mine --machine discovery requires --cas <dir> (or use `wrela evolve --cas <dir>`)",
        )?;
        return cmd_evolve(dir, 2, None);
    }
    let mut out = String::new();
    if machine == "prog2" {
        let train = training_pairs();
        let held = held_out_pairs();
        let catalog = mine_all_families(&train, &held)?;
        let mut archive = ParetoArchive::new();
        let mut admitted_count = 0usize;

        if let Some(dir) = cas_dir {
            let spec = load_eq_checker_spec(&repo_eq_checker_spec_path())
                .map_err(|e| format!("load eq_checker spec: {e}"))?;
            let mut core = Core::open(dir).map_err(|e| format!("open cas: {e}"))?;
            let prelude = admit_prelude(&mut core).map_err(|e| format!("admit prelude: {e}"))?;
            admit_eq_checker_spec(&mut core, &spec).map_err(|e| format!("admit spec: {e}"))?;
            let prepared = prepare_verification_domain(&mut core, &train)
                .map_err(|e| format!("prepare domain: {e}"))?;
            let ctx = CertContext {
                prelude: &prelude,
                spec: &spec,
                prepared: &prepared,
            };
            for cand in &catalog.candidates {
                let verified = certify_and_admit_checker(
                    &mut core,
                    &ctx,
                    cand.id.clone(),
                    cand.wasm.clone(),
                    None,
                )
                .map_err(|e| format!("certify {}: {e}", cand.id))?;
                let mut entry = cand.to_archive_entry();
                entry.sound_thm_hash = Some(verified.sound_thm_hash);
                entry.resource_bound_thm_hash = Some(verified.resource_bound_thm_hash);
                archive.insert(entry);
                admitted_count += 1;
            }
        } else {
            for cand in &catalog.candidates {
                archive.insert(cand.to_archive_entry());
            }
        }

        let frontier = archive.pareto_frontier();
        let grid = archive.map_elites_grid();
        let primitives = ArchivePrimitiveIndex::from_archive(&archive);
        let cfg = LevinSearchConfig {
            target_train_fuel: 2_850,
            max_code_size: Some(2048),
            max_phase_k: 34,
        };
        let flat = run_levin_search(&train, &primitives, false, cfg)?;
        let adaptive = run_levin_search(&train, &primitives, true, cfg)?;

        let _ = writeln!(
            out,
            "MINED machine=prog2 candidates={} pareto_frontier={} map_elites_niches={} cas_admitted={}",
            catalog.candidates.len(),
            frontier.len(),
            grid.len(),
            admitted_count
        );
        let _ = writeln!(
            out,
            "levin_search: flat_fuel={} vs adaptive_fuel={} (speedup={:.2}x)",
            flat.total_search_fuel,
            adaptive.total_search_fuel,
            flat.total_search_fuel as f64 / adaptive.total_search_fuel.max(1) as f64
        );
        for f in &frontier {
            let _ = writeln!(
                out,
                "  frontier: {} ({}) | fuel={} | size={}B | peak={}",
                f.id,
                f.family.as_str(),
                f.metrics.train_fuel,
                f.metrics.code_size,
                f.metrics.peak_pair_fuel
            );
        }
        return Ok(out);
    }

    let path = resolve_repo_machine(machine)?;
    let prog = compile_wrela_file(&path).map_err(|e| e.to_string())?;
    let (ir, deploy) = primary_machine(&prog)?;
    let cm = CostModel::throughput_x86();
    let util = utility_from_deploy(ir, deploy, None);
    let report = search_machine_plans(ir, &cm, &util, false)?;

    let mut cas_summary = "none".to_owned();
    if let Some(dir) = cas_dir {
        let mut core = Core::open(dir).map_err(|e| format!("open cas: {e}"))?;
        match ir.name.as_str() {
            "Seats" => {
                let adm = admit_seats_refinement_and_migration(&mut core, ir, deploy)
                    .map_err(|e| format!("admit seats: {e}"))?;
                cas_summary = format!(
                    "admitted refines={} (axioms_bad={})",
                    &to_hex(&adm.refines_thm)[..16],
                    adm.non_foundational_axioms
                );
            }
            "Store" => {
                let trace = read_heavy_store_trace();
                let mut ref_model = StoreRefModel::new();
                let (_, digest) = ref_model.run_trace(&trace);
                let enc = encode_store_trace(&trace);
                let ref_c = &report.candidates[0];
                let opt_c = &report.candidates[1];
                let adm = admit_trace_pair_proofs(
                    &mut core,
                    C_STORE_TRACE_SPEC,
                    &ref_c.wasm,
                    ref_c.unit_fuel,
                    &opt_c.wasm,
                    opt_c.unit_fuel,
                    &enc,
                    digest,
                )?;
                let _ = core
                    .admit(
                        &adm.refines_holb,
                        Relationship::Refines {
                            old_module_hash: adm.ref_hash,
                            new_module_hash: adm.opt_hash,
                            spec_hash: adm.spec_hash,
                        },
                    )
                    .map_err(|e| format!("admit store refines: {e}"))?;
                cas_summary = format!("admitted store spec={}", &to_hex(&adm.spec_hash)[..16]);
            }
            "Universe" => {
                let trace = particle_batch_trace();
                let (_, _, digest) = eval_universe_reference(&trace);
                let enc = encode_universe_trace(&trace);
                let ref_c = &report.candidates[0];
                let opt_c = &report.candidates[1];
                let adm = admit_trace_pair_proofs(
                    &mut core,
                    C_UNIVERSE_TRACE_SPEC,
                    &ref_c.wasm,
                    ref_c.unit_fuel,
                    &opt_c.wasm,
                    opt_c.unit_fuel,
                    &enc,
                    digest,
                )?;
                let _ = core
                    .admit(
                        &adm.refines_holb,
                        Relationship::Refines {
                            old_module_hash: adm.ref_hash,
                            new_module_hash: adm.opt_hash,
                            spec_hash: adm.spec_hash,
                        },
                    )
                    .map_err(|e| format!("admit universe refines: {e}"))?;
                cas_summary = format!("admitted universe spec={}", &to_hex(&adm.spec_hash)[..16]);
            }
            _ => {}
        }
    }

    let _ = writeln!(
        out,
        "MINED machine={} candidates={} pareto_frontier={} map_elites_niches={} egraph_rewrites={} cas={}",
        ir.name,
        report.candidates.len(),
        report.archive.qd.pareto_frontier().len(),
        report.archive.qd.map_elites_grid().len(),
        report.egraph_rewrites.len(),
        cas_summary
    );
    for c in &report.candidates {
        let _ = writeln!(
            out,
            "  candidate: {} | fuel={} | cost({})={} | size={}B",
            c.id, c.unit_fuel, cm.name, c.breakdown.total_cost, c.code_size
        );
    }
    Ok(out)
}

fn cmd_search(
    machine_path: &Path,
    cost_model: &CostModel,
    max_code_size: Option<usize>,
    cas_dir: Option<&Path>,
    optimizer: OptimizerMode,
) -> Result<String, String> {
    let prog = compile_wrela_file(machine_path).map_err(|e| e.to_string())?;
    let (ir, deploy) = primary_machine(&prog)?;
    let util = utility_from_deploy(ir, deploy, max_code_size);
    let report = if let Some(dir) = cas_dir {
        let mut core = Core::open(dir).map_err(|e| format!("open cas: {e}"))?;
        let strategy_wasm = match optimizer {
            OptimizerMode::EGraph => emit_default_egraph_strategy_wasm(),
            OptimizerMode::NoOp => emit_baseline_only_strategy_wasm(),
        };
        let strategy_hash = core
            .put_wasm(&strategy_wasm)
            .map_err(|e| format!("put strategy wasm: {e}"))?;
        let rep = search_machine_plans_with_cas_strategy(
            &core,
            &strategy_hash,
            ir,
            cost_model,
            &util,
            false,
            DEFAULT_STRATEGY_FUEL,
        )?;
        let strategy_fuel = rep
            .strategy_selection
            .as_ref()
            .map_or(0, |s| s.fuel_used);
        for c in &rep.candidates {
            let _ = core
                .put_wasm(&c.wasm)
                .map_err(|e| format!("put wasm {}: {e}", c.id))?;
            let rec = CandidateRecipeRecord {
                machine_name: ir.name.clone(),
                candidate_id: c.id.clone(),
                module_hash: c.module_hash,
                recipe: c.recipe.clone(),
                cost_model_name: cost_model.name.clone(),
                total_cost: c.breakdown.total_cost,
                unit_fuel: c.unit_fuel,
                code_size: c.code_size,
                strategy_fuel_used: strategy_fuel,
                implements_thm_hash: None,
                resource_bound_thm_hash: None,
                refines_thm_hash: None,
            };
            core.record_score(rec.to_score_record())
                .map_err(|e| format!("record recipe metadata {}: {e}", c.id))?;
        }
        rep
    } else {
        match optimizer {
            OptimizerMode::EGraph => search_machine_plans(ir, cost_model, &util, false)?,
            OptimizerMode::NoOp => {
                search_machine_plans_with_optimizer(ir, cost_model, &util, false, &NoOpProducer)?
            }
        }
    };

    let mut out = String::new();
    let _ = writeln!(
        out,
        "SEARCH machine={} cost_model={} champion={} U_D={} frontier={} niches={}",
        ir.name,
        cost_model.name,
        report.selection.champion_id,
        report.selection.utility_score,
        report.selection.pareto_frontier_size,
        report.archive.qd.map_elites_grid().len()
    );
    for rw in &report.egraph_rewrites {
        let _ = writeln!(
            out,
            "  egraph[{}]: {} => {} (nodes {}->{}, eclasses={}, saturated={})",
            rw.location,
            rw.original,
            rw.extracted,
            rw.original_nodes,
            rw.extracted_nodes,
            rw.eclasses,
            rw.saturated
        );
    }
    for c in &report.candidates {
        let _ = writeln!(
            out,
            "  plan {}: total_cost={} unit_fuel={} alu={} mem={} stride_pen={} simd={} branch_div={} size={}B",
            c.id,
            c.breakdown.total_cost,
            c.breakdown.unit_fuel,
            c.breakdown.alu_cost,
            c.breakdown.memory_cost,
            c.breakdown.stride_penalty,
            c.breakdown.simd_cost,
            c.breakdown.branch_divergence_penalty,
            c.code_size
        );
    }
    if !report.rejected_before_archive.is_empty() {
        for (id, reason) in &report.rejected_before_archive {
            let _ = writeln!(out, "  contract_rejected {id}: {reason}");
        }
    }
    Ok(out)
}

struct PreparedMachineDeployment {
    selection: DeploymentSelection,
    baseline_hash: Hash,
    baseline_cost: u64,
    opt_id: Option<String>,
    opt_hash: Option<Hash>,
    opt_cost: Option<u64>,
    refines_holb: Option<Vec<u8>>,
    migration_status: MigrationProofStatus,
    baseline_obligation: Obligation,
    opt_obligation: Option<Obligation>,
    upgrade_obligation: Option<Obligation>,
    candidate_records: Vec<CandidateRecipeRecord>,
    symbolic_expr_summary: Option<String>,
}

impl PreparedMachineDeployment {
    fn is_upgrade_selected(&self) -> bool {
        match (self.opt_hash, self.opt_cost) {
            (Some(opt_hash), Some(opt_cost)) => {
                self.selection.champion_hash == opt_hash && opt_cost < self.baseline_cost
            }
            _ => false,
        }
    }

    fn deployment_obligation(&self) -> &Obligation {
        if self.is_upgrade_selected() {
            self.upgrade_obligation
                .as_ref()
                .expect("upgrade obligation present when upgrade selected")
        } else if Some(self.selection.champion_hash) == self.opt_hash {
            self.opt_obligation
                .as_ref()
                .expect("opt obligation present when opt selected")
        } else {
            &self.baseline_obligation
        }
    }
}

fn prepare_verified_baseline_deployment(
    core: &mut Core,
    ir: &MachineIr,
    deploy: Option<&DeploySpec>,
    cost_model: &CostModel,
    util: &DeploymentUtility,
    strategy_hash: Option<Hash>,
    strategy_fuel_used: u64,
) -> Result<PreparedMachineDeployment, String> {
    let mut archive = ParetoArchive::new();
    let mut scores_by_id: BTreeMap<String, (archive_policy::CostScoreBreakdown, u64)> =
        BTreeMap::new();
    let mut obligations_by_id: BTreeMap<String, Obligation> = BTreeMap::new();
    let mut candidate_records = Vec::new();
    let baseline_recipe = RecipeVersion::baseline(strategy_hash);

    let (baseline_hash, baseline_cost, baseline_obligation) = match ir.name.as_str() {
        "Seats" => {
            let abi = abi_from_deploy(deploy, WasmAbi::Narrow)?;
            if abi != WasmAbi::Narrow {
                return Err(format!("Seats requires wasm.narrow ABI, got {abi}"));
            }
            let adm = admit_seats_reference_baseline(core, ir, deploy)
                .map_err(|e| format!("admit seats baseline: {e}"))?;
            let ref_cases: Vec<(u32, u32)> = all_128_cases(ir, SeatsPlanKind::Reference)
                .map_err(|e| e.to_string())?
                .into_iter()
                .map(|c| (c.input_word, c.expected_output_word))
                .collect();
            let bitset_cases: Vec<(u32, u32)> = all_128_cases(ir, SeatsPlanKind::Bitset)
                .map_err(|e| e.to_string())?
                .into_iter()
                .map(|c| (c.input_word, c.expected_output_word))
                .collect();
            let ref_ob = Obligation::for_seats(SeatsObligationSpec {
                ref_cases: &ref_cases,
                bitset_cases: &bitset_cases,
                old_module_hash: None,
                old_fuel: None,
                candidate_module_hash: adm.ref_hash,
                candidate_fuel: adm.ref_verify.max_fuel,
                fuel_cap: DEFAULT_STEP_FUEL,
                migration_required: false,
                migration: None,
            })
            .map_err(|e| format!("build seats baseline obligation: {e}"))?;

            let ref_inputs = build_seats_trace_inputs(ir, SeatsPlanKind::Reference)?;
            let (ref_bd, ref_peak, _) =
                score_module_trace(&adm.ref_plan.wasm, &ref_inputs, DEFAULT_STEP_FUEL, cost_model)
                    .map_err(|e| e.to_string())?;

            archive.insert(ArchivePlanEntry {
                id: "seats_reference".to_owned(),
                family: CandidateFamily::BaselineV0,
                emitter: EmitterKind::DirectNarrowWasm,
                module_hash: adm.ref_hash,
                wasm: adm.ref_plan.wasm.clone(),
                metrics: PlanMetrics {
                    train_fuel: ref_bd.unit_fuel,
                    code_size: adm.ref_plan.code_size,
                    peak_pair_fuel: ref_peak,
                    held_out_fuel: ref_bd.unit_fuel,
                },
                sound_thm_hash: Some(adm.ref_implements_thm),
                resource_bound_thm_hash: Some(adm.ref_resource_bound_thm),
            });
            scores_by_id.insert("seats_reference".to_owned(), (ref_bd, ref_peak));
            obligations_by_id.insert("seats_reference".to_owned(), ref_ob.clone());
            candidate_records.push(CandidateRecipeRecord {
                machine_name: ir.name.clone(),
                candidate_id: "seats_reference".to_owned(),
                module_hash: adm.ref_hash,
                recipe: baseline_recipe,
                cost_model_name: cost_model.name.clone(),
                total_cost: ref_bd.total_cost,
                unit_fuel: ref_bd.unit_fuel,
                code_size: adm.ref_plan.code_size,
                strategy_fuel_used,
                implements_thm_hash: Some(adm.ref_implements_thm),
                resource_bound_thm_hash: Some(adm.ref_resource_bound_thm),
                refines_thm_hash: None,
            });
            (adm.ref_hash, ref_bd.total_cost.max(1), ref_ob)
        }
        "Store" => {
            let abi = abi_from_deploy(deploy, WasmAbi::Mem)?;
            let scan_plan = lower_store_full_scan(ir).map_err(|e| e.to_string())?;
            let trace = read_heavy_store_trace();
            let mut ref_model = StoreRefModel::new();
            let (ref_outs, digest) = ref_model.run_trace(&trace);
            let fuel_cap = 10_000_000u64;
            let scan_run =
                run_store_plan_wasm(&scan_plan, &trace, fuel_cap).map_err(|e| e.to_string())?;
            if scan_run.digest != digest || scan_run.outputs != ref_outs {
                return Err("Store baseline plan failed reference trace validation".to_owned());
            }
            let enc = encode_store_trace(&trace);
            let adm = admit_trace_single_proof(
                core,
                C_STORE_TRACE_SPEC,
                &scan_plan.wasm,
                scan_run.fuel_used,
                &enc,
                digest,
            )?;
            let ref_ob = build_trace_single_obligation(
                "store",
                abi,
                &adm,
                &enc,
                digest,
                fuel_cap,
                util.allow_trace_only,
            )
            .map_err(|e| format!("build store baseline obligation: {e}"))?;

            let inputs = vec![enc];
            let (scan_bd, scan_peak, _) =
                score_module_trace(&scan_plan.wasm, &inputs, fuel_cap, cost_model)
                    .map_err(|e| e.to_string())?;

            archive.insert(ArchivePlanEntry {
                id: scan_plan.name.clone(),
                family: CandidateFamily::BaselineV0,
                emitter: EmitterKind::DirectNarrowWasm,
                module_hash: adm.module_hash,
                wasm: scan_plan.wasm.clone(),
                metrics: PlanMetrics {
                    train_fuel: scan_bd.unit_fuel,
                    code_size: scan_plan.code_size,
                    peak_pair_fuel: scan_peak,
                    held_out_fuel: scan_bd.unit_fuel,
                },
                sound_thm_hash: Some(adm.implements_thm),
                resource_bound_thm_hash: Some(adm.resource_bound_thm),
            });
            scores_by_id.insert(scan_plan.name.clone(), (scan_bd, scan_peak));
            obligations_by_id.insert(scan_plan.name.clone(), ref_ob.clone());
            candidate_records.push(CandidateRecipeRecord {
                machine_name: ir.name.clone(),
                candidate_id: scan_plan.name,
                module_hash: adm.module_hash,
                recipe: baseline_recipe,
                cost_model_name: cost_model.name.clone(),
                total_cost: scan_bd.total_cost,
                unit_fuel: scan_bd.unit_fuel,
                code_size: scan_plan.code_size,
                strategy_fuel_used,
                implements_thm_hash: Some(adm.implements_thm),
                resource_bound_thm_hash: Some(adm.resource_bound_thm),
                refines_thm_hash: None,
            });
            (adm.module_hash, scan_bd.total_cost.max(1), ref_ob)
        }
        "Universe" => {
            let abi = abi_from_deploy(deploy, WasmAbi::Mem)?;
            let aos_plan = lower_universe_aos(ir).map_err(|e| e.to_string())?;
            let trace = particle_batch_trace();
            let (_, _, digest) = eval_universe_reference(&trace);
            let fuel_cap = 10_000_000u64;
            validate_universe_plan(&aos_plan, &trace, None, fuel_cap)
                .map_err(|e| e.to_string())?;
            let aos_run =
                run_universe_plan_wasm(&aos_plan, &trace, fuel_cap).map_err(|e| e.to_string())?;
            let enc = encode_universe_trace(&trace);
            let adm = admit_trace_single_proof(
                core,
                C_UNIVERSE_TRACE_SPEC,
                &aos_plan.wasm,
                aos_run.fuel_used,
                &enc,
                digest,
            )?;
            let ref_ob = build_trace_single_obligation(
                "universe",
                abi,
                &adm,
                &enc,
                digest,
                fuel_cap,
                util.allow_trace_only,
            )
            .map_err(|e| format!("build universe baseline obligation: {e}"))?;

            let inputs = vec![enc];
            let (aos_bd, aos_peak, _) =
                score_module_trace(&aos_plan.wasm, &inputs, fuel_cap, cost_model)
                    .map_err(|e| e.to_string())?;

            archive.insert(ArchivePlanEntry {
                id: aos_plan.name.clone(),
                family: CandidateFamily::BaselineV0,
                emitter: EmitterKind::DirectNarrowWasm,
                module_hash: adm.module_hash,
                wasm: aos_plan.wasm.clone(),
                metrics: PlanMetrics {
                    train_fuel: aos_bd.unit_fuel,
                    code_size: aos_plan.code_size,
                    peak_pair_fuel: aos_peak,
                    held_out_fuel: aos_bd.unit_fuel,
                },
                sound_thm_hash: Some(adm.implements_thm),
                resource_bound_thm_hash: Some(adm.resource_bound_thm),
            });
            scores_by_id.insert(aos_plan.name.clone(), (aos_bd, aos_peak));
            obligations_by_id.insert(aos_plan.name.clone(), ref_ob.clone());
            candidate_records.push(CandidateRecipeRecord {
                machine_name: ir.name.clone(),
                candidate_id: aos_plan.name,
                module_hash: adm.module_hash,
                recipe: baseline_recipe,
                cost_model_name: cost_model.name.clone(),
                total_cost: aos_bd.total_cost,
                unit_fuel: aos_bd.unit_fuel,
                code_size: aos_plan.code_size,
                strategy_fuel_used,
                implements_thm_hash: Some(adm.implements_thm),
                resource_bound_thm_hash: Some(adm.resource_bound_thm),
                refines_thm_hash: None,
            });
            (adm.module_hash, aos_bd.total_cost.max(1), ref_ob)
        }
        other => {
            if let Ok(spec) = extract_wrapping_i32_machine_spec(ir) {
                let abi = abi_from_deploy(deploy, WasmAbi::Narrow)?;
                if abi != WasmAbi::Narrow {
                    return Err(format!(
                        "pure wrapping-i32 machine `{}` requires wasm.narrow ABI, got {abi}",
                        ir.name
                    ));
                }
                let identity_rw = ExtractedRewrite {
                    domain: ArithDomain::ExactWrappingI32,
                    binders: spec.binders.clone(),
                    original: spec.expr.clone(),
                    extracted: spec.expr.clone(),
                    steps: Vec::new(),
                };
                // Baseline-only mode skips symbolic extraction and validates/admits baseline .wasm bytes only.
                let adm = admit_wrapping_i32_rewrite(
                    core,
                    &identity_rw,
                    ProverBudget {
                        max_proof_ops: 0,
                        max_rewrite_steps: 0,
                    },
                    &DEFAULT_WRAPPING_I32_PROBES,
                    DEFAULT_WRAPPING_I32_FUEL,
                    false,
                )
                .map_err(|e| format!("admit wrapping_i32 baseline: {e}"))?;

                let mut ref_ob = Obligation::for_io_table(
                    ir.name.to_lowercase(),
                    abi,
                    C_WRAPPING_I32_IO_SPEC,
                    &adm.emitted_bytes_check.probe_cases,
                    None,
                    None,
                    adm.emitted_bytes_check.baseline_hash,
                    adm.emitted_bytes_check.baseline_max_fuel,
                    DEFAULT_WRAPPING_I32_FUEL,
                )
                .map_err(|e| format!("build wrapping_i32 baseline obligation: {e}"))?;
                ref_ob.fuel_policy.require_resource_bound = true;

                let inputs: Vec<Vec<u8>> = DEFAULT_WRAPPING_I32_PROBES
                    .iter()
                    .map(|x| x.to_le_bytes().to_vec())
                    .collect();
                let (base_bd, base_peak, _) = score_module_trace(
                    &adm.baseline_plan.wasm,
                    &inputs,
                    DEFAULT_WRAPPING_I32_FUEL,
                    cost_model,
                )
                .map_err(|e| e.to_string())?;
                let base_id = format!("{}_baseline", ir.name.to_lowercase());
                archive.insert(ArchivePlanEntry {
                    id: base_id.clone(),
                    family: CandidateFamily::BaselineV0,
                    emitter: EmitterKind::DirectNarrowWasm,
                    module_hash: adm.emitted_bytes_check.baseline_hash,
                    wasm: adm.baseline_plan.wasm.clone(),
                    metrics: PlanMetrics {
                        train_fuel: base_bd.unit_fuel,
                        code_size: adm.baseline_plan.code_size,
                        peak_pair_fuel: base_peak,
                        held_out_fuel: base_bd.unit_fuel,
                    },
                    sound_thm_hash: Some(adm.emitted_bytes_check.baseline_implements_thm),
                    resource_bound_thm_hash: Some(
                        adm.emitted_bytes_check.baseline_resource_bound_thm,
                    ),
                });
                scores_by_id.insert(base_id.clone(), (base_bd, base_peak));
                obligations_by_id.insert(base_id.clone(), ref_ob.clone());
                candidate_records.push(CandidateRecipeRecord {
                    machine_name: ir.name.clone(),
                    candidate_id: base_id,
                    module_hash: adm.emitted_bytes_check.baseline_hash,
                    recipe: baseline_recipe,
                    cost_model_name: cost_model.name.clone(),
                    total_cost: base_bd.total_cost,
                    unit_fuel: base_bd.unit_fuel,
                    code_size: adm.baseline_plan.code_size,
                    strategy_fuel_used,
                    implements_thm_hash: Some(adm.emitted_bytes_check.baseline_implements_thm),
                    resource_bound_thm_hash: Some(
                        adm.emitted_bytes_check.baseline_resource_bound_thm,
                    ),
                    refines_thm_hash: None,
                });
                (
                    adm.emitted_bytes_check.baseline_hash,
                    base_bd.total_cost.max(1),
                    ref_ob,
                )
            } else {
                return Err(format!(
                    "deploy currently supports Seats, Store, Universe, and pure wrapping-i32 machines (got `{other}`)"
                ));
            }
        }
    };

    let selection = select_for_deployment_checked(
        &archive,
        core,
        cost_model,
        util,
        |entry| {
            obligations_by_id
                .get(&entry.id)
                .cloned()
                .ok_or_else(|| {
                    archive_policy::ObligationError::SpecMismatch(format!(
                        "missing obligation for candidate `{}`",
                        entry.id
                    ))
                })
        },
        |e, _| {
            scores_by_id
                .get(&e.id)
                .copied()
                .ok_or_else(|| format!("missing score for {}", e.id))
        },
    )?;

    Ok(PreparedMachineDeployment {
        selection,
        baseline_hash,
        baseline_cost,
        opt_id: None,
        opt_hash: None,
        opt_cost: None,
        refines_holb: None,
        migration_status: MigrationProofStatus::NotRequired,
        baseline_obligation,
        opt_obligation: None,
        upgrade_obligation: None,
        candidate_records,
        symbolic_expr_summary: None,
    })
}

fn prepare_verified_machine_deployment(
    core: &mut Core,
    ir: &MachineIr,
    deploy: Option<&DeploySpec>,
    cost_model: &CostModel,
    util: &DeploymentUtility,
    strategy_hash: Option<Hash>,
    strategy_fuel_used: u64,
) -> Result<PreparedMachineDeployment, String> {
    let mut archive = ParetoArchive::new();
    let mut scores_by_id: BTreeMap<String, (archive_policy::CostScoreBreakdown, u64)> =
        BTreeMap::new();
    let mut obligations_by_id: BTreeMap<String, Obligation> = BTreeMap::new();
    let mut candidate_records = Vec::new();
    let baseline_recipe = RecipeVersion::baseline(strategy_hash);
    let egraph_recipe = RecipeVersion::egraph_exact(strategy_hash);

    let (
        baseline_hash,
        baseline_cost,
        opt_id,
        opt_hash,
        opt_cost,
        refines_holb,
        migration_status,
        baseline_obligation,
        opt_obligation,
        upgrade_obligation,
    ) = match ir.name.as_str() {
        "Seats" => {
            let abi = abi_from_deploy(deploy, WasmAbi::Narrow)?;
            if abi != WasmAbi::Narrow {
                return Err(format!("Seats requires wasm.narrow ABI, got {abi}"));
            }
            let adm = admit_seats_refinement_and_migration(core, ir, deploy)
                .map_err(|e| format!("admit seats: {e}"))?;
            let ref_cases: Vec<(u32, u32)> = all_128_cases(ir, SeatsPlanKind::Reference)
                .map_err(|e| e.to_string())?
                .into_iter()
                .map(|c| (c.input_word, c.expected_output_word))
                .collect();
            let bitset_cases: Vec<(u32, u32)> = all_128_cases(ir, SeatsPlanKind::Bitset)
                .map_err(|e| e.to_string())?
                .into_iter()
                .map(|c| (c.input_word, c.expected_output_word))
                .collect();
            let mig_cases: Vec<(u32, u32)> = all_16_migration_cases(true)
                .into_iter()
                .map(|c| (c.input_rep, c.expected_output_rep))
                .collect();
            let mig_back_cases: Vec<(u32, u32)> = all_16_migration_cases(false)
                .into_iter()
                .map(|c| (c.input_rep, c.expected_output_rep))
                .collect();
            let mig_obligation = MigrationObligation::for_seats_bidirectional(
                adm.migrate_hash,
                adm.migrate_verify.max_fuel,
                &mig_cases,
                adm.migrate_back_hash,
                adm.migrate_back_verify.max_fuel,
                &mig_back_cases,
            )
            .map_err(|e| format!("build seats migration obligation: {e}"))?;

            let ref_ob = Obligation::for_seats(SeatsObligationSpec {
                ref_cases: &ref_cases,
                bitset_cases: &bitset_cases,
                old_module_hash: None,
                old_fuel: None,
                candidate_module_hash: adm.ref_hash,
                candidate_fuel: adm.ref_verify.max_fuel,
                fuel_cap: DEFAULT_STEP_FUEL,
                migration_required: false,
                migration: None,
            })
            .map_err(|e| format!("build seats ref obligation: {e}"))?;
            let bitset_ob = Obligation::for_seats(SeatsObligationSpec {
                ref_cases: &ref_cases,
                bitset_cases: &bitset_cases,
                old_module_hash: None,
                old_fuel: None,
                candidate_module_hash: adm.bitset_hash,
                candidate_fuel: adm.bitset_verify.max_fuel,
                fuel_cap: DEFAULT_STEP_FUEL,
                migration_required: true,
                migration: Some(mig_obligation.clone()),
            })
            .map_err(|e| format!("build seats bitset obligation: {e}"))?;
            let upgrade_ob = Obligation::for_seats(SeatsObligationSpec {
                ref_cases: &ref_cases,
                bitset_cases: &bitset_cases,
                old_module_hash: Some(adm.ref_hash),
                old_fuel: Some(adm.ref_verify.max_fuel),
                candidate_module_hash: adm.bitset_hash,
                candidate_fuel: adm.bitset_verify.max_fuel,
                fuel_cap: DEFAULT_STEP_FUEL,
                migration_required: true,
                migration: Some(mig_obligation),
            })
            .map_err(|e| format!("build seats upgrade obligation: {e}"))?;

            let ref_inputs = build_seats_trace_inputs(ir, SeatsPlanKind::Reference)?;
            let bit_inputs = build_seats_trace_inputs(ir, SeatsPlanKind::Bitset)?;
            let (ref_bd, ref_peak, _) =
                score_module_trace(&adm.ref_plan.wasm, &ref_inputs, DEFAULT_STEP_FUEL, cost_model)
                    .map_err(|e| e.to_string())?;
            let (bit_bd, bit_peak, _) = score_module_trace(
                &adm.bitset_plan.wasm,
                &bit_inputs,
                DEFAULT_STEP_FUEL,
                cost_model,
            )
            .map_err(|e| e.to_string())?;

            archive.insert(ArchivePlanEntry {
                id: "seats_reference".to_owned(),
                family: CandidateFamily::BaselineV0,
                emitter: EmitterKind::DirectNarrowWasm,
                module_hash: adm.ref_hash,
                wasm: adm.ref_plan.wasm.clone(),
                metrics: PlanMetrics {
                    train_fuel: ref_bd.unit_fuel,
                    code_size: adm.ref_plan.code_size,
                    peak_pair_fuel: ref_peak,
                    held_out_fuel: ref_bd.unit_fuel,
                },
                sound_thm_hash: Some(adm.ref_implements_thm),
                resource_bound_thm_hash: Some(adm.ref_resource_bound_thm),
            });
            archive.insert(ArchivePlanEntry {
                id: "seats_bitset".to_owned(),
                family: CandidateFamily::Swar3Lane,
                emitter: EmitterKind::DirectNarrowWasm,
                module_hash: adm.bitset_hash,
                wasm: adm.bitset_plan.wasm.clone(),
                metrics: PlanMetrics {
                    train_fuel: bit_bd.unit_fuel,
                    code_size: adm.bitset_plan.code_size,
                    peak_pair_fuel: bit_peak,
                    held_out_fuel: bit_bd.unit_fuel,
                },
                sound_thm_hash: Some(adm.bitset_implements_thm),
                resource_bound_thm_hash: Some(adm.bitset_resource_bound_thm),
            });
            scores_by_id.insert("seats_reference".to_owned(), (ref_bd, ref_peak));
            scores_by_id.insert("seats_bitset".to_owned(), (bit_bd, bit_peak));
            obligations_by_id.insert("seats_reference".to_owned(), ref_ob.clone());
            obligations_by_id.insert("seats_bitset".to_owned(), bitset_ob.clone());
            candidate_records.push(CandidateRecipeRecord {
                machine_name: ir.name.clone(),
                candidate_id: "seats_reference".to_owned(),
                module_hash: adm.ref_hash,
                recipe: baseline_recipe,
                cost_model_name: cost_model.name.clone(),
                total_cost: ref_bd.total_cost,
                unit_fuel: ref_bd.unit_fuel,
                code_size: adm.ref_plan.code_size,
                strategy_fuel_used,
                implements_thm_hash: Some(adm.ref_implements_thm),
                resource_bound_thm_hash: Some(adm.ref_resource_bound_thm),
                refines_thm_hash: None,
            });
            candidate_records.push(CandidateRecipeRecord {
                machine_name: ir.name.clone(),
                candidate_id: "seats_bitset".to_owned(),
                module_hash: adm.bitset_hash,
                recipe: egraph_recipe,
                cost_model_name: cost_model.name.clone(),
                total_cost: bit_bd.total_cost,
                unit_fuel: bit_bd.unit_fuel,
                code_size: adm.bitset_plan.code_size,
                strategy_fuel_used,
                implements_thm_hash: Some(adm.bitset_implements_thm),
                resource_bound_thm_hash: Some(adm.bitset_resource_bound_thm),
                refines_thm_hash: Some(adm.refines_thm),
            });

            let refines_holb = prove_seats_refines(
                &adm.specs.prelude.refs,
                adm.ref_implements_thm,
                adm.ref_hash,
                adm.ref_verify.max_fuel,
                adm.bitset_implements_thm,
                adm.bitset_hash,
                adm.bitset_verify.max_fuel,
            )
            .map_err(|e| format!("prove seats refines: {e:?}"))?;

            (
                adm.ref_hash,
                ref_bd.total_cost.max(1),
                "seats_bitset".to_owned(),
                adm.bitset_hash,
                bit_bd.total_cost.max(1),
                refines_holb,
                MigrationProofStatus::Verified {
                    migration_hash: adm.migrate_hash,
                    thm_hash: adm.migrate_implements_thm,
                },
                ref_ob,
                bitset_ob,
                upgrade_ob,
            )
        }
        "Store" => {
            let abi = abi_from_deploy(deploy, WasmAbi::Mem)?;
            let scan_plan = lower_store_full_scan(ir).map_err(|e| e.to_string())?;
            let ivm_plan = lower_store_ivm_indexed(ir).map_err(|e| e.to_string())?;
            let trace = read_heavy_store_trace();
            let mut ref_model = StoreRefModel::new();
            let (ref_outs, digest) = ref_model.run_trace(&trace);
            let fuel_cap = 10_000_000u64;
            let scan_run =
                run_store_plan_wasm(&scan_plan, &trace, fuel_cap).map_err(|e| e.to_string())?;
            let ivm_run =
                run_store_plan_wasm(&ivm_plan, &trace, fuel_cap).map_err(|e| e.to_string())?;
            if scan_run.digest != digest
                || scan_run.outputs != ref_outs
                || ivm_run.digest != digest
                || ivm_run.outputs != ref_outs
            {
                return Err("Store plans failed reference trace validation".to_owned());
            }
            let enc = encode_store_trace(&trace);
            let adm = admit_trace_pair_proofs(
                core,
                C_STORE_TRACE_SPEC,
                &scan_plan.wasm,
                scan_run.fuel_used,
                &ivm_plan.wasm,
                ivm_run.fuel_used,
                &enc,
                digest,
            )?;
            let (ref_ob, opt_ob, upgrade_ob) = build_trace_pair_obligations(
                "store",
                abi,
                &adm,
                &enc,
                digest,
                fuel_cap,
                util.allow_trace_only,
            )
            .map_err(|e| format!("build store obligations: {e}"))?;

            let inputs = vec![enc];
            let (scan_bd, scan_peak, _) =
                score_module_trace(&scan_plan.wasm, &inputs, fuel_cap, cost_model)
                    .map_err(|e| e.to_string())?;
            let (ivm_bd, ivm_peak, _) =
                score_module_trace(&ivm_plan.wasm, &inputs, fuel_cap, cost_model)
                    .map_err(|e| e.to_string())?;

            archive.insert(ArchivePlanEntry {
                id: scan_plan.name.clone(),
                family: CandidateFamily::BaselineV0,
                emitter: EmitterKind::DirectNarrowWasm,
                module_hash: adm.ref_hash,
                wasm: scan_plan.wasm.clone(),
                metrics: PlanMetrics {
                    train_fuel: scan_bd.unit_fuel,
                    code_size: scan_plan.code_size,
                    peak_pair_fuel: scan_peak,
                    held_out_fuel: scan_bd.unit_fuel,
                },
                sound_thm_hash: Some(adm.ref_implements_thm),
                resource_bound_thm_hash: Some(adm.ref_resource_bound_thm),
            });
            archive.insert(ArchivePlanEntry {
                id: ivm_plan.name.clone(),
                family: CandidateFamily::ClassLut64,
                emitter: EmitterKind::DirectNarrowWasm,
                module_hash: adm.opt_hash,
                wasm: ivm_plan.wasm.clone(),
                metrics: PlanMetrics {
                    train_fuel: ivm_bd.unit_fuel,
                    code_size: ivm_plan.code_size,
                    peak_pair_fuel: ivm_peak,
                    held_out_fuel: ivm_bd.unit_fuel,
                },
                sound_thm_hash: Some(adm.opt_implements_thm),
                resource_bound_thm_hash: Some(adm.opt_resource_bound_thm),
            });
            scores_by_id.insert(scan_plan.name.clone(), (scan_bd, scan_peak));
            scores_by_id.insert(ivm_plan.name.clone(), (ivm_bd, ivm_peak));
            obligations_by_id.insert(scan_plan.name.clone(), ref_ob.clone());
            obligations_by_id.insert(ivm_plan.name.clone(), opt_ob.clone());
            candidate_records.push(CandidateRecipeRecord {
                machine_name: ir.name.clone(),
                candidate_id: scan_plan.name,
                module_hash: adm.ref_hash,
                recipe: baseline_recipe,
                cost_model_name: cost_model.name.clone(),
                total_cost: scan_bd.total_cost,
                unit_fuel: scan_bd.unit_fuel,
                code_size: scan_plan.code_size,
                strategy_fuel_used,
                implements_thm_hash: Some(adm.ref_implements_thm),
                resource_bound_thm_hash: Some(adm.ref_resource_bound_thm),
                refines_thm_hash: None,
            });
            candidate_records.push(CandidateRecipeRecord {
                machine_name: ir.name.clone(),
                candidate_id: ivm_plan.name.clone(),
                module_hash: adm.opt_hash,
                recipe: egraph_recipe,
                cost_model_name: cost_model.name.clone(),
                total_cost: ivm_bd.total_cost,
                unit_fuel: ivm_bd.unit_fuel,
                code_size: ivm_plan.code_size,
                strategy_fuel_used,
                implements_thm_hash: Some(adm.opt_implements_thm),
                resource_bound_thm_hash: Some(adm.opt_resource_bound_thm),
                refines_thm_hash: None,
            });

            (
                adm.ref_hash,
                scan_bd.total_cost.max(1),
                ivm_plan.name,
                adm.opt_hash,
                ivm_bd.total_cost.max(1),
                adm.refines_holb,
                MigrationProofStatus::NotRequired,
                ref_ob,
                opt_ob,
                upgrade_ob,
            )
        }
        "Universe" => {
            let abi = abi_from_deploy(deploy, WasmAbi::Mem)?;
            let aos_plan = lower_universe_aos(ir).map_err(|e| e.to_string())?;
            let soa_plan = lower_universe_fused_soa(ir).map_err(|e| e.to_string())?;
            let trace = particle_batch_trace();
            let (_, _, digest) = eval_universe_reference(&trace);
            let fuel_cap = 10_000_000u64;
            validate_universe_plan(&aos_plan, &trace, None, fuel_cap).map_err(|e| e.to_string())?;
            validate_universe_plan(&soa_plan, &trace, None, fuel_cap).map_err(|e| e.to_string())?;
            let aos_run =
                run_universe_plan_wasm(&aos_plan, &trace, fuel_cap).map_err(|e| e.to_string())?;
            let soa_run =
                run_universe_plan_wasm(&soa_plan, &trace, fuel_cap).map_err(|e| e.to_string())?;
            let enc = encode_universe_trace(&trace);
            let adm = admit_trace_pair_proofs(
                core,
                C_UNIVERSE_TRACE_SPEC,
                &aos_plan.wasm,
                aos_run.fuel_used,
                &soa_plan.wasm,
                soa_run.fuel_used,
                &enc,
                digest,
            )?;
            let (ref_ob, opt_ob, upgrade_ob) = build_trace_pair_obligations(
                "universe",
                abi,
                &adm,
                &enc,
                digest,
                fuel_cap,
                util.allow_trace_only,
            )
            .map_err(|e| format!("build universe obligations: {e}"))?;

            let inputs = vec![enc];
            let (aos_bd, aos_peak, _) =
                score_module_trace(&aos_plan.wasm, &inputs, fuel_cap, cost_model)
                    .map_err(|e| e.to_string())?;
            let (soa_bd, soa_peak, _) =
                score_module_trace(&soa_plan.wasm, &inputs, fuel_cap, cost_model)
                    .map_err(|e| e.to_string())?;

            archive.insert(ArchivePlanEntry {
                id: aos_plan.name.clone(),
                family: CandidateFamily::BaselineV0,
                emitter: EmitterKind::DirectNarrowWasm,
                module_hash: adm.ref_hash,
                wasm: aos_plan.wasm.clone(),
                metrics: PlanMetrics {
                    train_fuel: aos_bd.unit_fuel,
                    code_size: aos_plan.code_size,
                    peak_pair_fuel: aos_peak,
                    held_out_fuel: aos_bd.unit_fuel,
                },
                sound_thm_hash: Some(adm.ref_implements_thm),
                resource_bound_thm_hash: Some(adm.ref_resource_bound_thm),
            });
            archive.insert(ArchivePlanEntry {
                id: soa_plan.name.clone(),
                family: CandidateFamily::UnrolledSep3,
                emitter: EmitterKind::DirectNarrowWasm,
                module_hash: adm.opt_hash,
                wasm: soa_plan.wasm.clone(),
                metrics: PlanMetrics {
                    train_fuel: soa_bd.unit_fuel,
                    code_size: soa_plan.code_size,
                    peak_pair_fuel: soa_peak,
                    held_out_fuel: soa_bd.unit_fuel,
                },
                sound_thm_hash: Some(adm.opt_implements_thm),
                resource_bound_thm_hash: Some(adm.opt_resource_bound_thm),
            });
            scores_by_id.insert(aos_plan.name.clone(), (aos_bd, aos_peak));
            scores_by_id.insert(soa_plan.name.clone(), (soa_bd, soa_peak));
            obligations_by_id.insert(aos_plan.name.clone(), ref_ob.clone());
            obligations_by_id.insert(soa_plan.name.clone(), opt_ob.clone());
            candidate_records.push(CandidateRecipeRecord {
                machine_name: ir.name.clone(),
                candidate_id: aos_plan.name,
                module_hash: adm.ref_hash,
                recipe: baseline_recipe,
                cost_model_name: cost_model.name.clone(),
                total_cost: aos_bd.total_cost,
                unit_fuel: aos_bd.unit_fuel,
                code_size: aos_plan.code_size,
                strategy_fuel_used,
                implements_thm_hash: Some(adm.ref_implements_thm),
                resource_bound_thm_hash: Some(adm.ref_resource_bound_thm),
                refines_thm_hash: None,
            });
            candidate_records.push(CandidateRecipeRecord {
                machine_name: ir.name.clone(),
                candidate_id: soa_plan.name.clone(),
                module_hash: adm.opt_hash,
                recipe: egraph_recipe,
                cost_model_name: cost_model.name.clone(),
                total_cost: soa_bd.total_cost,
                unit_fuel: soa_bd.unit_fuel,
                code_size: soa_plan.code_size,
                strategy_fuel_used,
                implements_thm_hash: Some(adm.opt_implements_thm),
                resource_bound_thm_hash: Some(adm.opt_resource_bound_thm),
                refines_thm_hash: None,
            });

            (
                adm.ref_hash,
                aos_bd.total_cost.max(1),
                soa_plan.name,
                adm.opt_hash,
                soa_bd.total_cost.max(1),
                adm.refines_holb,
                MigrationProofStatus::NotRequired,
                ref_ob,
                opt_ob,
                upgrade_ob,
            )
        }
        other => {
            if let Ok(spec) = extract_wrapping_i32_machine_spec(ir) {
                let abi = abi_from_deploy(deploy, WasmAbi::Narrow)?;
                if abi != WasmAbi::Narrow {
                    return Err(format!(
                        "pure wrapping-i32 machine `{}` requires wasm.narrow ABI, got {abi}",
                        ir.name
                    ));
                }
                let rw = optimize_wrapping_i32(
                    &spec.expr,
                    &spec.binders,
                    ArithDomain::ExactWrappingI32,
                    &[],
                    &WrappingI32CostModel::default(),
                    16,
                    2000,
                )?;
                let adm = admit_wrapping_i32_rewrite(
                    core,
                    &rw,
                    ProverBudget::default(),
                    &DEFAULT_WRAPPING_I32_PROBES,
                    DEFAULT_WRAPPING_I32_FUEL,
                    false,
                )
                .map_err(|e| format!("admit wrapping_i32 rewrite: {e}"))?;

                let mut ref_ob = Obligation::for_io_table(
                    ir.name.to_lowercase(),
                    abi,
                    C_WRAPPING_I32_IO_SPEC,
                    &adm.emitted_bytes_check.probe_cases,
                    None,
                    None,
                    adm.emitted_bytes_check.baseline_hash,
                    adm.emitted_bytes_check.baseline_max_fuel,
                    DEFAULT_WRAPPING_I32_FUEL,
                )
                .map_err(|e| format!("build wrapping_i32 baseline obligation: {e}"))?;
                ref_ob.fuel_policy.require_resource_bound = true;

                let inputs: Vec<Vec<u8>> = DEFAULT_WRAPPING_I32_PROBES
                    .iter()
                    .map(|x| x.to_le_bytes().to_vec())
                    .collect();
                let (base_bd, base_peak, _) = score_module_trace(
                    &adm.baseline_plan.wasm,
                    &inputs,
                    DEFAULT_WRAPPING_I32_FUEL,
                    cost_model,
                )
                .map_err(|e| e.to_string())?;
                let base_id = format!("{}_baseline", ir.name.to_lowercase());
                archive.insert(ArchivePlanEntry {
                    id: base_id.clone(),
                    family: CandidateFamily::BaselineV0,
                    emitter: EmitterKind::DirectNarrowWasm,
                    module_hash: adm.emitted_bytes_check.baseline_hash,
                    wasm: adm.baseline_plan.wasm.clone(),
                    metrics: PlanMetrics {
                        train_fuel: base_bd.unit_fuel,
                        code_size: adm.baseline_plan.code_size,
                        peak_pair_fuel: base_peak,
                        held_out_fuel: base_bd.unit_fuel,
                    },
                    sound_thm_hash: Some(adm.emitted_bytes_check.baseline_implements_thm),
                    resource_bound_thm_hash: Some(
                        adm.emitted_bytes_check.baseline_resource_bound_thm,
                    ),
                });
                scores_by_id.insert(base_id.clone(), (base_bd, base_peak));
                obligations_by_id.insert(base_id.clone(), ref_ob.clone());
                candidate_records.push(CandidateRecipeRecord {
                    machine_name: ir.name.clone(),
                    candidate_id: base_id,
                    module_hash: adm.emitted_bytes_check.baseline_hash,
                    recipe: baseline_recipe,
                    cost_model_name: cost_model.name.clone(),
                    total_cost: base_bd.total_cost,
                    unit_fuel: base_bd.unit_fuel,
                    code_size: adm.baseline_plan.code_size,
                    strategy_fuel_used,
                    implements_thm_hash: Some(adm.emitted_bytes_check.baseline_implements_thm),
                    resource_bound_thm_hash: Some(
                        adm.emitted_bytes_check.baseline_resource_bound_thm,
                    ),
                    refines_thm_hash: None,
                });

                let mut summary = String::new();
                let _ = writeln!(summary, "rewrite: {} => {}", rw.original, rw.extracted);
                match &adm.symbolic_proof {
                    SymbolicProofOutcome::Proved(s) => {
                        let _ = writeln!(
                            summary,
                            "symbolic_expr_thm: {} | scope={} | proof_ops={} | steps={} | used_modules={}",
                            to_hex(&s.thm_hash),
                            s.scope,
                            s.proof_op_count,
                            s.rewrite_step_count,
                            s.used_modules.len()
                        );
                    }
                    SymbolicProofOutcome::FallbackUnknown(reason) => {
                        let _ = writeln!(summary, "symbolic_expr_thm: none (fallback_unknown: {reason})");
                    }
                    SymbolicProofOutcome::FallbackTimeout => {
                        let _ = writeln!(summary, "symbolic_expr_thm: none (fallback_timeout)");
                    }
                }
                let _ = writeln!(
                    summary,
                    "baseline_wasm: {}B | {} instrs | max_fuel={} | asm=[{}]",
                    adm.baseline_plan.code_size,
                    adm.baseline_plan.instructions.len(),
                    adm.validation.baseline_max_fuel,
                    adm.baseline_plan.disassembly()
                );
                let _ = writeln!(
                    summary,
                    "extracted_wasm: {}B | {} instrs | max_fuel={} | asm=[{}]",
                    adm.active_plan.code_size,
                    adm.active_plan.instructions.len(),
                    adm.validation.extracted_max_fuel,
                    adm.active_plan.disassembly()
                );
                let _ = write!(
                    summary,
                    "emitted_bytes_check: {} | probes={} | baseline_impl={} | candidate_impl={}",
                    adm.emitted_bytes_check.scope,
                    adm.emitted_bytes_check.probe_cases.len(),
                    &to_hex(&adm.emitted_bytes_check.baseline_implements_thm)[..16],
                    &to_hex(&adm.emitted_bytes_check.candidate_implements_thm)[..16]
                );

                if adm.used_extracted_candidate && adm.active_plan.wasm != adm.baseline_plan.wasm {
                    let ext_id = format!("{}_extracted", ir.name.to_lowercase());
                    let mut opt_ob = Obligation::for_io_table(
                        ir.name.to_lowercase(),
                        abi,
                        C_WRAPPING_I32_IO_SPEC,
                        &adm.emitted_bytes_check.probe_cases,
                        None,
                        None,
                        adm.emitted_bytes_check.candidate_hash,
                        adm.emitted_bytes_check.candidate_max_fuel,
                        DEFAULT_WRAPPING_I32_FUEL,
                    )
                    .map_err(|e| format!("build wrapping_i32 extracted obligation: {e}"))?;
                    opt_ob.fuel_policy.require_resource_bound = true;

                    let mut upgrade_ob = Obligation::for_io_table(
                        ir.name.to_lowercase(),
                        abi,
                        C_WRAPPING_I32_IO_SPEC,
                        &adm.emitted_bytes_check.probe_cases,
                        Some(adm.emitted_bytes_check.baseline_hash),
                        Some(adm.emitted_bytes_check.baseline_max_fuel),
                        adm.emitted_bytes_check.candidate_hash,
                        adm.emitted_bytes_check.candidate_max_fuel,
                        DEFAULT_WRAPPING_I32_FUEL,
                    )
                    .map_err(|e| format!("build wrapping_i32 upgrade obligation: {e}"))?;
                    upgrade_ob.fuel_policy.require_resource_bound = true;

                    let (ext_bd, ext_peak, _) = score_module_trace(
                        &adm.active_plan.wasm,
                        &inputs,
                        DEFAULT_WRAPPING_I32_FUEL,
                        cost_model,
                    )
                    .map_err(|e| e.to_string())?;
                    archive.insert(ArchivePlanEntry {
                        id: ext_id.clone(),
                        family: CandidateFamily::AlgebraicRules,
                        emitter: EmitterKind::DirectNarrowWasm,
                        module_hash: adm.emitted_bytes_check.candidate_hash,
                        wasm: adm.active_plan.wasm.clone(),
                        metrics: PlanMetrics {
                            train_fuel: ext_bd.unit_fuel,
                            code_size: adm.active_plan.code_size,
                            peak_pair_fuel: ext_peak,
                            held_out_fuel: ext_bd.unit_fuel,
                        },
                        sound_thm_hash: Some(adm.emitted_bytes_check.candidate_implements_thm),
                        resource_bound_thm_hash: Some(
                            adm.emitted_bytes_check.candidate_resource_bound_thm,
                        ),
                    });
                    scores_by_id.insert(ext_id.clone(), (ext_bd, ext_peak));
                    obligations_by_id.insert(ext_id.clone(), opt_ob.clone());
                    candidate_records.push(CandidateRecipeRecord {
                        machine_name: ir.name.clone(),
                        candidate_id: ext_id.clone(),
                        module_hash: adm.emitted_bytes_check.candidate_hash,
                        recipe: egraph_recipe,
                        cost_model_name: cost_model.name.clone(),
                        total_cost: ext_bd.total_cost,
                        unit_fuel: ext_bd.unit_fuel,
                        code_size: adm.active_plan.code_size,
                        strategy_fuel_used,
                        implements_thm_hash: Some(adm.emitted_bytes_check.candidate_implements_thm),
                        resource_bound_thm_hash: Some(
                            adm.emitted_bytes_check.candidate_resource_bound_thm,
                        ),
                        refines_thm_hash: None,
                    });

                    let selection = select_for_deployment_checked(
                        &archive,
                        core,
                        cost_model,
                        util,
                        |entry| {
                            obligations_by_id.get(&entry.id).cloned().ok_or_else(|| {
                                archive_policy::ObligationError::SpecMismatch(format!(
                                    "missing obligation for candidate `{}`",
                                    entry.id
                                ))
                            })
                        },
                        |e, _| {
                            scores_by_id
                                .get(&e.id)
                                .copied()
                                .ok_or_else(|| format!("missing score for {}", e.id))
                        },
                    )?;
                    return Ok(PreparedMachineDeployment {
                        selection,
                        baseline_hash: adm.emitted_bytes_check.baseline_hash,
                        baseline_cost: base_bd.total_cost.max(1),
                        opt_id: Some(ext_id),
                        opt_hash: Some(adm.emitted_bytes_check.candidate_hash),
                        opt_cost: Some(ext_bd.total_cost.max(1)),
                        refines_holb: adm.emitted_bytes_check.refines_holb,
                        migration_status: MigrationProofStatus::NotRequired,
                        baseline_obligation: ref_ob,
                        opt_obligation: Some(opt_ob),
                        upgrade_obligation: Some(upgrade_ob),
                        candidate_records,
                        symbolic_expr_summary: Some(summary),
                    });
                } else {
                    let selection = select_for_deployment_checked(
                        &archive,
                        core,
                        cost_model,
                        util,
                        |entry| {
                            obligations_by_id.get(&entry.id).cloned().ok_or_else(|| {
                                archive_policy::ObligationError::SpecMismatch(format!(
                                    "missing obligation for candidate `{}`",
                                    entry.id
                                ))
                            })
                        },
                        |e, _| {
                            scores_by_id
                                .get(&e.id)
                                .copied()
                                .ok_or_else(|| format!("missing score for {}", e.id))
                        },
                    )?;
                    return Ok(PreparedMachineDeployment {
                        selection,
                        baseline_hash: adm.emitted_bytes_check.baseline_hash,
                        baseline_cost: base_bd.total_cost.max(1),
                        opt_id: None,
                        opt_hash: None,
                        opt_cost: None,
                        refines_holb: None,
                        migration_status: MigrationProofStatus::NotRequired,
                        baseline_obligation: ref_ob,
                        opt_obligation: None,
                        upgrade_obligation: None,
                        candidate_records,
                        symbolic_expr_summary: Some(summary),
                    });
                }
            }
            return Err(format!(
                "deploy currently supports Seats, Store, Universe, and pure wrapping-i32 machines (got `{other}`)"
            ));
        }
    };

    let selection = select_for_deployment_checked(
        &archive,
        core,
        cost_model,
        util,
        |entry| {
            obligations_by_id
                .get(&entry.id)
                .cloned()
                .ok_or_else(|| {
                    archive_policy::ObligationError::SpecMismatch(format!(
                        "missing obligation for candidate `{}`",
                        entry.id
                    ))
                })
        },
        |e, _| {
            scores_by_id
                .get(&e.id)
                .copied()
                .ok_or_else(|| format!("missing score for {}", e.id))
        },
    )?;

    Ok(PreparedMachineDeployment {
        selection,
        baseline_hash,
        baseline_cost,
        opt_id: Some(opt_id),
        opt_hash: Some(opt_hash),
        opt_cost: Some(opt_cost),
        refines_holb: Some(refines_holb),
        migration_status,
        baseline_obligation,
        opt_obligation: Some(opt_obligation),
        upgrade_obligation: Some(upgrade_obligation),
        candidate_records,
        symbolic_expr_summary: None,
    })
}

#[allow(clippy::too_many_arguments)]
pub fn activate_cli_bootstrap(
    core: &mut Core,
    activator: &mut Activator,
    label: String,
    candidate_hash: Hash,
    candidate_cost: u64,
    jobs_per_workload: u64,
    migration_status: MigrationProofStatus,
    obligation: &Obligation,
) -> Result<ActivationRecord, ActivationError> {
    let _ = (candidate_cost, jobs_per_workload);
    activator.cold_install(core, label, candidate_hash, migration_status, obligation)
}

fn format_verified_obligation_section(out: &mut String, verified: &VerifiedObligation, trace_only_declared: bool) {
    let _ = writeln!(out, "=== Verified Deployment Obligation ===");
    let scope_desc = if verified.scope.is_trace_only() {
        format!("{} (trace-only, explicitly declared={trace_only_declared})", verified.scope)
    } else {
        verified.scope.to_string()
    };
    let _ = writeln!(
        out,
        "contract: {} | scope: {} | abi: {}",
        verified.contract_id, scope_desc, verified.abi
    );
    let _ = writeln!(
        out,
        "primary_thm_hash: {}",
        to_hex(&verified.primary_thm_hash)
    );
    let _ = writeln!(
        out,
        "implements_thm_hash: {}",
        to_hex(&verified.implements_thm_hash)
    );
    let _ = writeln!(
        out,
        "spec_hash: {} (spec_const=0x{:08x})",
        to_hex(&verified.spec_hash),
        verified.spec_const_id
    );
    let _ = writeln!(out, "observation: {}", verified.observation_summary);
    let _ = writeln!(
        out,
        "migration: forward_thm={} | backward_thm={}",
        verified
            .migration_thm_hash
            .as_ref()
            .map_or_else(|| "none".to_owned(), to_hex),
        verified
            .migration_back_thm_hash
            .as_ref()
            .map_or_else(|| "none".to_owned(), to_hex)
    );
    let _ = writeln!(
        out,
        "fuel_policy: fuel={} <= fuel_cap={}",
        verified.candidate_fuel, verified.fuel_cap
    );
}

fn cmd_explain(
    machine_path: &Path,
    cost_model: &CostModel,
    max_code_size: Option<usize>,
    cas_dir: Option<&Path>,
    optimizer: OptimizerMode,
    band_path: Option<&Path>,
) -> Result<String, String> {
    let prog = compile_wrela_file(machine_path).map_err(|e| e.to_string())?;
    let (ir, deploy) = primary_machine(&prog)?;
    if matches!(ir.name.as_str(), "DurableStore" | "Renderer") {
        return effects_host::cmd_explain_effect_machine(ir, &prog, optimizer);
    }
    let calibrated_band = match band_path {
        Some(path) => CalibrationBandManifest::load_from_file(path)?.band(),
        None => default_calibrated_band_for(cost_model),
    };
    let util = utility_from_deploy(ir, deploy, max_code_size)
        .with_calibrated_band(calibrated_band);
    let report = match optimizer {
        OptimizerMode::EGraph => search_machine_plans(ir, cost_model, &util, false)?,
        OptimizerMode::NoOp => {
            search_machine_plans_with_optimizer(ir, cost_model, &util, false, &NoOpProducer)?
        }
    };

    let mut out = String::new();
    out.push_str(&explain_program(&prog));
    out.push('\n');
    if !report.egraph_rewrites.is_empty() {
        let _ = writeln!(out, "=== E-Graph Expression Saturation ===");
        for rw in &report.egraph_rewrites {
            let _ = writeln!(
                out,
                "  {}: {}  ==>  {}  (nodes {}->{}, eclasses={}, enodes={}, saturated={})",
                rw.location,
                rw.original,
                rw.extracted,
                rw.original_nodes,
                rw.extracted_nodes,
                rw.eclasses,
                rw.enodes,
                rw.saturated
            );
        }
        out.push('\n');
    }

    if let Some(dir) = cas_dir {
        let replayed = Core::replay(dir).map_err(|e| format!("Core::replay failed: {e}"))?;
        let activations = verify_activation_audit_log(&replayed)?;
        let risk_summary = reconstruct_risk_ledger_summary(&replayed)?;
        let last = activations.last().ok_or_else(|| {
            format!(
                "no verified activation records found in CAS {}",
                dir.display()
            )
        })?;
        if let Some(ref persisted) = last.obligation {
            let prev_hash = if last.kind_tag == PatchKind::WorkerUpgrade.tag() {
                last.prev_module_hash
            } else {
                last.prev_policy_hash
            };
            let old_opt = last.refines_thm_hash.map(|_| prev_hash);
            let ob = persisted
                .to_obligation(old_opt, last.activated_hash())
                .map_err(|e| format!("reconstruct CAS obligation: {e}"))?;
            let verified = ob
                .verify(&replayed)
                .map_err(|e| format!("verify CAS obligation: {e}"))?;
            format_verified_obligation_section(&mut out, &verified, persisted.trace_only_declared);
            out.push('\n');
        }
        if let Some(ref rec_band) = last.calibrated_band {
            let _ = writeln!(out, "=== Verified Calibrated Error-Band Switch ===");
            let _ = writeln!(
                out,
                "alpha: {:.4} ({}bps) | model: {} | alpha_snapshot_hash: {}",
                rec_band.alpha_f64(),
                rec_band.alpha_bps,
                rec_band.cost_model_name,
                to_hex(&rec_band.snapshot_hash),
            );
            let _ = writeln!(
                out,
                "switch_bounds: V_D_lower(installNow)={} > V_D_upper(continue)={} (point: {} > {})\n",
                last.proven_install_lower_bound,
                last.proven_continue_upper_bound,
                last.install_now_value,
                last.continue_current_value,
            );
        }
        format_risk_ledger_explain_section(&mut out, &risk_summary);
        out.push('\n');
    } else {
        let default_scope = util.required_scope.unwrap_or(ProofScope::FiniteDomain);
        let _ = writeln!(out, "=== Verified Risk Ledger & Proof Scope ===");
        let _ = writeln!(
            out,
            "proof_scope: {} | proved_eps: eps=0 | active_incumbent_mode: deductive_default | cumulative_risk_used: 0 | remaining_risk_budget: deductive_only | queued_escalation_jobs: 0\n",
            default_scope
        );
    }

    if matches!(ir.name.as_str(), "Seats" | "Store" | "Universe") || is_pure_wrapping_i32_machine(ir)
    {
        let mut mem_core = Core::in_memory();
        let prep = match optimizer {
            OptimizerMode::EGraph => prepare_verified_machine_deployment(
                &mut mem_core,
                ir,
                deploy,
                cost_model,
                &util,
                None,
                0,
            )?,
            OptimizerMode::NoOp => prepare_verified_baseline_deployment(
                &mut mem_core,
                ir,
                deploy,
                cost_model,
                &util,
                None,
                0,
            )?,
        };
        let active_ob = prep.deployment_obligation();
        if prep.is_upgrade_selected() {
            let refines_holb = prep
                .refines_holb
                .as_ref()
                .expect("refines proof present for upgrade");
            mem_core
                .admit(refines_holb, active_ob.expected_relationship())
                .map_err(|e| format!("admit explain refines: {e}"))?;
        }
        let verified = active_ob
            .verify(&mem_core)
            .map_err(|e| format!("verify explain obligation: {e}"))?;
        if let Some(ref sym_summary) = prep.symbolic_expr_summary {
            let _ = writeln!(out, "=== Symbolic WASM_STEP Proof & Emitted-Byte Reduction ===");
            let _ = writeln!(out, "{sym_summary}\n");
        }
        if cas_dir.is_none() {
            format_verified_obligation_section(&mut out, &verified, active_ob.trace_only_declared);
            out.push('\n');
        }
        out.push_str(&prep.selection.explain_text);
    } else {
        out.push_str(&report.selection.explain_text);
    }
    Ok(out)
}

fn cmd_deploy(
    machine_path: &Path,
    cas_dir: &Path,
    cost_model: &CostModel,
    max_code_size: Option<usize>,
    optimizer: OptimizerMode,
    band_path: Option<&Path>,
) -> Result<String, String> {
    let prog = compile_wrela_file(machine_path).map_err(|e| e.to_string())?;
    let (ir, deploy) = primary_machine(&prog)?;
    if matches!(ir.name.as_str(), "DurableStore" | "Renderer") {
        return effects_host::cmd_deploy_effect_machine(ir, &prog, cas_dir, optimizer);
    }
    let explicit_manifest = match band_path {
        Some(path) => {
            let m = CalibrationBandManifest::load_from_file(path)?;
            if m.has_goodhart_violation() {
                return Err(format!(
                    "calibration manifest {} has {} Goodhart violations",
                    path.display(),
                    m.goodhart_violations.len()
                ));
            }
            Some(m)
        }
        None => None,
    };
    let mut util = utility_from_deploy(ir, deploy, max_code_size);
    if let Some(ref m) = explicit_manifest {
        util = util.with_calibrated_band(m.band());
    }

    let mut core = Core::open(cas_dir).map_err(|e| format!("open cas: {e}"))?;

    // Register the metered Wasm strategy in CAS and evaluate it under an explicit fuel budget.
    let strategy_wasm = match optimizer {
        OptimizerMode::EGraph => emit_default_egraph_strategy_wasm(),
        OptimizerMode::NoOp => emit_baseline_only_strategy_wasm(),
    };
    let strategy_hash = core
        .put_wasm(&strategy_wasm)
        .map_err(|e| format!("put strategy wasm: {e}"))?;
    let strategy_input = StrategyInput::for_machine(
        ir,
        cost_model,
        false,
        matches!(optimizer, OptimizerMode::NoOp),
    );
    let strategy_sel =
        evaluate_cas_strategy(&core, &strategy_hash, strategy_input, DEFAULT_STRATEGY_FUEL);

    let mut prep = match strategy_sel.recipe_id {
        RecipeId::BaselineReference => prepare_verified_baseline_deployment(
            &mut core,
            ir,
            deploy,
            cost_model,
            &util,
            Some(strategy_hash),
            strategy_sel.fuel_used,
        )?,
        RecipeId::EGraphExact | RecipeId::EGraphApproxContract => {
            prepare_verified_machine_deployment(
                &mut core,
                ir,
                deploy,
                cost_model,
                &util,
                Some(strategy_hash),
                strategy_sel.fuel_used,
            )?
        }
    };

    let policy_hash = sha256(format!("wrela.deploy.policy.{}", cost_model.name).as_bytes());
    let horizon = util
        .horizon_budget
        .max(prep.baseline_cost.saturating_mul(20))
        .max(1_000_000);
    let init_snap =
        ActivationSnapshot::from_core(&core, prep.baseline_hash, policy_hash, 0, horizon);
    let mut activator = Activator::new(init_snap, vec![1, 2]);
    if let Some(ref m) = explicit_manifest {
        activator = activator.with_calibrated_band(m.band());
    }

    let act_rec = if prep.is_upgrade_selected() {
        let opt_id = prep.opt_id.as_ref().expect("opt_id for upgrade");
        let opt_hash = prep.opt_hash.expect("opt_hash for upgrade");
        let opt_cost = prep.opt_cost.expect("opt_cost for upgrade");
        let refines_holb = prep.refines_holb.as_ref().expect("refines_holb for upgrade");
        let upgrade_ob = prep
            .upgrade_obligation
            .as_ref()
            .expect("upgrade_obligation for upgrade");

        let rollout = ContinuationRollout::for_worker_upgrade(
            prep.baseline_cost,
            opt_cost,
            util.jobs_per_workload,
            100,
            50,
            100,
        );
        let patch = ActivationPatch {
            candidate_module_hash: opt_hash,
            label: format!("deploy:{}:{}", ir.name, opt_id),
            kind: PatchKind::WorkerUpgrade,
            migration_status: prep.migration_status,
        };
        let rollout_deploy = RolloutDeployment {
            check_overhead_fuel: 16,
            search_step_fuel: 100,
            cert_check_fuel: 100,
            migration_fuel: 50,
            install_fuel: 100,
            workload_cost_per_job: prep.baseline_cost,
            job_reward: 1,
        };
        let cert = if let Some(ref m) = explicit_manifest {
            let interval = rollout.evaluate_with_band(&rollout_deploy, activator.snapshot(), &m.band());
            SwitchCertificate::issue_with_band_and_obligation(
                activator.snapshot(),
                &patch,
                &interval,
                upgrade_ob,
            )
            .map_err(|e| format!("issue calibrated v2 switch certificate: {e}"))?
        } else {
            let outcome = rollout.evaluate(&rollout_deploy, activator.snapshot());
            SwitchCertificate::issue_with_obligation(
                activator.snapshot(),
                &patch,
                &outcome,
                upgrade_ob,
            )
            .map_err(|e| format!("issue v2 switch certificate: {e}"))?
        };
        let admit_ob = CoreAdmitObligation {
            holb: refines_holb,
            relationship: upgrade_ob.expected_relationship(),
        };
        if let Some(ref m) = explicit_manifest {
            let gh_check = GoodhartSanityCheck::from_violations(&m.goodhart_violations, Some(opt_id.as_str()));
            activator
                .activate_with_goodhart_check(
                    &mut core,
                    &rollout_deploy,
                    &rollout,
                    &patch,
                    &cert,
                    Some(admit_ob),
                    Some(upgrade_ob),
                    None,
                    None,
                    Some(&gh_check),
                )
                .map_err(|e| format!("activator rejected deployment: {e}"))?
        } else {
            activator
                .activate_with_obligation(
                    &mut core,
                    &rollout_deploy,
                    &rollout,
                    &patch,
                    &cert,
                    Some(admit_ob),
                    upgrade_ob,
                )
                .map_err(|e| format!("activator rejected deployment: {e}"))?
        }
    } else {
        let (bootstrap_ob, mig_status) = if Some(prep.selection.champion_hash) == prep.opt_hash {
            (
                prep.opt_obligation
                    .as_ref()
                    .expect("opt obligation present"),
                prep.migration_status,
            )
        } else {
            (&prep.baseline_obligation, MigrationProofStatus::NotRequired)
        };
        activate_cli_bootstrap(
            &mut core,
            &mut activator,
            format!("deploy:{}:{}", ir.name, prep.selection.champion_id),
            prep.selection.champion_hash,
            prep.selection.champion_breakdown.total_cost,
            util.jobs_per_workload,
            mig_status,
            bootstrap_ob,
        )
        .map_err(|e| format!("activator rejected bootstrap deployment: {e}"))?
    };

    // Persist candidate recipe versions + admitted proof references in CAS (never live e-graphs).
    for rec in &mut prep.candidate_records {
        if Some(rec.module_hash) == prep.opt_hash && rec.refines_thm_hash.is_none() {
            rec.refines_thm_hash = act_rec.refines_thm_hash;
        }
        core.record_score(rec.to_score_record())
            .map_err(|e| format!("record candidate recipe metadata: {e}"))?;
    }

    let mut out = String::new();
    let _ = writeln!(
        out,
        "DEPLOYED machine={} champion={} module_hash={} cost_model={} U_D={}",
        ir.name,
        prep.selection.champion_id,
        to_hex(&prep.selection.champion_hash),
        cost_model.name,
        prep.selection.utility_score
    );
    let _ = writeln!(
        out,
        "strategy: recipe={} hash={} fuel_used={} fallback={}",
        strategy_sel.recipe_id,
        &to_hex(&strategy_sel.strategy_hash)[..16],
        strategy_sel.fuel_used,
        strategy_sel.fell_back_to_baseline
    );
    if let Some(ref sym_summary) = prep.symbolic_expr_summary {
        for line in sym_summary.lines() {
            let _ = writeln!(out, "{line}");
        }
    }
    if let Some(ref persisted) = act_rec.obligation {
        let _ = writeln!(
            out,
            "obligation: policy_ver={} scope={} trace_only={} thm_hash={} implements_thm={} spec_hash={} abi={}",
            act_rec.policy_ver,
            persisted.scope,
            persisted.trace_only_declared,
            to_hex(&persisted.expected_thm_hash),
            to_hex(&persisted.expected_implements_thm_hash),
            to_hex(&persisted.spec_hash),
            persisted.abi,
        );
    }
    match act_rec.activation_mode {
        ActivationMode::ColdInstall | ActivationMode::RiskFallbackToDeductive => {
            let _ = writeln!(
                out,
                "activation: mode={} label={} cert={}",
                act_rec.activation_mode.tag(),
                act_rec.label,
                &to_hex(&act_rec.cert_digest)[..16]
            );
        }
        ActivationMode::ProvedUpgrade
        | ActivationMode::ProbabilisticPromotion
        | ActivationMode::DeductiveEscalationRepromote => {
            let _ = writeln!(
                out,
                "activation: mode={} label={} install_now={} > continue_current={} switch_thm={} cert={}",
                act_rec.activation_mode.tag(),
                act_rec.label,
                act_rec.install_now_value,
                act_rec.continue_current_value,
                act_rec
                    .switch_thm_hash
                    .as_ref()
                    .map_or_else(|| "none".to_owned(), |h| to_hex(h)[..16].to_owned()),
                &to_hex(&act_rec.cert_digest)[..16]
            );
        }
    }
    let _ = writeln!(
        out,
        "cas: dir={} wasm_modules={} ledger_entries={} non_foundational_axioms=0",
        cas_dir.display(),
        core.wasm_count(),
        core.entries().len()
    );
    out.push('\n');
    out.push_str(&prep.selection.explain_text);
    Ok(out)
}

fn format_risk_ledger_explain_section(out: &mut String, summary: &RiskLedgerReplaySummary) {
    let scope_str = summary
        .active_proof_scope
        .map_or_else(|| "unspecified".to_owned(), |s| s.to_string());
    let proved_eps_str = summary.active_proof_scope.map_or_else(
        || "eps=0".to_owned(),
        |s| RiskLedgerReplaySummary::proved_eps_label(s, &summary.active_proved_eps),
    );
    let rem_str = summary
        .remaining_risk_budget
        .as_ref()
        .map_or_else(|| "deductive_only".to_owned(), DyadicRisk::to_string);
    let _ = writeln!(out, "=== Verified Risk Ledger & Proof Scope ===");
    let _ = writeln!(
        out,
        "proof_scope: {} | proved_eps: {} | active_incumbent_mode: {} | risk_budget_ok: {}",
        scope_str, proved_eps_str, summary.active_incumbent_mode, summary.risk_budget_ok
    );
    let _ = writeln!(
        out,
        "cumulative_risk_used: {} | remaining_risk_budget: {} | queued_escalation_jobs: {} | discharged_escalation_jobs: {}",
        summary.cumulative_risk_used,
        rem_str,
        summary.queued_escalation_jobs.len(),
        summary.discharged_escalation_jobs.len()
    );
    if !summary.queued_escalation_jobs.is_empty() {
        let _ = writeln!(out, "queued_escalations:");
        for job in &summary.queued_escalation_jobs {
            let _ = writeln!(
                out,
                "  - job={} candidate={} eps<=2^-{} target_scope={} trigger={} status={}",
                &to_hex(&job.job_id)[..16],
                &to_hex(&job.candidate_module_hash)[..16],
                job.current_eps_neg_log2,
                job.target_scope,
                job.trigger_reason,
                job.status,
            );
        }
    }
    if !summary.deployed_artifacts.is_empty() {
        let _ = writeln!(out, "deployed_artifacts:");
        for art in &summary.deployed_artifacts {
            let marker = if art.is_active { "*" } else { " " };
            let eps_lbl =
                RiskLedgerReplaySummary::proved_eps_label(art.proof_scope, &art.proved_eps);
            let _ = writeln!(
                out,
                "  {marker} seq={} label={} module={} mode={} proof_scope={} proved_eps={} blast_radius={}",
                art.seq,
                art.label,
                &to_hex(&art.module_hash)[..16],
                art.activation_mode,
                art.proof_scope,
                eps_lbl,
                art.blast_radius,
            );
        }
    }
}

fn cmd_replay(cas_dir: &Path, max_mem_pages: u32) -> Result<String, String> {
    let core = Core::replay_with_max_mem_pages(cas_dir, max_mem_pages)
        .map_err(|e| format!("Core::replay failed: {e}"))?;
    let mut bad_axioms = 0u32;
    for entry in core.entries() {
        bad_axioms |= entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
    }
    if bad_axioms != 0 {
        return Err(format!(
            "replay detected forbidden non-foundational axioms: 0x{bad_axioms:x}"
        ));
    }
    let activations = verify_activation_audit_log(&core)?;
    let risk_summary = reconstruct_risk_ledger_summary(&core)?;

    let mut out = String::new();
    let _ = writeln!(
        out,
        "REPLAY_OK cas={} wasm_modules={} ledger_entries={} activations_verified={} non_foundational_axioms=0",
        cas_dir.display(),
        core.wasm_count(),
        core.entries().len(),
        activations.len()
    );
    for rec in &activations {
        let scope_str = rec
            .verified_scope()
            .map_or_else(|| "legacy_v1".to_owned(), |s| s.to_string());
        let thm_str = rec
            .expected_thm_hash()
            .as_ref()
            .map_or_else(|| "none".to_owned(), to_hex);
        match rec.activation_mode {
            ActivationMode::ColdInstall => {
                let _ = writeln!(
                    out,
                    "  activation: mode=cold_install label={} kind={} policy_ver={} scope={} thm_hash={} active={} migration={}",
                    rec.label,
                    rec.kind_tag,
                    rec.policy_ver,
                    scope_str,
                    thm_str,
                    &to_hex(&rec.activated_hash())[..16],
                    rec.migration_thm_hash
                        .as_ref()
                        .map_or_else(|| "none".to_owned(), |h| to_hex(h)[..16].to_owned())
                );
            }
            ActivationMode::RiskFallbackToDeductive => {
                let (trig, job_str) = rec
                    .risk_audit
                    .as_ref()
                    .and_then(|r| r.escalation_job.as_ref())
                    .map_or_else(
                        || ("none".to_owned(), "none".to_owned()),
                        |j| (j.trigger_reason.as_str().to_owned(), to_hex(&j.job_id)[..16].to_owned()),
                    );
                let _ = writeln!(
                    out,
                    "  activation: mode=risk_fallback_to_deductive label={} active_deductive={} trigger={} queued_job={}",
                    rec.label,
                    &to_hex(&rec.activated_hash())[..16],
                    trig,
                    job_str
                );
            }
            ActivationMode::ProvedUpgrade
            | ActivationMode::ProbabilisticPromotion
            | ActivationMode::DeductiveEscalationRepromote => {
                let anchor_str = rec
                    .pinned_utility_anchor
                    .as_ref()
                    .map_or_else(|| "none".to_owned(), |a| to_hex(&a.anchor_digest)[..16].to_owned());
                let band_str = rec.calibrated_band.as_ref().map_or_else(
                    || "none".to_owned(),
                    |b| format!("{}bps:{}", b.alpha_bps, &to_hex(&b.snapshot_hash)[..16]),
                );
                let risk_str = rec.risk_audit.as_ref().map_or_else(
                    || "none".to_owned(),
                    |r| format!("eps={};cum={}", r.entry_eps, r.cumulative_risk_after),
                );
                let _ = writeln!(
                    out,
                    "  activation: mode={} label={} kind={} policy_ver={} scope={} thm_hash={} active={} install_now={} > continue={} bounds=[lb={} > ub={}] switch_thm={} refines={} migration={} util_anchor={} alpha_band={} risk={}",
                    rec.activation_mode.tag(),
                    rec.label,
                    rec.kind_tag,
                    rec.policy_ver,
                    scope_str,
                    thm_str,
                    &to_hex(&rec.activated_hash())[..16],
                    rec.install_now_value,
                    rec.continue_current_value,
                    rec.proven_install_lower_bound,
                    rec.proven_continue_upper_bound,
                    rec.switch_thm_hash
                        .as_ref()
                        .map_or_else(|| "none".to_owned(), |h| to_hex(h)[..16].to_owned()),
                    rec.refines_thm_hash
                        .as_ref()
                        .map_or_else(|| "none".to_owned(), |h| to_hex(h)[..16].to_owned()),
                    rec.migration_thm_hash
                        .as_ref()
                        .map_or_else(|| "none".to_owned(), |h| to_hex(h)[..16].to_owned()),
                    anchor_str,
                    band_str,
                    risk_str
                );
            }
        }
    }
    if risk_summary.has_risk_ledger {
        let active_scope = risk_summary
            .active_proof_scope
            .map_or_else(|| "unspecified".to_owned(), |s| s.to_string());
        let proved_eps = risk_summary.active_proof_scope.map_or_else(
            || "eps=0".to_owned(),
            |s| RiskLedgerReplaySummary::proved_eps_label(s, &risk_summary.active_proved_eps),
        );
        let rem_str = risk_summary
            .remaining_risk_budget
            .as_ref()
            .map_or_else(|| "deductive_only".to_owned(), DyadicRisk::to_string);
        let _ = writeln!(
            out,
            "  risk_summary: risk_budget_ok={} active_mode={} active_scope={} proved_eps={} cumulative_risk_used={} remaining_risk_budget={} escalations=queued:{},discharged:{}",
            risk_summary.risk_budget_ok,
            risk_summary.active_incumbent_mode,
            active_scope,
            proved_eps,
            risk_summary.cumulative_risk_used,
            rem_str,
            risk_summary.queued_escalation_jobs.len(),
            risk_summary.discharged_escalation_jobs.len(),
        );
    }
    Ok(out)
}

pub fn build_core_calibration_suite() -> Result<Vec<CalibrationCase>, String> {
    let mut cases = Vec::new();

    // 1. Seats (reference vs bitset on 64-step box_office_trace)
    let seats_prog = compile_wrela_file(&resolve_repo_machine("seats")?).map_err(|e| e.to_string())?;
    let seats = &seats_prog.machines["Seats"];
    let seats_ref = lower_seats_reference(seats).map_err(|e| e.to_string())?;
    let seats_bit = lower_seats_bitset(seats).map_err(|e| e.to_string())?;
    let seats_ref_in = build_seats_trace_inputs(seats, SeatsPlanKind::Reference)?;
    let seats_bit_in = build_seats_trace_inputs(seats, SeatsPlanKind::Bitset)?;
    cases.push(CalibrationCase {
        name: "seats_reference".to_owned(),
        family: "seats".to_owned(),
        wasm: seats_ref.wasm,
        inputs: seats_ref_in,
        fuel_cap: DEFAULT_STEP_FUEL,
        native_iters_per_round: 2_000,
    });
    cases.push(CalibrationCase {
        name: "seats_bitset".to_owned(),
        family: "seats".to_owned(),
        wasm: seats_bit.wasm,
        inputs: seats_bit_in,
        fuel_cap: DEFAULT_STEP_FUEL,
        native_iters_per_round: 2_000,
    });

    // 2. Store (full scan vs IVM indexed on read_heavy_store_trace)
    let store_prog = compile_wrela_file(&resolve_repo_machine("store")?).map_err(|e| e.to_string())?;
    let store = &store_prog.machines["Store"];
    let store_scan = lower_store_full_scan(store).map_err(|e| e.to_string())?;
    let store_ivm = lower_store_ivm_indexed(store).map_err(|e| e.to_string())?;
    let store_enc = vec![encode_store_trace(&read_heavy_store_trace())];
    cases.push(CalibrationCase {
        name: store_scan.name,
        family: "store".to_owned(),
        wasm: store_scan.wasm,
        inputs: store_enc.clone(),
        fuel_cap: 10_000_000,
        native_iters_per_round: 600,
    });
    cases.push(CalibrationCase {
        name: store_ivm.name,
        family: "store".to_owned(),
        wasm: store_ivm.wasm,
        inputs: store_enc,
        fuel_cap: 10_000_000,
        native_iters_per_round: 600,
    });

    // 3. Universe (AoS two-pass vs fused SoA on particle_batch_trace)
    let univ_prog =
        compile_wrela_file(&resolve_repo_machine("universe")?).map_err(|e| e.to_string())?;
    let univ = &univ_prog.machines["Universe"];
    let univ_aos = lower_universe_aos(univ).map_err(|e| e.to_string())?;
    let univ_soa = lower_universe_fused_soa(univ).map_err(|e| e.to_string())?;
    let univ_enc = vec![encode_universe_trace(&particle_batch_trace())];
    cases.push(CalibrationCase {
        name: univ_aos.name,
        family: "universe".to_owned(),
        wasm: univ_aos.wasm,
        inputs: univ_enc.clone(),
        fuel_cap: 10_000_000,
        native_iters_per_round: 600,
    });
    cases.push(CalibrationCase {
        name: univ_soa.name,
        family: "universe".to_owned(),
        wasm: univ_soa.wasm,
        inputs: univ_enc,
        fuel_cap: 10_000_000,
        native_iters_per_round: 600,
    });

    Ok(cases)
}

pub fn build_full_calibration_suite() -> Result<Vec<CalibrationCase>, String> {
    let mut cases = build_core_calibration_suite()?;
    // 4. Prog2 (v0 vs unrolled_sep3 vs swar3 vs singleton_lut6 vs class_lut64)
    cases.extend(default_prog2_calibration_cases()?);
    Ok(cases)
}

pub const EXIT_CODE_ERROR: i32 = 1;
pub const EXIT_CODE_GOODHART_VIOLATION: i32 = 2;
pub const EXIT_CODE_PARTIAL_CELL_FAILURE: i32 = 3;

pub fn error_exit_code(err: &str) -> i32 {
    if err.contains("GOODHART_VIOLATION_DETECTED") {
        EXIT_CODE_GOODHART_VIOLATION
    } else if err.contains("PARTIAL_CELL_FAILURE") {
        EXIT_CODE_PARTIAL_CELL_FAILURE
    } else {
        EXIT_CODE_ERROR
    }
}

#[allow(clippy::too_many_arguments)]
pub fn run_calibration_with_options_cli(
    cost_model: &CostModel,
    rounds: usize,
    cache_mode: CacheMode,
    jit: CalibrationJit,
    retries: usize,
    iqr_cutoff_bps: u32,
    cpu_label: Option<&str>,
    core_only: bool,
) -> Result<CalibrationReport, String> {
    let cases = if core_only {
        build_core_calibration_suite()?
    } else {
        build_full_calibration_suite()?
    };
    calibrate_cost_model_with_options(
        &cases,
        cost_model,
        rounds,
        cache_mode,
        jit,
        cpu_label,
        retries,
        iqr_cutoff_bps,
    )
    .map_err(|e| e.to_string())
}

pub fn run_calibration_with_mode(
    cost_model: &CostModel,
    rounds: usize,
    cache_mode: CacheMode,
    cpu_label: Option<&str>,
    core_only: bool,
) -> Result<CalibrationReport, String> {
    let cases = if core_only {
        build_core_calibration_suite()?
    } else {
        build_full_calibration_suite()?
    };
    calibrate_cost_model_native_with_mode(&cases, cost_model, rounds, cache_mode, cpu_label)
        .map_err(|e| e.to_string())
}

pub fn run_full_calibration(
    cost_model: &CostModel,
    rounds: usize,
) -> Result<CalibrationReport, String> {
    let cases = build_full_calibration_suite()?;
    calibrate_cost_model_native(&cases, cost_model, rounds).map_err(|e| e.to_string())
}

fn collect_json_files(path: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if path.is_file() {
        out.push(path.to_path_buf());
        return Ok(());
    }
    if path.is_dir() {
        let mut entries: Vec<PathBuf> = fs::read_dir(path)
            .map_err(|e| format!("read dir {}: {e}", path.display()))?
            .map(|res| res.map(|e| e.path()))
            .collect::<Result<_, _>>()
            .map_err(|e| format!("iterate dir {}: {e}", path.display()))?;
        entries.sort();
        for p in entries {
            if p.is_dir() {
                collect_json_files(&p, out)?;
            } else if p.extension().is_some_and(|ext| ext == "json") {
                out.push(p);
            }
        }
        return Ok(());
    }
    Err(format!(
        "calibration input path does not exist: {}",
        path.display()
    ))
}

#[allow(clippy::too_many_arguments)]
fn cmd_calibrate_band(
    inputs: &[PathBuf],
    out_path: Option<&Path>,
    iqr_cutoff_bps: u32,
    goodhart_min_predicted_gain_bps: u32,
    expected_cells: Option<usize>,
    strict_cells: bool,
    drift_baseline: Option<&Path>,
    drift_threshold_bps: u32,
    write_only_on_drift: bool,
) -> Result<String, String> {
    let mut files = Vec::new();
    for inp in inputs {
        collect_json_files(inp, &mut files)?;
    }
    files.sort();
    files.dedup();
    if files.is_empty() {
        if let Some(min_cells) = expected_cells.filter(|&n| n > 0) {
            return Err(format!(
                "PARTIAL_CELL_FAILURE expected_cells={min_cells} valid_distinct_cells=0 total_files=0 (no JSON calibration cell reports found in --in paths)"
            ));
        }
        return Err("no JSON calibration cell reports found in --in paths".to_owned());
    }

    let mut reports = Vec::with_capacity(files.len());
    for file in &files {
        let raw = fs::read_to_string(file)
            .map_err(|e| format!("read cell report {}: {e}", file.display()))?;
        let rep = CalibrationReport::from_json(&raw)
            .map_err(|e| format!("parse cell report {}: {e}", file.display()))?;
        reports.push(rep);
    }

    let manifest = match CalibrationBandManifest::aggregate(
        &reports,
        iqr_cutoff_bps,
        goodhart_min_predicted_gain_bps,
    ) {
        Ok(m) => m,
        Err(e) if expected_cells.is_some() || strict_cells => {
            return Err(format!("PARTIAL_CELL_FAILURE {e}"));
        }
        Err(e) => return Err(e),
    };

    if manifest.has_goodhart_violation() {
        return Err(format!(
            "GOODHART_VIOLATION_DETECTED ({} violations)\n{}",
            manifest.goodhart_violations.len(),
            manifest.format_summary()
        ));
    }

    let distinct_total = manifest.distinct_cell_count();
    let distinct_valid = manifest.distinct_valid_cell_count();
    if strict_cells && distinct_total != manifest.cells.len() {
        return Err(format!(
            "PARTIAL_CELL_FAILURE duplicate (cpu, jit, cache_mode) cells detected: total_cells={} distinct_cells={}\n{}",
            manifest.cells.len(),
            distinct_total,
            manifest.format_summary()
        ));
    }
    if strict_cells && distinct_valid != manifest.cells.len() {
        return Err(format!(
            "PARTIAL_CELL_FAILURE strict_cells enabled but {} of {} cells produced zero clean pairs after IQR filtering\n{}",
            manifest.cells.len().saturating_sub(distinct_valid),
            manifest.cells.len(),
            manifest.format_summary()
        ));
    }
    if let Some(min_cells) = expected_cells {
        if distinct_valid < min_cells {
            return Err(format!(
                "PARTIAL_CELL_FAILURE expected_cells={min_cells} valid_distinct_cells={distinct_valid} total_cells={}\n{}",
                manifest.cells.len(),
                manifest.format_summary()
            ));
        }
    }

    let mut out = manifest.format_summary();
    let drift = match drift_baseline {
        Some(path) => {
            let baseline = CalibrationBandManifest::load_from_file(path)
                .map_err(|e| format!("load --drift-baseline {}: {e}", path.display()))?;
            let report = manifest.compare_drift(&baseline, drift_threshold_bps);
            let _ = writeln!(out, "{}", report.format_line());
            Some(report)
        }
        None => None,
    };

    if let Some(dest) = out_path {
        let should_write = match (&drift, write_only_on_drift) {
            (Some(d), true) => d.drifted,
            _ => true,
        };
        if should_write {
            if let Some(parent) = dest.parent() {
                if !parent.as_os_str().is_empty() {
                    fs::create_dir_all(parent)
                        .map_err(|e| format!("create dir {}: {e}", parent.display()))?;
                }
            }
            fs::write(dest, manifest.to_json())
                .map_err(|e| format!("write manifest {}: {e}", dest.display()))?;
            let _ = writeln!(out, "wrote_manifest={}", dest.display());
        } else {
            let _ = writeln!(out, "skipped_write_within_drift_threshold=true");
        }
    }
    Ok(out)
}

fn cmd_theory(action: &TheoryAction) -> Result<String, String> {
    match action {
        TheoryAction::Admit { cas_dir } => {
            let mut core = Core::open(cas_dir).map_err(|e| format!("Core::open failed: {e}"))?;
            let entries_before = core.entries().len();
            let lib = admit_wrapping_i32_theory_library(&mut core)
                .map_err(|e| format!("admit theory package failed: {e}"))?;
            let entries_after = core.entries().len();

            let mut out = String::new();
            let _ = writeln!(
                out,
                "THEORY_ADMIT_OK cas={} rules={} ledger_entries_before={} ledger_entries_after={} non_foundational_axioms=0",
                cas_dir.display(),
                lib.rules.len(),
                entries_before,
                entries_after
            );
            for r in &lib.rules {
                let _ = writeln!(
                    out,
                    "  rule: name={} thm_hash={}",
                    r.name,
                    to_hex(&r.thm_hash)
                );
            }
            for ext in pr10_lean_only_inventory() {
                let _ = writeln!(
                    out,
                    "  lean_only: {}.{} status={:?} domain_size={}",
                    ext.lean_module, ext.lean_name, ext.status, ext.domain_size
                );
            }
            Ok(out)
        }
        TheoryAction::Reuse { cas_dir, producer } => {
            let mut core = Core::open(cas_dir).map_err(|e| format!("Core::open failed: {e}"))?;
            let lib = discover_admitted_theory_library(&core)
                .map_err(|e| format!("discover admitted theory failed: {e:?}"))?;
            if lib.rules.is_empty() {
                return Err(format!(
                    "no admitted PR-19 rewrite theory theorems found in {}; run `wrela theory admit --cas {}` first",
                    cas_dir.display(),
                    cas_dir.display()
                ));
            }
            let lemmas = prior_lemmas_from_theory_library(&lib);
            let expr = benchmark_composite_wrapping_i32_expr();
            let binders = [0u32];
            let opt_plan = lower_wrapping_i32_expr("pr19_live_opt", &wrela_lower::WrappingI32Expr::var(0), &binders)
                .map_err(|e| e.to_string())?;
            let base_plan = lower_wrapping_i32_expr("pr19_live_base", &expr, &binders)
                .map_err(|e| e.to_string())?;
            let val = validate_emitted_wrapping_i32_bytes(
                &base_plan.wasm,
                &opt_plan.wasm,
                &expr,
                &wrela_lower::WrappingI32Expr::var(0),
                &DEFAULT_WRAPPING_I32_PROBES,
                DEFAULT_WRAPPING_I32_FUEL,
            )
            .map_err(|e| e.to_string())?;
            let exec_cost = ExecutionFuelCost {
                detvm_exec_fuel: val.extracted_max_fuel,
                peak_exec_fuel: val.extracted_max_fuel,
                wasm_bytes: opt_plan.code_size as u64,
            };

            let mut out = String::new();
            let entries_start = core.entries().len();
            let _ = writeln!(
                out,
                "THEORY_REUSE_OK cas={} discovered_rules={} ledger_entries_before={}",
                cas_dir.display(),
                lib.rules.len(),
                entries_start
            );

            let run_egraph = matches!(
                producer,
                TheoryProducerMode::EGraph | TheoryProducerMode::Both
            );
            let run_norm = matches!(
                producer,
                TheoryProducerMode::Normalizer | TheoryProducerMode::Both
            );

            if run_egraph {
                let rw = optimize_wrapping_i32(
                    &expr,
                    &binders,
                    ArithDomain::ExactWrappingI32,
                    &lemmas,
                    &WrappingI32CostModel::default(),
                    16,
                    8_000,
                )?;
                let res = prove_and_admit_rewrite_with_reuse(
                    &mut core,
                    "egraph_producer",
                    &rw,
                    ProverBudget::default(),
                    exec_cost,
                )?;
                core.record_score(res.accounting.to_score_record())
                    .map_err(|e| format!("record_score: {e}"))?;
                let _ = writeln!(
                    out,
                    "  producer={} thm_hash={} entry_id={} reused_existing_entry={} ref_thms={} cert_prod_ops={} cert_prod_ns={} replay_proof_ops={} holb_bytes={} detvm_exec_fuel={}",
                    res.producer,
                    to_hex(&res.entry.thm_hash),
                    res.entry.entry_id,
                    res.reused_existing_entry,
                    res.used_theory_lemmas.len(),
                    res.accounting.proof_gen.cert_prod_ops,
                    res.accounting.proof_gen.cert_prod_ns,
                    res.accounting.proof_replay.replay_proof_ops,
                    res.accounting.proof_replay.holb_bytes,
                    res.accounting.execution.detvm_exec_fuel
                );
            }
            if run_norm {
                let rw = AlgebraicNormalizerProducer::from_theory_library(&lib)
                    .normalize_wrapping_i32(&expr, &binders, ArithDomain::ExactWrappingI32)?;
                let res = prove_and_admit_rewrite_with_reuse(
                    &mut core,
                    "algebraic_normalizer_producer",
                    &rw,
                    ProverBudget::default(),
                    exec_cost,
                )?;
                core.record_score(res.accounting.to_score_record())
                    .map_err(|e| format!("record_score: {e}"))?;
                let _ = writeln!(
                    out,
                    "  producer={} thm_hash={} entry_id={} reused_existing_entry={} ref_thms={} cert_prod_ops={} cert_prod_ns={} replay_proof_ops={} holb_bytes={} detvm_exec_fuel={}",
                    res.producer,
                    to_hex(&res.entry.thm_hash),
                    res.entry.entry_id,
                    res.reused_existing_entry,
                    res.used_theory_lemmas.len(),
                    res.accounting.proof_gen.cert_prod_ops,
                    res.accounting.proof_gen.cert_prod_ns,
                    res.accounting.proof_replay.replay_proof_ops,
                    res.accounting.proof_replay.holb_bytes,
                    res.accounting.execution.detvm_exec_fuel
                );
            }
            let _ = writeln!(out, "  ledger_entries_after={}", core.entries().len());
            Ok(out)
        }
        TheoryAction::Bench { runs } => {
            let rep = run_ref_thm_vs_inline_benchmark(*runs)?;
            let mut out = String::new();
            let _ = writeln!(
                out,
                "THEORY_BENCH_OK runs={} original_nodes={} extracted_nodes={} thm_hash={}",
                rep.runs,
                rep.original_nodes,
                rep.extracted_nodes,
                to_hex(&rep.inline.thm_hash)
            );
            let _ = writeln!(
                out,
                "  detvm_exec_fuel: baseline={} extracted={}",
                rep.baseline_detvm_fuel, rep.extracted_detvm_fuel
            );
            for m in [&rep.inline, &rep.normalizer_ref_thm, &rep.egraph_ref_thm] {
                let _ = writeln!(
                    out,
                    "  mode={:<28} proof_ops={:<5} holb_bytes={:<6} ref_thms={} replay_median_ms={:.3} replay_range_ms={:.3}..{:.3} cert_prod_ops={} detvm_exec_fuel={}",
                    m.producer,
                    m.proof_op_count,
                    m.holb_bytes,
                    m.ref_thm_count,
                    m.replay_median_ms,
                    m.replay_min_ms,
                    m.replay_max_ms,
                    m.accounting.proof_gen.cert_prod_ops,
                    m.accounting.execution.detvm_exec_fuel
                );
            }
            let _ = writeln!(
                out,
                "  normalizer_vs_inline: proof_ops_saved={} holb_bytes_saved={} strictly_reduces_ops={} strictly_reduces_bytes={}",
                rep.normalizer_delta.proof_ops_saved(),
                rep.normalizer_delta.holb_bytes_saved(),
                rep.normalizer_delta.strictly_reduces_replay_ops(),
                rep.normalizer_delta.strictly_reduces_holb_bytes()
            );
            let _ = writeln!(
                out,
                "  egraph_vs_inline:     proof_ops_saved={} holb_bytes_saved={} strictly_reduces_ops={} strictly_reduces_bytes={}",
                rep.egraph_delta.proof_ops_saved(),
                rep.egraph_delta.holb_bytes_saved(),
                rep.egraph_delta.strictly_reduces_replay_ops(),
                rep.egraph_delta.strictly_reduces_holb_bytes()
            );
            Ok(out)
        }
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use archive_policy::CostModel;

    use super::{execute_command, parse_cli_args, run_full_calibration};

    static CLI_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_dir(tag: &str) -> PathBuf {
        let n = CLI_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "wrela_cli_test_{tag}_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        dir
    }

    fn machine_file(name: &str) -> String {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../specs/contracts")
            .join(format!("{name}.wrela"))
            .to_string_lossy()
            .into_owned()
    }

    fn run_args(args: &[&str]) -> String {
        let v: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
        let cmd = parse_cli_args(&v).expect("parse cli args");
        execute_command(&cmd).expect("execute cli command")
    }

    #[test]
    fn end_to_end_compile_mine_search_explain_deploy_replay_for_seats_store_universe() {
        for (short, machine_name, expected_champ) in [
            ("seats", "Seats", "seats_bitset"),
            ("store", "Store", "store_ivm_indexed"),
            ("universe", "Universe", "universe_fused_soa"),
        ] {
            let file = machine_file(short);
            let out_dir = temp_dir(&format!("out_{short}"));
            let cas_dir = temp_dir(&format!("cas_{short}"));
            let out_s = out_dir.to_string_lossy().into_owned();
            let cas_s = cas_dir.to_string_lossy().into_owned();

            let compiled = run_args(&["wrela", "compile", &file, "--plan", "all", "--out", &out_s]);
            assert!(compiled.contains(&format!("COMPILED machine={machine_name}")));
            assert!(out_dir.join(format!("{expected_champ}.wasm")).is_file());

            let mined = run_args(&["wrela", "mine", "--machine", short]);
            assert!(mined.contains(&format!("MINED machine={machine_name}")));

            let searched =
                run_args(&["wrela", "search", &file, "--cost-model", "throughput"]);
            assert!(searched.contains(&format!("champion={expected_champ}")));

            let explained =
                run_args(&["wrela", "explain", &file, "--cost-model", "throughput"]);
            assert!(explained.contains("=== Verified Deployment Obligation ==="));
            assert!(explained.contains("=== Deployment Selection Explanation ==="));
            assert!(explained.contains("measured_vs_proved:"));

            let deployed = run_args(&[
                "wrela",
                "deploy",
                &file,
                "--cas",
                &cas_s,
                "--cost-model",
                "throughput",
            ]);
            assert!(deployed.contains(&format!("DEPLOYED machine={machine_name}")));
            assert!(deployed.contains(&format!("champion={expected_champ}")));
            assert!(deployed.contains("policy_ver=2"));
            assert!(deployed.contains("non_foundational_axioms=0"));

            let replayed = run_args(&["wrela", "replay", "--cas", &cas_s]);
            assert!(replayed.contains("REPLAY_OK"));
            assert!(replayed.contains("activations_verified=1"));
            assert!(replayed.contains("policy_ver=2"));
            assert!(replayed.contains("non_foundational_axioms=0"));

            let explained_cas = run_args(&[
                "wrela",
                "explain",
                &file,
                "--cost-model",
                "throughput",
                "--cas",
                &cas_s,
            ]);

            let expected_scope = if short == "seats" {
                "FiniteDomain"
            } else {
                "ConcreteWitness"
            };
            assert!(explained.contains(&format!("scope: {expected_scope}")));
            assert!(explained_cas.contains(&format!("scope: {expected_scope}")));
            assert!(replayed.contains(&format!("scope={expected_scope}")));
            if short == "seats" {
                assert!(explained.contains("128 step cases"));
                assert!(explained.contains("16x2 bidirectional migration"));
            } else {
                assert!(explained.contains("trace-only, explicitly declared=true"));
                assert!(explained.contains("encoded trace"));
                assert!(explained.contains("digest=0x"));
            }

            let explain_thm = explained
                .lines()
                .find_map(|l| l.strip_prefix("primary_thm_hash: "))
                .expect("primary_thm_hash line in explain");
            let explain_cas_thm = explained_cas
                .lines()
                .find_map(|l| l.strip_prefix("primary_thm_hash: "))
                .expect("primary_thm_hash line in explain --cas");
            assert_eq!(explain_thm.len(), 64);
            assert_eq!(explain_thm, explain_cas_thm);
            assert!(
                replayed.contains(&format!("thm_hash={explain_thm}")),
                "replayed thm_hash must match explain primary_thm_hash ({explain_thm}):\n{replayed}"
            );

            let _ = fs::remove_dir_all(&out_dir);
            let _ = fs::remove_dir_all(&cas_dir);
        }
    }

    #[test]
    fn cli_bootstrap_rejects_insufficient_evidence_and_preserves_incumbent() {
        use archive_policy::{
            ActivationError, ActivationMode, ActivationPatch, ActivationSnapshot, Activator,
            ContinuationRollout, EncodedTraceObligationSpec, MigrationObligation,
            MigrationProofStatus, Obligation, PatchKind, ProofScope, RolloutDeployment,
            SeatsObligationSpec, SwitchCertificate, WasmAbi,
        };
        use archive_prelude::admit_prelude;
        use holw_sdk::core::Core;
        use holw_sdk::relation::Relationship;
        use holw_sdk::sha256::sha256;
        use wrela_ir::compile_wrela_file;
        use wrela_lower::{
            admit_seats_refinement_and_migration, all_128_cases, all_16_migration_cases,
            encode_store_trace, lower_seats_reference, lower_store_full_scan,
            prove_io_table_implements, read_heavy_store_trace, run_store_plan_wasm, SeatsPlanKind,
            StoreRefModel, C_SEATS_REF_SPEC, DEFAULT_STEP_FUEL,
        };

        use super::activate_cli_bootstrap;
        use crate::cas_admit::{admit_trace_pair_proofs, C_STORE_TRACE_SPEC};

        let seats_prog =
            compile_wrela_file(&PathBuf::from(machine_file("seats"))).expect("compile seats");
        let seats_ir = &seats_prog.machines["Seats"];
        let ref_cases: Vec<(u32, u32)> = all_128_cases(seats_ir, SeatsPlanKind::Reference)
            .unwrap()
            .into_iter()
            .map(|c| (c.input_word, c.expected_output_word))
            .collect();
        let bitset_cases: Vec<(u32, u32)> = all_128_cases(seats_ir, SeatsPlanKind::Bitset)
            .unwrap()
            .into_iter()
            .map(|c| (c.input_word, c.expected_output_word))
            .collect();

        let cas_unproved = temp_dir("bootstrap_unproved");
        let mut core_unproved = Core::open(&cas_unproved).expect("open cas");
        let prelude = admit_prelude(&mut core_unproved).expect("prelude");
        let ref_plan = lower_seats_reference(seats_ir).expect("lower ref");
        let incumbent_hash = core_unproved
            .put_wasm(&ref_plan.wasm)
            .expect("put incumbent");
        let cand_plan = wrela_lower::lower_seats_bitset(seats_ir).expect("lower bitset");
        let cand_hash = core_unproved.put_wasm(&cand_plan.wasm).expect("put cand");
        let pol_hash = sha256(b"test.bootstrap.policy");
        let snap0 =
            ActivationSnapshot::from_core(&core_unproved, incumbent_hash, pol_hash, 0, 1_000_000);
        let mut activator = Activator::new(snap0.clone(), vec![1]);

        let seats_ob = Obligation::for_seats(SeatsObligationSpec {
            ref_cases: &ref_cases,
            bitset_cases: &bitset_cases,
            old_module_hash: None,
            old_fuel: None,
            candidate_module_hash: cand_hash,
            candidate_fuel: 20,
            fuel_cap: DEFAULT_STEP_FUEL,
            migration_required: false,
            migration: None,
        })
        .expect("build seats ob");

        assert!(activate_cli_bootstrap(
            &mut core_unproved,
            &mut activator,
            "bootstrap:unproved_seats".to_owned(),
            cand_hash,
            100,
            64,
            MigrationProofStatus::NotRequired,
            &seats_ob,
        )
        .is_err());
        assert_eq!(activator.active_module_hash(), incumbent_hash);
        assert_eq!(activator.snapshot(), &snap0);
        assert!(activator.history().is_empty());
        assert!(core_unproved.scores().unwrap().is_empty());

        let singleton_spec_holb = {
            let mut arena = holw_sdk::hol::HolArena::new();
            let ty_h = arena.ty_hash();
            let ty_u64 = arena.ty_u64();
            let m = arena.mk_bvar(1, ty_h);
            let f = arena.mk_bvar(0, ty_u64);
            let inp = holw_sdk::mk_le32_input(&mut arena, ref_cases[0].0);
            let body = holw_sdk::mk_eval_eq_term(
                &mut arena,
                m,
                inp,
                f,
                holw_sdk::detwasm::VmOutcome::Ok(Some(holw_sdk::detwasm::Val::I32(ref_cases[0].1))),
            );
            let af = arena.mk_abs(ty_u64, body);
            let rhs = arena.mk_abs(ty_h, af);
            let mut pb = holw_sdk::ProofBuilder::new(&mut arena);
            pb.def_const(C_SEATS_REF_SPEC, 0, rhs);
            pb.encode_holb().unwrap()
        };
        let singleton_spec_hash = core_unproved
            .admit(&singleton_spec_holb, Relationship::Theorem)
            .expect("admit singleton spec")
            .thm_hash;
        let singleton_impl_holb = prove_io_table_implements(
            &prelude.refs,
            C_SEATS_REF_SPEC,
            singleton_spec_hash,
            incumbent_hash,
            &ref_cases[..1],
            DEFAULT_STEP_FUEL,
        )
        .expect("prove singleton seats impl");
        let _ = core_unproved
            .admit(
                &singleton_impl_holb,
                Relationship::Implements {
                    spec_hash: singleton_spec_hash,
                    module_hash: incumbent_hash,
                },
            )
            .expect("admit singleton impl");
        let seats_ref_ob = Obligation::for_seats(SeatsObligationSpec {
            ref_cases: &ref_cases,
            bitset_cases: &bitset_cases,
            old_module_hash: None,
            old_fuel: None,
            candidate_module_hash: incumbent_hash,
            candidate_fuel: DEFAULT_STEP_FUEL,
            fuel_cap: DEFAULT_STEP_FUEL,
            migration_required: false,
            migration: None,
        })
        .expect("build full 128-case seats ob");
        assert!(activate_cli_bootstrap(
            &mut core_unproved,
            &mut activator,
            "bootstrap:singleton_seats".to_owned(),
            incumbent_hash,
            100,
            64,
            MigrationProofStatus::NotRequired,
            &seats_ref_ob,
        )
        .is_err());
        assert_eq!(activator.active_module_hash(), incumbent_hash);
        assert!(activator.history().is_empty());

        let cas_seats = temp_dir("seats_mig_and_bootstrap");
        let mut core_seats = Core::open(&cas_seats).expect("open seats cas");
        let adm = admit_seats_refinement_and_migration(&mut core_seats, seats_ir, None)
            .expect("admit seats");
        let mig_cases: Vec<(u32, u32)> = all_16_migration_cases(true)
            .into_iter()
            .map(|c| (c.input_rep, c.expected_output_rep))
            .collect();
        let mig_back_cases: Vec<(u32, u32)> = all_16_migration_cases(false)
            .into_iter()
            .map(|c| (c.input_rep, c.expected_output_rep))
            .collect();

        let snap_s0 =
            ActivationSnapshot::from_core(&core_seats, adm.ref_hash, pol_hash, 0, 1_000_000);
        let mut seats_act = Activator::new(snap_s0.clone(), vec![1]);

        let missing_mig_ob = Obligation::for_seats(SeatsObligationSpec {
            ref_cases: &ref_cases,
            bitset_cases: &bitset_cases,
            old_module_hash: Some(adm.ref_hash),
            old_fuel: Some(adm.ref_verify.max_fuel),
            candidate_module_hash: adm.bitset_hash,
            candidate_fuel: adm.bitset_verify.max_fuel,
            fuel_cap: DEFAULT_STEP_FUEL,
            migration_required: true,
            migration: None,
        })
        .expect("build seats missing mig ob");
        let rollout = ContinuationRollout::for_worker_upgrade(200, 50, 64, 100, 50, 100);
        let rdeploy = RolloutDeployment {
            check_overhead_fuel: 16,
            search_step_fuel: 100,
            cert_check_fuel: 100,
            migration_fuel: 50,
            install_fuel: 100,
            workload_cost_per_job: 200,
            job_reward: 1,
        };
        let patch_no_mig = ActivationPatch {
            candidate_module_hash: adm.bitset_hash,
            label: "seats_missing_mig".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let out_s = rollout.evaluate(&rdeploy, &snap_s0);
        let cert_no_mig = SwitchCertificate::issue_with_obligation(
            &snap_s0,
            &patch_no_mig,
            &out_s,
            &missing_mig_ob,
        )
        .unwrap();
        assert_eq!(
            seats_act.activate_with_obligation(
                &mut core_seats,
                &rdeploy,
                &rollout,
                &patch_no_mig,
                &cert_no_mig,
                None,
                &missing_mig_ob,
            ),
            Err(ActivationError::UnverifiedMigration)
        );
        assert_eq!(seats_act.active_module_hash(), adm.ref_hash);

        let wrong_back_mig = MigrationObligation::for_seats_bidirectional(
            adm.migrate_hash,
            adm.migrate_verify.max_fuel,
            &mig_cases,
            adm.migrate_hash,
            adm.migrate_back_verify.max_fuel,
            &mig_back_cases,
        )
        .expect("build wrong backward mig");
        let wrong_mig_ob = Obligation::for_seats(SeatsObligationSpec {
            ref_cases: &ref_cases,
            bitset_cases: &bitset_cases,
            old_module_hash: Some(adm.ref_hash),
            old_fuel: Some(adm.ref_verify.max_fuel),
            candidate_module_hash: adm.bitset_hash,
            candidate_fuel: adm.bitset_verify.max_fuel,
            fuel_cap: DEFAULT_STEP_FUEL,
            migration_required: true,
            migration: Some(wrong_back_mig),
        })
        .expect("build seats wrong back mig ob");
        let patch_wrong_mig = ActivationPatch {
            candidate_module_hash: adm.bitset_hash,
            label: "seats_wrong_back_mig".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::Verified {
                migration_hash: adm.migrate_hash,
                thm_hash: adm.migrate_implements_thm,
            },
        };
        let cert_wrong_mig = SwitchCertificate::issue_with_obligation(
            &snap_s0,
            &patch_wrong_mig,
            &out_s,
            &wrong_mig_ob,
        )
        .unwrap();
        assert_eq!(
            seats_act.activate_with_obligation(
                &mut core_seats,
                &rdeploy,
                &rollout,
                &patch_wrong_mig,
                &cert_wrong_mig,
                None,
                &wrong_mig_ob,
            ),
            Err(ActivationError::UnverifiedMigration)
        );
        assert_eq!(seats_act.active_module_hash(), adm.ref_hash);

        let valid_bootstrap_ob = Obligation::for_seats(SeatsObligationSpec {
            ref_cases: &ref_cases,
            bitset_cases: &bitset_cases,
            old_module_hash: None,
            old_fuel: None,
            candidate_module_hash: adm.ref_hash,
            candidate_fuel: adm.ref_verify.max_fuel,
            fuel_cap: DEFAULT_STEP_FUEL,
            migration_required: false,
            migration: None,
        })
        .expect("build valid seats bootstrap ob");
        let rec = activate_cli_bootstrap(
            &mut core_seats,
            &mut seats_act,
            "deploy:Seats:seats_reference".to_owned(),
            adm.ref_hash,
            100,
            64,
            MigrationProofStatus::NotRequired,
            &valid_bootstrap_ob,
        )
        .expect("valid full-evidence Seats bootstrap succeeds");
        assert_eq!(rec.verified_scope(), Some(ProofScope::FiniteDomain));
        assert_eq!(rec.activation_mode, ActivationMode::ColdInstall);
        assert_eq!(rec.switch_thm_hash, None);
        let cas_seats_s = cas_seats.to_string_lossy().into_owned();
        let replayed_boot = run_args(&["wrela", "replay", "--cas", &cas_seats_s]);
        assert!(replayed_boot.contains("REPLAY_OK"));
        assert!(replayed_boot.contains("mode=cold_install"));
        assert!(replayed_boot.contains("policy_ver=2"));
        assert!(replayed_boot.contains("scope=FiniteDomain"));

        let cas_store = temp_dir("bootstrap_store_mutated");
        let mut core_store = Core::open(&cas_store).expect("open store cas");
        let store_prog =
            compile_wrela_file(&PathBuf::from(machine_file("store"))).expect("compile store");
        let store_ir = &store_prog.machines["Store"];
        let scan_plan = lower_store_full_scan(store_ir).expect("lower scan");
        let trace = read_heavy_store_trace();
        let mut ref_model = StoreRefModel::new();
        let (_, digest) = ref_model.run_trace(&trace);
        let run = run_store_plan_wasm(&scan_plan, &trace, 10_000_000).expect("run scan");
        let enc = encode_store_trace(&trace);
        let store_adm = admit_trace_pair_proofs(
            &mut core_store,
            C_STORE_TRACE_SPEC,
            &scan_plan.wasm,
            run.fuel_used,
            &scan_plan.wasm,
            run.fuel_used,
            &enc,
            digest,
        )
        .expect("admit store");
        let snap_st =
            ActivationSnapshot::from_core(&core_store, store_adm.ref_hash, pol_hash, 0, 10_000_000);
        let mut store_act = Activator::new(snap_st, vec![1]);

        let mut mutated_enc = enc.clone();
        mutated_enc[0] ^= 0x01;
        let mutated_trace_ob = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
            contract_id: "store".to_owned(),
            abi: WasmAbi::Mem,
            spec_const_id: C_STORE_TRACE_SPEC,
            input_bytes: &mutated_enc,
            expected_digest: digest,
            trace_only_declared: true,
            old_module_hash: None,
            old_fuel: None,
            candidate_module_hash: store_adm.ref_hash,
            candidate_fuel: store_adm.ref_fuel,
            fuel_cap: 10_000_000,
        })
        .expect("build mutated trace ob");
        assert!(activate_cli_bootstrap(
            &mut core_store,
            &mut store_act,
            "bootstrap:mutated_store".to_owned(),
            store_adm.ref_hash,
            500,
            320,
            MigrationProofStatus::NotRequired,
            &mutated_trace_ob,
        )
        .is_err());
        assert!(store_act.history().is_empty());

        let undeclared_trace_ob = Obligation::for_encoded_trace(EncodedTraceObligationSpec {
            contract_id: "store".to_owned(),
            abi: WasmAbi::Mem,
            spec_const_id: C_STORE_TRACE_SPEC,
            input_bytes: &enc,
            expected_digest: digest,
            trace_only_declared: false,
            old_module_hash: None,
            old_fuel: None,
            candidate_module_hash: store_adm.ref_hash,
            candidate_fuel: store_adm.ref_fuel,
            fuel_cap: 10_000_000,
        })
        .expect("build undeclared trace ob");
        assert!(activate_cli_bootstrap(
            &mut core_store,
            &mut store_act,
            "bootstrap:undeclared_store".to_owned(),
            store_adm.ref_hash,
            500,
            320,
            MigrationProofStatus::NotRequired,
            &undeclared_trace_ob,
        )
        .is_err());
        assert!(store_act.history().is_empty());

        let _ = fs::remove_dir_all(&cas_unproved);
        let _ = fs::remove_dir_all(&cas_seats);
        let _ = fs::remove_dir_all(&cas_store);
    }

    #[test]
    fn cli_mine_prog2_and_full_native_calibration_succeed_with_zero_errors() {
        let mined = run_args(&["wrela", "mine", "--machine", "prog2"]);
        assert!(mined.contains("MINED machine=prog2"));
        assert!(mined.contains("levin_search:"));

        let report = run_full_calibration(&CostModel::throughput_x86(), 7)
            .expect("full cross-machine native calibration");
        assert_eq!(report.total_parity_errors, 0);
        assert_eq!(report.rounds, 7);
        assert_eq!(report.entries.len(), 11);
        for e in &report.entries {
            assert_eq!(e.parity_errors, 0);
            assert!(e.native_median_ms > 0.0);
        }
    }

    #[test]
    fn noop_optimizer_compiles_via_baseline_and_replays_prior_egraph_cas_artifacts() {
        use archive_optimizers::{read_candidate_recipe_records, RecipeId};
        use archive_policy::verify_activation_audit_log;
        use holw_sdk::core::Core;

        for (short, machine_name, expected_egraph_champ, expected_baseline_champ) in [
            ("seats", "Seats", "seats_bitset", "seats_reference"),
            ("store", "Store", "store_ivm_indexed", "store_full_scan"),
            (
                "universe",
                "Universe",
                "universe_fused_soa",
                "universe_aos_two_pass",
            ),
        ] {
            let file = machine_file(short);
            let cas_egraph = temp_dir(&format!("pr17_egraph_{short}"));
            let cas_noop = temp_dir(&format!("pr17_noop_{short}"));
            let cas_egraph_s = cas_egraph.to_string_lossy().into_owned();
            let cas_noop_s = cas_noop.to_string_lossy().into_owned();

            // 1. Deploy with default e-graph optimizer -> stores strategy, candidate bytes,
            //    reproducible recipe versions, and admitted proof refs (never live e-graphs).
            let dep_eg = run_args(&[
                "wrela",
                "deploy",
                &file,
                "--cas",
                &cas_egraph_s,
                "--cost-model",
                "throughput",
            ]);
            assert!(dep_eg.contains(&format!("DEPLOYED machine={machine_name}")));
            assert!(dep_eg.contains(&format!("champion={expected_egraph_champ}")));
            assert!(dep_eg.contains("strategy: recipe=egraph_exact"));

            let replayed_eg = Core::replay(&cas_egraph).expect("Core::replay egraph CAS");
            let acts_eg =
                verify_activation_audit_log(&replayed_eg).expect("verify egraph activation log");
            assert_eq!(acts_eg.len(), 1);
            let records_eg =
                read_candidate_recipe_records(&replayed_eg).expect("read egraph recipe records");
            assert_eq!(records_eg.len(), 2);
            assert!(records_eg
                .iter()
                .all(|r| r.recipe.strategy_module_hash.is_some()));
            assert!(records_eg
                .iter()
                .all(|r| r.implements_thm_hash.is_some() && r.resource_bound_thm_hash.is_some()));
            assert!(records_eg
                .iter()
                .any(|r| r.candidate_id == expected_egraph_champ
                    && r.recipe.recipe_id == RecipeId::EGraphExact
                    && r.refines_thm_hash.is_some()));
            for score in replayed_eg.scores().expect("read raw scores") {
                assert!(!score.note.contains("eclass"));
                assert!(!score.note.contains("enode"));
            }

            // 2. Swap out the e-graph producer for NoOpProducer (--optimizer noop):
            //    search, explain, and deploy all succeed via the baseline plan alone.
            let searched_noop = run_args(&[
                "wrela",
                "search",
                &file,
                "--cost-model",
                "throughput",
                "--optimizer",
                "noop",
            ]);
            assert!(searched_noop.contains(&format!("champion={expected_baseline_champ}")));
            assert!(!searched_noop.contains("egraph["));

            let explained_noop = run_args(&[
                "wrela",
                "explain",
                &file,
                "--cost-model",
                "throughput",
                "--optimizer",
                "noop",
            ]);
            assert!(!explained_noop.contains("=== E-Graph Expression Saturation ==="));
            assert!(explained_noop.contains("=== Verified Deployment Obligation ==="));

            let dep_noop = run_args(&[
                "wrela",
                "deploy",
                &file,
                "--cas",
                &cas_noop_s,
                "--cost-model",
                "throughput",
                "--optimizer",
                "noop",
            ]);
            assert!(dep_noop.contains(&format!("DEPLOYED machine={machine_name}")));
            assert!(dep_noop.contains(&format!("champion={expected_baseline_champ}")));
            assert!(dep_noop.contains("strategy: recipe=baseline_reference"));

            // 3. Both CAS directories replay cleanly from genesis.
            let rep_eg_cli = run_args(&["wrela", "replay", "--cas", &cas_egraph_s]);
            assert!(rep_eg_cli.contains("REPLAY_OK"));
            assert!(rep_eg_cli.contains("mode=proved_upgrade"));
            assert!(rep_eg_cli.contains("activations_verified=1"));

            let rep_noop_cli = run_args(&["wrela", "replay", "--cas", &cas_noop_s]);
            assert!(rep_noop_cli.contains("REPLAY_OK"));
            assert!(rep_noop_cli.contains("mode=cold_install"));
            assert!(rep_noop_cli.contains("activations_verified=1"));

            let replayed_noop = Core::replay(&cas_noop).expect("Core::replay noop CAS");
            let records_noop =
                read_candidate_recipe_records(&replayed_noop).expect("read noop recipe records");
            assert_eq!(records_noop.len(), 1);
            assert_eq!(records_noop[0].candidate_id, expected_baseline_champ);
            assert_eq!(records_noop[0].recipe.recipe_id, RecipeId::BaselineReference);
            assert!(records_noop[0].implements_thm_hash.is_some());
            assert!(records_noop[0].resource_bound_thm_hash.is_some());

            let _ = fs::remove_dir_all(&cas_egraph);
            let _ = fs::remove_dir_all(&cas_noop);
        }
    }

    #[test]
    fn pr18_wrapping_i32_cli_e2e_negative_controls_and_release_perf_gate() {
        use std::time::Instant;

        use archive_optimizers::{
            optimize_wrapping_i32, wrapping_i32_from_opt_expr, OptExpr, PriorLemmaSpec,
            WrappingI32CostModel,
        };
        use archive_provers::prove_io_table_implements;
        use holw_sdk::core::Core;
        use holw_sdk::hol::{FoundationalAxiomKind, HolArena};
        use holw_sdk::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
        use holw_sdk::wasm_axioms::{SymbolicAluOp, WasmAxiomKind};
        use holw_sdk::ProofBuilder;
        use wrela_lower::{
            admit_wrapping_i32_rewrite, expected_symbolic_rewrite_thm_hash,
            lower_wrapping_i32_expr, prove_extracted_rewrite, validate_emitted_wrapping_i32_bytes,
            ArithDomain, DecodedWasmInstr, ExtractedRewrite, ProverBudget, ProverOutcome,
            RewriteDirection, RewriteRule, RewriteStep, SymbolicProofOutcome, WrappingI32Expr,
            C_WRAPPING_I32_IO_SPEC, DEFAULT_WRAPPING_I32_FUEL, DEFAULT_WRAPPING_I32_PROBES,
        };

        let file = machine_file("wrapping_i32");
        let cas_dir = temp_dir("pr18_wrapping_i32_cli");
        let cas_noop = temp_dir("pr18_wrapping_i32_noop");
        let cas_s = cas_dir.to_string_lossy().into_owned();
        let cas_noop_s = cas_noop.to_string_lossy().into_owned();

        // 1. CLI compile, search, explain, deploy, replay on wrapping_i32.wrela
        let compiled = run_args(&["wrela", "compile", &file, "--plan", "all"]);
        assert!(compiled.contains("COMPILED machine=WrappingI32"));
        assert!(compiled.contains("asm=[local.get 0; i32.const 0; i32.add; i32.const 1; i32.mul; end]"));
        assert!(compiled.contains("asm=[local.get 0; end]"));
        assert!(compiled.contains("max_fuel=2 (was 6)"));

        let searched = run_args(&["wrela", "search", &file, "--cost-model", "throughput"]);
        assert!(searched.contains("SEARCH machine=WrappingI32"));
        assert!(searched.contains("champion=wrappingi32_extracted"));

        let explained = run_args(&["wrela", "explain", &file, "--cost-model", "throughput"]);
        assert!(explained.contains("=== Symbolic WASM_STEP Proof & Emitted-Byte Reduction ==="));
        assert!(explained.contains("rewrite: ((x + 0) * 1) => x"));
        assert!(explained.contains("used_modules=0"));
        assert!(explained.contains("scope: FiniteDomain"));

        let deployed = run_args(&[
            "wrela",
            "deploy",
            &file,
            "--cas",
            &cas_s,
            "--cost-model",
            "throughput",
        ]);
        assert!(deployed.contains("DEPLOYED machine=WrappingI32 champion=wrappingi32_extracted"));
        assert!(deployed.contains("symbolic_expr_thm:"));
        assert!(deployed.contains("baseline_wasm:"));
        assert!(deployed.contains("extracted_wasm:"));
        assert!(deployed.contains("scope=FiniteDomain"));

        let replayed_cli = run_args(&["wrela", "replay", "--cas", &cas_s]);
        assert!(replayed_cli.contains("REPLAY_OK"));
        assert!(replayed_cli.contains("activations_verified=1"));
        assert!(replayed_cli.contains("scope=FiniteDomain"));

        // Baseline-only (--optimizer noop) also compiles, deploys, and replays cleanly.
        let deployed_noop = run_args(&[
            "wrela",
            "deploy",
            &file,
            "--cas",
            &cas_noop_s,
            "--cost-model",
            "throughput",
            "--optimizer",
            "noop",
        ]);
        assert!(deployed_noop.contains("DEPLOYED machine=WrappingI32 champion=wrappingi32_baseline"));
        let replayed_noop = run_args(&["wrela", "replay", "--cas", &cas_noop_s]);
        assert!(replayed_noop.contains("REPLAY_OK"));

        // Verify clean-slate Core::replay sees symbolic Theorem (used_modules=[]) SEPARATELY from WasmEval entries.
        let replayed_core = Core::replay(&cas_dir).expect("clean-slate Core::replay");
        let sym_entries: Vec<_> = replayed_core
            .entries()
            .iter()
            .filter(|e| {
                e.relationship == Relationship::Theorem
                    && e.used_modules.is_empty()
                    && (e.used_axioms & holw_sdk::hol::AxiomSet::WASM_SMALL_STEP.0) != 0
            })
            .collect();
        assert_eq!(sym_entries.len(), 1);
        assert!(replayed_core.entries().iter().any(|e| matches!(
            e.relationship,
            Relationship::Refines { .. }
        )));
        assert!(replayed_core.entries().iter().any(|e| matches!(
            e.relationship,
            Relationship::ResourceBound { max_fuel: 2, .. }
        )));

        // 2. Multi-step nested wrapping-i32 rewrite + PriorLemma RefThm reuse + Replay
        let cm = WrappingI32CostModel::default();
        let x = WrappingI32Expr::var(0);
        let add0_mul1 = WrappingI32Expr::i32_mul(
            WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::constant(0)),
            WrappingI32Expr::constant(1),
        );
        let deep_orig = WrappingI32Expr::i32_add(
            WrappingI32Expr::i32_or(
                add0_mul1.clone(),
                WrappingI32Expr::i32_shr_u(
                    WrappingI32Expr::i32_shl(x.clone(), WrappingI32Expr::constant(0)),
                    WrappingI32Expr::constant(0),
                ),
            ),
            WrappingI32Expr::i32_xor(
                WrappingI32Expr::i32_sub(x.clone(), x.clone()),
                WrappingI32Expr::i32_lt_u(x.clone(), x.clone()),
            ),
        );
        let rw_deep = optimize_wrapping_i32(
            &deep_orig,
            &[0],
            ArithDomain::ExactWrappingI32,
            &[],
            &cm,
            16,
            4000,
        )
        .expect("extract deep rewrite");
        assert_eq!(rw_deep.extracted, x);

        let cas_deep = temp_dir("pr18_deep_nested");
        let mut core_deep = Core::open(&cas_deep).expect("open deep cas");
        let rep_deep = admit_wrapping_i32_rewrite(
            &mut core_deep,
            &rw_deep,
            ProverBudget::default(),
            &DEFAULT_WRAPPING_I32_PROBES,
            DEFAULT_WRAPPING_I32_FUEL,
            true,
        )
        .expect("admit deep nested");
        assert!(rep_deep.used_extracted_candidate);
        assert!(rep_deep.active_plan.instructions.len() < rep_deep.baseline_plan.instructions.len());
        assert_eq!(
            rep_deep.active_plan.instructions,
            vec![DecodedWasmInstr::LocalGet(0), DecodedWasmInstr::End]
        );
        assert!(rep_deep.validation.extracted_max_fuel < rep_deep.validation.baseline_max_fuel);
        let deep_replayed = Core::replay(&cas_deep).expect("clean-slate replay deep");
        assert_eq!(deep_replayed.entries().len(), core_deep.entries().len());

        // 3. All 6 required negative controls end-to-end
        // Neg 1: false rewrite rule (`x + 1 = x`, `x * 2 = x`) rejected by prover & Core::admit
        let false_rw = ExtractedRewrite {
            domain: ArithDomain::ExactWrappingI32,
            binders: vec![0],
            original: WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::constant(1)),
            extracted: x.clone(),
            steps: vec![RewriteStep {
                path: vec![],
                rule: RewriteRule::AluIdentity {
                    op: SymbolicAluOp::I32Add,
                    direction: RewriteDirection::Forward,
                },
                after: x.clone(),
            }],
        };
        assert!(matches!(
            prove_extracted_rewrite(&false_rw, ProverBudget::default()),
            ProverOutcome::Unknown(_)
        ));
        {
            let mut arena = HolArena::new();
            let tu32 = arena.ty_u32();
            let xv = arena.mk_fvar(0, tu32);
            let two = arena.intern_term(holw_sdk::hol::TermKind::U32Lit(2));
            let mul2 = wrela_lower::mk_wasm_step_term(
                &mut arena,
                SymbolicAluOp::I32Mul.opcode_byte(),
                xv,
                two,
            );
            let mut pb = ProofBuilder::new(&mut arena);
            let ax = pb.foundational_axiom(FoundationalAxiomKind::Wasm(
                WasmAxiomKind::AluIdentity(SymbolicAluOp::I32Mul),
            ));
            let r = pb.refl(mul2);
            let _ = pb.trans(ax, r);
            let bad_holb = pb.encode_holb().expect("encode bad");
            assert!(Core::in_memory().admit(&bad_holb, Relationship::Theorem).is_err());
        }

        // Neg 2: swap emitted .wasm bytes (x + 1 bytes while claiming (x + 0) * 1 = x)
        let swapped = lower_wrapping_i32_expr(
            "swapped",
            &WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::constant(1)),
            &[0],
        )
        .expect("lower swapped");
        assert!(validate_emitted_wrapping_i32_bytes(
            &rep_deep.baseline_plan.wasm,
            &swapped.wasm,
            &rw_deep.original,
            &rw_deep.extracted,
            &DEFAULT_WRAPPING_I32_PROBES,
            DEFAULT_WRAPPING_I32_FUEL,
        )
        .is_err());
        let swapped_hash = core_deep.put_wasm(&swapped.wasm).expect("put swapped");
        let forged_eval = prove_io_table_implements(
            &rep_deep.prelude.refs,
            C_WRAPPING_I32_IO_SPEC,
            rep_deep.emitted_bytes_check.spec_hash,
            swapped_hash,
            &rep_deep.emitted_bytes_check.probe_cases,
            DEFAULT_WRAPPING_I32_FUEL,
        )
        .expect("forged eval");
        assert!(core_deep
            .admit(
                &forged_eval,
                Relationship::Implements {
                    spec_hash: rep_deep.emitted_bytes_check.spec_hash,
                    module_hash: swapped_hash,
                },
            )
            .is_err());

        // Neg 3: alter variable binder (y vs x / swapped binder order)
        let y = WrappingI32Expr::var(1);
        let bad_binder = ExtractedRewrite {
            domain: ArithDomain::ExactWrappingI32,
            binders: vec![0],
            original: WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::constant(0)),
            extracted: y.clone(),
            steps: vec![RewriteStep {
                path: vec![],
                rule: RewriteRule::AluIdentity {
                    op: SymbolicAluOp::I32Add,
                    direction: RewriteDirection::Forward,
                },
                after: y.clone(),
            }],
        };
        assert!(matches!(
            prove_extracted_rewrite(&bad_binder, ProverBudget::default()),
            ProverOutcome::Unknown(_)
        ));
        let two_var =
            WrappingI32Expr::i32_add(x.clone(), WrappingI32Expr::i32_sub(y.clone(), y.clone()));
        assert_ne!(
            expected_symbolic_rewrite_thm_hash(&two_var, &x, &[0, 1]).unwrap(),
            expected_symbolic_rewrite_thm_hash(&two_var, &x, &[1, 0]).unwrap()
        );

        // Neg 4: omit required prior RefThm lemma from Core -> Core::admit fails
        let rw_simple = optimize_wrapping_i32(
            &add0_mul1,
            &[0],
            ArithDomain::ExactWrappingI32,
            &[],
            &cm,
            16,
            2000,
        )
        .expect("extract simple");
        let lemma_hash = expected_symbolic_rewrite_thm_hash(&add0_mul1, &x, &[0]).unwrap();
        let rw_with_lemma = optimize_wrapping_i32(
            &WrappingI32Expr::i32_mul(
                WrappingI32Expr::i32_add(
                    WrappingI32Expr::i32_and(x.clone(), x.clone()),
                    WrappingI32Expr::constant(0),
                ),
                WrappingI32Expr::constant(1),
            ),
            &[0],
            ArithDomain::ExactWrappingI32,
            &[PriorLemmaSpec {
                thm_hash: lemma_hash,
                lhs_pattern: add0_mul1.clone(),
                rhs_pattern: x.clone(),
                binders: vec![0],
            }],
            &cm,
            16,
            2000,
        )
        .expect("extract with lemma");
        let ProverOutcome::Proved(art_with_lemma) =
            prove_extracted_rewrite(&rw_with_lemma, ProverBudget::default())
        else {
            panic!("expected lemma proof to construct");
        };
        assert!(art_with_lemma.used_prior_lemmas.contains(&lemma_hash));
        assert!(
            Core::in_memory()
                .admit(&art_with_lemma.holb, Relationship::Theorem)
                .is_err(),
            "omitting prior RefThm lemma from Core must fail Core::admit"
        );

        // Neg 5: timeout (budget = 0) or Unknown rule falls back cleanly to checked baseline
        let mut core_fb = Core::in_memory();
        let rep_timeout = admit_wrapping_i32_rewrite(
            &mut core_fb,
            &rw_simple,
            ProverBudget {
                max_proof_ops: 0,
                max_rewrite_steps: 10,
            },
            &DEFAULT_WRAPPING_I32_PROBES,
            DEFAULT_WRAPPING_I32_FUEL,
            true,
        )
        .expect("timeout fallback");
        assert!(!rep_timeout.used_extracted_candidate);
        assert_eq!(rep_timeout.symbolic_proof, SymbolicProofOutcome::FallbackTimeout);
        assert_eq!(rep_timeout.active_plan.wasm, rep_timeout.baseline_plan.wasm);

        // Neg 6: Q16 / epsilon-approx expression rejected by exact wrapping-i32 pipeline
        let q16_rw = ExtractedRewrite {
            domain: ArithDomain::Q16Approx { max_abs_error: 256 },
            ..rw_simple.clone()
        };
        assert!(matches!(
            prove_extracted_rewrite(&q16_rw, ProverBudget::default()),
            ProverOutcome::Unknown(_)
        ));
        let q16_opt = OptExpr::Q16Mul(
            Box::new(OptExpr::Var("x".to_owned())),
            Box::new(OptExpr::Const(65_536)),
        );
        assert!(wrapping_i32_from_opt_expr(&q16_opt, &["x".to_owned()]).is_err());

        // 4. Perf measurement over 7 runs (release fail gate: proof gen + replay <= 50 ms!)
        const RUNS: usize = 7;
        for (label, rw) in [("add0_mul1", &rw_simple), ("deep_nested", &rw_deep)] {
            let mut gen_ms = Vec::with_capacity(RUNS);
            let mut replay_ms = Vec::with_capacity(RUNS);
            let mut total_ms = Vec::with_capacity(RUNS);
            let mut op_count = 0usize;

            for _ in 0..RUNS {
                let t0 = Instant::now();
                let ProverOutcome::Proved(art) =
                    prove_extracted_rewrite(rw, ProverBudget::default())
                else {
                    panic!("perf rewrite must prove");
                };
                let t1 = Instant::now();
                op_count = art.proof_op_count;

                let mut c = Core::in_memory();
                let e = c.admit(&art.holb, Relationship::Theorem).expect("admit");
                assert_eq!(e.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS, 0);
                let t2 = Instant::now();

                gen_ms.push((t1 - t0).as_nanos() as f64 / 1e6);
                replay_ms.push((t2 - t1).as_nanos() as f64 / 1e6);
                total_ms.push((t2 - t0).as_nanos() as f64 / 1e6);
            }
            gen_ms.sort_by(|a, b| a.total_cmp(b));
            replay_ms.sort_by(|a, b| a.total_cmp(b));
            total_ms.sort_by(|a, b| a.total_cmp(b));
            let med_total = total_ms[RUNS / 2];
            println!(
                "PR18_PERF[{label}] ops={op_count} gen_med={:.4}ms [{:.4}..{:.4}]ms | replay_med={:.4}ms [{:.4}..{:.4}]ms | total_med={:.4}ms [{:.4}..{:.4}]ms",
                gen_ms[RUNS / 2],
                gen_ms[0],
                gen_ms[RUNS - 1],
                replay_ms[RUNS / 2],
                replay_ms[0],
                replay_ms[RUNS - 1],
                med_total,
                total_ms[0],
                total_ms[RUNS - 1],
            );
            if !cfg!(debug_assertions) {
                assert!(
                    med_total <= 50.0,
                    "PR-18 perf gate failed for {label}: {med_total:.3}ms > 50 ms"
                );
            }
        }

        let _ = fs::remove_dir_all(&cas_dir);
        let _ = fs::remove_dir_all(&cas_noop);
        let _ = fs::remove_dir_all(&cas_deep);
    }

    #[test]
    fn pr19_cli_two_invocation_theory_admit_reuse_and_replay() {
        let cas_dir = temp_dir("pr19_cli_theory");
        let cas_s = cas_dir.to_string_lossy().into_owned();

        // Invocation 1: admit rewrite theory package into fresh CAS
        let cmd1 = parse_cli_args(&[
            "wrela".to_owned(),
            "theory".to_owned(),
            "admit".to_owned(),
            "--cas".to_owned(),
            cas_s.clone(),
        ])
        .expect("parse theory admit");
        let out1 = execute_command(&cmd1).expect("execute theory admit");
        assert!(out1.contains("THEORY_ADMIT_OK"));
        assert!(out1.contains("rules=6"));
        assert!(out1.contains("swar3_fast_0_7_9_correct_all"));
        assert!(out1.contains("algebraic_swar3_correct_all"));

        // Invocation 2a: reuse admitted theory via RefThm from e-graph producer
        let cmd2a = parse_cli_args(&[
            "wrela".to_owned(),
            "theory".to_owned(),
            "reuse".to_owned(),
            "--cas".to_owned(),
            cas_s.clone(),
            "--producer".to_owned(),
            "egraph".to_owned(),
        ])
        .expect("parse theory reuse egraph");
        let out2a = execute_command(&cmd2a).expect("execute theory reuse egraph");
        assert!(out2a.contains("THEORY_REUSE_OK"));
        assert!(out2a.contains("producer=egraph_producer"));
        assert!(out2a.contains("reused_existing_entry=false"));
        assert!(out2a.contains("ref_thms=4"));

        // Invocation 2b: reuse from second non-e-graph normalizer producer -> reuses existing ledger entry!
        let cmd2b = parse_cli_args(&[
            "wrela".to_owned(),
            "theory".to_owned(),
            "reuse".to_owned(),
            "--cas".to_owned(),
            cas_s.clone(),
            "--producer".to_owned(),
            "normalizer".to_owned(),
        ])
        .expect("parse theory reuse normalizer");
        let out2b = execute_command(&cmd2b).expect("execute theory reuse normalizer");
        assert!(out2b.contains("THEORY_REUSE_OK"));
        assert!(out2b.contains("producer=algebraic_normalizer_producer"));
        assert!(out2b.contains("reused_existing_entry=true"));
        assert!(out2b.contains("replay_proof_ops=0"));

        // Clean-slate replay succeeds!
        let cmd3 = parse_cli_args(&[
            "wrela".to_owned(),
            "replay".to_owned(),
            "--cas".to_owned(),
            cas_s,
        ])
        .expect("parse replay");
        let out3 = execute_command(&cmd3).expect("execute replay");
        assert!(out3.contains("REPLAY_OK"));
        assert!(out3.contains("non_foundational_axioms=0"));

        let _ = fs::remove_dir_all(&cas_dir);
    }

    #[test]
    fn pr30_cli_joint_compile_wrapping_i32_algebraic_compress_and_replay() {
        let cas_w32 = temp_dir("pr30_cli_w32");
        let cas_bv8 = temp_dir("pr30_cli_bv8");
        let cas_dm = temp_dir("pr30_cli_dm");
        let w32_path = super::resolve_repo_machine("wrapping_i32").expect("wrapping_i32.wrela");

        // 1. Live CLI `wrela compile specs/contracts/wrapping_i32.wrela --joint --budget 1450 --cas <tmp>`
        //    Joint (~1333) succeeds while decoupled (~1501) stalls under budget=1450!
        let cmd_w32 = parse_cli_args(&[
            "wrela".to_owned(),
            "compile".to_owned(),
            w32_path.to_string_lossy().into_owned(),
            "--joint".to_owned(),
            "--budget".to_owned(),
            "1450".to_owned(),
            "--cas".to_owned(),
            cas_w32.to_string_lossy().into_owned(),
        ])
        .expect("parse joint w32");
        let out_w32 = execute_command(&cmd_w32).expect("exec joint w32");
        assert!(out_w32.contains("JOINT_COMPILE spec=WrappingI32"));
        assert!(out_w32.contains("joint:     status=OK"));
        assert!(out_w32.contains("decoupled: status=STALLED"));
        assert!(out_w32.contains("thm_hashes_identical=true"));
        assert!(out_w32.contains("ledger_unchanged=true"));
        assert!(out_w32.contains("cas_replay: OK"));

        // 2. Live CLI algebraic BV8 workload under tight budget=10000 (joint succeeds, decoupled stalls)
        let cmd_bv8 = parse_cli_args(&[
            "wrela".to_owned(),
            "compile".to_owned(),
            "--joint".to_owned(),
            "--workload".to_owned(),
            "bv8".to_owned(),
            "--budget".to_owned(),
            "10000".to_owned(),
            "--cas".to_owned(),
            cas_bv8.to_string_lossy().into_owned(),
        ])
        .expect("parse joint bv8");
        let out_bv8 = execute_command(&cmd_bv8).expect("exec joint bv8");
        assert!(out_bv8.contains("fragment=mask_xor_bv8"));
        assert!(out_bv8.contains("decoupled: status=STALLED"));
        assert!(out_bv8.contains("ledger_unchanged=true"));
        assert!(out_bv8.contains("cas_replay: OK"));

        // 3. Live CLI demand-driven lemma mining workload
        let cmd_dm = parse_cli_args(&[
            "wrela".to_owned(),
            "compile".to_owned(),
            "--joint".to_owned(),
            "--workload".to_owned(),
            "demand-mine".to_owned(),
            "--budget".to_owned(),
            "1500".to_owned(),
            "--cas".to_owned(),
            cas_dm.to_string_lossy().into_owned(),
        ])
        .expect("parse joint demand-mine");
        let out_dm = execute_command(&cmd_dm).expect("exec joint demand-mine");
        assert!(out_dm.contains("mined_lemmas=1"));
        assert!(out_dm.contains("decoupled: status=STALLED"));
        assert!(out_dm.contains("cas_replay: OK"));

        let _ = fs::remove_dir_all(&cas_w32);
        let _ = fs::remove_dir_all(&cas_bv8);
        let _ = fs::remove_dir_all(&cas_dm);
    }

    #[test]
    fn pr31_cli_evolve_and_mine_discovery_replay_end_to_end() {
        let cas_ev = temp_dir("pr31_cli_evolve");
        let cas_mine = temp_dir("pr31_cli_mine_discovery");

        let cmd_ev = parse_cli_args(&[
            "wrela".to_owned(),
            "evolve".to_owned(),
            "--cas".to_owned(),
            cas_ev.to_string_lossy().into_owned(),
        ])
        .expect("parse evolve");
        let out_ev = execute_command(&cmd_ev).expect("exec evolve");
        assert!(out_ev.contains("EVOLVE_OK"));
        assert!(out_ev.contains("generations=2"));
        assert!(out_ev.contains("activations_verified=2"));
        assert!(out_ev.contains("non_foundational_axioms=0"));

        let cmd_rep = parse_cli_args(&[
            "wrela".to_owned(),
            "replay".to_owned(),
            "--cas".to_owned(),
            cas_ev.to_string_lossy().into_owned(),
        ])
        .expect("parse replay");
        let out_rep = execute_command(&cmd_rep).expect("exec replay");
        assert!(out_rep.contains("REPLAY_OK"));
        assert!(out_rep.contains("activations_verified=2"));
        assert!(out_rep.contains("non_foundational_axioms=0"));
        assert!(out_rep.contains("util_anchor="));

        let cmd_mine = parse_cli_args(&[
            "wrela".to_owned(),
            "mine".to_owned(),
            "--machine".to_owned(),
            "discovery".to_owned(),
            "--cas".to_owned(),
            cas_mine.to_string_lossy().into_owned(),
        ])
        .expect("parse mine discovery");
        let out_mine = execute_command(&cmd_mine).expect("exec mine discovery");
        assert!(out_mine.contains("EVOLVE_OK"));
        assert!(out_mine.contains("activations_verified=2"));

        let _ = fs::remove_dir_all(&cas_ev);
        let _ = fs::remove_dir_all(&cas_mine);
    }

    #[test]
    fn pr32_cli_calibrate_band_iqr_goodhart_explain_and_deploy_replay() {
        use archive_policy::{
            compute_round_stats, default_calibration_band_manifest, CacheMode,
            CalibrationBandManifest, CalibrationEntry, CalibrationReport, CostScoreBreakdown,
        };
        use holw_sdk::sha256::to_hex;

        let work_dir = temp_dir("pr32_cli_band");
        fs::create_dir_all(&work_dir).expect("create work dir");

        let mk_entry = |name: &str, family: &str, cost: u64, rounds: Vec<f64>| {
            let (med, min_v, max_v, iqr, iqr_bps) = compute_round_stats(&rounds);
            CalibrationEntry {
                name: name.to_owned(),
                family: family.to_owned(),
                code_size_bytes: 256,
                unit_fuel: cost,
                cost_model_score: cost,
                breakdown: CostScoreBreakdown {
                    total_cost: cost,
                    unit_fuel: cost,
                    ..CostScoreBreakdown::default()
                },
                native_median_ms: med,
                native_min_ms: min_v,
                native_max_ms: max_v,
                native_iqr_ms: iqr,
                iqr_ratio_bps: iqr_bps,
                native_ns_per_workload: med * 1e6,
                native_iters_per_round: 1,
                round_ms: rounds,
                parity_errors: 0,
            }
        };

        let cell_a = CalibrationReport {
            cpu: "c3-standard-4".to_owned(),
            backend: "wasmtime".to_owned(),
            cache_mode: CacheMode::Warm,
            cost_model_name: "throughput_x86".to_owned(),
            rounds: 7,
            entries: vec![
                mk_entry("seats_reference", "seats", 1_000, vec![10.0; 7]),
                mk_entry("seats_bitset", "seats", 500, vec![7.2; 7]),
                mk_entry(
                    "seats_noisy_outlier",
                    "seats",
                    500,
                    vec![1.0, 3.0, 5.0, 10.0, 15.0, 18.0, 22.0],
                ),
                mk_entry("alu_ref", "alu", 1_000, vec![10.0; 7]),
                mk_entry("alu_opt", "alu", 500, vec![5.0; 7]),
            ],
            total_parity_errors: 0,
            pearson_r: 1.0,
            spearman_rho: 1.0,
        };
        let cell_b = CalibrationReport {
            cpu: "n1-standard-4".to_owned(),
            backend: "node-v8-wasm-jit".to_owned(),
            cache_mode: CacheMode::ColdFlush,
            cost_model_name: "throughput_x86".to_owned(),
            rounds: 7,
            entries: vec![
                mk_entry("store_full_scan", "store", 2_000, vec![20.0; 7]),
                mk_entry("store_ivm_indexed", "store", 1_000, vec![15.625; 7]), // distortion=1.5625 -> alpha=0.2500
            ],
            total_parity_errors: 0,
            pearson_r: 1.0,
            spearman_rho: 1.0,
        };

        let cell_a_path = work_dir.join("cell_a.json");
        let cell_b_path = work_dir.join("cell_b.json");
        let out_m1 = work_dir.join("band_1.json");
        let out_m2 = work_dir.join("band_2.json");
        fs::write(&cell_a_path, cell_a.to_json()).expect("write cell a");
        fs::write(&cell_b_path, cell_b.to_json()).expect("write cell b");

        let a_s = cell_a_path.to_string_lossy().into_owned();
        let b_s = cell_b_path.to_string_lossy().into_owned();
        let m1_s = out_m1.to_string_lossy().into_owned();
        let m2_s = out_m2.to_string_lossy().into_owned();

        let out1 = run_args(&["wrela", "calibrate-band", "--in", &a_s, "--in", &b_s, "--out", &m1_s]);
        let out2 = run_args(&["wrela", "calibrate-band", "--in", &b_s, "--in", &a_s, "--out", &m2_s]);
        assert!(out1.contains("CALIBRATE_BAND_OK"));
        assert!(out1.contains("alpha=0.2500 (2500bps)"));
        assert!(out1.contains("discarded_noisy_pairs=2"));
        assert!(out1.contains("goodhart_violations=0"));
        assert_eq!(
            fs::read_to_string(&out_m1).expect("read m1"),
            fs::read_to_string(&out_m2).expect("read m2"),
            "wrela calibrate-band output must be byte-identical regardless of --in order"
        );
        assert!(out2.contains("CALIBRATE_BAND_OK"));

        let parsed_manifest =
            CalibrationBandManifest::load_from_file(&out_m1).expect("load generated manifest");
        assert_eq!(parsed_manifest.alpha_bps, 2_500);

        // Synthetic Goodhart cell must fail with non-zero error and NOT write --out!
        let gh_cell = CalibrationReport {
            cpu: "n1-standard-4".to_owned(),
            backend: "wasmtime".to_owned(),
            cache_mode: CacheMode::ColdFlush,
            cost_model_name: "throughput_x86".to_owned(),
            rounds: 7,
            entries: vec![
                mk_entry("baseline", "synth", 1_000, vec![10.0; 7]),
                mk_entry("goodhart_cand", "synth", 400, vec![14.0; 7]), // predicted 2.5x faster, real 1.4x slower
            ],
            total_parity_errors: 0,
            pearson_r: -1.0,
            spearman_rho: -1.0,
        };
        let gh_path = work_dir.join("goodhart.json");
        let gh_out = work_dir.join("should_not_exist.json");
        fs::write(&gh_path, gh_cell.to_json()).expect("write gh cell");
        let gh_cmd = parse_cli_args(&[
            "wrela".to_owned(),
            "calibrate-band".to_owned(),
            "--in".to_owned(),
            gh_path.to_string_lossy().into_owned(),
            "--out".to_owned(),
            gh_out.to_string_lossy().into_owned(),
        ])
        .expect("parse goodhart cmd");
        let gh_err = execute_command(&gh_cmd).expect_err("Goodhart regression must fail CLI");
        assert!(gh_err.contains("GOODHART_VIOLATION_DETECTED"));
        assert!(gh_err.contains("goodhart_cand"));
        assert!(!gh_out.exists(), "Goodhart failure must not write manifest");

        // `wrela explain` displays conservative interval bounds and pinned alpha snapshot hash!
        let seats_file = machine_file("seats");
        let explain_default = run_args(&["wrela", "explain", &seats_file, "--cost-model", "throughput"]);
        let pinned = default_calibration_band_manifest().expect("default pinned manifest valid");
        assert!(explain_default.contains("calibrated_error_band:"));
        assert!(explain_default.contains(&to_hex(&pinned.snapshot_hash)));
        assert!(explain_default.contains("cost_interval:"));
        assert!(explain_default.contains("utility_interval:"));

        let explain_custom = run_args(&[
            "wrela",
            "explain",
            &seats_file,
            "--cost-model",
            "throughput",
            "--band",
            &m1_s,
        ]);
        assert!(explain_custom.contains("alpha=0.2500 (2500bps)"));
        assert!(explain_custom.contains(&to_hex(&parsed_manifest.snapshot_hash)));

        // `wrela deploy --band <m1>` + `wrela replay` + `wrela explain --cas` end-to-end!
        let cas_dir = temp_dir("pr32_cli_deploy_band");
        let cas_s = cas_dir.to_string_lossy().into_owned();
        let dep = run_args(&[
            "wrela",
            "deploy",
            &seats_file,
            "--cas",
            &cas_s,
            "--cost-model",
            "throughput",
            "--band",
            &m1_s,
        ]);
        assert!(dep.contains("DEPLOYED machine=Seats champion=seats_bitset"));
        let rep = run_args(&["wrela", "replay", "--cas", &cas_s]);
        assert!(rep.contains("REPLAY_OK"));
        assert!(rep.contains("alpha_band=2500bps:"));
        let exp_cas = run_args(&[
            "wrela",
            "explain",
            &seats_file,
            "--cost-model",
            "throughput",
            "--cas",
            &cas_s,
            "--band",
            &m1_s,
        ]);
        assert!(exp_cas.contains("=== Verified Calibrated Error-Band Switch ==="));
        assert!(exp_cas.contains(&to_hex(&parsed_manifest.snapshot_hash)));

        let _ = fs::remove_dir_all(&work_dir);
        let _ = fs::remove_dir_all(&cas_dir);
    }

    #[test]
    fn pr33_cli_calibrate_band_16_cell_partial_noisy_goodhart_drift_and_exit_codes() {
        use std::path::Path;

        use archive_policy::{
            compute_round_stats, CacheMode, CalibrationBandManifest, CalibrationEntry,
            CalibrationReport, CostScoreBreakdown,
        };

        use crate::{
            error_exit_code, EXIT_CODE_GOODHART_VIOLATION, EXIT_CODE_PARTIAL_CELL_FAILURE,
        };

        let work_dir = temp_dir("pr33_cli_16cell");
        let dir_green = work_dir.join("cells_green");
        let dir_partial = work_dir.join("cells_partial");
        let dir_noisy = work_dir.join("cells_noisy");
        let dir_goodhart = work_dir.join("cells_goodhart");
        let dir_small_drift = work_dir.join("cells_small_drift");
        let dir_large_drift = work_dir.join("cells_large_drift");
        for d in [
            &dir_green,
            &dir_partial,
            &dir_noisy,
            &dir_goodhart,
            &dir_small_drift,
            &dir_large_drift,
        ] {
            fs::create_dir_all(d).expect("create cell dir");
        }

        let mk_entry = |name: &str, family: &str, cost: u64, rounds: Vec<f64>| {
            let (med, min_v, max_v, iqr, iqr_bps) = compute_round_stats(&rounds);
            CalibrationEntry {
                name: name.to_owned(),
                family: family.to_owned(),
                code_size_bytes: 256,
                unit_fuel: cost,
                cost_model_score: cost,
                breakdown: CostScoreBreakdown {
                    total_cost: cost,
                    unit_fuel: cost,
                    ..CostScoreBreakdown::default()
                },
                native_median_ms: med,
                native_min_ms: min_v,
                native_max_ms: max_v,
                native_iqr_ms: iqr,
                iqr_ratio_bps: iqr_bps,
                native_ns_per_workload: med * 1e6,
                native_iters_per_round: 1,
                round_ms: rounds,
                parity_errors: 0,
            }
        };

        let cpus = [
            "c3-standard-4",
            "c3d-standard-4",
            "c4a-standard-4",
            "n1-standard-4",
        ];
        let jits = ["wasmtime-cranelift", "node-v8-wasm-jit"];
        let modes = [CacheMode::Warm, CacheMode::ColdFlush];

        let write_suite = |dest: &Path, alpha_scale: f64, skip_c4a: bool, add_noisy: bool, add_gh: bool| {
            for (ci, cpu) in cpus.iter().enumerate() {
                if skip_c4a && *cpu == "c4a-standard-4" {
                    continue;
                }
                for (ji, jit) in jits.iter().enumerate() {
                    for (mi, &mode) in modes.iter().enumerate() {
                        let is_max = ci == 3 && ji == 1 && mi == 1;
                        let mult = if is_max {
                            alpha_scale * alpha_scale
                        } else {
                            1.1025
                        };
                        let mut entries = vec![
                            mk_entry("seats_reference", "seats", 1_000, vec![10.0; 7]),
                            mk_entry("seats_bitset", "seats", 500, vec![5.0 * mult; 7]),
                            mk_entry("store_full_scan", "store", 2_000, vec![20.0; 7]),
                            mk_entry("store_ivm_indexed", "store", 1_000, vec![10.0 * mult; 7]),
                        ];
                        if add_noisy && ci == 1 && ji == 0 && mi == 1 {
                            entries.push(mk_entry(
                                "seats_noisy_outlier",
                                "seats",
                                500,
                                vec![1.0, 2.0, 4.0, 10.0, 18.0, 22.0, 30.0],
                            ));
                        }
                        if add_gh && is_max {
                            entries.push(mk_entry("gh_base", "gh_fam", 1_000, vec![10.0; 7]));
                            entries.push(mk_entry("gh_bad_cand", "gh_fam", 400, vec![14.0; 7]));
                        }
                        let rep = CalibrationReport {
                            cpu: (*cpu).to_owned(),
                            backend: (*jit).to_owned(),
                            cache_mode: mode,
                            cost_model_name: "throughput_x86".to_owned(),
                            rounds: 7,
                            entries,
                            total_parity_errors: 0,
                            pearson_r: 0.99,
                            spearman_rho: 1.0,
                        };
                        let fname = format!("{cpu}__{jit}__{}.json", mode.as_str());
                        fs::write(dest.join(fname), rep.to_json()).expect("write cell json");
                    }
                }
            }
        };

        write_suite(&dir_green, 1.25, false, false, false);
        write_suite(&dir_partial, 1.25, true, false, false);
        write_suite(&dir_noisy, 1.25, false, true, false);
        write_suite(&dir_goodhart, 1.25, false, false, true);
        write_suite(&dir_small_drift, 1.26, false, false, false);
        write_suite(&dir_large_drift, 1.375, false, false, false);

        // 1. Full 16-cell green sweep -> deterministic alpha and snapshot_hash
        let base_manifest_path = work_dir.join("baseline_16.json");
        let repeat_manifest_path = work_dir.join("repeat_16.json");
        let green_s = dir_green.to_string_lossy().into_owned();
        let base_s = base_manifest_path.to_string_lossy().into_owned();
        let repeat_s = repeat_manifest_path.to_string_lossy().into_owned();

        let out_green_1 = run_args(&[
            "wrela",
            "calibrate-band",
            "--in",
            &green_s,
            "--out",
            &base_s,
            "--expected-cells",
            "16",
            "--strict-cells",
        ]);
        let out_green_2 = run_args(&[
            "wrela",
            "calibrate-band",
            "--in",
            &green_s,
            "--out",
            &repeat_s,
            "--min-cells",
            "16",
            "--strict-cells",
        ]);
        assert!(out_green_1.contains("CALIBRATE_BAND_OK"));
        assert!(out_green_1.contains("alpha=0.2500 (2500bps)"));
        assert!(out_green_1.contains("cells=16"));
        assert_eq!(
            fs::read_to_string(&base_manifest_path).expect("read base"),
            fs::read_to_string(&repeat_manifest_path).expect("read repeat")
        );
        assert!(out_green_2.contains("CALIBRATE_BAND_OK"));

        // 2. Partial cell failure (missing c4a-standard-4 -> 12/16) -> PARTIAL_CELL_FAILURE (exit code 3)
        let partial_out = work_dir.join("partial_should_not_exist.json");
        let partial_cmd = parse_cli_args(&[
            "wrela".to_owned(),
            "calibrate-band".to_owned(),
            "--in".to_owned(),
            dir_partial.to_string_lossy().into_owned(),
            "--out".to_owned(),
            partial_out.to_string_lossy().into_owned(),
            "--expected-cells".to_owned(),
            "16".to_owned(),
        ])
        .expect("parse partial cmd");
        let partial_err = execute_command(&partial_cmd).expect_err("partial sweep must fail");
        assert!(partial_err.contains("PARTIAL_CELL_FAILURE"));
        assert_eq!(error_exit_code(&partial_err), EXIT_CODE_PARTIAL_CELL_FAILURE);
        assert!(!partial_out.exists(), "partial failure must not write manifest");

        // 3. Noisy cell rejection (IQR > 5%) -> discards noisy pairs, keeps exact alpha=2500bps
        let noisy_out = work_dir.join("noisy_band.json");
        let noisy_res = run_args(&[
            "wrela",
            "calibrate-band",
            "--in",
            &dir_noisy.to_string_lossy(),
            "--out",
            &noisy_out.to_string_lossy(),
            "--expected-cells",
            "16",
        ]);
        assert!(noisy_res.contains("alpha=0.2500 (2500bps)"));
        assert!(noisy_res.contains("discarded_noisy_pairs=2"));
        let m_noisy = CalibrationBandManifest::load_from_file(&noisy_out).expect("load noisy manifest");
        assert_eq!(m_noisy.alpha_bps, 2_500);

        // 4. Goodhart regression violation on n1-standard-4 cold_flush -> exit code 2, no overwrite
        let gh_manifest = work_dir.join("gh_protected.json");
        fs::write(&gh_manifest, "ORIGINAL_PROTECTED_MANIFEST").expect("seed protected file");
        let gh_cmd = parse_cli_args(&[
            "wrela".to_owned(),
            "calibrate-band".to_owned(),
            "--in".to_owned(),
            dir_goodhart.to_string_lossy().into_owned(),
            "--out".to_owned(),
            gh_manifest.to_string_lossy().into_owned(),
            "--expected-cells".to_owned(),
            "16".to_owned(),
        ])
        .expect("parse goodhart cmd");
        let gh_err = execute_command(&gh_cmd).expect_err("goodhart violation must fail");
        assert!(gh_err.contains("GOODHART_VIOLATION_DETECTED"));
        assert!(gh_err.contains("n1-standard-4"));
        assert!(gh_err.contains("gh_bad_cand"));
        assert_eq!(error_exit_code(&gh_err), EXIT_CODE_GOODHART_VIOLATION);
        assert_eq!(
            fs::read_to_string(&gh_manifest).expect("read protected"),
            "ORIGINAL_PROTECTED_MANIFEST",
            "Goodhart failure must never overwrite existing manifest"
        );

        // 5. Drift gating: within threshold skips write under --write-only-on-drift; exceeding threshold writes
        let drift_out_skip = work_dir.join("drift_skipped.json");
        let small_out = run_args(&[
            "wrela",
            "calibrate-band",
            "--in",
            &dir_small_drift.to_string_lossy(),
            "--out",
            &drift_out_skip.to_string_lossy(),
            "--expected-cells",
            "16",
            "--drift-baseline",
            &base_s,
            "--drift-threshold-bps",
            "250",
            "--write-only-on-drift",
        ]);
        assert!(small_out.contains("DRIFT_STATUS drifted=false"));
        assert!(small_out.contains("alpha_delta_bps=100"));
        assert!(small_out.contains("skipped_write_within_drift_threshold=true"));
        assert!(!drift_out_skip.exists());

        let drift_out_write = work_dir.join("drift_written.json");
        let large_out = run_args(&[
            "wrela",
            "calibrate-band",
            "--in",
            &dir_large_drift.to_string_lossy(),
            "--out",
            &drift_out_write.to_string_lossy(),
            "--expected-cells",
            "16",
            "--drift-baseline",
            &base_s,
            "--drift-threshold-bps",
            "250",
            "--write-only-on-drift",
        ]);
        assert!(large_out.contains("DRIFT_STATUS drifted=true"));
        assert!(large_out.contains("alpha_delta_bps=1250"));
        assert!(drift_out_write.exists());

        // 6. Verify `wrela calibrate` parses --jit, --retries, --iqr-cutoff-bps cleanly
        let cal_cmd = parse_cli_args(&[
            "wrela".to_owned(),
            "calibrate".to_owned(),
            "--cost-model".to_owned(),
            "throughput".to_owned(),
            "--jit".to_owned(),
            "v8".to_owned(),
            "--cache-mode".to_owned(),
            "warm".to_owned(),
            "--machines".to_owned(),
            "core".to_owned(),
            "--rounds".to_owned(),
            "3".to_owned(),
            "--retries".to_owned(),
            "1".to_owned(),
            "--iqr-cutoff-bps".to_owned(),
            "500".to_owned(),
        ])
        .expect("parse calibrate with --jit and --retries");
        let cal_out = execute_command(&cal_cmd).expect("execute v8 warm calibrate");
        assert!(cal_out.contains("node-v8-wasm-jit"));
        assert!(cal_out.contains("parity_errors=0"));

        let _ = fs::remove_dir_all(&work_dir);
    }

    #[test]
    fn pr41_check_and_explain_json_live_patch_deploy_replay_and_cas_immutability() {
        use archive_discovery::apply_unified_diff;
        use archive_policy::CasStoreIntegritySnapshot;
        use holw_sdk::core::Core;

        use super::execute_command_with_status;

        let work_dir = temp_dir("pr41_cli");
        fs::create_dir_all(&work_dir).expect("mkdir work_dir");

        // 1. All 5 reference machines pass `wrela check --json` cleanly with exit code 0!
        for fname in [
            "seats.wrela",
            "store.wrela",
            "universe.wrela",
            "durable_store.wrela",
            "renderer.wrela",
        ] {
            let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../specs/contracts")
                .join(fname);
            let cmd = parse_cli_args(&[
                "wrela".to_owned(),
                "check".to_owned(),
                p.to_string_lossy().into_owned(),
                "--json".to_owned(),
            ])
            .expect("parse check --json");
            let (out, code) = execute_command_with_status(&cmd).expect("execute check --json");
            assert_eq!(code, 0, "clean {fname} must exit 0");
            assert!(out.contains(r#""schema_version":1"#));
            assert!(out.contains(r#""ok":true"#));
            assert!(out.contains(r#""diagnostics":[]"#));
        }

        // 2. Broken machine with missing `require` guard returns `ok: false`, exit code 1,
        //    exact line span, and shortest failing concrete event trace.
        let broken_path = work_dir.join("broken_guard.wrela");
        fs::write(
            &broken_path,
            r#"machine BrokenGuard {
  type Id = 0..7
  type User = 0..3
  type Task = { owner: User, done: Bool }
  state tasks: Map<Id, Task> = {}
  on assign(id: Id, owner: User) {
    next tasks[id] = { owner: owner, done: tasks[id].done }
    reply Assigned
  }
}
"#,
        )
        .expect("write broken_guard.wrela");
        let broken_cmd = parse_cli_args(&[
            "wrela".to_owned(),
            "check".to_owned(),
            broken_path.to_string_lossy().into_owned(),
            "--json".to_owned(),
        ])
        .expect("parse broken check");
        let (broken_out, broken_code) =
            execute_command_with_status(&broken_cmd).expect("execute broken check");
        assert_eq!(broken_code, 1);
        assert!(broken_out.contains(r#""ok":false"#));
        assert!(broken_out.contains(r#""kind":"missing_require_guard""#));
        assert!(broken_out.contains(r#""line":7"#));
        assert!(broken_out.contains(r#""event":"assign""#));

        // 3. Live end-to-end: overspecified DurableStore -> `wrela explain --json` ->
        //    extract unified diff -> apply patch -> `wrela check --json` ->
        //    `wrela deploy` -> `wrela replay` (6.80x Fsync reduction, 0 forbidden axioms!).
        let overspec_src = r#"machine DurableStore {
  type Key = 0..63
  type Val = U32
  type ReqId = U32

  state lsn: U32 = 0
  state durable_lsn: U32 = 0
  state pending_count: U32 = 0
  state kv: Map<Key, Val> = {}
  state durable_kv: Map<Key, Val> = {}

  effect WalAppend(lsn: U32, key: Key, val: Val)
  effect Fsync(upto_lsn: U32)
  effect Respond(req_id: ReqId, status: U32)

  view committed_lsn: U32 = durable_lsn
  view inflight_writes: U32 = pending_count
  view current_lsn: U32 = lsn

  invariant durable_never_exceeds_lsn: durable_lsn <= lsn

  on write(req_id: ReqId, key: Key, val: Val) {
    next lsn = lsn + 1
    next pending_count = pending_count + 1
    next kv[key] = val
    emit WalAppend(lsn + 1, key, val)
    emit Fsync(lsn + 1)
    reply Pending
  }

  on fsync_done(upto_lsn: U32) {
    require upto_lsn <= lsn else InvalidLsn
    next durable_lsn = if upto_lsn > durable_lsn then upto_lsn else durable_lsn
    next pending_count = if upto_lsn >= lsn then 0 else lsn - upto_lsn
    next durable_kv = kv
    emit Respond(upto_lsn, 1)
    reply Acked
  }

  on crash() {
    next lsn = durable_lsn
    next pending_count = 0
    next kv = durable_kv
    reply Recovered
  }
}

deploy DurableStore on wasm.mem {
  require code_size <= 8 KiB
  minimize fsync_count over burst_wal_trace within 10_000_000 fuel
}
"#;
        let overspec_path = work_dir.join("overspecified_durable_store.wrela");
        fs::write(&overspec_path, overspec_src).expect("write overspecified DurableStore");

        // Seed an existing CAS directory and assert `wrela explain --json --cas <dir>` makes ZERO writes!
        let existing_cas = work_dir.join("existing_cas");
        let deploy_existing_cmd = parse_cli_args(&[
            "wrela".to_owned(),
            "deploy".to_owned(),
            overspec_path.to_string_lossy().into_owned(),
            "--cas".to_owned(),
            existing_cas.to_string_lossy().into_owned(),
        ])
        .expect("parse deploy existing");
        let _ = execute_command(&deploy_existing_cmd).expect("seed existing cas");
        let cas_before =
            CasStoreIntegritySnapshot::capture(&existing_cas).expect("capture existing cas");

        let explain_cmd = parse_cli_args(&[
            "wrela".to_owned(),
            "explain".to_owned(),
            overspec_path.to_string_lossy().into_owned(),
            "--json".to_owned(),
            "--cas".to_owned(),
            existing_cas.to_string_lossy().into_owned(),
        ])
        .expect("parse explain --json --cas");
        let explain_json = execute_command(&explain_cmd).expect("execute explain --json --cas");

        // Verify exact byte-for-byte immutability of existing CAS!
        cas_before
            .verify_unmutated(&existing_cas)
            .expect("wrela explain --json --cas must make ZERO writes to CAS");

        assert!(explain_json.contains(r#""schema_version":1"#));
        assert!(explain_json.contains(r#""machine":"DurableStore""#));
        assert!(explain_json.contains(r#""diagnostic_only":true"#));
        assert!(explain_json.contains(r#""ledger_mutated":false"#));
        assert!(explain_json.contains(r#""activator_invoked":false"#));
        assert!(explain_json.contains(r#""strict_fsync_count":2"#));
        assert!(explain_json.contains(r#""weak_fsync_count":1"#));
        assert!(explain_json.contains(r#"durable_before_reply(max_batch_ticks = 8)"#));

        // Extract `unified_diff` JSON string field verbatim, unescape, apply cleanly!
        let marker = r#""unified_diff":""#;
        let start = explain_json
            .find(marker)
            .expect("unified_diff field present")
            + marker.len();
        let bytes = explain_json.as_bytes();
        let mut i = start;
        let mut diff_unescaped = String::new();
        while i < bytes.len() {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                match bytes[i + 1] {
                    b'n' => diff_unescaped.push('\n'),
                    b'r' => diff_unescaped.push('\r'),
                    b't' => diff_unescaped.push('\t'),
                    b'"' => diff_unescaped.push('"'),
                    b'\\' => diff_unescaped.push('\\'),
                    other => diff_unescaped.push(other as char),
                }
                i += 2;
            } else if bytes[i] == b'"' {
                break;
            } else {
                diff_unescaped.push(bytes[i] as char);
                i += 1;
            }
        }
        let patched_src =
            apply_unified_diff(overspec_src, &diff_unescaped).expect("apply emitted unified diff");
        let patched_path = work_dir.join("patched_durable_store.wrela");
        fs::write(&patched_path, &patched_src).expect("write patched DurableStore");

        // Check patched `.wrela` -> ok: true!
        let check_patched = parse_cli_args(&[
            "wrela".to_owned(),
            "check".to_owned(),
            patched_path.to_string_lossy().into_owned(),
            "--json".to_owned(),
        ])
        .expect("parse check patched");
        let (check_patched_out, check_patched_rc) =
            execute_command_with_status(&check_patched).expect("check patched");
        assert_eq!(check_patched_rc, 0);
        assert!(check_patched_out.contains(r#""ok":true"#));

        // Deploy patched `.wrela` to a fresh CAS store and verify group_commit (fsyncs=5)!
        let fresh_cas = work_dir.join("fresh_patched_cas");
        let deploy_patched = parse_cli_args(&[
            "wrela".to_owned(),
            "deploy".to_owned(),
            patched_path.to_string_lossy().into_owned(),
            "--cas".to_owned(),
            fresh_cas.to_string_lossy().into_owned(),
        ])
        .expect("parse deploy patched");
        let deploy_out = execute_command(&deploy_patched).expect("deploy patched DurableStore");
        assert!(deploy_out.contains("champion=durable_store_group_commit"));
        assert!(deploy_out.contains("fsyncs=5"));
        assert!(deploy_out.contains("non_foundational_axioms=0"));

        // Replay fresh CAS cleanly from genesis!
        let replayed = Core::replay(&fresh_cas).expect("Core::replay fresh patched CAS");
        assert!(replayed.entries().len() >= 10);

        let _ = fs::remove_dir_all(&work_dir);
    }

    #[test]
    fn pr36_cli_explain_json_and_replay_risk_ledger() {
        use archive_policy::risk_ledger::admit_probability_theories;
        use archive_policy::{
            derive_sz_challenges_from_digest, verify_activation_audit_log, ActivationPatch, ActivationSnapshot, Activator,
            CasStoreIntegritySnapshot, ContinuationRollout, DyadicRisk, EscalationJobStatus,
            MigrationProofStatus, Obligation, PatchKind, ProbabilisticCheckerKind,
            ProbabilisticPromotionEvidence, ProofScope, RiskPolicySpec, RolloutDeployment,
            ScriptedHostEntropy, SwitchCertificate, WasmAbi,
        };
        use archive_provers::{build_fresh_sz_target_5var_deg4, prove_schwartz_zippel_certified};
        use holw_sdk::core::Core;
        use holw_sdk::hol::HolArena;
        use holw_sdk::relation::Relationship;
        use holw_sdk::{ProofBuilder, WasmBuilder};

        let work_dir = temp_dir("pr36_cli");
        let cas_dir = work_dir.join("cas");
        fs::create_dir_all(&cas_dir).expect("mkdir cas");

        // Deploy Seats first to establish a real eps=0 deductive ColdInstall in fresh CAS!
        let seats_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../specs/contracts/seats.wrela");
        let deploy_cmd = parse_cli_args(&[
            "wrela".to_owned(),
            "deploy".to_owned(),
            seats_path.to_string_lossy().into_owned(),
            "--cas".to_owned(),
            cas_dir.to_string_lossy().into_owned(),
            "--optimizer".to_owned(),
            "noop".to_owned(),
        ])
        .expect("parse deploy seats");
        let _ = execute_command(&deploy_cmd).expect("cold-install seats");

        // Open CAS and perform PR-36 ProbabilisticPromotion -> RiskFallbackToDeductive!
        let mut core = Core::open(&cas_dir).expect("open cas");
        let th = admit_probability_theories(&mut core).expect("admit probability theories");
        let recs = verify_activation_audit_log(&core).expect("verify initial log");
        let cold = recs.last().expect("cold install record");
        let inc_hash = cold.new_module_hash;
        let pol_hash = cold.new_policy_hash;

        let seats_prog = wrela_ir::compile_wrela_file(&seats_path).expect("compile seats.wrela");
        let seats_ir = seats_prog.machines.values().next().expect("seats machine");
        let booked_tag = seats_ir.reply_tag("Booked").expect("Booked tag") as i32;
        let busy_tag = seats_ir.reply_tag("Busy").expect("Busy tag") as i32;
        let released_tag = seats_ir.reply_tag("Released").expect("Released tag") as i32;
        let step_fuel = wrela_lower::DEFAULT_STEP_FUEL;
        // O(1) unrolled version of `seats_reference` with identical 4-nibble ABI across all inputs!
        let cand_wasm = {
            let mut wb = WasmBuilder::with_export("check");
            wb.local_i32s(5);
            wb.local_get(0).i32_const(0xFFFF).i32_and().local_set(1);
            wb.local_get(0)
                .i32_const(17)
                .i32_shr_u()
                .i32_const(3)
                .i32_and()
                .i32_const(2)
                .i32_shl()
                .local_set(2);
            wb.local_get(0)
                .i32_const(16)
                .i32_shr_u()
                .i32_const(1)
                .i32_and()
                .i32_eqz()
                .if_void();
            {
                wb.local_get(1)
                    .local_get(2)
                    .i32_shr_u()
                    .i32_const(1)
                    .i32_and()
                    .if_void();
                {
                    wb.local_get(1).local_set(3);
                    wb.i32_const(busy_tag).local_set(4);
                }
                wb.else_();
                {
                    wb.local_get(1)
                        .i32_const(0x1111)
                        .i32_and()
                        .i32_const(1)
                        .local_get(2)
                        .i32_shl()
                        .i32_or()
                        .local_set(3);
                    wb.i32_const(booked_tag).local_set(4);
                }
                wb.end();
            }
            wb.else_();
            {
                wb.local_get(1)
                    .i32_const(0x1111)
                    .i32_and()
                    .i32_const(1)
                    .local_get(2)
                    .i32_shl()
                    .i32_const(-1)
                    .i32_xor()
                    .i32_and()
                    .local_set(3);
                wb.i32_const(released_tag).local_set(4);
            }
            wb.end();
            wb.local_get(3).i32_const(1).i32_and().i32_const(1).i32_xor();
            wb.local_get(3)
                .i32_const(4)
                .i32_shr_u()
                .i32_const(1)
                .i32_and()
                .i32_const(1)
                .i32_xor()
                .i32_const(1)
                .i32_shl()
                .i32_or();
            wb.local_get(3)
                .i32_const(8)
                .i32_shr_u()
                .i32_const(1)
                .i32_and()
                .i32_const(1)
                .i32_xor()
                .i32_const(2)
                .i32_shl()
                .i32_or();
            wb.local_get(3)
                .i32_const(12)
                .i32_shr_u()
                .i32_const(1)
                .i32_and()
                .i32_const(1)
                .i32_xor()
                .i32_const(3)
                .i32_shl()
                .i32_or()
                .local_set(5);
            wb.local_get(3)
                .local_get(4)
                .i32_const(16)
                .i32_shl()
                .i32_or()
                .local_get(5)
                .i32_const(20)
                .i32_shl()
                .i32_or();
            wb.finish_narrow_verified().expect("cand wasm")
        };
        let cand_hash = core.put_wasm(&cand_wasm).expect("put cand wasm");
        let budget = DyadicRisk::from_neg_log2(128);
        let policy = RiskPolicySpec::new(1_000_000, budget.clone(), 5_000, 128).unwrap();
        let snap0 = ActivationSnapshot::from_core(&core, inc_hash, pol_hash, 0, 20_000_000);
        let mut act = Activator::new(snap0, vec![1])
            .with_risk_policy(policy)
            .unwrap();

        let commit = act
            .commit_candidate(&core, cand_hash)
            .expect("commit cand against live CAS tip");
        let mut ent = ScriptedHostEntropy::from_host_salt(b"wrela_cli_pr36", 2);
        let receipt = act.draw_host_challenge(&commit, &mut ent).expect("draw chal");

        // Admit a real PR-35 5-variable degree-4 Schwartz-Zippel eps <= 2^-128 proof bound to
        // the exact post-commit challenge digest!
        let (p_expr, q_expr) = build_fresh_sz_target_5var_deg4();
        let sz_chals = derive_sz_challenges_from_digest(&receipt.challenge_digest, 65_521, 5, 10);
        let sz_cert = prove_schwartz_zippel_certified(
            &mut core,
            &th,
            &p_expr,
            &q_expr,
            65_521,
            5,
            4,
            10,
            128,
            &sz_chals,
            2_000_000,
        )
        .expect("prove real PR-35 SZ eps <= 2^-128 bound");
        let snd_thm = sz_cert.soundness_thm_hash;
        let bnd_thm = sz_cert.target_bound_thm_hash;
        let eval_thm = sz_cert.wasm_eval_thm_hash;
        let chk_hash = sz_cert.wasm_hash;
        let prelude = archive_prelude::admit_prelude(&mut core).expect("admit prelude");
        let parsed_cand = holw_sdk::detwasm::parse_det_wasm(&cand_wasm).expect("parse cand wasm");
        let cand_outcome =
            holw_sdk::detwasm::eval_module_bytes(&parsed_cand, &[0u8; 4], step_fuel).outcome;
        let bind_holb = {
            let mut arena = HolArena::new();
            let ty_h = arena.ty_hash();
            let m_lit = arena.intern_term(holw_sdk::hol::TermKind::HashLit(cand_hash));
            let inp = arena.intern_bytes(&[0u8; 4]);
            let f_lit = arena.intern_term(holw_sdk::hol::TermKind::U64Lit(step_fuel));
            let ev_tm = holw_sdk::mk_eval_eq_term(&mut arena, m_lit, inp, f_lit, cand_outcome);
            let tgt_lit = arena.intern_term(holw_sdk::hol::TermKind::HashLit(bnd_thm));
            let tag_tm = arena.mk_eq_typed(ty_h, tgt_lit, tgt_lit);
            let mut pb = ProofBuilder::new(&mut arena);
            let truth_step = pb.ref_thm(prelude.refs.truth);
            let and_def_step = pb.ref_thm(prelude.refs.and_def);
            let ev_step = pb.wasm_eval(cand_hash, vec![0u8; 4], step_fuel);
            let tag_step = pb.refl(tgt_lit);
            let _ = pb.conj(ev_step, ev_tm, tag_step, tag_tm, truth_step, and_def_step);
            pb.encode_holb().expect("encode cand binding holb")
        };
        core.admit(&bind_holb, Relationship::Theorem)
            .expect("admit cand binding theorem");

        let prob_ob = Obligation::for_probabilistic_bound(
            "seats".to_owned(),
            128,
            WasmAbi::Narrow,
            cand_hash,
            step_fuel,
            step_fuel,
            snd_thm,
            bnd_thm,
            eval_thm,
            chk_hash,
            receipt.challenge_digest,
            "cli_prob_test".to_owned(),
        )
        .unwrap();
        let prob_ev = ProbabilisticPromotionEvidence {
            checker_kind: ProbabilisticCheckerKind::SchwartzZippel,
            max_eps_neg_log2: 128,
            blast_radius: 500,
            soundness_thm_hash: snd_thm,
            target_bound_thm_hash: bnd_thm,
            wasm_eval_thm_hash: eval_thm,
            checker_wasm_hash: chk_hash,
            challenge_receipt: receipt,
        };
        act.sync_observation(&core, 0, 20_000_000);
        let snap1 = act.snapshot().clone();
        let deploy = RolloutDeployment {
            check_overhead_fuel: 16,
            search_step_fuel: 100,
            cert_check_fuel: 100,
            migration_fuel: 50,
            install_fuel: 100,
            workload_cost_per_job: 1_000,
            job_reward: 1,
        };
        let rollout = ContinuationRollout::for_worker_upgrade(1_000, 400, 64, 100, 50, 100);
        let patch = ActivationPatch {
            candidate_module_hash: cand_hash,
            label: "cli_prob_2m128".to_owned(),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let out = rollout.evaluate(&deploy, &snap1);
        let cert = SwitchCertificate::issue_with_obligation(&snap1, &patch, &out, &prob_ob).unwrap();
        act.activate_probabilistic(
            &mut core, &deploy, &rollout, &patch, &cert, &prob_ob, &prob_ev, None, None,
        )
        .expect("probabilistic promotion");

        // 1. Inspect `wrela explain` (text + `--json`) while ProbabilisticBound(128) is active!
        let snap_before = CasStoreIntegritySnapshot::capture(&cas_dir).unwrap();
        let explain_txt_cmd = parse_cli_args(&[
            "wrela".to_owned(),
            "explain".to_owned(),
            seats_path.to_string_lossy().into_owned(),
            "--cas".to_owned(),
            cas_dir.to_string_lossy().into_owned(),
        ])
        .unwrap();
        let explain_txt = execute_command(&explain_txt_cmd).expect("explain text");
        assert!(explain_txt.contains("proof_scope: ProbabilisticBound(128)"));
        assert!(explain_txt.contains("proved_eps: eps<=2^-128"));
        assert!(explain_txt.contains("cumulative_risk_used: 2^-128"));
        assert!(explain_txt.contains("remaining_risk_budget: 0"));

        let explain_json_cmd = parse_cli_args(&[
            "wrela".to_owned(),
            "explain".to_owned(),
            seats_path.to_string_lossy().into_owned(),
            "--json".to_owned(),
            "--cas".to_owned(),
            cas_dir.to_string_lossy().into_owned(),
        ])
        .unwrap();
        let explain_json = execute_command(&explain_json_cmd).expect("explain --json");
        snap_before
            .verify_unmutated(&cas_dir)
            .expect("explain must not mutate CAS");
        assert!(explain_json.contains(r#""proof_scope":"ProbabilisticBound(128)""#));
        assert!(explain_json.contains(r#""proved_eps":"eps<=2^-128""#));
        assert!(explain_json.contains(r#""cumulative_risk_used":"2^-128""#));
        assert!(explain_json.contains(r#""remaining_risk_budget":"0""#));
        assert!(explain_json.contains(r#""active_incumbent_mode":"probabilistic_promotion""#));

        // 2. Trip cumulative risk ceiling -> fallback to eps=0 + queued escalation job!
        let (_, job) = act
            .enforce_risk_ceiling_or_fallback(
                &mut core,
                "cli_risk_cap_fallback".to_owned(),
                None,
                None,
                ProofScope::FiniteDomain,
            )
            .unwrap()
            .expect("fallback triggered");
        assert_eq!(job.status, EscalationJobStatus::Queued);

        let replay_cmd = parse_cli_args(&[
            "wrela".to_owned(),
            "replay".to_owned(),
            "--cas".to_owned(),
            cas_dir.to_string_lossy().into_owned(),
        ])
        .unwrap();
        let replay_out = execute_command(&replay_cmd).expect("wrela replay");
        assert!(replay_out.contains("REPLAY_OK"));
        assert!(replay_out.contains("risk_budget_ok=true"));
        assert!(replay_out.contains("active_mode=risk_fallback_to_deductive"));
        assert!(replay_out.contains("escalations=queued:1,discharged:0"));

        let explain_after_fb = execute_command(&explain_json_cmd).expect("explain --json fallback");
        assert!(explain_after_fb.contains(r#""active_incumbent_mode":"risk_fallback_to_deductive""#));
        assert!(explain_after_fb.contains(r#""trigger_reason":"cumulative_risk_ceiling""#));

        let _ = fs::remove_dir_all(&work_dir);
    }
}
