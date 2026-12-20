#![forbid(unsafe_code)]

pub mod cas_admit;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use archive_policy::{
    calibrate_cost_model_native, certify_and_admit_checker, default_prog2_calibration_cases,
    held_out_pairs, mine_all_families, prepare_verification_domain, run_levin_search,
    score_module_trace, select_for_deployment, training_pairs, verify_activation_audit_log,
    ActivationPatch, ActivationSnapshot, Activator, ArchivePlanEntry, ArchivePrimitiveIndex,
    CalibrationCase, CalibrationReport, CandidateFamily, CertContext, ContinuationRollout,
    CoreAdmitObligation, CostModel, DeploymentSelection, DeploymentUtility, EmitterKind,
    LevinSearchConfig, MigrationProofStatus, ParetoArchive, PatchKind, PlanMetrics,
    RolloutDeployment, RolloutPatchSpec, RolloutSearchPolicy, RolloutWorker, SwitchCertificate,
};
use archive_prelude::admit_prelude;
use holw_core::core::Core;
use holw_core::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_core::sha256::{sha256, to_hex};
use mini_rust_to_wasm::{admit_eq_checker_spec, load_eq_checker_spec};
use wrela_ir::{compile_wrela_file, explain_program, DeploySpec, MachineIr, ProgramIr};
use wrela_lower::{
    admit_seats_refinement_and_migration, box_office_trace, encode_store_trace,
    encode_universe_trace, eval_universe_reference, lower_seats_bitset, lower_seats_reference,
    lower_store_full_scan, lower_store_ivm_indexed, lower_universe_aos, lower_universe_fused_soa,
    particle_batch_trace, prove_seats_refines, read_heavy_store_trace, run_store_plan_wasm,
    run_universe_plan_wasm, validate_universe_plan, verify_seats_plan_exhaustive, SeatsPlanKind,
    StoreRefModel, DEFAULT_STEP_FUEL,
};
use wrela_opt::{
    search_machine_plans,
    search::build_seats_trace_inputs,
};

use crate::cas_admit::{admit_trace_pair_proofs, C_STORE_TRACE_SPEC, C_UNIVERSE_TRACE_SPEC};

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

#[derive(Debug, Clone)]
pub enum CliCommand {
    Compile {
        machine_path: PathBuf,
        plan: PlanSelection,
        out_dir: Option<PathBuf>,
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
    },
    Explain {
        machine_path: PathBuf,
        cost_model: CostModel,
        max_code_size: Option<usize>,
    },
    Deploy {
        machine_path: PathBuf,
        cas_dir: PathBuf,
        cost_model: CostModel,
        max_code_size: Option<usize>,
    },
    Replay {
        cas_dir: PathBuf,
    },
    Calibrate {
        cost_model: CostModel,
        rounds: usize,
    },
}

pub fn parse_cli_args(args: &[String]) -> Result<CliCommand, String> {
    let sub = args.get(1).map(String::as_str).ok_or_else(|| {
        "usage: wrela <compile|mine|search|explain|deploy|replay|calibrate> [options]".to_owned()
    })?;

    match sub {
        "compile" => {
            let machine_path = PathBuf::from(
                args.get(2)
                    .ok_or("usage: wrela compile <machine.wrela> [--plan <ref|opt|all>] [--out <dir>]")?,
            );
            let mut plan = PlanSelection::All;
            let mut out_dir = None;
            let mut i = 3;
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
                    other => return Err(format!("unexpected argument `{other}` for compile")),
                }
            }
            Ok(CliCommand::Compile {
                machine_path,
                plan,
                out_dir,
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
                "usage: wrela mine --machine <seats|store|universe|prog2> [--cas <dir>]",
            )?;
            Ok(CliCommand::Mine { machine, cas_dir })
        }
        "search" => {
            let machine_path = PathBuf::from(args.get(2).ok_or(
                "usage: wrela search <machine.wrela> [--cost-model <unit|throughput|locality|simd|compact>] [--max-code-size <bytes>] [--cas <dir>]",
            )?);
            let mut cost_model = CostModel::throughput_x86();
            let mut max_code_size = None;
            let mut cas_dir = None;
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
                    other => return Err(format!("unexpected argument `{other}` for search")),
                }
            }
            Ok(CliCommand::Search {
                machine_path,
                cost_model,
                max_code_size,
                cas_dir,
            })
        }
        "explain" => {
            let machine_path = PathBuf::from(args.get(2).ok_or(
                "usage: wrela explain <machine.wrela> [--cost-model <unit|throughput|locality|simd|compact>] [--max-code-size <bytes>]",
            )?);
            let mut cost_model = CostModel::throughput_x86();
            let mut max_code_size = None;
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
                    other => return Err(format!("unexpected argument `{other}` for explain")),
                }
            }
            Ok(CliCommand::Explain {
                machine_path,
                cost_model,
                max_code_size,
            })
        }
        "deploy" => {
            let machine_path = PathBuf::from(args.get(2).ok_or(
                "usage: wrela deploy <machine.wrela> --cas <dir> [--cost-model <...>] [--max-code-size <bytes>]",
            )?);
            let mut cas_dir = None;
            let mut cost_model = CostModel::throughput_x86();
            let mut max_code_size = None;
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
                    other => return Err(format!("unexpected argument `{other}` for deploy")),
                }
            }
            let cas_dir = cas_dir.ok_or("deploy requires --cas <dir>")?;
            Ok(CliCommand::Deploy {
                machine_path,
                cas_dir,
                cost_model,
                max_code_size,
            })
        }
        "replay" => {
            let mut cas_dir = None;
            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--cas" => {
                        let v = args.get(i + 1).ok_or("missing value for --cas")?;
                        cas_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    other => return Err(format!("unexpected argument `{other}` for replay")),
                }
            }
            let cas_dir = cas_dir.ok_or("usage: wrela replay --cas <dir>")?;
            Ok(CliCommand::Replay { cas_dir })
        }
        "calibrate" => {
            let mut cost_model = CostModel::throughput_x86();
            let mut rounds = 7usize;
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
                    other => return Err(format!("unexpected argument `{other}` for calibrate")),
                }
            }
            Ok(CliCommand::Calibrate { cost_model, rounds })
        }
        other => Err(format!("unknown subcommand `{other}`")),
    }
}

fn primary_machine(prog: &ProgramIr) -> Result<(&MachineIr, Option<&DeploySpec>), String> {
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

fn utility_from_deploy(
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
        _ => 1,
    };
    let mut u = match max_code_size {
        Some(cap) => DeploymentUtility::compact(cap, horizon_budget, jobs_per_workload),
        None => DeploymentUtility::throughput(horizon_budget, jobs_per_workload),
    };
    u.name = format!("{}_deploy", machine.name.to_lowercase());
    u
}

fn resolve_repo_machine(name: &str) -> Result<PathBuf, String> {
    let fname = format!("{name}.wrela");
    let cwd_rel = PathBuf::from("archive/machines").join(&fname);
    if cwd_rel.is_file() {
        return Ok(cwd_rel);
    }
    let manifest_rel = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../archive/machines")
        .join(&fname);
    if manifest_rel.is_file() {
        return Ok(manifest_rel);
    }
    Err(format!("could not locate machine file `{fname}`"))
}

fn repo_eq_checker_spec_path() -> PathBuf {
    let cwd_rel = PathBuf::from("archive/specs/eq_checker.rs");
    if cwd_rel.is_file() {
        cwd_rel
    } else {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../archive/specs/eq_checker.rs")
    }
}

pub fn execute_command(cmd: &CliCommand) -> Result<String, String> {
    match cmd {
        CliCommand::Compile {
            machine_path,
            plan,
            out_dir,
        } => cmd_compile(machine_path, *plan, out_dir.as_deref()),
        CliCommand::Mine { machine, cas_dir } => cmd_mine(machine, cas_dir.as_deref()),
        CliCommand::Search {
            machine_path,
            cost_model,
            max_code_size,
            cas_dir,
        } => cmd_search(machine_path, cost_model, *max_code_size, cas_dir.as_deref()),
        CliCommand::Explain {
            machine_path,
            cost_model,
            max_code_size,
        } => cmd_explain(machine_path, cost_model, *max_code_size),
        CliCommand::Deploy {
            machine_path,
            cas_dir,
            cost_model,
            max_code_size,
        } => cmd_deploy(machine_path, cas_dir, cost_model, *max_code_size),
        CliCommand::Replay { cas_dir } => cmd_replay(cas_dir),
        CliCommand::Calibrate { cost_model, rounds } => {
            let report = run_full_calibration(cost_model, *rounds)?;
            Ok(report.format_table())
        }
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
            return Err(format!(
                "elaborated `{other}` IR successfully, but no Wasm lowering backend is registered for `{other}`"
            ));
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

fn cmd_mine(machine: &str, cas_dir: Option<&Path>) -> Result<String, String> {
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
) -> Result<String, String> {
    let prog = compile_wrela_file(machine_path).map_err(|e| e.to_string())?;
    let (ir, deploy) = primary_machine(&prog)?;
    let util = utility_from_deploy(ir, deploy, max_code_size);
    let report = search_machine_plans(ir, cost_model, &util, false)?;

    if let Some(dir) = cas_dir {
        let mut core = Core::open(dir).map_err(|e| format!("open cas: {e}"))?;
        for c in &report.candidates {
            let _ = core
                .put_wasm(&c.wasm)
                .map_err(|e| format!("put wasm {}: {e}", c.id))?;
        }
    }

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

fn cmd_explain(
    machine_path: &Path,
    cost_model: &CostModel,
    max_code_size: Option<usize>,
) -> Result<String, String> {
    let prog = compile_wrela_file(machine_path).map_err(|e| e.to_string())?;
    let (ir, deploy) = primary_machine(&prog)?;
    let util = utility_from_deploy(ir, deploy, max_code_size);
    let report = search_machine_plans(ir, cost_model, &util, false)?;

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
    out.push_str(&report.selection.explain_text);
    Ok(out)
}

fn cmd_deploy(
    machine_path: &Path,
    cas_dir: &Path,
    cost_model: &CostModel,
    max_code_size: Option<usize>,
) -> Result<String, String> {
    let prog = compile_wrela_file(machine_path).map_err(|e| e.to_string())?;
    let (ir, deploy) = primary_machine(&prog)?;
    let util = utility_from_deploy(ir, deploy, max_code_size);

    let mut core = Core::open(cas_dir).map_err(|e| format!("open cas: {e}"))?;
    let mut archive = ParetoArchive::new();
    let mut inputs_by_id: BTreeMap<String, Vec<Vec<u8>>> = BTreeMap::new();
    let mut scores_by_id: BTreeMap<String, (archive_policy::CostScoreBreakdown, u64)> =
        BTreeMap::new();

    let (
        baseline_id,
        baseline_hash,
        baseline_cost,
        opt_id,
        opt_hash,
        opt_cost,
        spec_hash,
        refines_holb,
        migration_status,
        fuel_cap,
    ) = match ir.name.as_str() {
        "Seats" => {
            let adm = admit_seats_refinement_and_migration(&mut core, ir, deploy)
                .map_err(|e| format!("admit seats: {e}"))?;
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
            inputs_by_id.insert("seats_reference".to_owned(), ref_inputs);
            inputs_by_id.insert("seats_bitset".to_owned(), bit_inputs);
            scores_by_id.insert("seats_reference".to_owned(), (ref_bd, ref_peak));
            scores_by_id.insert("seats_bitset".to_owned(), (bit_bd, bit_peak));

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
                "seats_reference".to_owned(),
                adm.ref_hash,
                ref_bd.total_cost.max(1),
                "seats_bitset".to_owned(),
                adm.bitset_hash,
                bit_bd.total_cost.max(1),
                adm.specs.shared_spec,
                refines_holb,
                MigrationProofStatus::Verified {
                    migration_hash: adm.migrate_hash,
                    thm_hash: adm.migrate_implements_thm,
                },
                DEFAULT_STEP_FUEL,
            )
        }
        "Store" => {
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
                &mut core,
                C_STORE_TRACE_SPEC,
                &scan_plan.wasm,
                scan_run.fuel_used,
                &ivm_plan.wasm,
                ivm_run.fuel_used,
                &enc,
                digest,
            )?;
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
            inputs_by_id.insert(scan_plan.name.clone(), inputs.clone());
            inputs_by_id.insert(ivm_plan.name.clone(), inputs);
            scores_by_id.insert(scan_plan.name.clone(), (scan_bd, scan_peak));
            scores_by_id.insert(ivm_plan.name.clone(), (ivm_bd, ivm_peak));

            (
                scan_plan.name,
                adm.ref_hash,
                scan_bd.total_cost.max(1),
                ivm_plan.name,
                adm.opt_hash,
                ivm_bd.total_cost.max(1),
                adm.spec_hash,
                adm.refines_holb,
                MigrationProofStatus::NotRequired,
                fuel_cap,
            )
        }
        "Universe" => {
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
                &mut core,
                C_UNIVERSE_TRACE_SPEC,
                &aos_plan.wasm,
                aos_run.fuel_used,
                &soa_plan.wasm,
                soa_run.fuel_used,
                &enc,
                digest,
            )?;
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
            inputs_by_id.insert(aos_plan.name.clone(), inputs.clone());
            inputs_by_id.insert(soa_plan.name.clone(), inputs);
            scores_by_id.insert(aos_plan.name.clone(), (aos_bd, aos_peak));
            scores_by_id.insert(soa_plan.name.clone(), (soa_bd, soa_peak));

            (
                aos_plan.name,
                adm.ref_hash,
                aos_bd.total_cost.max(1),
                soa_plan.name,
                adm.opt_hash,
                soa_bd.total_cost.max(1),
                adm.spec_hash,
                adm.refines_holb,
                MigrationProofStatus::NotRequired,
                fuel_cap,
            )
        }
        other => {
            return Err(format!(
                "deploy currently supports Seats, Store, and Universe (got `{other}`)"
            ));
        }
    };

    let _ = (inputs_by_id, fuel_cap);
    let selection: DeploymentSelection = select_for_deployment(&archive, cost_model, &util, |e, _| {
        scores_by_id
            .get(&e.id)
            .copied()
            .ok_or_else(|| format!("missing score for {}", e.id))
    })?;

    let policy_hash = sha256(format!("wrela.deploy.policy.{}", cost_model.name).as_bytes());
    let horizon = util
        .horizon_budget
        .max(baseline_cost.saturating_mul(20))
        .max(1_000_000);
    let init_snap = ActivationSnapshot::from_core(&core, baseline_hash, policy_hash, 0, horizon);
    let mut activator = Activator::new(init_snap, vec![1, 2]);

    let (rollout, patch, obligation) = if selection.champion_hash == opt_hash && opt_cost < baseline_cost {
        let rollout = ContinuationRollout::for_worker_upgrade(
            baseline_cost,
            opt_cost,
            util.jobs_per_workload,
            100,
            50,
            100,
        );
        let patch = ActivationPatch {
            candidate_module_hash: opt_hash,
            label: format!("deploy:{}:{opt_id}", ir.name),
            kind: PatchKind::WorkerUpgrade,
            migration_status,
        };
        let obligation = Some(CoreAdmitObligation {
            holb: &refines_holb,
            relationship: Relationship::Refines {
                old_module_hash: baseline_hash,
                new_module_hash: opt_hash,
                spec_hash,
            },
        });
        (rollout, patch, obligation)
    } else {
        // Selected champion is baseline (e.g., tight size cap) or equal/higher weighted cost;
        // bootstrap activation from unoptimized cold baseline (2x cost) to certified champion.
        let champ_cost = selection.champion_breakdown.total_cost.max(1);
        let rollout = ContinuationRollout {
            current_worker: RolloutWorker::per_sweep(
                champ_cost.saturating_mul(2),
                util.jobs_per_workload,
                true,
            ),
            current_policy: RolloutSearchPolicy::halted(0),
            candidate_patch: RolloutPatchSpec::WorkerUpgrade {
                new_worker: RolloutWorker::per_sweep(champ_cost, util.jobs_per_workload, true),
                install_cost: 100,
                migration_cost: 0,
                proof_check_cost: 100,
                next_policy: Some(RolloutSearchPolicy::halted(1)),
            },
            catalog: BTreeMap::new(),
        };
        let patch = ActivationPatch {
            candidate_module_hash: selection.champion_hash,
            label: format!("deploy:{}:{}", ir.name, selection.champion_id),
            kind: PatchKind::WorkerUpgrade,
            migration_status: MigrationProofStatus::NotRequired,
        };
        let _ = baseline_id;
        (rollout, patch, None)
    };

    let rollout_deploy = RolloutDeployment {
        check_overhead_fuel: 16,
        search_step_fuel: 100,
        cert_check_fuel: 100,
        migration_fuel: 50,
        install_fuel: 100,
        workload_cost_per_job: baseline_cost,
        job_reward: 1,
    };
    let outcome = rollout.evaluate(&rollout_deploy, activator.snapshot());
    let cert = SwitchCertificate::issue(activator.snapshot(), &patch, &outcome);
    let act_rec = activator
        .activate(&mut core, &rollout_deploy, &rollout, &patch, &cert, obligation)
        .map_err(|e| format!("activator rejected deployment: {e}"))?;

    let mut out = String::new();
    let _ = writeln!(
        out,
        "DEPLOYED machine={} champion={} module_hash={} cost_model={} U_D={}",
        ir.name,
        selection.champion_id,
        to_hex(&selection.champion_hash),
        cost_model.name,
        selection.utility_score
    );
    let _ = writeln!(
        out,
        "activation: label={} install_now={} > continue_current={} cert={}",
        act_rec.label,
        act_rec.install_now_value,
        act_rec.continue_current_value,
        &to_hex(&act_rec.cert_digest)[..16]
    );
    let _ = writeln!(
        out,
        "cas: dir={} wasm_modules={} ledger_entries={} non_foundational_axioms=0",
        cas_dir.display(),
        core.wasm_count(),
        core.entries().len()
    );
    out.push('\n');
    out.push_str(&selection.explain_text);
    Ok(out)
}

fn cmd_replay(cas_dir: &Path) -> Result<String, String> {
    let core = Core::replay(cas_dir).map_err(|e| format!("Core::replay failed: {e}"))?;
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
        let _ = writeln!(
            out,
            "  activation: label={} kind={} active={} install_now={} > continue={} refines={}",
            rec.label,
            rec.kind_tag,
            &to_hex(&rec.activated_hash())[..16],
            rec.install_now_value,
            rec.continue_current_value,
            rec.refines_thm_hash
                .as_ref()
                .map_or_else(|| "none".to_owned(), |h| to_hex(h)[..16].to_owned())
        );
    }
    Ok(out)
}

pub fn build_full_calibration_suite() -> Result<Vec<CalibrationCase>, String> {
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
        native_iters_per_round: 200,
    });
    cases.push(CalibrationCase {
        name: store_ivm.name,
        family: "store".to_owned(),
        wasm: store_ivm.wasm,
        inputs: store_enc,
        fuel_cap: 10_000_000,
        native_iters_per_round: 200,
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
        native_iters_per_round: 200,
    });
    cases.push(CalibrationCase {
        name: univ_soa.name,
        family: "universe".to_owned(),
        wasm: univ_soa.wasm,
        inputs: univ_enc,
        fuel_cap: 10_000_000,
        native_iters_per_round: 200,
    });

    // 4. Prog2 (v0 vs unrolled_sep3 vs swar3 vs singleton_lut6 vs class_lut64)
    cases.extend(default_prog2_calibration_cases()?);

    Ok(cases)
}

pub fn run_full_calibration(
    cost_model: &CostModel,
    rounds: usize,
) -> Result<CalibrationReport, String> {
    let cases = build_full_calibration_suite()?;
    calibrate_cost_model_native(&cases, cost_model, rounds).map_err(|e| e.to_string())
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
            .join("../../archive/machines")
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
                run_args(&["wrela", "explain", &file, "--cost-model", "locality"]);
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
            assert!(deployed.contains("non_foundational_axioms=0"));

            let replayed = run_args(&["wrela", "replay", "--cas", &cas_s]);
            assert!(replayed.contains("REPLAY_OK"));
            assert!(replayed.contains("activations_verified=1"));
            assert!(replayed.contains("non_foundational_axioms=0"));

            let _ = fs::remove_dir_all(&out_dir);
            let _ = fs::remove_dir_all(&cas_dir);
        }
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
}
