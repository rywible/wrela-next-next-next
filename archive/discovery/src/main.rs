#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::time::Instant;
use std::{env, fs, process};

use archive_discovery::{
    ensure_outside_cas_ledger, run_discovery, write_conjectures_jsonl, ExplorationBudget,
};
use archive_prelude::admit_prelude;
use archive_theories::rewrites::admit_rewrite_theory_package;
use holw_core::core::Core;
use holw_core::sha256::{sha256, Hash};

struct CliArgs {
    cas_dir: PathBuf,
    out_path: PathBuf,
    seed: u64,
    budget: ExplorationBudget,
    seed_theories: bool,
}

fn usage() -> &'static str {
    "usage: wrela-discover --cas <dir> --out <conjectures.jsonl> --seed <u64> --budget <usize> [--seed-theories] [--max-depth <usize>] [--max-expressions <usize>] [--fuel <u64>] [--max-emitted <usize>] [--random-probes <usize>]"
}

fn parse_args(args: &[String]) -> Result<CliArgs, String> {
    let mut cas_dir: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut seed: u64 = 42;
    let mut max_candidates: usize = 10_000;
    let mut seed_theories = false;
    let mut max_depth: Option<usize> = None;
    let mut max_expressions: Option<usize> = None;
    let mut fuel: Option<u64> = None;
    let mut max_emitted: Option<usize> = None;
    let mut random_probes: Option<usize> = None;

    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!("{}", usage());
                process::exit(0);
            }
            "--cas" => {
                let v = args.get(i + 1).ok_or("missing value for --cas")?;
                cas_dir = Some(PathBuf::from(v));
                i += 2;
            }
            "--out" => {
                let v = args.get(i + 1).ok_or("missing value for --out")?;
                out_path = Some(PathBuf::from(v));
                i += 2;
            }
            "--seed" => {
                let v = args.get(i + 1).ok_or("missing value for --seed")?;
                seed = v
                    .parse()
                    .map_err(|_| format!("invalid u64 for --seed: `{v}`"))?;
                i += 2;
            }
            "--budget" => {
                let v = args.get(i + 1).ok_or("missing value for --budget")?;
                max_candidates = v
                    .parse()
                    .map_err(|_| format!("invalid usize for --budget: `{v}`"))?;
                i += 2;
            }
            "--seed-theories" => {
                seed_theories = true;
                i += 1;
            }
            "--max-depth" => {
                let v = args.get(i + 1).ok_or("missing value for --max-depth")?;
                max_depth = Some(
                    v.parse()
                        .map_err(|_| format!("invalid usize for --max-depth: `{v}`"))?,
                );
                i += 2;
            }
            "--max-expressions" => {
                let v = args
                    .get(i + 1)
                    .ok_or("missing value for --max-expressions")?;
                max_expressions = Some(
                    v.parse()
                        .map_err(|_| format!("invalid usize for --max-expressions: `{v}`"))?,
                );
                i += 2;
            }
            "--fuel" => {
                let v = args.get(i + 1).ok_or("missing value for --fuel")?;
                fuel = Some(
                    v.parse()
                        .map_err(|_| format!("invalid u64 for --fuel: `{v}`"))?,
                );
                i += 2;
            }
            "--max-emitted" => {
                let v = args.get(i + 1).ok_or("missing value for --max-emitted")?;
                max_emitted = Some(
                    v.parse()
                        .map_err(|_| format!("invalid usize for --max-emitted: `{v}`"))?,
                );
                i += 2;
            }
            "--random-probes" => {
                let v = args.get(i + 1).ok_or("missing value for --random-probes")?;
                random_probes = Some(
                    v.parse()
                        .map_err(|_| format!("invalid usize for --random-probes: `{v}`"))?,
                );
                i += 2;
            }
            other => return Err(format!("unexpected argument `{other}`\n{}", usage())),
        }
    }

    let cas_dir = cas_dir.ok_or_else(|| format!("missing required --cas\n{}", usage()))?;
    let out_path = out_path.ok_or_else(|| format!("missing required --out\n{}", usage()))?;

    let mut budget = ExplorationBudget::for_candidates(max_candidates);
    if let Some(d) = max_depth {
        budget.max_ast_depth = d;
    }
    if let Some(e) = max_expressions {
        budget.max_expressions = e;
    }
    if let Some(f) = fuel {
        budget.exploration_fuel = f;
    }
    if let Some(m) = max_emitted {
        budget.max_emitted = m;
    }
    if let Some(rp) = random_probes {
        budget.random_probe_vectors = rp;
    }

    Ok(CliArgs {
        cas_dir,
        out_path,
        seed,
        budget,
        seed_theories,
    })
}

fn hash_optional_file(path: &Path) -> Result<Option<Hash>, String> {
    match fs::read(path) {
        Ok(bytes) => Ok(Some(sha256(&bytes))),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("failed reading {}: {e}", path.display())),
    }
}

fn run(args: &[String]) -> Result<(), String> {
    let cfg = parse_args(args)?;

    // Reject any output path targeting CAS ledger files before opening or writing.
    ensure_outside_cas_ledger(&cfg.out_path, Some(&cfg.cas_dir))?;

    let core = if cfg.seed_theories {
        let mut mutable_core = Core::open(&cfg.cas_dir)
            .map_err(|e| format!("Core::open({}) failed: {e}", cfg.cas_dir.display()))?;
        admit_prelude(&mut mutable_core)
            .map_err(|e| format!("admit_prelude failed: {e}"))?;
        admit_rewrite_theory_package(&mut mutable_core)
            .map_err(|e| format!("admit_rewrite_theory_package failed: {e}"))?;
        mutable_core
    } else {
        Core::replay(&cfg.cas_dir)
            .map_err(|e| format!("Core::replay({}) failed: {e}", cfg.cas_dir.display()))?
    };

    // Freeze Core as strictly read-only (`&Core`) before running discovery.
    let core_ref: &Core = &core;
    let ledger_path = cfg.cas_dir.join("ledger.jsonl");
    let scores_path = cfg.cas_dir.join("scores.jsonl");
    let ledger_entries_before = core_ref.entries().len();
    let ledger_hash_before = hash_optional_file(&ledger_path)?;
    let scores_hash_before = hash_optional_file(&scores_path)?;

    let t0 = Instant::now();
    let report = run_discovery(core_ref, cfg.seed, cfg.budget)?;
    let elapsed = t0.elapsed();

    write_conjectures_jsonl(&cfg.out_path, Some(&cfg.cas_dir), &report.conjectures)?;

    let ledger_entries_after = core_ref.entries().len();
    let ledger_hash_after = hash_optional_file(&ledger_path)?;
    let scores_hash_after = hash_optional_file(&scores_path)?;

    let ledger_unchanged = ledger_entries_before == ledger_entries_after
        && ledger_hash_before == ledger_hash_after
        && scores_hash_before == scores_hash_after;
    if !ledger_unchanged {
        return Err("CAS isolation invariant violated: ledger or scores changed during discovery".to_owned());
    }

    let elapsed_secs = elapsed.as_secs_f64();
    let throughput = if elapsed_secs > 0.0 {
        (report.stats.candidates_evaluated as f64) / elapsed_secs
    } else {
        report.stats.candidates_evaluated as f64
    };

    println!(
        "DISCOVERY_OK seed={} budget={} evaluated={} falsified={} reflexive={} deduplicated={} subsumed={} emitted={} (algebraic_identity={} invariant={} canonical_form={} separating_set={}) expressions={} clusters={} probes={} fuel_spent={}/{} theory_rules_detected={} elapsed_ms={:.3} throughput={:.1} cands/sec ledger_entries_before={} ledger_entries_after={} ledger_unchanged={} out={}",
        report.stats.seed,
        cfg.budget.max_candidates,
        report.stats.candidates_evaluated,
        report.stats.candidates_falsified,
        report.stats.reflexive_filtered,
        report.stats.deduplicated,
        report.stats.subsumed_by_core,
        report.stats.emitted,
        report.stats.emitted_algebraic_identity,
        report.stats.emitted_invariant,
        report.stats.emitted_canonical_form,
        report.stats.emitted_separating_set,
        report.stats.expressions_enumerated,
        report.stats.equivalence_clusters,
        report.stats.probes_per_candidate,
        report.stats.fuel_spent,
        report.stats.fuel_budget,
        report.stats.admitted_theory_rules_detected,
        elapsed_secs * 1_000.0,
        throughput,
        ledger_entries_before,
        ledger_entries_after,
        ledger_unchanged,
        cfg.out_path.display(),
    );

    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if let Err(e) = run(&args) {
        eprintln!("ERR: {e}");
        process::exit(1);
    }
}
