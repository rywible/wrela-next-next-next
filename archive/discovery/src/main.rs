#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::time::Instant;
use std::{env, fs, process};

use archive_discovery::{
    benchmark_certified_vs_brute_force, benchmark_recursive_policy_perf,
    ensure_outside_cas_ledger, run_autonomous_lemma_mining, run_certified_decider_discovery,
    run_discovery, run_full_definition_invention, run_recursive_policy_evolution,
    seed_fresh_store_with_theories, write_conjectures_jsonl, DefConstInventionConfig,
    ExplorationBudget, MiningConfig, RecursiveEvolutionConfig,
};
use archive_prelude::admit_prelude;
use archive_theories::rewrites::admit_rewrite_theory_package;
use holw_core::core::Core;
use holw_core::sha256::{sha256, to_hex, Hash};

struct CliArgs {
    cas_dir: PathBuf,
    out_path: Option<PathBuf>,
    seed: u64,
    seed_explicit: bool,
    budget: ExplorationBudget,
    seed_theories: bool,
    mine_mode: bool,
    invent_mode: bool,
    decide_mode: bool,
    evolve_mode: bool,
    generations: u32,
    bench_runs: Option<usize>,
    max_round1_attempts: usize,
    max_round2_attempts: usize,
    skip_downstream_bench: bool,
}

fn usage() -> &'static str {
    "usage:\n  wrela-discover --cas <dir> --out <conjectures.jsonl> --seed <u64> --budget <usize> [--seed-theories] [--max-depth <usize>] [--max-expressions <usize>] [--fuel <u64>] [--max-emitted <usize>] [--random-probes <usize>]\n  wrela-discover [mine | --mine] --cas <dir> [--out <conjectures.jsonl>] [--seed <u64>] [--budget <usize>] [--seed-theories] [--max-round1 <usize>] [--max-round2 <usize>] [--no-downstream-bench]\n  wrela-discover [invent | --invent] --cas <dir>\n  wrela-discover [decide | --decide] --cas <dir> [--bench-runs <usize>]\n  wrela-discover [evolve | --evolve] --cas <dir> [--generations <1|2>] [--seed <u64>] [--bench-runs <usize>]"
}

fn parse_args(args: &[String]) -> Result<CliArgs, String> {
    let mut cas_dir: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut seed: u64 = 42;
    let mut seed_explicit = false;
    let mut max_candidates: usize = 10_000;
    let mut seed_theories = false;
    let mut mine_mode = false;
    let mut invent_mode = false;
    let mut decide_mode = false;
    let mut evolve_mode = false;
    let mut generations: u32 = 2;
    let mut bench_runs: Option<usize> = None;
    let mut max_depth: Option<usize> = None;
    let mut max_expressions: Option<usize> = None;
    let mut fuel: Option<u64> = None;
    let mut max_emitted: Option<usize> = None;
    let mut random_probes: Option<usize> = None;
    let mut max_round1_attempts: usize = 2_000;
    let mut max_round2_attempts: usize = 128;
    let mut skip_downstream_bench = false;

    let mut i = 1usize;
    if args.get(1).map(String::as_str) == Some("mine") {
        mine_mode = true;
        i = 2;
    } else if args.get(1).map(String::as_str) == Some("invent") {
        invent_mode = true;
        i = 2;
    } else if args.get(1).map(String::as_str) == Some("decide") {
        decide_mode = true;
        i = 2;
    } else if args.get(1).map(String::as_str) == Some("evolve") {
        evolve_mode = true;
        i = 2;
    }

    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!("{}", usage());
                process::exit(0);
            }
            "--mine" => {
                mine_mode = true;
                i += 1;
            }
            "--invent" => {
                invent_mode = true;
                i += 1;
            }
            "--decide" => {
                decide_mode = true;
                i += 1;
            }
            "--evolve" => {
                evolve_mode = true;
                i += 1;
            }
            "--generations" => {
                let v = args.get(i + 1).ok_or("missing value for --generations")?;
                generations = v
                    .parse()
                    .map_err(|_| format!("invalid u32 for --generations: `{v}`"))?;
                i += 2;
            }
            "--bench-runs" => {
                let v = args.get(i + 1).ok_or("missing value for --bench-runs")?;
                bench_runs = Some(
                    v.parse()
                        .map_err(|_| format!("invalid usize for --bench-runs: `{v}`"))?,
                );
                i += 2;
            }
            "--no-downstream-bench" => {
                skip_downstream_bench = true;
                i += 1;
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
                seed_explicit = true;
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
            "--max-round1" => {
                let v = args.get(i + 1).ok_or("missing value for --max-round1")?;
                max_round1_attempts = v
                    .parse()
                    .map_err(|_| format!("invalid usize for --max-round1: `{v}`"))?;
                i += 2;
            }
            "--max-round2" => {
                let v = args.get(i + 1).ok_or("missing value for --max-round2")?;
                max_round2_attempts = v
                    .parse()
                    .map_err(|_| format!("invalid usize for --max-round2: `{v}`"))?;
                i += 2;
            }
            other => return Err(format!("unexpected argument `{other}`\n{}", usage())),
        }
    }

    let cas_dir = cas_dir.ok_or_else(|| format!("missing required --cas\n{}", usage()))?;
    if !mine_mode && !invent_mode && !decide_mode && !evolve_mode && out_path.is_none() {
        return Err(format!("missing required --out\n{}", usage()));
    }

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
        seed_explicit,
        budget,
        seed_theories,
        mine_mode,
        invent_mode,
        decide_mode,
        evolve_mode,
        generations,
        bench_runs,
        max_round1_attempts,
        max_round2_attempts,
        skip_downstream_bench,
    })
}

fn hash_optional_file(path: &Path) -> Result<Option<Hash>, String> {
    match fs::read(path) {
        Ok(bytes) => Ok(Some(sha256(&bytes))),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("failed reading {}: {e}", path.display())),
    }
}

fn run_mine(cfg: CliArgs) -> Result<(), String> {
    if let Some(out) = &cfg.out_path {
        ensure_outside_cas_ledger(out, Some(&cfg.cas_dir))?;
    }

    let mut core = Core::open(&cfg.cas_dir)
        .map_err(|e| format!("Core::open({}) failed: {e}", cfg.cas_dir.display()))?;
    if cfg.seed_theories {
        seed_fresh_store_with_theories(&mut core)?;
    }

    let ledger_entries_before = core.entries().len();
    let mining_cfg = MiningConfig {
        seed: cfg.seed,
        discovery_budget: cfg.budget,
        max_round1_attempts: cfg.max_round1_attempts,
        max_round2_attempts: cfg.max_round2_attempts,
        run_downstream_benchmark: !cfg.skip_downstream_bench,
        ..MiningConfig::default()
    };

    let t0 = Instant::now();
    let report = run_autonomous_lemma_mining(&mut core, &mining_cfg)?;
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1_000.0;

    if let Some(out) = &cfg.out_path {
        write_conjectures_jsonl(out, Some(&cfg.cas_dir), &report.round1_conjectures)?;
    }

    let ledger_entries_after = core.entries().len();
    let (before_ops, after_ops, ops_saved, reused_mined) = match &report.downstream_reuse {
        Some(d) => (
            d.before_proof_ops,
            d.after_proof_ops,
            d.proof_ops_saved,
            d.reused_mined_lemmas.len(),
        ),
        None => (0, 0, 0, 0),
    };

    println!(
        "MINING_OK seed={} seed_rules={} round1_attempted={} round1_mined={} round2_generated={} round2_mined={} total_mined={} pareto_frontier={} map_elites_niches={} retained={} before_proof_ops={} after_proof_ops={} ops_saved={} reused_mined_lemmas={} ledger_entries_before={} ledger_entries_after={} elapsed_ms={:.3}",
        cfg.seed,
        report.seed_rule_hashes.len(),
        report.round1_conjectures_attempted,
        report.round1_lemmas_mined,
        report.round2_conjectures_generated,
        report.round2_lemmas_mined,
        report.mined_lemmas.len(),
        report.lemma_archive.pareto_len(),
        report.lemma_archive.niche_count(),
        report.lemma_archive.retained_lemmas().len(),
        before_ops,
        after_ops,
        ops_saved,
        reused_mined,
        ledger_entries_before,
        ledger_entries_after,
        elapsed_ms,
    );

    if let Some(d) = &report.downstream_reuse {
        for h in &d.reused_mined_lemmas {
            if let Some(rec) = report.mined_lemmas.iter().find(|m| m.thm_hash == *h) {
                println!(
                    "REUSED_MINED_LEMMA round={} tactic={} ops={} inline_ops={} thm_hash={} eq={} = {}",
                    rec.round,
                    rec.winning_tactic.as_str(),
                    rec.proof_op_count,
                    rec.inline_proof_ops,
                    to_hex(&rec.thm_hash),
                    rec.lhs,
                    rec.rhs
                );
            }
        }
    }

    Ok(())
}

fn run_invent(cfg: CliArgs) -> Result<(), String> {
    let mut core = Core::open(&cfg.cas_dir)
        .map_err(|e| format!("Core::open({}) failed: {e}", cfg.cas_dir.display()))?;
    let ledger_entries_before = core.entries().len();

    let t0 = Instant::now();
    let report = run_full_definition_invention(&mut core, &DefConstInventionConfig::default())?;
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1_000.0;
    let ledger_entries_after = core.entries().len();

    let w = &report.wasm_step;
    let s = &report.seats;
    let sh = &s.hashes;

    println!(
        "INVENT_OK corpus_theorems={} invented_defconsts={} dedup_reused={} before_corpus_bytes={} after_corpus_bytes={} def_overhead_bytes={} after_net_bytes={} corpus_bytes_saved={} net_bytes_saved={} before_corpus_ops={} after_corpus_ops={} def_overhead_ops={} after_net_ops={} seats_candidates={} seats_lossy_rejected={} seats_ty_id=0x{:08x} seats_union_axioms=0x{:x} ledger_entries_before={} ledger_entries_after={} elapsed_ms={:.3}",
        w.scanned_corpus_theorems,
        w.invented_defs.len(),
        w.dedup_check_reused_existing,
        w.before_corpus_holb_bytes,
        w.after_corpus_holb_bytes,
        w.def_overhead_holb_bytes,
        w.after_net_holb_bytes,
        (w.before_corpus_holb_bytes as i64) - (w.after_corpus_holb_bytes as i64),
        (w.before_corpus_holb_bytes as i64) - (w.after_net_holb_bytes as i64),
        w.before_corpus_proof_ops,
        w.after_corpus_proof_ops,
        w.def_overhead_proof_ops,
        w.after_net_proof_ops,
        s.evaluated_candidates,
        s.rejected_lossy_candidates.len(),
        s.ty_id,
        s.union_used_axioms,
        ledger_entries_before,
        ledger_entries_after,
        elapsed_ms,
    );

    for def in &w.invented_defs {
        println!(
            "INVENTED_DEFCONST name={} const_id=0x{:08x} arity={} overhead_bytes={} overhead_ops={} def_thm={} fold_simp_thm={} rhs={} => {}",
            def.name,
            def.const_id,
            def.binders.len(),
            def.overhead_holb_bytes(),
            def.overhead_proof_ops(),
            to_hex(&def.def_thm_hash),
            to_hex(&def.fold_thm_hash),
            def.pattern,
            def.simplified,
        );
    }

    println!(
        "INVENTED_DEFTYPE name={} ty_id=0x{:08x} abs_id=0x{:08x} rep_id=0x{:08x} witness_thm={} abs_rep_thm={} step_128_thm={} forward_sim_thm={} trace_refines_thm={} obs_eq_thm={} migrate_to_free_refines_thm={} migrate_from_free_refines_thm={} migrate_to_free_obs_eq_thm={} migrate_from_free_obs_eq_thm={} lossy_1bit_refutation_thm={} lossy_2bit_refutation_thm={}",
        s.accepted_candidate.name(),
        s.ty_id,
        s.abs_id,
        s.rep_id,
        to_hex(&sh.nonemptiness_witness),
        to_hex(&sh.rep_free_mask_bij.abs_rep),
        to_hex(&sh.seats_free_mask_step_128),
        to_hex(&sh.seats_free_mask_forward_sim),
        to_hex(&sh.seats_free_mask_trace_refines),
        to_hex(&sh.seats_bitset_free_trace_obs_eq),
        to_hex(&sh.seats_live_migration_to_free_refines),
        to_hex(&sh.seats_live_migration_from_free_refines),
        to_hex(&sh.seats_live_migration_to_free_obs_eq),
        to_hex(&sh.seats_live_migration_from_free_obs_eq),
        to_hex(&sh.lossy_1bit_cannot_preserve_seats_obs),
        to_hex(&sh.lossy_2bit_cannot_preserve_seats_obs),
    );

    for rej in &s.rejected_lossy_candidates {
        println!("REJECTED_LOSSY_SEATS_REP {rej}");
    }

    Ok(())
}

fn run_decide(cfg: CliArgs) -> Result<(), String> {
    let mut core = Core::open(&cfg.cas_dir)
        .map_err(|e| format!("Core::open({}) failed: {e}", cfg.cas_dir.display()))?;

    let report = run_certified_decider_discovery(&mut core)?;

    println!(
        "DECIDE_OK fragments={} certified_procedures={} proved_targets={} total_certified_proof_ops={} ledger_entries_before={} ledger_entries_after={} elapsed_ms={:.3}",
        report.discovered_bases.len(),
        report.certified_procedures.len(),
        report.proved_targets.len(),
        report.total_certified_proof_ops,
        report.ledger_entries_before,
        report.ledger_entries_after,
        report.elapsed_ms,
    );

    for basis in &report.discovered_bases {
        println!(
            "DISCOVERED_BASIS fragment={} domain_size={} family_size={} probes={:?} candidates_tested={} subset_falsifications={} matches_soundness={}",
            basis.fragment.as_str(),
            basis.domain_size,
            basis.function_family_size,
            basis.discovered_probes,
            basis.candidates_tested,
            basis.subset_falsifications,
            basis.matches_certified_soundness_probes,
        );
    }

    for proc in &report.certified_procedures {
        let canon_str = proc
            .canonical_normalizer_thm_hash
            .as_ref()
            .map(to_hex)
            .unwrap_or_else(|| "none".to_owned());
        println!(
            "CERTIFIED_DECIDER fragment={} name={} probes={:?} wasm_bytes={} soundness_thm={} canon_normalizer_thm={}",
            proc.fragment.as_str(),
            proc.procedure_name,
            proc.separating_probes,
            proc.checker_wasm.len(),
            to_hex(&proc.soundness_thm_hash),
            canon_str,
        );
    }

    for t in &report.proved_targets {
        println!(
            "PROVED_TARGET fragment={} name={} probes={} ops={} holb_bytes={} wasm_ok={} reused={} soundness_thm={} thm_hash={} eq=\"{}\"",
            t.fragment.as_str(),
            t.name,
            t.certified_probes,
            t.certified_proof_ops,
            t.certified_holb_bytes,
            t.wasm_checker_verdict,
            t.reused_existing,
            to_hex(&t.cited_soundness_thm),
            to_hex(&t.thm_hash),
            t.description,
        );
    }

    if let Some(runs) = cfg.bench_runs {
        let perf = benchmark_certified_vs_brute_force(runs)?;
        println!(
            "PERF_GENERAL_TACTIC target=\"{}\" proved_by_levin={} elapsed_ms={:.3}",
            perf.general_tactic_check.target_description,
            perf.general_tactic_check.proved_by_levin_rewrite_search,
            perf.general_tactic_check.levin_elapsed_ms,
        );
        for row in &perf.target_rows {
            println!(
                "PERF_TARGET fragment={} name={} thm_hash={} probes={}/{} ops={}/{} ({:.2}x) bytes={}/{} gen_ms={:.3}[{:.3}..{:.3}]/{:.3}[{:.3}..{:.3}] ({:.2}x) replay_ms={:.3}[{:.3}..{:.3}]/{:.3}[{:.3}..{:.3}] ({:.2}x)",
                row.fragment.as_str(),
                row.name,
                to_hex(&row.thm_hash),
                row.certified_probes,
                row.brute_force_probes,
                row.certified_proof_ops,
                row.brute_force_proof_ops,
                row.proof_op_speedup,
                row.certified_holb_bytes,
                row.brute_force_holb_bytes,
                row.certified_gen_ms.median_ms,
                row.certified_gen_ms.min_ms,
                row.certified_gen_ms.max_ms,
                row.brute_force_gen_ms.median_ms,
                row.brute_force_gen_ms.min_ms,
                row.brute_force_gen_ms.max_ms,
                row.gen_speedup,
                row.certified_replay_ms.median_ms,
                row.certified_replay_ms.min_ms,
                row.certified_replay_ms.max_ms,
                row.brute_force_replay_ms.median_ms,
                row.brute_force_replay_ms.min_ms,
                row.brute_force_replay_ms.max_ms,
                row.replay_speedup,
            );
        }
        for s in &perf.fragment_summaries {
            println!(
                "PERF_FRAGMENT fragment={} targets={} ops={}/{} ({:.2}x) bytes={}/{} gen_ms={:.3}[{:.3}..{:.3}]/{:.3}[{:.3}..{:.3}] ({:.2}x) replay_ms={:.3}[{:.3}..{:.3}]/{:.3}[{:.3}..{:.3}] ({:.2}x)",
                s.fragment.as_str(),
                s.target_count,
                s.certified_total_ops,
                s.brute_force_total_ops,
                s.proof_op_speedup,
                s.certified_total_bytes,
                s.brute_force_total_bytes,
                s.certified_gen_ms.median_ms,
                s.certified_gen_ms.min_ms,
                s.certified_gen_ms.max_ms,
                s.brute_force_gen_ms.median_ms,
                s.brute_force_gen_ms.min_ms,
                s.brute_force_gen_ms.max_ms,
                s.gen_speedup,
                s.certified_replay_ms.median_ms,
                s.certified_replay_ms.min_ms,
                s.certified_replay_ms.max_ms,
                s.brute_force_replay_ms.median_ms,
                s.brute_force_replay_ms.min_ms,
                s.brute_force_replay_ms.max_ms,
                s.replay_speedup,
            );
        }
    }

    Ok(())
}

fn run_evolve(cfg: CliArgs) -> Result<(), String> {
    let mut ev_cfg = RecursiveEvolutionConfig {
        generations: cfg.generations,
        ..RecursiveEvolutionConfig::default()
    };
    if cfg.seed_explicit {
        ev_cfg.search_seed = cfg.seed;
    }
    let report = run_recursive_policy_evolution(&cfg.cas_dir, ev_cfg)?;
    let inc = &report.held_out_incumbent_horizon;
    let g1 = &report.held_out_gen1_horizon;
    let fin = &report.held_out_final_horizon;
    println!(
        "EVOLVE_OK cas={} seed=0x{:x} generations={} initial_policy={} final_policy={} util_anchor={} cands_proposed={} cands_evaluated={} elites_admitted={} total_search_fuel={} wasm_modules={} ledger_entries={} activations_verified={} non_foundational_axioms={} elapsed_ms={:.3}",
        cfg.cas_dir.display(),
        report.seed,
        report.upgrades.len(),
        &to_hex(&report.initial_policy_hash)[..16],
        &to_hex(&report.final_policy_hash)[..16],
        &to_hex(&report.pinned_anchor.anchor_digest)[..16],
        report.total_candidates_proposed,
        report.total_candidates_evaluated,
        report.total_candidates_admitted_to_elites,
        report.total_search_fuel_spent,
        report.cas_wasm_modules,
        report.cas_ledger_entries,
        report.replayed_activations,
        report.non_foundational_axioms,
        report.elapsed_ms,
    );
    for up in &report.upgrades {
        let st = &up.search_telemetry;
        println!(
            "POLICY_UPGRADE gen={} label={} from={} to={} install_now={} > continue={} switch_thm={} upfront_fuel={} (search={} sw_chk={} proof_chk={} install={}) | search: seed=0x{:x} proposed={} eval={} elites={}/{} capped={} rej_imp={} lineage_steps={}",
            up.generation,
            up.label,
            &to_hex(&up.from_policy_hash)[..16],
            &to_hex(&up.to_policy_hash)[..16],
            up.rollout_outcome.install_now,
            up.rollout_outcome.continue_current,
            &to_hex(&up.switch_thm_hash)[..16],
            up.overhead.total(),
            up.overhead.training_discovery_fuel,
            up.overhead.switch_check_fuel,
            up.overhead.switch_proof_check_fuel,
            up.overhead.install_fuel,
            st.seed,
            st.candidates_proposed,
            st.candidates_evaluated,
            st.candidates_admitted_to_elites,
            st.elite_archive_size,
            st.candidates_fuel_capped,
            st.candidates_rejected_impostor,
            st.winning_mutation_lineage.len(),
        );
        println!(
            "SEARCH_LINEAGE gen={} seed=0x{:x} steps={}",
            up.generation,
            st.seed,
            st.winning_mutation_lineage.join(" -> "),
        );
    }
    println!(
        "HELD_OUT_HORIZON horizon={} | incumbent_v0: sweeps={} jobs={} ob={} utility={} eff={:.3}/1M sweep_fuel={} (search={} cert_prod={} check={}) | discovered_gen1: sweeps={} jobs={} ob={} utility={} eff={:.3}/1M upfront={} sweep_fuel={} | final: sweeps={} jobs={} ob={} utility={} eff={:.3}/1M upfront={} sweep_fuel={} (search={} cert_prod={} check={}) | utility_gain={:.2}x",
        inc.horizon_fuel,
        inc.completed_sweeps,
        inc.total_certified_jobs,
        inc.total_obligations_discharged,
        inc.total_horizon_utility,
        inc.certified_plus_obligations_per_million_fuel,
        report.held_out_incumbent_sweep.total_sweep_fuel,
        report.held_out_incumbent_sweep.search_fuel,
        report.held_out_incumbent_sweep.cert_prod_fuel,
        report.held_out_incumbent_sweep.check_fuel,
        g1.completed_sweeps,
        g1.total_certified_jobs,
        g1.total_obligations_discharged,
        g1.total_horizon_utility,
        g1.certified_plus_obligations_per_million_fuel,
        g1.upfront_overhead.total(),
        report.held_out_gen1_sweep.total_sweep_fuel,
        fin.completed_sweeps,
        fin.total_certified_jobs,
        fin.total_obligations_discharged,
        fin.total_horizon_utility,
        fin.certified_plus_obligations_per_million_fuel,
        fin.upfront_overhead.total(),
        report.held_out_final_sweep.total_sweep_fuel,
        report.held_out_final_sweep.search_fuel,
        report.held_out_final_sweep.cert_prod_fuel,
        report.held_out_final_sweep.check_fuel,
        fin.total_horizon_utility as f64 / inc.total_horizon_utility.max(1) as f64,
    );

    if let Some(runs) = cfg.bench_runs {
        let perf_root = std::env::temp_dir().join(format!("wrela_pr31_perf_{}", process::id()));
        let _ = fs::remove_dir_all(&perf_root);
        fs::create_dir_all(&perf_root)
            .map_err(|e| format!("create perf temp dir {}: {e}", perf_root.display()))?;
        let perf = benchmark_recursive_policy_perf(&perf_root, runs, ev_cfg)?;
        let _ = fs::remove_dir_all(&perf_root);

        let range = |v: &[f64]| -> (f64, f64) {
            let min = v.iter().copied().fold(f64::INFINITY, f64::min);
            let max = v.iter().copied().fold(f64::NEG_INFINITY, f64::max);
            (min, max)
        };
        let (i_lo, i_hi) = range(&perf.incumbent_wall_ms);
        let (g1_lo, g1_hi) = range(&perf.gen1_wall_ms);
        let (g2_lo, g2_hi) = range(&perf.gen2_wall_ms);
        let (e_lo, e_hi) = range(&perf.evolve_e2e_wall_ms);
        println!(
            "PERF_EVOLVE runs={} incumbent_ms={:.3}[{:.3}..{:.3}] gen1_ms={:.3}[{:.3}..{:.3}] gen2_ms={:.3}[{:.3}..{:.3}] e2e_ms={:.3}[{:.3}..{:.3}] wall_speedup={:.2}x",
            perf.runs,
            perf.incumbent_median_ms,
            i_lo,
            i_hi,
            perf.gen1_median_ms,
            g1_lo,
            g1_hi,
            perf.gen2_median_ms,
            g2_lo,
            g2_hi,
            perf.evolve_e2e_median_ms,
            e_lo,
            e_hi,
            perf.incumbent_median_ms / perf.gen2_median_ms.max(0.001),
        );
    }

    Ok(())
}

fn run(args: &[String]) -> Result<(), String> {
    let cfg = parse_args(args)?;
    if cfg.evolve_mode {
        return run_evolve(cfg);
    }
    if cfg.decide_mode {
        return run_decide(cfg);
    }
    if cfg.invent_mode {
        return run_invent(cfg);
    }
    if cfg.mine_mode {
        return run_mine(cfg);
    }

    let out_path = cfg
        .out_path
        .as_ref()
        .ok_or_else(|| format!("missing required --out\n{}", usage()))?;

    // Reject any output path targeting CAS ledger files before opening or writing.
    ensure_outside_cas_ledger(out_path, Some(&cfg.cas_dir))?;

    let core = if cfg.seed_theories {
        let mut mutable_core = Core::open(&cfg.cas_dir)
            .map_err(|e| format!("Core::open({}) failed: {e}", cfg.cas_dir.display()))?;
        admit_prelude(&mut mutable_core).map_err(|e| format!("admit_prelude failed: {e}"))?;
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

    write_conjectures_jsonl(out_path, Some(&cfg.cas_dir), &report.conjectures)?;

    let ledger_entries_after = core_ref.entries().len();
    let ledger_hash_after = hash_optional_file(&ledger_path)?;
    let scores_hash_after = hash_optional_file(&scores_path)?;

    let ledger_unchanged = ledger_entries_before == ledger_entries_after
        && ledger_hash_before == ledger_hash_after
        && scores_hash_before == scores_hash_after;
    if !ledger_unchanged {
        return Err(
            "CAS isolation invariant violated: ledger or scores changed during discovery".to_owned(),
        );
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
        out_path.display(),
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
