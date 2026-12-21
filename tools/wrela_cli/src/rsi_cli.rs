use std::path::PathBuf;

use archive_discovery::{parse_hex_hash_arg, run_rsi_submit, RsiSubmitConfig};
use archive_policy::{
    profile_archive, SubmitMode, DEFAULT_PROFILE_LIMIT,
};
use archive_provers::{
    bench_checker_file, diagnose_proof_file, DEFAULT_CHECKER_BENCH_FUEL,
};
use holw_core::sha256::Hash;

pub const DEFAULT_WORKTREE_CAS_DIR: &str = "./cas";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RsiCommand {
    Help(&'static str),
    Submit {
        cas_dir: PathBuf,
        suite: String,
        baseline: Option<PathBuf>,
        mode: SubmitMode,
        json: bool,
    },
    ProfileArchive {
        cas_dir: PathBuf,
        limit: usize,
        json: bool,
    },
    DiagnoseProof {
        file: PathBuf,
        cas_dir: Option<PathBuf>,
        cas_explicit: bool,
        checker_hash: Option<Hash>,
        json: bool,
    },
    CheckerBench {
        proto_wasm: PathBuf,
        corpus: PathBuf,
        cas_dir: Option<PathBuf>,
        cas_explicit: bool,
        fuel: u64,
        json: bool,
    },
}

pub const SUBMIT_HELP_TEXT: &str = "\
usage: wrela submit [--cas <dir>] --suite <suite> [--baseline <path>] [--mode <auto|upgrade|lemma>] [--json]

Evaluate a replayed CAS against a frozen procedural held-out multi-family suite under
CostModel + PinnedUtilityAnchor, verify GodelSwitch + Activator for search/checker
upgrades, enforce conditional_bridges == 0, and check strict Pareto dominance or
MAP-Elites stepping-stone niche admission.

options:
  --cas <dir>                 CAS directory (defaults to ./cas)
  --suite <suite>             Frozen held-out suite name (default|heldout-v1) or JSON path
  --baseline <path>           Optional baseline snapshot JSON (previous submit --json output)
  --mode <auto|upgrade|lemma> Verdict mode (defaults to auto)
  --json                      Emit deterministic JSON report to stdout

exit codes:
  0  accepted == true (always prints full report to stdout)
  1  accepted == false (always prints full JSON/text report to stdout)
";

pub const PROFILE_ARCHIVE_HELP_TEXT: &str = "\
usage: wrela profile-archive [--cas <dir>] [--limit <n>] [--json]

Replay a CAS directory and rank top ProofOp replay hogs, highest fan-in RefThm lemmas,
and checker dispatch / score-family rejection & fallback statistics.

options:
  --cas <dir>    CAS directory (defaults to ./cas)
  --limit <n>    Maximum rows per ranked list (defaults to 10)
  --json         Emit deterministic JSON report to stdout
";

pub const DIAGNOSE_PROOF_HELP_TEXT: &str = "\
usage: wrela diagnose-proof <file.holb|file.wchk> [--cas <dir>] [--checker-hash <hex>] [--json]

Step a .holb proof op-by-op with pretty-printed expected vs actual HOL-W terms/types,
or step a .wchk checker execution instruction-by-instruction in DetVm with failing PC,
opcode, stack snapshot, and bounded linear-memory diff.

options:
  --cas <dir>             CAS directory (defaults to ./cas when present)
  --checker-hash <hex>    Override .wchk checker module lookup by 64-hex SHA-256
  --json                  Emit deterministic JSON report to stdout

exit codes:
  0  proof/check succeeded (ok == true)
  1  proof/check failed (ok == false; always prints full report to stdout)
";

pub const CHECKER_BENCH_HELP_TEXT: &str = "\
usage: wrela checker-bench <proto.wasm> --corpus <dir> [--cas <dir>] [--fuel <n>] [--json]

Benchmark an unproved prototype DetWasm checker against positive claims and negative
controls before discharging soundness proofs, reporting false positives, fallback rate,
average certificate size, and check_fuel speedup.

options:
  --corpus <dir>  Corpus directory (corpus.jsonl, cases/*.json, or pos_*.bin/neg_*.bin)
  --cas <dir>     Optional CAS directory for registered baseline checkers (defaults to ./cas)
  --fuel <n>      Per-case DetVm fuel cap (defaults to 500000)
  --json          Emit deterministic JSON report to stdout

exit codes:
  0  sound_on_corpus == true (false_positives == 0)
  1  sound_on_corpus == false (false_positives > 0; always prints full report to stdout)
";

pub fn parse_submit_args(rest: &[String]) -> Result<RsiCommand, String> {
    let mut cas_dir = PathBuf::from(DEFAULT_WORKTREE_CAS_DIR);
    let mut suite: Option<String> = None;
    let mut baseline: Option<PathBuf> = None;
    let mut mode = SubmitMode::Auto;
    let mut json = false;
    let mut i = 0;

    while i < rest.len() {
        match rest[i].as_str() {
            "-h" | "--help" => return Ok(RsiCommand::Help(SUBMIT_HELP_TEXT)),
            "--cas" => {
                let v = rest.get(i + 1).ok_or("missing value for --cas")?;
                cas_dir = PathBuf::from(v);
                i += 2;
            }
            "--suite" => {
                let v = rest.get(i + 1).ok_or("missing value for --suite")?;
                suite = Some(v.clone());
                i += 2;
            }
            "--baseline" => {
                let v = rest.get(i + 1).ok_or("missing value for --baseline")?;
                baseline = Some(PathBuf::from(v));
                i += 2;
            }
            "--mode" => {
                let v = rest.get(i + 1).ok_or("missing value for --mode")?;
                mode = SubmitMode::parse(v)?;
                i += 2;
            }
            "--json" => {
                json = true;
                i += 1;
            }
            other => return Err(format!("unexpected argument `{other}` for submit")),
        }
    }

    let suite = suite.ok_or(
        "usage: wrela submit [--cas <dir>] --suite <suite> [--baseline <path>] [--mode <auto|upgrade|lemma>] [--json]",
    )?;
    Ok(RsiCommand::Submit {
        cas_dir,
        suite,
        baseline,
        mode,
        json,
    })
}

pub fn parse_profile_archive_args(rest: &[String]) -> Result<RsiCommand, String> {
    let mut cas_dir = PathBuf::from(DEFAULT_WORKTREE_CAS_DIR);
    let mut limit = DEFAULT_PROFILE_LIMIT;
    let mut json = false;
    let mut i = 0;

    while i < rest.len() {
        match rest[i].as_str() {
            "-h" | "--help" => return Ok(RsiCommand::Help(PROFILE_ARCHIVE_HELP_TEXT)),
            "--cas" => {
                let v = rest.get(i + 1).ok_or("missing value for --cas")?;
                cas_dir = PathBuf::from(v);
                i += 2;
            }
            "--limit" => {
                let v = rest.get(i + 1).ok_or("missing value for --limit")?;
                limit = v
                    .parse::<usize>()
                    .map_err(|_| format!("invalid --limit `{v}` (expected non-negative integer)"))?;
                i += 2;
            }
            "--json" => {
                json = true;
                i += 1;
            }
            other => return Err(format!("unexpected argument `{other}` for profile-archive")),
        }
    }

    Ok(RsiCommand::ProfileArchive {
        cas_dir,
        limit,
        json,
    })
}

pub fn parse_diagnose_proof_args(rest: &[String]) -> Result<RsiCommand, String> {
    let mut file: Option<PathBuf> = None;
    let mut cas_dir: Option<PathBuf> = None;
    let mut cas_explicit = false;
    let mut checker_hash: Option<Hash> = None;
    let mut json = false;
    let mut i = 0;

    while i < rest.len() {
        match rest[i].as_str() {
            "-h" | "--help" => return Ok(RsiCommand::Help(DIAGNOSE_PROOF_HELP_TEXT)),
            "--cas" => {
                let v = rest.get(i + 1).ok_or("missing value for --cas")?;
                cas_dir = Some(PathBuf::from(v));
                cas_explicit = true;
                i += 2;
            }
            "--checker-hash" => {
                let v = rest.get(i + 1).ok_or("missing value for --checker-hash")?;
                checker_hash = Some(parse_hex_hash_arg(v, "--checker-hash")?);
                i += 2;
            }
            "--json" => {
                json = true;
                i += 1;
            }
            other if other.starts_with('-') => {
                return Err(format!("unexpected argument `{other}` for diagnose-proof"));
            }
            other => {
                if file.is_some() {
                    return Err(format!(
                        "unexpected extra positional argument `{other}` for diagnose-proof"
                    ));
                }
                file = Some(PathBuf::from(other));
                i += 1;
            }
        }
    }

    let file = file.ok_or(
        "usage: wrela diagnose-proof <file.holb|file.wchk> [--cas <dir>] [--checker-hash <hex>] [--json]",
    )?;
    if !cas_explicit {
        let default_cas = PathBuf::from(DEFAULT_WORKTREE_CAS_DIR);
        if default_cas.is_dir() {
            cas_dir = Some(default_cas);
        }
    }
    Ok(RsiCommand::DiagnoseProof {
        file,
        cas_dir,
        cas_explicit,
        checker_hash,
        json,
    })
}

pub fn parse_checker_bench_args(rest: &[String]) -> Result<RsiCommand, String> {
    let mut proto_wasm: Option<PathBuf> = None;
    let mut corpus: Option<PathBuf> = None;
    let mut cas_dir: Option<PathBuf> = None;
    let mut cas_explicit = false;
    let mut fuel = DEFAULT_CHECKER_BENCH_FUEL;
    let mut json = false;
    let mut i = 0;

    while i < rest.len() {
        match rest[i].as_str() {
            "-h" | "--help" => return Ok(RsiCommand::Help(CHECKER_BENCH_HELP_TEXT)),
            "--corpus" => {
                let v = rest.get(i + 1).ok_or("missing value for --corpus")?;
                corpus = Some(PathBuf::from(v));
                i += 2;
            }
            "--cas" => {
                let v = rest.get(i + 1).ok_or("missing value for --cas")?;
                cas_dir = Some(PathBuf::from(v));
                cas_explicit = true;
                i += 2;
            }
            "--fuel" => {
                let v = rest.get(i + 1).ok_or("missing value for --fuel")?;
                fuel = v
                    .parse::<u64>()
                    .map_err(|_| format!("invalid --fuel `{v}` (expected positive integer)"))?;
                i += 2;
            }
            "--json" => {
                json = true;
                i += 1;
            }
            other if other.starts_with('-') => {
                return Err(format!("unexpected argument `{other}` for checker-bench"));
            }
            other => {
                if proto_wasm.is_some() {
                    return Err(format!(
                        "unexpected extra positional argument `{other}` for checker-bench"
                    ));
                }
                proto_wasm = Some(PathBuf::from(other));
                i += 1;
            }
        }
    }

    let proto_wasm = proto_wasm.ok_or(
        "usage: wrela checker-bench <proto.wasm> --corpus <dir> [--cas <dir>] [--fuel <n>] [--json]",
    )?;
    let corpus = corpus.ok_or(
        "usage: wrela checker-bench <proto.wasm> --corpus <dir> [--cas <dir>] [--fuel <n>] [--json]",
    )?;
    if !cas_explicit {
        let default_cas = PathBuf::from(DEFAULT_WORKTREE_CAS_DIR);
        if default_cas.is_dir() {
            cas_dir = Some(default_cas);
        }
    }
    Ok(RsiCommand::CheckerBench {
        proto_wasm,
        corpus,
        cas_dir,
        cas_explicit,
        fuel,
        json,
    })
}

pub fn execute_rsi_command_with_status(cmd: &RsiCommand) -> Result<(String, i32), String> {
    match cmd {
        RsiCommand::Help(text) => Ok(((*text).to_owned(), 0)),
        RsiCommand::Submit {
            cas_dir,
            suite,
            baseline,
            mode,
            json,
        } => {
            let report = run_rsi_submit(&RsiSubmitConfig {
                cas_dir: cas_dir.clone(),
                suite: suite.clone(),
                baseline_path: baseline.clone(),
                mode: *mode,
            })?;
            let out = if *json {
                format!("{}\n", report.to_json())
            } else {
                report.to_text()
            };
            let code = if report.accepted { 0 } else { 1 };
            Ok((out, code))
        }
        RsiCommand::ProfileArchive {
            cas_dir,
            limit,
            json,
        } => {
            let report = profile_archive(cas_dir, *limit)?;
            let out = if *json {
                format!("{}\n", report.to_json())
            } else {
                report.to_text()
            };
            Ok((out, 0))
        }
        RsiCommand::DiagnoseProof {
            file,
            cas_dir,
            cas_explicit,
            checker_hash,
            json,
        } => {
            let resolved_cas = match cas_dir {
                Some(dir) if *cas_explicit || dir.is_dir() => Some(dir.as_path()),
                _ => None,
            };
            let report = diagnose_proof_file(file, resolved_cas, *checker_hash)?;
            let out = if *json {
                format!("{}\n", report.to_json())
            } else {
                report.to_text()
            };
            let code = if report.is_ok() { 0 } else { 1 };
            Ok((out, code))
        }
        RsiCommand::CheckerBench {
            proto_wasm,
            corpus,
            cas_dir,
            cas_explicit,
            fuel,
            json,
        } => {
            let resolved_cas = match cas_dir {
                Some(dir) if *cas_explicit || dir.is_dir() => Some(dir.as_path()),
                _ => None,
            };
            let report = bench_checker_file(proto_wasm, corpus, resolved_cas, *fuel)?;
            let out = if *json {
                format!("{}\n", report.to_json())
            } else {
                report.to_text()
            };
            let code = if report.false_positives == 0 { 0 } else { 1 };
            Ok((out, code))
        }
    }
}
