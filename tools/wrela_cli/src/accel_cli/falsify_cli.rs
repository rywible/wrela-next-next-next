#![forbid(unsafe_code)]

//! CLI handler for `wrela falsify --json` (Lock 2 §3.1).

use std::fs;
use std::path::PathBuf;

use archive_discovery::falsify::{
    falsify, CheckerCase, FalsifyConfig, FalsifyReport, FalsifyTarget, FalsifyVerdict,
    DEFAULT_FALSIFY_BUDGET_MS, DEFAULT_FALSIFY_MAX_SAMPLES, DEFAULT_FALSIFY_SEED,
    DEFAULT_FALSIFY_SHRINK_STEPS, FALSIFY_SCHEMA_VERSION,
};
use archive_provers::proof_sketch::parse_v2_term_sexp;
use holw_sdk::v2::{decode_reg_v2, parse_hol_v2, HolV2Form, MAGIC_REG_V2};
use wrela_ir::compile_wrela_file;

use crate::primary_machine;

#[derive(Debug, Clone)]
pub enum FalsifyInput {
    Goal(String),
    Checker {
        checker_path: PathBuf,
        corpus_path: PathBuf,
    },
    Machine(PathBuf),
}

#[derive(Debug, Clone)]
pub struct FalsifyArgs {
    pub help: bool,
    pub input: Option<FalsifyInput>,
    pub config: FalsifyConfig,
    pub json: bool,
}

pub const FALSIFY_HELP_TEXT: &str = "\
usage: wrela falsify (--goal <sexp|@file.hol> | --checker <file.reg|file.chkisa> --corpus <file.jsonl> | --machine <file.wrela>)
                     [--seed 0x5752454c41350001] [--max-samples 4096] [--shrink-steps 256] [--budget-ms 200] [--json]

exit codes:
  0  no_counterexample_found
  1  counterexample_found
  2  unsupported_fragment | timeout | error
";

fn parse_u64_hex_or_dec(s: &str) -> Result<u64, String> {
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|_| format!("invalid hex u64 `{s}`"))
    } else {
        s.parse::<u64>().map_err(|_| format!("invalid u64 `{s}`"))
    }
}

pub fn parse_falsify_args(rest: &[String]) -> Result<FalsifyArgs, String> {
    if rest.is_empty() || matches!(rest[0].as_str(), "-h" | "--help" | "help") {
        return Ok(FalsifyArgs {
            help: true,
            input: None,
            config: FalsifyConfig::default(),
            json: false,
        });
    }

    let mut goal: Option<String> = None;
    let mut checker: Option<PathBuf> = None;
    let mut corpus: Option<PathBuf> = None;
    let mut machine: Option<PathBuf> = None;
    let mut cfg = FalsifyConfig {
        seed: DEFAULT_FALSIFY_SEED,
        max_samples: DEFAULT_FALSIFY_MAX_SAMPLES,
        shrink_steps: DEFAULT_FALSIFY_SHRINK_STEPS,
        budget_ms: DEFAULT_FALSIFY_BUDGET_MS,
    };
    let mut json = false;

    let mut i = 0;
    while i < rest.len() {
        match rest[i].as_str() {
            "-h" | "--help" => {
                return Ok(FalsifyArgs {
                    help: true,
                    input: None,
                    config: cfg,
                    json,
                });
            }
            "--goal" => {
                let v = rest.get(i + 1).ok_or("missing value for --goal")?;
                goal = Some(v.clone());
                i += 2;
            }
            "--checker" => {
                let v = rest.get(i + 1).ok_or("missing value for --checker")?;
                checker = Some(PathBuf::from(v));
                i += 2;
            }
            "--corpus" => {
                let v = rest.get(i + 1).ok_or("missing value for --corpus")?;
                corpus = Some(PathBuf::from(v));
                i += 2;
            }
            "--machine" => {
                let v = rest.get(i + 1).ok_or("missing value for --machine")?;
                machine = Some(PathBuf::from(v));
                i += 2;
            }
            "--seed" => {
                let v = rest.get(i + 1).ok_or("missing value for --seed")?;
                cfg.seed = parse_u64_hex_or_dec(v)?;
                i += 2;
            }
            "--max-samples" => {
                let v = rest.get(i + 1).ok_or("missing value for --max-samples")?;
                cfg.max_samples = v
                    .parse::<u32>()
                    .map_err(|_| format!("invalid --max-samples `{v}`"))?;
                i += 2;
            }
            "--shrink-steps" => {
                let v = rest.get(i + 1).ok_or("missing value for --shrink-steps")?;
                cfg.shrink_steps = v
                    .parse::<u32>()
                    .map_err(|_| format!("invalid --shrink-steps `{v}`"))?;
                i += 2;
            }
            "--budget-ms" => {
                let v = rest.get(i + 1).ok_or("missing value for --budget-ms")?;
                cfg.budget_ms = v
                    .parse::<u64>()
                    .map_err(|_| format!("invalid --budget-ms `{v}`"))?;
                i += 2;
            }
            "--json" => {
                json = true;
                i += 1;
            }
            other => return Err(format!("unexpected argument `{other}` for falsify")),
        }
    }

    let modes = usize::from(goal.is_some())
        + usize::from(checker.is_some())
        + usize::from(machine.is_some());
    if modes != 1 {
        return Err(
            "specify exactly one of --goal, --checker (with --corpus), or --machine".to_string(),
        );
    }

    let input = if let Some(g) = goal {
        FalsifyInput::Goal(g)
    } else if let Some(cp) = checker {
        let corp = corpus.ok_or("--checker requires --corpus <file.jsonl>")?;
        FalsifyInput::Checker {
            checker_path: cp,
            corpus_path: corp,
        }
    } else if let Some(mp) = machine {
        FalsifyInput::Machine(mp)
    } else {
        return Err("missing falsify target".to_string());
    };

    Ok(FalsifyArgs {
        help: false,
        input: Some(input),
        config: cfg,
        json,
    })
}

fn decode_hex(s: &str) -> Result<Vec<u8>, String> {
    let s = s.strip_prefix("0x").unwrap_or(s);
    if !s.len().is_multiple_of(2) {
        return Err(format!("odd hex length: {}", s.len()));
    }
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for chunk in bytes.as_chunks::<2>().0 {
        let hi = hex_nib(chunk[0])?;
        let lo = hex_nib(chunk[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn hex_nib(b: u8) -> Result<u8, String> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(format!("invalid hex byte 0x{b:02x}")),
    }
}

fn parse_corpus_jsonl(raw: &str) -> Result<Vec<CheckerCase>, String> {
    let mut out = Vec::new();
    for (idx, line) in raw.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let val = archive_policy::parse_json_value(trimmed)
            .map_err(|e| format!("corpus line {} invalid JSON: {e}", idx + 1))?;
        let obj = val
            .as_obj()
            .ok_or_else(|| format!("corpus line {} must be JSON object", idx + 1))?;
        let claim_hex = obj
            .get("claim_pkg_hex")
            .and_then(|v| v.as_str())
            .ok_or_else(|| format!("corpus line {} missing claim_pkg_hex", idx + 1))?;
        let cert_hex = obj
            .get("cert_hex")
            .and_then(|v| v.as_str())
            .ok_or_else(|| format!("corpus line {} missing cert_hex", idx + 1))?;
        let expect_s = obj
            .get("expect")
            .and_then(|v| v.as_str())
            .ok_or_else(|| format!("corpus line {} missing expect", idx + 1))?;
        let expect_accept = match expect_s {
            "accept" => true,
            "reject" => false,
            other => {
                return Err(format!(
                    "corpus line {} invalid expect `{other}` (expected accept|reject)",
                    idx + 1
                ));
            }
        };
        out.push(CheckerCase {
            claim_pkg: decode_hex(claim_hex)?,
            cert: decode_hex(cert_hex)?,
            expect_accept,
        });
    }
    Ok(out)
}

fn load_goal_spec(spec: &str) -> Result<archive_provers::holes::HTerm, String> {
    if let Some(path) = spec.strip_prefix('@') {
        let raw = fs::read_to_string(path).map_err(|e| format!("failed to read {path}: {e}"))?;
        if let Ok(hol_file) = parse_hol_v2(&raw, false) {
            for form in hol_file.forms.iter().rev() {
                if let HolV2Form::Formula { term, .. } = form {
                    return Ok(term.clone());
                }
            }
            return Err(format!("{path} contains no (formula ...) form"));
        }
        parse_v2_term_sexp(&raw).map_err(|e| format!("failed to parse goal in {path}: {e}"))
    } else {
        parse_v2_term_sexp(spec).map_err(|e| format!("failed to parse --goal S-expr: {e}"))
    }
}

pub fn run_falsify_cli(args: &FalsifyArgs) -> Result<(String, i32), String> {
    if args.help {
        return Ok((FALSIFY_HELP_TEXT.to_string(), 0));
    }
    let Some(input) = &args.input else {
        return Err("missing falsify target".to_string());
    };

    let report_res: Result<FalsifyReport, (&'static str, String)> = match input {
        FalsifyInput::Goal(spec) => match load_goal_spec(spec) {
            Ok(term) => Ok(falsify(&FalsifyTarget::HolGoal(term), &args.config)),
            Err(e) => Err(("hol_goal", e)),
        },
        FalsifyInput::Checker {
            checker_path,
            corpus_path,
        } => {
            let code_res = fs::read(checker_path)
                .map_err(|e| format!("failed to read {}: {e}", checker_path.display()))
                .and_then(|raw| {
                    if raw.len() >= 4 && &raw[..4] == MAGIC_REG_V2 {
                        decode_reg_v2(&raw)
                            .map(|r| r.code)
                            .map_err(|e| format!("failed to decode .reg: {e}"))
                    } else {
                        Ok(raw)
                    }
                });
            let corpus_res = fs::read_to_string(corpus_path)
                .map_err(|e| format!("failed to read {}: {e}", corpus_path.display()))
                .and_then(|s| parse_corpus_jsonl(&s));
            match (code_res, corpus_res) {
                (Ok(code), Ok(corpus)) => {
                    let mut rep =
                        falsify(&FalsifyTarget::Checker { code, corpus }, &args.config);
                    rep.target_ref = checker_path.to_string_lossy().replace('\\', "/");
                    Ok(rep)
                }
                (Err(e), _) | (_, Err(e)) => Err(("checker", e)),
            }
        }
        FalsifyInput::Machine(path) => match compile_wrela_file(path) {
            Ok(prog) => match primary_machine(&prog) {
                Ok((m, _)) => {
                    let mut rep = falsify(&FalsifyTarget::Machine(m.clone()), &args.config);
                    rep.target_ref = path.to_string_lossy().replace('\\', "/");
                    Ok(rep)
                }
                Err(e) => Err(("machine", e)),
            },
            Err(e) => Err(("machine", format!("failed to compile {}: {e}", path.display()))),
        },
    };

    let report = match report_res {
        Ok(r) => r,
        Err((kind, msg)) => FalsifyReport {
            schema_version: FALSIFY_SCHEMA_VERSION,
            target_kind: kind,
            target_ref: String::new(),
            seed: args.config.seed,
            samples_tested: 0,
            shrink_steps: 0,
            verdict: FalsifyVerdict::Error,
            counterexample: None,
            error: Some(msg),
            elapsed_ms: 0,
            repro_cmd: format!("wrela falsify --seed 0x{:016x} --json", args.config.seed),
        },
    };

    let exit_code = report.verdict.exit_code();
    let out = if args.json {
        format!("{}\n", report.to_json())
    } else {
        format!(
            "verdict={} samples={} shrinks={} elapsed_ms={}\n",
            report.verdict.as_str(),
            report.samples_tested,
            report.shrink_steps,
            report.elapsed_ms
        )
    };
    Ok((out, exit_code))
}
