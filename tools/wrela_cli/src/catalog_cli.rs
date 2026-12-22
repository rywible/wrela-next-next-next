//! CLI handlers for `wrela catalog` subcommands (Stage 4 PR-44 / PR-45 / PR-46 / PR-49).

use std::fmt::Write as _;
use std::path::PathBuf;

use archive_discovery::catalog::{
    build_curation_queue_with_alg, detect_mechanical_file_digest_alg,
    sync_mechanical_catalog_with_alg, CatalogDigestAlg,
};
use archive_discovery::{
    build_seeded_catalog_cas, push_json_str, query_catalog, show_catalog_entry, validate_catalog,
    CatalogProofScope, CatalogQuery, CatalogRelationshipFilter, CatalogStatusFilter,
    CATALOG_SCHEMA_VERSION, DEFAULT_CURATION_QUEUE_LIMIT,
};
use holw_sdk::core::Core;
use holw_sdk::sha256::to_hex;

use crate::accel_cli::match_cli::{parse_match_args, run_match_cli, MatchArgs};

const DEFAULT_CATALOG_DIR: &str = "archive/catalog";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CatalogAction {
    Help,
    Sync {
        cas_dir: PathBuf,
        out_path: PathBuf,
        digest_alg: Option<CatalogDigestAlg>,
        check_only: bool,
        admitted_commit: String,
        json: bool,
    },
    Seed {
        cas_dir: PathBuf,
        json: bool,
    },
    Queue {
        cas_dir: PathBuf,
        catalog_dir: PathBuf,
        digest_alg: Option<CatalogDigestAlg>,
        limit: usize,
        json: bool,
    },
    Validate {
        catalog_dir: PathBuf,
        cas_dir: Option<PathBuf>,
        json: bool,
    },
    Query {
        catalog_dir: PathBuf,
        query: CatalogQuery,
        json: bool,
    },
    Show {
        catalog_dir: PathBuf,
        name_or_hash: String,
        json: bool,
    },
    Match(MatchArgs),
}

pub const CATALOG_HELP_TEXT: &str = "\
usage: wrela catalog <subcommand> [options]

subcommands:
  sync      --cas <dir> --out <path> [--digest-alg <v1|v2>] [--check] [--commit <sha>] [--json]
            Replay CAS read-only and generate (or --check) mechanical.jsonl.
  seed      --cas <dir> [--json]
            Initialize a clean CAS directory with deterministic seeded Wrela theories.
  queue     --cas <dir> --catalog <dir> [--digest-alg <v1|v2>] [--limit <n>] [--json]
            Emit blinded mathematical curation dossiers for uncurated theorems.
  validate  --catalog <dir> [--cas <dir>] [--json]
            Validate curated overlay cards against mechanical.jsonl (and optional CAS replay).
  query     [--catalog <dir>] [--text <q>] [--head-symbol <sym>] [--max-axioms <n>]
            [--proof-scope <deductive|probabilistic>] [--relationship <rel>]
            [--status <active|deprecated|superseded|uncurated>] [--min-reuse <n>]
            [--limit <n>] [--json]
            Search mechanical.jsonl merged with curated/**/*.json at read time.
  show      <name-or-hash> [--catalog <dir>] [--json]
            Show a single catalog entry by canonical_name, alias, thm_hash, or unique prefix.
  match     --goal <sexp|@file> [--catalog <dir>] [--cas <dir>] [--mode <all|exact|instance|rewrite|backchain>]
            [--max-axioms <n>] [--limit <n>] [--rebuild-index] [--json]
            Match a rigid HOL-W v2 goal against the theorem catalog using the discrimination tree.
  --help
            Show this help message.
";

pub fn parse_catalog_args(rest: &[String]) -> Result<CatalogAction, String> {
    let Some(sub) = rest.first().map(String::as_str) else {
        return Ok(CatalogAction::Help);
    };
    match sub {
        "-h" | "--help" | "help" => Ok(CatalogAction::Help),
        "sync" => {
            let mut cas_dir: Option<PathBuf> = None;
            let mut out_path: Option<PathBuf> = None;
            let mut digest_alg: Option<CatalogDigestAlg> = None;
            let mut check_only = false;
            let mut admitted_commit = String::new();
            let mut json = false;
            let mut i = 1;
            while i < rest.len() {
                match rest[i].as_str() {
                    "-h" | "--help" => return Ok(CatalogAction::Help),
                    "--cas" => {
                        let v = rest.get(i + 1).ok_or("missing value for --cas")?;
                        cas_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--out" => {
                        let v = rest.get(i + 1).ok_or("missing value for --out")?;
                        out_path = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--digest-alg" => {
                        let v = rest.get(i + 1).ok_or("missing value for --digest-alg")?;
                        digest_alg = Some(CatalogDigestAlg::parse(v)?);
                        i += 2;
                    }
                    "--check" => {
                        check_only = true;
                        i += 1;
                    }
                    "--commit" => {
                        let v = rest.get(i + 1).ok_or("missing value for --commit")?;
                        admitted_commit = v.clone();
                        i += 2;
                    }
                    "--json" => {
                        json = true;
                        i += 1;
                    }
                    other => {
                        return Err(format!("unexpected argument `{other}` for catalog sync"));
                    }
                }
            }
            let cas_dir = cas_dir.ok_or(
                "usage: wrela catalog sync --cas <dir> --out <path> [--digest-alg <v1|v2>] [--check] [--commit <sha>] [--json]",
            )?;
            let out_path = out_path.ok_or(
                "usage: wrela catalog sync --cas <dir> --out <path> [--digest-alg <v1|v2>] [--check] [--commit <sha>] [--json]",
            )?;
            Ok(CatalogAction::Sync {
                cas_dir,
                out_path,
                digest_alg,
                check_only,
                admitted_commit,
                json,
            })
        }
        "seed" => {
            let mut cas_dir: Option<PathBuf> = None;
            let mut json = false;
            let mut i = 1;
            while i < rest.len() {
                match rest[i].as_str() {
                    "-h" | "--help" => return Ok(CatalogAction::Help),
                    "--cas" => {
                        let v = rest.get(i + 1).ok_or("missing value for --cas")?;
                        cas_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--json" => {
                        json = true;
                        i += 1;
                    }
                    other => {
                        return Err(format!("unexpected argument `{other}` for catalog seed"));
                    }
                }
            }
            let cas_dir = cas_dir.ok_or("usage: wrela catalog seed --cas <dir> [--json]")?;
            Ok(CatalogAction::Seed { cas_dir, json })
        }
        "queue" => {
            let mut cas_dir: Option<PathBuf> = None;
            let mut catalog_dir: Option<PathBuf> = None;
            let mut digest_alg: Option<CatalogDigestAlg> = None;
            let mut limit = DEFAULT_CURATION_QUEUE_LIMIT;
            let mut json = false;
            let mut i = 1;
            while i < rest.len() {
                match rest[i].as_str() {
                    "-h" | "--help" => return Ok(CatalogAction::Help),
                    "--cas" => {
                        let v = rest.get(i + 1).ok_or("missing value for --cas")?;
                        cas_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--catalog" => {
                        let v = rest.get(i + 1).ok_or("missing value for --catalog")?;
                        catalog_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--digest-alg" => {
                        let v = rest.get(i + 1).ok_or("missing value for --digest-alg")?;
                        digest_alg = Some(CatalogDigestAlg::parse(v)?);
                        i += 2;
                    }
                    "--limit" => {
                        let v = rest.get(i + 1).ok_or("missing value for --limit")?;
                        limit = v.parse::<usize>().map_err(|_| {
                            format!("invalid --limit `{v}` (expected non-negative integer)")
                        })?;
                        i += 2;
                    }
                    "--json" => {
                        json = true;
                        i += 1;
                    }
                    other => {
                        return Err(format!("unexpected argument `{other}` for catalog queue"));
                    }
                }
            }
            let cas_dir = cas_dir.ok_or(
                "usage: wrela catalog queue --cas <dir> --catalog <dir> [--digest-alg <v1|v2>] [--limit <n>] [--json]",
            )?;
            let catalog_dir = catalog_dir.ok_or(
                "usage: wrela catalog queue --cas <dir> --catalog <dir> [--digest-alg <v1|v2>] [--limit <n>] [--json]",
            )?;
            Ok(CatalogAction::Queue {
                cas_dir,
                catalog_dir,
                digest_alg,
                limit,
                json,
            })
        }
        "validate" => {
            let mut catalog_dir: Option<PathBuf> = None;
            let mut cas_dir: Option<PathBuf> = None;
            let mut json = false;
            let mut i = 1;
            while i < rest.len() {
                match rest[i].as_str() {
                    "-h" | "--help" => return Ok(CatalogAction::Help),
                    "--catalog" => {
                        let v = rest.get(i + 1).ok_or("missing value for --catalog")?;
                        catalog_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--cas" => {
                        let v = rest.get(i + 1).ok_or("missing value for --cas")?;
                        cas_dir = Some(PathBuf::from(v));
                        i += 2;
                    }
                    "--json" => {
                        json = true;
                        i += 1;
                    }
                    other => {
                        return Err(format!(
                            "unexpected argument `{other}` for catalog validate"
                        ));
                    }
                }
            }
            let catalog_dir = catalog_dir.ok_or(
                "usage: wrela catalog validate --catalog <dir> [--cas <dir>] [--json]",
            )?;
            Ok(CatalogAction::Validate {
                catalog_dir,
                cas_dir,
                json,
            })
        }
        "query" => {
            let mut catalog_dir = PathBuf::from(DEFAULT_CATALOG_DIR);
            let mut query = CatalogQuery::default();
            let mut json = false;
            let mut i = 1;
            while i < rest.len() {
                match rest[i].as_str() {
                    "-h" | "--help" => return Ok(CatalogAction::Help),
                    "--catalog" => {
                        let v = rest.get(i + 1).ok_or("missing value for --catalog")?;
                        catalog_dir = PathBuf::from(v);
                        i += 2;
                    }
                    "--text" => {
                        let v = rest.get(i + 1).ok_or("missing value for --text")?;
                        query.text = Some(v.clone());
                        i += 2;
                    }
                    "--head-symbol" => {
                        let v = rest.get(i + 1).ok_or("missing value for --head-symbol")?;
                        query.head_symbol = Some(v.clone());
                        i += 2;
                    }
                    "--max-axioms" => {
                        let v = rest.get(i + 1).ok_or("missing value for --max-axioms")?;
                        let parsed = v.parse::<u32>().map_err(|_| {
                            format!("invalid --max-axioms `{v}` (expected non-negative integer)")
                        })?;
                        query.max_axioms = Some(parsed);
                        i += 2;
                    }
                    "--proof-scope" => {
                        let v = rest.get(i + 1).ok_or("missing value for --proof-scope")?;
                        let lower = v.trim().to_ascii_lowercase();
                        query.proof_scope = Some(CatalogProofScope::parse(&lower)?);
                        i += 2;
                    }
                    "--relationship" => {
                        let v = rest.get(i + 1).ok_or("missing value for --relationship")?;
                        query.relationship = Some(CatalogRelationshipFilter::parse(v)?);
                        i += 2;
                    }
                    "--status" => {
                        let v = rest.get(i + 1).ok_or("missing value for --status")?;
                        query.status = Some(CatalogStatusFilter::parse(v)?);
                        i += 2;
                    }
                    "--min-reuse" => {
                        let v = rest.get(i + 1).ok_or("missing value for --min-reuse")?;
                        let parsed = v.parse::<usize>().map_err(|_| {
                            format!("invalid --min-reuse `{v}` (expected non-negative integer)")
                        })?;
                        query.min_reuse = Some(parsed);
                        i += 2;
                    }
                    "--limit" => {
                        let v = rest.get(i + 1).ok_or("missing value for --limit")?;
                        let parsed = v.parse::<usize>().map_err(|_| {
                            format!("invalid --limit `{v}` (expected non-negative integer)")
                        })?;
                        query.limit = Some(parsed);
                        i += 2;
                    }
                    "--json" => {
                        json = true;
                        i += 1;
                    }
                    other => {
                        return Err(format!("unexpected argument `{other}` for catalog query"));
                    }
                }
            }
            Ok(CatalogAction::Query {
                catalog_dir,
                query,
                json,
            })
        }
        "show" => {
            let mut catalog_dir = PathBuf::from(DEFAULT_CATALOG_DIR);
            let mut name_or_hash: Option<String> = None;
            let mut json = false;
            let mut i = 1;
            while i < rest.len() {
                match rest[i].as_str() {
                    "-h" | "--help" => return Ok(CatalogAction::Help),
                    "--catalog" => {
                        let v = rest.get(i + 1).ok_or("missing value for --catalog")?;
                        catalog_dir = PathBuf::from(v);
                        i += 2;
                    }
                    "--json" => {
                        json = true;
                        i += 1;
                    }
                    other if other.starts_with('-') => {
                        return Err(format!("unexpected argument `{other}` for catalog show"));
                    }
                    other => {
                        if name_or_hash.is_some() {
                            return Err(format!(
                                "unexpected extra positional argument `{other}` for catalog show"
                            ));
                        }
                        name_or_hash = Some(other.to_owned());
                        i += 1;
                    }
                }
            }
            let name_or_hash = name_or_hash.ok_or(
                "usage: wrela catalog show <name-or-hash> [--catalog <dir>] [--json]",
            )?;
            Ok(CatalogAction::Show {
                catalog_dir,
                name_or_hash,
                json,
            })
        }
        "match" => Ok(CatalogAction::Match(parse_match_args(rest)?)),
        other => Err(format!(
            "unknown catalog subcommand `{other}` (expected sync|seed|queue|validate|query|show|match|--help)"
        )),
    }
}

pub fn execute_catalog_action(action: &CatalogAction) -> Result<String, String> {
    match action {
        CatalogAction::Help => Ok(CATALOG_HELP_TEXT.to_owned()),
        CatalogAction::Sync {
            cas_dir,
            out_path,
            digest_alg,
            check_only,
            admitted_commit,
            json,
        } => {
            let core = Core::replay(cas_dir)
                .map_err(|e| format!("failed to replay CAS {}: {e}", cas_dir.display()))?;
            let resolved_alg = match digest_alg {
                Some(alg) => *alg,
                None if *check_only => detect_mechanical_file_digest_alg(out_path)
                    .unwrap_or(CatalogDigestAlg::V1Sha256),
                // Retained at V1Sha256 when `--digest-alg` is omitted on Layer-1 `Core` CAS
                // so unmodifiable PR-45/46 CLI tests stay green until PR-50 retires Layer-1.
                None => CatalogDigestAlg::V1Sha256,
            };
            let report = sync_mechanical_catalog_with_alg(
                &core,
                out_path,
                *check_only,
                admitted_commit,
                resolved_alg,
            )?;
            if *json {
                let mut out = report.to_json();
                out.push('\n');
                Ok(out)
            } else {
                let mode = if report.check_only { "check" } else { "write" };
                Ok(format!(
                    "OK: catalog sync ({mode}) out={} alg={} rows={} entries={} deductive={} probabilistic={} changed={} digest={} sha256={}\n",
                    report.out_path.display(),
                    report.digest_alg,
                    report.row_count,
                    report.total_entries_scanned,
                    report.deductive_count,
                    report.probabilistic_count,
                    report.changed,
                    report.file_digest,
                    to_hex(&report.file_sha256),
                ))
            }
        }
        CatalogAction::Seed { cas_dir, json } => {
            let core = build_seeded_catalog_cas(cas_dir)?;
            if *json {
                let mut out = String::with_capacity(160);
                let _ = write!(out, r#"{{"schema_version":{},"cas_dir":"#, CATALOG_SCHEMA_VERSION);
                push_json_str(&mut out, &cas_dir.to_string_lossy());
                let _ = writeln!(
                    out,
                    r#","entries":{},"wasm_modules":{}}}"#,
                    core.entries().len(),
                    core.wasm_count()
                );
                Ok(out)
            } else {
                Ok(format!(
                    "OK: seeded catalog CAS {} (entries={}, wasm_modules={})\n",
                    cas_dir.display(),
                    core.entries().len(),
                    core.wasm_count(),
                ))
            }
        }
        CatalogAction::Queue {
            cas_dir,
            catalog_dir,
            digest_alg,
            limit,
            json,
        } => {
            let core = Core::replay(cas_dir)
                .map_err(|e| format!("failed to replay CAS {}: {e}", cas_dir.display()))?;
            let resolved_alg = match digest_alg {
                Some(alg) => *alg,
                None => detect_mechanical_file_digest_alg(&catalog_dir.join("mechanical.jsonl"))
                    .unwrap_or_default(),
            };
            let report = build_curation_queue_with_alg(&core, catalog_dir, *limit, resolved_alg)?;
            if *json {
                let mut out = report.to_json();
                out.push('\n');
                Ok(out)
            } else {
                Ok(report.to_text())
            }
        }
        CatalogAction::Validate {
            catalog_dir,
            cas_dir,
            json,
        } => {
            let core = match cas_dir {
                Some(dir) => Some(
                    Core::replay(dir)
                        .map_err(|e| format!("failed to replay CAS {}: {e}", dir.display()))?,
                ),
                None => None,
            };
            let report = validate_catalog(catalog_dir, core.as_ref())?;
            if report.ok {
                if *json {
                    Ok(format!("{}\n", report.to_json()))
                } else {
                    Ok(format!("{}\n", report.to_text()))
                }
            } else if *json {
                Err(report.to_json())
            } else {
                Err(report.to_text())
            }
        }
        CatalogAction::Query {
            catalog_dir,
            query,
            json,
        } => {
            let report = query_catalog(catalog_dir, query)?;
            if *json {
                let mut out = report.to_json();
                out.push('\n');
                Ok(out)
            } else {
                Ok(report.to_text())
            }
        }
        CatalogAction::Show {
            catalog_dir,
            name_or_hash,
            json,
        } => {
            let hit = show_catalog_entry(catalog_dir, name_or_hash)?;
            if *json {
                let mut out = hit.to_json();
                out.push('\n');
                Ok(out)
            } else {
                Ok(hit.to_text())
            }
        }
        CatalogAction::Match(args) => run_match_cli(args),
    }
}
