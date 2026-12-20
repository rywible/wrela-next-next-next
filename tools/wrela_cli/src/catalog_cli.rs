//! CLI handlers for `wrela catalog` subcommands (Stage 4 PR-44).

use std::fmt::Write as _;
use std::path::PathBuf;

use archive_discovery::{
    build_seeded_catalog_cas, push_json_str, sync_mechanical_catalog, CATALOG_SCHEMA_VERSION,
};
use holw_core::core::Core;
use holw_core::sha256::to_hex;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CatalogAction {
    Help,
    Sync {
        cas_dir: PathBuf,
        out_path: PathBuf,
        check_only: bool,
        admitted_commit: String,
        json: bool,
    },
    Seed {
        cas_dir: PathBuf,
        json: bool,
    },
}

pub const CATALOG_HELP_TEXT: &str = "\
usage: wrela catalog <subcommand> [options]

subcommands:
  sync  --cas <dir> --out <path> [--check] [--commit <sha>] [--json]
        Replay CAS read-only and generate (or --check) mechanical.jsonl.
  seed  --cas <dir> [--json]
        Initialize a clean CAS directory with deterministic seeded Wrela theories.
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
                "usage: wrela catalog sync --cas <dir> --out <path> [--check] [--commit <sha>] [--json]",
            )?;
            let out_path = out_path.ok_or(
                "usage: wrela catalog sync --cas <dir> --out <path> [--check] [--commit <sha>] [--json]",
            )?;
            Ok(CatalogAction::Sync {
                cas_dir,
                out_path,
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
        other => Err(format!(
            "unknown catalog subcommand `{other}` (expected sync|seed|--help)"
        )),
    }
}

pub fn execute_catalog_action(action: &CatalogAction) -> Result<String, String> {
    match action {
        CatalogAction::Help => Ok(CATALOG_HELP_TEXT.to_owned()),
        CatalogAction::Sync {
            cas_dir,
            out_path,
            check_only,
            admitted_commit,
            json,
        } => {
            let core = Core::replay(cas_dir)
                .map_err(|e| format!("failed to replay CAS {}: {e}", cas_dir.display()))?;
            let report = sync_mechanical_catalog(&core, out_path, *check_only, admitted_commit)?;
            if *json {
                let mut out = report.to_json();
                out.push('\n');
                Ok(out)
            } else {
                let mode = if report.check_only { "check" } else { "write" };
                Ok(format!(
                    "OK: catalog sync ({mode}) out={} rows={} entries={} deductive={} probabilistic={} changed={} sha256={}\n",
                    report.out_path.display(),
                    report.row_count,
                    report.total_entries_scanned,
                    report.deductive_count,
                    report.probabilistic_count,
                    report.changed,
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
    }
}
