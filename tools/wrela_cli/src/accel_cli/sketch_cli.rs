#![forbid(unsafe_code)]

//! CLI handler for `wrela sketch --json` (Lock 2 §3.4).
//!
//! Zero-trust invariant: zero `--admit` flag; `--check` runs a dry-run on an
//! ephemeral in-memory `SeedCore` that is never persisted.

use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use archive_provers::holes::extract_goals;
use archive_provers::proof_sketch::{
    compile_sketch, parse_sketch_auto, LemmaOracle, SketchCtx, SketchFormat, SketchJsonReport,
};
use holw_core::seed::SeedCore;

use super::match_cli::load_or_build_unify_index;
use super::{load_sketch_ctx_from_cas, replay_v2_cas_into_seed};

#[derive(Debug, Clone)]
pub struct SketchArgs {
    pub help: bool,
    pub input_path: Option<PathBuf>,
    pub cas_dir: Option<PathBuf>,
    pub out_path: Option<PathBuf>,
    pub catalog_dir: Option<PathBuf>,
    pub check: bool,
    pub json: bool,
}

pub const SKETCH_HELP_TEXT: &str = "\
usage: wrela sketch <in.sketch|in.json> [--cas <dir>] --out <out.holb|out.hld2> [--catalog <dir>] [--check] [--json]

Compile a structured ProofSketch to pure .holb v2 (0 holes) or .hld2 (>=1 holes).
--check performs a dry-run verification via holw-seed (never persists or admits).
";

pub fn parse_sketch_args(rest: &[String]) -> Result<SketchArgs, String> {
    if rest.is_empty() || matches!(rest[0].as_str(), "-h" | "--help" | "help") {
        return Ok(SketchArgs {
            help: true,
            input_path: None,
            cas_dir: None,
            out_path: None,
            catalog_dir: None,
            check: false,
            json: false,
        });
    }
    let mut input_path: Option<PathBuf> = None;
    let mut cas_dir: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut catalog_dir: Option<PathBuf> = None;
    let mut check = false;
    let mut json = false;

    let mut i = 0;
    while i < rest.len() {
        match rest[i].as_str() {
            "-h" | "--help" => {
                return Ok(SketchArgs {
                    help: true,
                    input_path: None,
                    cas_dir: None,
                    out_path: None,
                    catalog_dir: None,
                    check: false,
                    json,
                });
            }
            "--admit" => {
                return Err(
                    "--admit is forbidden on wrela sketch (accelerators carry zero authority; use --check for dry-run verification)"
                        .to_string(),
                );
            }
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
            "--catalog" => {
                let v = rest.get(i + 1).ok_or("missing value for --catalog")?;
                catalog_dir = Some(PathBuf::from(v));
                i += 2;
            }
            "--check" => {
                check = true;
                i += 1;
            }
            "--json" => {
                json = true;
                i += 1;
            }
            other if !other.starts_with('-') && input_path.is_none() => {
                input_path = Some(PathBuf::from(other));
                i += 1;
            }
            other => return Err(format!("unexpected argument `{other}` for sketch")),
        }
    }

    let input_path = input_path.ok_or(
        "usage: wrela sketch <in.sketch|in.json> [--cas <dir>] --out <out.holb|out.hld2> [--catalog <dir>] [--check] [--json]",
    )?;
    let out_path = out_path.ok_or("missing required --out <out.holb|out.hld2>")?;

    Ok(SketchArgs {
        help: false,
        input_path: Some(input_path),
        cas_dir,
        out_path: Some(out_path),
        catalog_dir,
        check,
        json,
    })
}

pub fn run_sketch_cli(args: &SketchArgs) -> Result<(String, i32), String> {
    if args.help {
        return Ok((SKETCH_HELP_TEXT.to_string(), 0));
    }
    let start = Instant::now();
    let input_path = args.input_path.as_ref().ok_or("missing sketch input")?;
    let out_path = args.out_path.as_ref().ok_or("missing --out")?;
    let sketch_rel = input_path.to_string_lossy().replace('\\', "/");
    let out_rel = out_path.to_string_lossy().replace('\\', "/");

    let raw = fs::read_to_string(input_path)
        .map_err(|e| format!("failed to read {}: {e}", input_path.display()))?;
    let sketch = match parse_sketch_auto(&raw) {
        Ok(s) => s,
        Err(e) => {
            let rep = SketchJsonReport {
                ok: false,
                sketch_path: sketch_rel,
                out_path: out_rel,
                format: SketchFormat::Holb,
                steps_compiled: 0,
                emitted_ops: 0,
                hole_count: 0,
                out_blob_digest: None,
                concl: None,
                verified_by_seed: false,
                failing_step_index: e.failing_step_index,
                error: Some(e.to_string()),
                elapsed_ms: start.elapsed().as_millis() as u64,
            };
            let out = if args.json {
                format!("{}\n", rep.to_json())
            } else {
                format!("ERR: {e}\n")
            };
            return Ok((out, 1));
        }
    };

    let ctx = match &args.cas_dir {
        Some(cas) => load_sketch_ctx_from_cas(cas)?,
        None => SketchCtx::new(),
    };

    let oracle_owned = match &args.catalog_dir {
        Some(cat) => Some(load_or_build_unify_index(cat, args.cas_dir.as_deref(), false)?),
        None => None,
    };
    let oracle_ref: Option<&dyn LemmaOracle> = oracle_owned
        .as_ref()
        .map(|idx| idx as &dyn LemmaOracle);

    let compiled = match compile_sketch(&sketch, &ctx, oracle_ref) {
        Ok(out) => out,
        Err(e) => {
            let rep = SketchJsonReport {
                ok: false,
                sketch_path: sketch_rel,
                out_path: out_rel,
                format: SketchFormat::Holb,
                steps_compiled: 0,
                emitted_ops: 0,
                hole_count: 0,
                out_blob_digest: None,
                concl: None,
                verified_by_seed: false,
                failing_step_index: e.failing_step_index,
                error: Some(e.to_string()),
                elapsed_ms: start.elapsed().as_millis() as u64,
            };
            let out = if args.json {
                format!("{}\n", rep.to_json())
            } else {
                format!("ERR: {e}\n")
            };
            return Ok((out, 1));
        }
    };

    let mut verified_by_seed = false;
    if args.check {
        match compiled.format {
            SketchFormat::Holb => {
                let mut seed = match &args.cas_dir {
                    Some(cas) => replay_v2_cas_into_seed(cas)?.0,
                    None => {
                        SeedCore::spawn().map_err(|e| format!("failed to spawn holw-seed: {e}"))?
                    }
                };
                if let Err(e) = seed.admit_holb(&compiled.bytes) {
                    let _ = seed.close();
                    let rep = SketchJsonReport {
                        ok: false,
                        sketch_path: sketch_rel,
                        out_path: out_rel,
                        format: compiled.format,
                        steps_compiled: compiled.steps_compiled,
                        emitted_ops: compiled.emitted_ops,
                        hole_count: compiled.hole_count,
                        out_blob_digest: Some(compiled.out_blob_digest),
                        concl: Some(compiled.concl),
                        verified_by_seed: false,
                        failing_step_index: None,
                        error: Some(format!("holw-seed rejected compiled .holb: {e}")),
                        elapsed_ms: start.elapsed().as_millis() as u64,
                    };
                    let out = if args.json {
                        format!("{}\n", rep.to_json())
                    } else {
                        format!("ERR: holw-seed rejected compiled .holb: {e}\n")
                    };
                    return Ok((out, 1));
                }
                let _ = seed.close();
                verified_by_seed = true;
            }
            SketchFormat::Hld2 => {
                if let Err(e) = extract_goals(&compiled.bytes, &ctx.env) {
                    let rep = SketchJsonReport {
                        ok: false,
                        sketch_path: sketch_rel,
                        out_path: out_rel,
                        format: compiled.format,
                        steps_compiled: compiled.steps_compiled,
                        emitted_ops: compiled.emitted_ops,
                        hole_count: compiled.hole_count,
                        out_blob_digest: Some(compiled.out_blob_digest),
                        concl: Some(compiled.concl),
                        verified_by_seed: false,
                        failing_step_index: None,
                        error: Some(format!("draft skeleton check failed: {e}")),
                        elapsed_ms: start.elapsed().as_millis() as u64,
                    };
                    let out = if args.json {
                        format!("{}\n", rep.to_json())
                    } else {
                        format!("ERR: draft skeleton check failed: {e}\n")
                    };
                    return Ok((out, 1));
                }
            }
        }
    }

    if let Some(parent) = out_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
        }
    }
    fs::write(out_path, &compiled.bytes)
        .map_err(|e| format!("failed to write {}: {e}", out_path.display()))?;

    let rep = SketchJsonReport {
        ok: true,
        sketch_path: sketch_rel,
        out_path: out_rel,
        format: compiled.format,
        steps_compiled: compiled.steps_compiled,
        emitted_ops: compiled.emitted_ops,
        hole_count: compiled.hole_count,
        out_blob_digest: Some(compiled.out_blob_digest),
        concl: Some(compiled.concl),
        verified_by_seed,
        failing_step_index: None,
        error: None,
        elapsed_ms: start.elapsed().as_millis() as u64,
    };
    let out = if args.json {
        format!("{}\n", rep.to_json())
    } else {
        format!(
            "OK: sketch format={} steps={} ops={} holes={} verified_by_seed={} elapsed_ms={}\n",
            rep.format.as_str(),
            rep.steps_compiled,
            rep.emitted_ops,
            rep.hole_count,
            rep.verified_by_seed,
            rep.elapsed_ms
        )
    };
    Ok((out, 0))
}
