#![forbid(unsafe_code)]

//! CLI handlers for `wrela goals` and `wrela stitch` (Lock 2 §3.2).
//!
//! This is the CLI layer joining `archive-provers` (`holes`) with
//! `archive-discovery` (`unify_index`) and dry-run `holw_core::seed::SeedCore`.

use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use archive_discovery::unify_index::MatchMode;
use archive_provers::holes::{
    extract_goals, hv2_hld2, stitch_draft, CatalogMatchBrief, GoalsReport, HoleEnv,
    StitchJsonReport, HOLES_SCHEMA_VERSION,
};
use holw_core::seed::SeedCore;
use holw_sdk::v2::{bytes_to_hex, hv2_holb, ALLOWED_AXIOMS_V2, Digest128};

use super::match_cli::load_or_build_unify_index;
use super::{load_sketch_ctx_from_cas, replay_v2_cas_into_seed};

#[derive(Debug, Clone)]
pub struct GoalsArgs {
    pub help: bool,
    pub draft_path: Option<PathBuf>,
    pub cas_dir: Option<PathBuf>,
    pub catalog_dir: Option<PathBuf>,
    pub json: bool,
}

#[derive(Debug, Clone)]
pub struct StitchArgs {
    pub help: bool,
    pub draft_path: Option<PathBuf>,
    pub fills: Vec<(u32, PathBuf)>,
    pub out_path: Option<PathBuf>,
    pub check_fragment: Option<PathBuf>,
    pub cas_dir: Option<PathBuf>,
    pub check: bool,
    pub json: bool,
}

pub const GOALS_HELP_TEXT: &str = "\
usage: wrela goals <draft.hld2> [--cas <dir>] [--catalog <dir>] [--json]

Replay non-hole steps of a .hld2 proof draft and emit each hole's canonical
goal, required curried-imp fragment goal, and optional top catalog matches.
";

pub const STITCH_HELP_TEXT: &str = "\
usage: wrela stitch --draft <draft.hld2> --fill <id>=<frag.holb> ... --out <out.holb> [--cas <dir>] [--check] [--json]
       wrela stitch --check-fragment <frag.holb> [--cas <dir>] [--json]

Deterministically splice closed .holb v2 fragments into a .hld2 draft and
optionally dry-run verify the stitched .holb via holw-seed (never persisted).
";

pub fn parse_goals_args(rest: &[String]) -> Result<GoalsArgs, String> {
    if rest.is_empty() || matches!(rest[0].as_str(), "-h" | "--help" | "help") {
        return Ok(GoalsArgs {
            help: true,
            draft_path: None,
            cas_dir: None,
            catalog_dir: None,
            json: false,
        });
    }
    let mut draft_path: Option<PathBuf> = None;
    let mut cas_dir: Option<PathBuf> = None;
    let mut catalog_dir: Option<PathBuf> = None;
    let mut json = false;
    let mut i = 0;
    while i < rest.len() {
        match rest[i].as_str() {
            "-h" | "--help" => {
                return Ok(GoalsArgs {
                    help: true,
                    draft_path: None,
                    cas_dir: None,
                    catalog_dir: None,
                    json,
                });
            }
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
            "--json" => {
                json = true;
                i += 1;
            }
            other if !other.starts_with('-') && draft_path.is_none() => {
                draft_path = Some(PathBuf::from(other));
                i += 1;
            }
            other => return Err(format!("unexpected argument `{other}` for goals")),
        }
    }
    let draft_path = draft_path.ok_or("usage: wrela goals <draft.hld2> [--cas <dir>] [--catalog <dir>] [--json]")?;
    Ok(GoalsArgs {
        help: false,
        draft_path: Some(draft_path),
        cas_dir,
        catalog_dir,
        json,
    })
}

pub fn parse_stitch_args(rest: &[String]) -> Result<StitchArgs, String> {
    if rest.is_empty() || matches!(rest[0].as_str(), "-h" | "--help" | "help") {
        return Ok(StitchArgs {
            help: true,
            draft_path: None,
            fills: Vec::new(),
            out_path: None,
            check_fragment: None,
            cas_dir: None,
            check: false,
            json: false,
        });
    }
    let mut draft_path: Option<PathBuf> = None;
    let mut fills: Vec<(u32, PathBuf)> = Vec::new();
    let mut out_path: Option<PathBuf> = None;
    let mut check_fragment: Option<PathBuf> = None;
    let mut cas_dir: Option<PathBuf> = None;
    let mut check = false;
    let mut json = false;

    let mut i = 0;
    while i < rest.len() {
        match rest[i].as_str() {
            "-h" | "--help" => {
                return Ok(StitchArgs {
                    help: true,
                    draft_path: None,
                    fills: Vec::new(),
                    out_path: None,
                    check_fragment: None,
                    cas_dir: None,
                    check: false,
                    json,
                });
            }
            "--draft" => {
                let v = rest.get(i + 1).ok_or("missing value for --draft")?;
                draft_path = Some(PathBuf::from(v));
                i += 2;
            }
            "--fill" => {
                let v = rest.get(i + 1).ok_or("missing value for --fill")?;
                let (id_s, path_s) = v
                    .split_once('=')
                    .ok_or_else(|| format!("--fill expects <id>=<path>, got `{v}`"))?;
                let id = id_s
                    .parse::<u32>()
                    .map_err(|_| format!("invalid hole id `{id_s}` in --fill"))?;
                fills.push((id, PathBuf::from(path_s)));
                i += 2;
            }
            "--out" => {
                let v = rest.get(i + 1).ok_or("missing value for --out")?;
                out_path = Some(PathBuf::from(v));
                i += 2;
            }
            "--check-fragment" => {
                let v = rest.get(i + 1).ok_or("missing value for --check-fragment")?;
                check_fragment = Some(PathBuf::from(v));
                i += 2;
            }
            "--cas" => {
                let v = rest.get(i + 1).ok_or("missing value for --cas")?;
                cas_dir = Some(PathBuf::from(v));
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
            other => return Err(format!("unexpected argument `{other}` for stitch")),
        }
    }

    if check_fragment.is_none() && (draft_path.is_none() || out_path.is_none()) {
        return Err(
            "usage: wrela stitch --draft <draft.hld2> --fill <id>=<frag.holb> ... --out <out.holb> [--cas <dir>] [--check] [--json]"
                .to_string(),
        );
    }

    Ok(StitchArgs {
        help: false,
        draft_path,
        fills,
        out_path,
        check_fragment,
        cas_dir,
        check,
        json,
    })
}

pub fn run_goals_cli(args: &GoalsArgs) -> Result<(String, i32), String> {
    if args.help {
        return Ok((GOALS_HELP_TEXT.to_string(), 0));
    }
    let start = Instant::now();
    let draft_path = args.draft_path.as_ref().ok_or("missing draft path")?;
    let bytes = fs::read(draft_path)
        .map_err(|e| format!("failed to read {}: {e}", draft_path.display()))?;
    let env = match &args.cas_dir {
        Some(cas) => load_sketch_ctx_from_cas(cas)?.env,
        None => HoleEnv::new(),
    };

    let mut report = match extract_goals(&bytes, &env) {
        Ok(rep) => rep,
        Err(e) => {
            let err_rep = GoalsReport {
                schema_version: HOLES_SCHEMA_VERSION,
                draft_digest: hv2_hld2(&bytes),
                skeleton_valid: false,
                total_ops: 0,
                top_goal: None,
                holes: Vec::new(),
                error: Some(e.to_string()),
                elapsed_ms: start.elapsed().as_millis() as u64,
            };
            let out = if args.json {
                format!("{}\n", err_rep.to_json())
            } else {
                format!("ERR: {e}\n")
            };
            return Ok((out, 1));
        }
    };

    // Enrich holes with top catalog matches if `--catalog` is provided.
    if let Some(catalog_dir) = &args.catalog_dir {
        if let Ok(index) = load_or_build_unify_index(catalog_dir, args.cas_dir.as_deref(), false) {
            for hole in &mut report.holes {
                let hits = index.query(&hole.concl, MatchMode::All, ALLOWED_AXIOMS_V2, 5);
                hole.top_catalog_matches = hits
                    .into_iter()
                    .map(|h| CatalogMatchBrief {
                        thm_hash: bytes_to_hex(&h.thm_hash),
                        kind: h.kind.as_str().to_string(),
                    })
                    .collect();
            }
        }
    }

    report.elapsed_ms = start.elapsed().as_millis() as u64;
    let out = if args.json {
        format!("{}\n", report.to_json())
    } else {
        format!(
            "OK: goals holes={} total_ops={} elapsed_ms={}\n",
            report.holes.len(),
            report.total_ops,
            report.elapsed_ms
        )
    };
    Ok((out, 0))
}

fn dry_run_verify_holb(holb_bytes: &[u8], cas_dir: Option<&PathBuf>) -> Result<Digest128, String> {
    let mut seed = match cas_dir {
        Some(cas) => replay_v2_cas_into_seed(cas)?.0,
        None => SeedCore::spawn().map_err(|e| format!("failed to spawn holw-seed: {e}"))?,
    };
    let (thm_hash, _) = seed
        .admit_holb(holb_bytes)
        .map_err(|e| format!("holw-seed rejected .holb: {e}"))?;
    let _ = seed.close();
    Ok(Digest128(thm_hash))
}

pub fn run_stitch_cli(args: &StitchArgs) -> Result<(String, i32), String> {
    if args.help {
        return Ok((STITCH_HELP_TEXT.to_string(), 0));
    }
    let start = Instant::now();

    // Standalone fragment dry-run verification mode: `wrela stitch --check-fragment <frag.holb>`
    if let Some(frag_path) = &args.check_fragment {
        let frag_bytes = fs::read(frag_path)
            .map_err(|e| format!("failed to read {}: {e}", frag_path.display()))?;
        let blob_digest = hv2_holb(&frag_bytes);
        let check_res = dry_run_verify_holb(&frag_bytes, args.cas_dir.as_ref());
        let (ok, thm_digest, err) = match check_res {
            Ok(d) => (true, Some(d), None),
            Err(e) => (false, None, Some(e)),
        };
        let rep = StitchJsonReport {
            ok,
            draft_digest: Digest128::ZERO,
            out_path: frag_path.to_string_lossy().replace('\\', "/"),
            holes_filled: 0,
            holes_remaining: 0,
            total_ops: 0,
            out_blob_digest: Some(blob_digest),
            out_thm_digest: thm_digest,
            verified_by_seed: ok,
            error: err,
            elapsed_ms: start.elapsed().as_millis() as u64,
        };
        let out = if args.json {
            format!("{}\n", rep.to_json())
        } else if ok {
            format!("OK: fragment verified by holw-seed ({} ms)\n", rep.elapsed_ms)
        } else {
            format!("ERR: {}\n", rep.error.as_deref().unwrap_or("verify failed"))
        };
        return Ok((out, if ok { 0 } else { 1 }));
    }

    let draft_path = args.draft_path.as_ref().ok_or("missing --draft")?;
    let out_path = args.out_path.as_ref().ok_or("missing --out")?;
    let out_rel = out_path.to_string_lossy().replace('\\', "/");

    let draft_bytes = fs::read(draft_path)
        .map_err(|e| format!("failed to read {}: {e}", draft_path.display()))?;
    let draft_digest = hv2_hld2(&draft_bytes);
    let env = match &args.cas_dir {
        Some(cas) => load_sketch_ctx_from_cas(cas)?.env,
        None => HoleEnv::new(),
    };

    let mut fills = Vec::with_capacity(args.fills.len());
    for (id, p) in &args.fills {
        let fb = fs::read(p)
            .map_err(|e| format!("failed to read fragment {} for hole {id}: {e}", p.display()))?;
        fills.push((*id, fb));
    }

    let stitched = match stitch_draft(&draft_bytes, &fills, &env) {
        Ok(res) => res,
        Err(e) => {
            let rep = StitchJsonReport {
                ok: false,
                draft_digest,
                out_path: out_rel,
                holes_filled: 0,
                holes_remaining: 0,
                total_ops: 0,
                out_blob_digest: None,
                out_thm_digest: None,
                verified_by_seed: false,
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
        match dry_run_verify_holb(&stitched.holb_bytes, args.cas_dir.as_ref()) {
            Ok(seed_thm) => {
                if seed_thm != stitched.out_thm_digest {
                    let rep = StitchJsonReport {
                        ok: false,
                        draft_digest,
                        out_path: out_rel,
                        holes_filled: stitched.holes_filled,
                        holes_remaining: 0,
                        total_ops: stitched.total_ops,
                        out_blob_digest: Some(stitched.out_blob_digest),
                        out_thm_digest: Some(seed_thm),
                        verified_by_seed: false,
                        error: Some("seed theorem digest mismatch".to_string()),
                        elapsed_ms: start.elapsed().as_millis() as u64,
                    };
                    let out = if args.json {
                        format!("{}\n", rep.to_json())
                    } else {
                        "ERR: seed theorem digest mismatch\n".to_string()
                    };
                    return Ok((out, 1));
                }
                verified_by_seed = true;
            }
            Err(e) => {
                let rep = StitchJsonReport {
                    ok: false,
                    draft_digest,
                    out_path: out_rel,
                    holes_filled: stitched.holes_filled,
                    holes_remaining: 0,
                    total_ops: stitched.total_ops,
                    out_blob_digest: Some(stitched.out_blob_digest),
                    out_thm_digest: Some(stitched.out_thm_digest),
                    verified_by_seed: false,
                    error: Some(e.clone()),
                    elapsed_ms: start.elapsed().as_millis() as u64,
                };
                let out = if args.json {
                    format!("{}\n", rep.to_json())
                } else {
                    format!("ERR: {e}\n")
                };
                return Ok((out, 1));
            }
        }
    }

    if let Some(parent) = out_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
        }
    }
    fs::write(out_path, &stitched.holb_bytes)
        .map_err(|e| format!("failed to write {}: {e}", out_path.display()))?;

    let rep = StitchJsonReport {
        ok: true,
        draft_digest: stitched.draft_digest,
        out_path: out_rel,
        holes_filled: stitched.holes_filled,
        holes_remaining: stitched.holes_remaining,
        total_ops: stitched.total_ops,
        out_blob_digest: Some(stitched.out_blob_digest),
        out_thm_digest: Some(stitched.out_thm_digest),
        verified_by_seed,
        error: None,
        elapsed_ms: start.elapsed().as_millis() as u64,
    };
    let out = if args.json {
        format!("{}\n", rep.to_json())
    } else {
        format!(
            "OK: stitched holes={} total_ops={} verified_by_seed={} elapsed_ms={}\n",
            rep.holes_filled, rep.total_ops, rep.verified_by_seed, rep.elapsed_ms
        )
    };
    Ok((out, 0))
}
