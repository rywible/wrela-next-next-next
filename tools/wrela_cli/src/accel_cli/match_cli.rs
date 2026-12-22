#![forbid(unsafe_code)]

//! CLI handler for `wrela catalog match --goal --json` (Lock 2 §3.3).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use archive_discovery::catalog::{load_curated_cards, parse_mechanical_jsonl};
use archive_discovery::unify_index::{
    compute_index_key, decode_uix2, save_uix2_atomic, uix2_cache_path, MatchJsonReport, MatchMode,
    UnifyEntry, UnifyIndex,
};
use archive_provers::proof_sketch::parse_v2_term_sexp;
use holw_sdk::v2::{
    parse_hol_v2, sha512, Digest128, HolV2Form, ALLOWED_AXIOMS_V2, LEDGER_KIND_CHK,
    LEDGER_KIND_HOLB,
};

use super::{read_v2_ledger_tip, replay_v2_cas_into_seed};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchArgs {
    pub goal: String,
    pub catalog_dir: PathBuf,
    pub cas_dir: Option<PathBuf>,
    pub mode: MatchMode,
    pub max_axioms: u32,
    pub limit: usize,
    pub rebuild_index: bool,
    pub json: bool,
}

pub fn parse_match_args(rest: &[String]) -> Result<MatchArgs, String> {
    let mut goal: Option<String> = None;
    let mut catalog_dir = PathBuf::from("archive/catalog");
    let mut cas_dir: Option<PathBuf> = None;
    let mut mode = MatchMode::All;
    let mut max_axioms = ALLOWED_AXIOMS_V2;
    let mut limit = 10usize;
    let mut rebuild_index = false;
    let mut json = false;

    let mut i = 1;
    while i < rest.len() {
        match rest[i].as_str() {
            "--goal" => {
                let v = rest.get(i + 1).ok_or("missing value for --goal")?;
                goal = Some(v.clone());
                i += 2;
            }
            "--catalog" => {
                let v = rest.get(i + 1).ok_or("missing value for --catalog")?;
                catalog_dir = PathBuf::from(v);
                i += 2;
            }
            "--cas" => {
                let v = rest.get(i + 1).ok_or("missing value for --cas")?;
                cas_dir = Some(PathBuf::from(v));
                i += 2;
            }
            "--mode" => {
                let v = rest.get(i + 1).ok_or("missing value for --mode")?;
                mode = MatchMode::parse(v).map_err(|e| e.to_string())?;
                i += 2;
            }
            "--max-axioms" => {
                let v = rest.get(i + 1).ok_or("missing value for --max-axioms")?;
                max_axioms = v
                    .parse::<u32>()
                    .map_err(|_| format!("invalid --max-axioms `{v}`"))?;
                i += 2;
            }
            "--limit" => {
                let v = rest.get(i + 1).ok_or("missing value for --limit")?;
                limit = v
                    .parse::<usize>()
                    .map_err(|_| format!("invalid --limit `{v}`"))?;
                i += 2;
            }
            "--rebuild-index" => {
                rebuild_index = true;
                i += 1;
            }
            "--json" => {
                json = true;
                i += 1;
            }
            other => return Err(format!("unexpected argument `{other}` for catalog match")),
        }
    }

    let goal = goal.ok_or(
        "usage: wrela catalog match --goal <sexp|@file> [--catalog archive/catalog] [--cas D] [--mode all|exact|instance|rewrite|backchain] [--max-axioms 7] [--limit 10] [--rebuild-index] --json",
    )?;

    Ok(MatchArgs {
        goal,
        catalog_dir,
        cas_dir,
        mode,
        max_axioms,
        limit,
        rebuild_index,
        json,
    })
}

fn load_curated_name_map(catalog_dir: &Path) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    if let Ok(cards) = load_curated_cards(catalog_dir) {
        for (_, _, card) in cards {
            map.insert(card.thm_hash, card.canonical_name);
        }
    }
    map
}

/// Load warm `UIX2` cache when fresh, or rebuild from CAS (`THM_CANON` via `SeedCore`)
/// plus `mechanical.jsonl` metadata and persist atomically under `<cas>/v2/unify/`.
pub fn load_or_build_unify_index(
    catalog_dir: &Path,
    cas_dir: Option<&Path>,
    rebuild_index: bool,
) -> Result<UnifyIndex, String> {
    let curated_names = load_curated_name_map(catalog_dir);
    let mech_path = catalog_dir.join("mechanical.jsonl");
    let mech_bytes = fs::read(&mech_path).unwrap_or_default();
    let mech_sha512 = sha512(&mech_bytes);

    let ledger_tip = match cas_dir {
        Some(cas) => read_v2_ledger_tip(cas)?,
        None => Digest128::ZERO,
    };

    if let Some(cas) = cas_dir {
        let cache_path = uix2_cache_path(cas, &ledger_tip);
        if !rebuild_index && cache_path.is_file() {
            if let Ok(raw) = fs::read(&cache_path) {
                if let Ok(dec) = decode_uix2(&raw) {
                    if dec.ledger_tip == ledger_tip && dec.mech_sha512 == mech_sha512 {
                        return UnifyIndex::from_uix2_bytes(&raw, &curated_names)
                            .map_err(|e| e.to_string());
                    }
                }
            }
        }
    }

    // Parse optional mechanical.jsonl metadata map (`thm_hash_hex -> (entry_id, axioms, reuse)`).
    let mut meta_by_hex: BTreeMap<String, (u64, u32, u32)> = BTreeMap::new();
    if !mech_bytes.is_empty() {
        if let Ok(mech_str) = std::str::from_utf8(&mech_bytes) {
            if let Ok(rows) = parse_mechanical_jsonl(mech_str) {
                for r in rows {
                    meta_by_hex.insert(
                        r.thm_hash_hex,
                        (r.entry_id, r.used_axioms, r.reuse_count as u32),
                    );
                }
            }
        }
    }

    let mut entries: Vec<UnifyEntry> = Vec::new();
    if let Some(cas) = cas_dir {
        let (mut seed, actual_tip, ledger_entries) = replay_v2_cas_into_seed(cas)?;
        let mut seen: BTreeMap<[u8; 128], ()> = BTreeMap::new();
        for (rec, _) in &ledger_entries {
            if rec.kind != LEDGER_KIND_HOLB && rec.kind != LEDGER_KIND_CHK {
                continue;
            }
            if seen.contains_key(&rec.result_digest.0) {
                continue;
            }
            if let Ok((axioms, canon)) = seed.thm_canon(&rec.result_digest.0) {
                let hex = rec.result_digest.to_hex();
                let (entry_id, meta_axioms, reuse_count) = meta_by_hex
                    .get(&hex)
                    .copied()
                    .unwrap_or((rec.entry_id, axioms, 0));
                let canonical_name = curated_names.get(&hex).cloned();
                entries.push(UnifyEntry {
                    thm: rec.result_digest.0,
                    used_axioms: meta_axioms.min(axioms).max(axioms),
                    reuse_count,
                    entry_id,
                    canon,
                    canonical_name,
                });
                seen.insert(rec.result_digest.0, ());
            }
        }
        let _ = seed.close();
        let cache_path = uix2_cache_path(cas, &actual_tip);
        let _ = save_uix2_atomic(&cache_path, &actual_tip, &mech_sha512, &entries);
        let index_key = compute_index_key(&actual_tip, &mech_sha512);
        return UnifyIndex::build(&entries, index_key).map_err(|e| e.to_string());
    }

    let index_key = compute_index_key(&ledger_tip, &mech_sha512);
    UnifyIndex::build(&entries, index_key).map_err(|e| e.to_string())
}

fn load_goal_arg(spec: &str) -> Result<archive_provers::holes::HTerm, String> {
    if let Some(path) = spec.strip_prefix('@') {
        let raw = fs::read_to_string(path).map_err(|e| format!("failed to read {path}: {e}"))?;
        if let Ok(hol_file) = parse_hol_v2(&raw, false) {
            for f in hol_file.forms.iter().rev() {
                if let HolV2Form::Formula { term, .. } = f {
                    return Ok(term.clone());
                }
            }
        }
        parse_v2_term_sexp(&raw).map_err(|e| format!("failed to parse goal from {path}: {e}"))
    } else {
        parse_v2_term_sexp(spec).map_err(|e| format!("failed to parse --goal S-expr: {e}"))
    }
}

pub fn run_match_cli(args: &MatchArgs) -> Result<String, String> {
    let start = Instant::now();
    let goal = load_goal_arg(&args.goal)?;
    let index = load_or_build_unify_index(
        &args.catalog_dir,
        args.cas_dir.as_deref(),
        args.rebuild_index,
    )?;
    let hits = index.query(&goal, args.mode, args.max_axioms, args.limit);
    let rep = MatchJsonReport {
        goal,
        corpus_size: index.corpus_size(),
        index_key: index.index_key().to_string(),
        hits,
        error: None,
        elapsed_ms: start.elapsed().as_millis() as u64,
    };
    if args.json {
        Ok(format!("{}\n", rep.to_json()))
    } else {
        Ok(format!(
            "OK: catalog match corpus={} hits={} elapsed_ms={}\n",
            rep.corpus_size,
            rep.hits.len(),
            rep.elapsed_ms
        ))
    }
}
