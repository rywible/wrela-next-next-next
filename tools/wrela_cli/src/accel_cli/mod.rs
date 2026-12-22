#![forbid(unsafe_code)]

//! CLI subcommands for Stage 5 M1 (`PR-53b`) proof accelerators:
//! - `wrela falsify`
//! - `wrela goals`
//! - `wrela stitch`
//! - `wrela catalog match`
//! - `wrela sketch`

pub mod falsify_cli;
pub mod holes_cli;
pub mod match_cli;
pub mod sketch_cli;

use std::fs;
use std::path::Path;

use archive_provers::holes::decode_canon_term;
use archive_provers::proof_sketch::SketchCtx;
use holw_core::seed::SeedCore;
use holw_sdk::v2::{
    decode_holb_v2, hash_v2_thm, hv2_ledger, Digest128, V2LedgerRecord, V2ProofOp, V2Record,
    V2Term, V2Type, LEDGER_KIND_CHK, LEDGER_KIND_HOLB, LEDGER_KIND_REG, LEDGER_RECORD_BYTES,
};

#[derive(Debug, Clone)]
pub enum AccelCommand {
    Falsify(falsify_cli::FalsifyArgs),
    Goals(holes_cli::GoalsArgs),
    Stitch(holes_cli::StitchArgs),
    Sketch(sketch_cli::SketchArgs),
}

pub fn execute_accel_command_with_status(cmd: &AccelCommand) -> Result<(String, i32), String> {
    match cmd {
        AccelCommand::Falsify(args) => falsify_cli::run_falsify_cli(args),
        AccelCommand::Goals(args) => holes_cli::run_goals_cli(args),
        AccelCommand::Stitch(args) => holes_cli::run_stitch_cli(args),
        AccelCommand::Sketch(args) => sketch_cli::run_sketch_cli(args),
    }
}

pub(crate) type ReplayedV2Cas = (SeedCore, Digest128, Vec<(V2LedgerRecord, Vec<u8>)>);

/// Replay `<cas>/v2/ledger.bin` into a fresh in-memory `SeedCore` (never persists!)
/// and return `(seed, ledger_tip, replayed_entries)`.
pub(crate) fn replay_v2_cas_into_seed(cas_dir: &Path) -> Result<ReplayedV2Cas, String> {
    let mut seed = SeedCore::spawn().map_err(|e| format!("failed to spawn holw-seed: {e}"))?;
    let ledger_path = cas_dir.join("v2").join("ledger.bin");
    if !ledger_path.is_file() {
        return Ok((seed, Digest128::ZERO, Vec::new()));
    }
    let raw = fs::read(&ledger_path)
        .map_err(|e| format!("failed to read {}: {e}", ledger_path.display()))?;
    if !raw.len().is_multiple_of(LEDGER_RECORD_BYTES) {
        return Err(format!(
            "corrupt v2 ledger length {} in {}",
            raw.len(),
            ledger_path.display()
        ));
    }
    let mut entries = Vec::with_capacity(raw.len() / LEDGER_RECORD_BYTES);
    let mut tip = Digest128::ZERO;
    for chunk in raw.as_chunks::<LEDGER_RECORD_BYTES>().0 {
        let rec = V2LedgerRecord::decode(chunk)
            .map_err(|e| format!("failed to decode v2 ledger record: {e}"))?;
        let ext = match rec.kind {
            LEDGER_KIND_HOLB => "holb",
            LEDGER_KIND_REG => "reg",
            LEDGER_KIND_CHK => "chk",
            other => return Err(format!("unknown v2 ledger kind {other}")),
        };
        let blob_path = cas_dir.join(rec.blob_digest.cas_rel_path(ext));
        let blob = fs::read(&blob_path)
            .map_err(|e| format!("missing v2 CAS blob {}: {e}", blob_path.display()))?;
        seed.replay_record(chunk, &blob)
            .map_err(|e| format!("holw-seed replay failed at entry {}: {e}", rec.entry_id))?;
        tip = hv2_ledger(&tip, chunk);
        entries.push((rec, blob));
    }
    Ok((seed, tip, entries))
}

/// Read the current v2 ledger tip without spawning `holw-seed`.
pub(crate) fn read_v2_ledger_tip(cas_dir: &Path) -> Result<Digest128, String> {
    let ledger_path = cas_dir.join("v2").join("ledger.bin");
    if !ledger_path.is_file() {
        return Ok(Digest128::ZERO);
    }
    let raw = fs::read(&ledger_path)
        .map_err(|e| format!("failed to read {}: {e}", ledger_path.display()))?;
    if !raw.len().is_multiple_of(LEDGER_RECORD_BYTES) {
        return Err(format!("corrupt v2 ledger length {}", raw.len()));
    }
    let mut tip = Digest128::ZERO;
    for chunk in raw.as_chunks::<LEDGER_RECORD_BYTES>().0 {
        tip = hv2_ledger(&tip, chunk);
    }
    Ok(tip)
}

/// Build a `SketchCtx` (containing `HoleEnv` + `const_defs`) from a v2 CAS via `SeedCore`.
pub(crate) fn load_sketch_ctx_from_cas(cas_dir: &Path) -> Result<SketchCtx, String> {
    let mut ctx = SketchCtx::new();
    let ledger_path = cas_dir.join("v2").join("ledger.bin");
    if !ledger_path.is_file() {
        return Ok(ctx);
    }
    let (mut seed, _, entries) = replay_v2_cas_into_seed(cas_dir)?;
    for (rec, blob) in &entries {
        if rec.kind == LEDGER_KIND_HOLB || rec.kind == LEDGER_KIND_CHK {
            if let Ok((_, canon)) = seed.thm_canon(&rec.result_digest.0) {
                if let Ok(tm) = decode_canon_term(&canon) {
                    ctx.env.thms.insert(rec.result_digest.0, tm);
                }
            }
        }
        if rec.kind == LEDGER_KIND_HOLB {
            if let Ok(holb) = decode_holb_v2(blob) {
                extract_defs_from_holb(&holb.records, &mut ctx, &mut seed);
            }
        }
    }
    let _ = seed.close();
    Ok(ctx)
}

fn extract_defs_from_holb(records: &[V2Record], ctx: &mut SketchCtx, seed: &mut SeedCore) {
    let mut types: Vec<V2Type> = Vec::new();
    let mut terms: Vec<V2Term> = Vec::new();
    for rec in records {
        match rec {
            V2Record::TyVar { var_id } => types.push(V2Type::Var(*var_id)),
            V2Record::TyApp { ctor_ext, args } => {
                let v: Vec<V2Type> = args
                    .iter()
                    .filter_map(|&a| types.get(a as usize).cloned())
                    .collect();
                types.push(V2Type::App(*ctor_ext, v));
            }
            V2Record::TmBVar { idx, ty_idx } => {
                if let Some(ty) = types.get(*ty_idx as usize).cloned() {
                    terms.push(V2Term::BVar(*idx, ty));
                }
            }
            V2Record::TmFVar { id, ty_idx } => {
                if let Some(ty) = types.get(*ty_idx as usize).cloned() {
                    terms.push(V2Term::FVar(*id, ty));
                }
            }
            V2Record::TmConst { const_ext, ty_args } => {
                let v: Vec<V2Type> = ty_args
                    .iter()
                    .filter_map(|&a| types.get(a as usize).cloned())
                    .collect();
                terms.push(V2Term::Const(*const_ext, v));
            }
            V2Record::TmApp { fn_idx, arg_idx } => {
                if let (Some(f), Some(a)) = (
                    terms.get(*fn_idx as usize).cloned(),
                    terms.get(*arg_idx as usize).cloned(),
                ) {
                    terms.push(V2Term::app(f, a));
                }
            }
            V2Record::TmAbs {
                dom_ty_idx,
                body_tm_idx,
            } => {
                if let (Some(d), Some(b)) = (
                    types.get(*dom_ty_idx as usize).cloned(),
                    terms.get(*body_tm_idx as usize).cloned(),
                ) {
                    terms.push(V2Term::abs(d, b));
                }
            }
            V2Record::Op(V2ProofOp::DefConst {
                ext_id,
                arity,
                rhs,
            }) => {
                if let Some(rhs_tm) = terms.get(*rhs as usize).cloned() {
                    if let Ok(rhs_ty) = ctx.env.infer_type(&rhs_tm) {
                        ctx.env.const_sigs.insert(*ext_id, (*arity, rhs_ty.clone()));
                        let ty_args: Vec<V2Type> = (0..*arity).map(V2Type::Var).collect();
                        let def_concl =
                            V2Term::eq_typed(rhs_ty, V2Term::Const(*ext_id, ty_args), rhs_tm);
                        if let Ok(d) = hash_v2_thm(&def_concl) {
                            if seed.has_thm(&d.0).unwrap_or(false) {
                                ctx.env.thms.insert(d.0, def_concl);
                                ctx.const_defs.insert(*ext_id, d.0);
                            }
                        }
                    }
                }
            }
            V2Record::Op(V2ProofOp::DefType {
                ty_ext,
                arity,
                abs_ext,
                rep_ext,
                ..
            }) => {
                ctx.env.ctor_arities.insert(*ty_ext, *arity);
                let _ = (abs_ext, rep_ext);
            }
            V2Record::Op(_) => {}
        }
    }
}
