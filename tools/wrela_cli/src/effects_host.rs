//! Thin host effect runner and CAS deploy/replay integration for PR-40
//! (`DurableStore` and `Renderer`).
//!
//! All host I/O (temporary WAL file persistence, `sync_data`, simulated crash
//! recovery, and zero-copy framebuffer byte inspection) lives strictly HERE
//! outside `core/` and outside `DetWasm`.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs::{self, OpenOptions};
use std::io::Write as _;
use std::path::Path;

use archive_policy::{
    admit_effects_theory, verify_dirty_rect_framebuffer, verify_durable_before_reply_trace,
    verify_effect_obligation, verify_exact_effect_trace, DirtyRectPresentEffect,
    DurableTraceInputEvent, DurableWalEffect, EffectEquivPolicy, EffectObligationSpec,
    EffectRecord, EffectsTheoryHashes, VerifiedEffectObligation, WasmAbi,
    C_DURABLE_STORE_EXACT_SPEC, C_DURABLE_STORE_QUOTIENT_SPEC, C_RENDERER_DIRTY_RECT_SPEC,
    C_RENDERER_EXACT_SPEC,
};
use holw_sdk::core::Core;
use holw_sdk::relation::{Relationship, ALLOWED_FOUNDATIONAL_AXIOMS};
use holw_sdk::sha256::{sha256, to_hex, Hash};
use holw_sdk::detwasm::{
    eval_module_bytes_with_config, parse_det_wasm, Val, VmMemoryConfig, VmOutcome,
};
use wrela_ir::{compile_wrela_file, explain_program, EffectEquivContract, MachineIr, ProgramIr};
use wrela_lower::{
    burst_durable_store_trace, encode_durable_store_trace, encode_renderer_trace,
    eval_renderer_reference, lower_durable_store_exact, lower_durable_store_group_commit,
    lower_renderer_dirty_rect, lower_renderer_full_redraw, run_durable_store_plan_wasm,
    run_renderer_plan_wasm, sparse_renderer_trace, CompiledDurableStorePlan, CompiledRendererPlan,
    DurableEffect, DurableStoreEvent, DurableStoreRefModel, PresentFrameEffect, RendererFrameCmd,
    EFFECT_TAG_FSYNC, EFFECT_TAG_RESPOND, EFFECT_TAG_WAL_APPEND, RENDERER_EFFECT_OUT_BASE,
    RENDERER_FB_BASE, RENDERER_FB_BYTES, RENDERER_HEIGHT, RENDERER_MAX_MEM_PAGES,
    RENDERER_MEM_PAGES, RENDERER_WIDTH,
};

use crate::cas_admit::{admit_trace_pair_proofs, admit_trace_single_proof};
use crate::{OptimizerMode, PlanSelection};

pub fn policy_from_ir(c: EffectEquivContract) -> EffectEquivPolicy {
    match c {
        EffectEquivContract::Exact => EffectEquivPolicy::Exact,
        EffectEquivContract::DurableBeforeReply { max_batch_ticks } => {
            EffectEquivPolicy::DurableBeforeReply { max_batch_ticks }
        }
        EffectEquivContract::DirtyRect { pixel_tolerance } => {
            EffectEquivPolicy::DirtyRect { pixel_tolerance }
        }
    }
}

pub fn to_policy_durable_events(events: &[DurableStoreEvent]) -> Vec<DurableTraceInputEvent> {
    events
        .iter()
        .map(|&ev| match ev {
            DurableStoreEvent::Write { req_id, key, val } => {
                DurableTraceInputEvent::Write { req_id, key, val }
            }
            DurableStoreEvent::FsyncDone { upto_lsn } => {
                DurableTraceInputEvent::FsyncDone { upto_lsn }
            }
            DurableStoreEvent::Crash => DurableTraceInputEvent::Crash,
            DurableStoreEvent::Flush => DurableTraceInputEvent::Flush,
            DurableStoreEvent::Read { key } => DurableTraceInputEvent::Read { key },
        })
        .collect()
}

pub fn to_policy_durable_effects(effects: &[DurableEffect]) -> Vec<DurableWalEffect> {
    effects
        .iter()
        .map(|&ef| match ef {
            DurableEffect::WalAppend { lsn, key, val } => {
                DurableWalEffect::WalAppend { lsn, key, val }
            }
            DurableEffect::Fsync { upto_lsn } => DurableWalEffect::Fsync { upto_lsn },
            DurableEffect::Respond {
                req_id,
                status,
                lsn,
            } => DurableWalEffect::Respond {
                req_id,
                status,
                lsn,
            },
        })
        .collect()
}

pub fn durable_effects_to_records(effects: &[DurableEffect]) -> Vec<EffectRecord> {
    effects
        .iter()
        .map(|&ef| match ef {
            DurableEffect::WalAppend { lsn, key, val } => EffectRecord {
                tag: EFFECT_TAG_WAL_APPEND,
                a0: lsn,
                a1: key,
                a2: val,
            },
            DurableEffect::Fsync { upto_lsn } => EffectRecord {
                tag: EFFECT_TAG_FSYNC,
                a0: upto_lsn,
                a1: 0,
                a2: 0,
            },
            DurableEffect::Respond {
                req_id,
                status,
                lsn,
            } => EffectRecord {
                tag: EFFECT_TAG_RESPOND,
                a0: req_id,
                a1: status,
                a2: lsn,
            },
        })
        .collect()
}

pub fn to_policy_present_effects(effects: &[PresentFrameEffect]) -> Vec<DirtyRectPresentEffect> {
    effects
        .iter()
        .map(|&e| DirtyRectPresentEffect {
            frame_id: e.frame_id,
            width: e.width,
            height: e.height,
            dirty_x: e.dirty_x,
            dirty_y: e.dirty_y,
            dirty_w: e.dirty_w,
            dirty_h: e.dirty_h,
        })
        .collect()
}

// ============================================================================
// Thin Host Effect Runner 1: DurableStore (WAL File + Crash Recovery)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DurableHostRunReport {
    pub plan_name: String,
    pub wal_appends: u32,
    pub fsyncs: u32,
    pub responds_ok: u32,
    pub disk_wal_bytes: usize,
    pub recovered_kv: BTreeMap<u32, u32>,
    pub reads: Vec<(u32, u32)>,
    pub fuel_used: u64,
}

/// Executes a pure `DurableStore` `DetWasm` module and replays its emitted
/// `WalAppend` / `Fsync` / `Respond` stream against a real host WAL file on
/// disk (outside `core/`), verifying crash recovery from disk!
pub fn run_durable_store_host_with_crash_recovery(
    plan: &CompiledDurableStorePlan,
    events: &[DurableStoreEvent],
    wal_file_path: &Path,
    fuel: u64,
) -> Result<DurableHostRunReport, String> {
    let run = run_durable_store_plan_wasm(plan, events, 1, fuel).map_err(|e| e.to_string())?;

    if let Some(parent) = wal_file_path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("create WAL dir: {e}"))?;
    }
    let _ = fs::remove_file(wal_file_path);

    // Identify requests written before a crash without an intervening FsyncDone so the host
    // runner catches any buggy premature Respond(Ok) for an uncommitted write!
    let mut crashed_uncommitted_reqs = Vec::new();
    {
        let mut inflight = Vec::new();
        for &ev in events {
            match ev {
                DurableStoreEvent::Write { req_id, .. } => inflight.push(req_id),
                DurableStoreEvent::FsyncDone { .. } => inflight.clear(),
                DurableStoreEvent::Crash => crashed_uncommitted_reqs.append(&mut inflight),
                DurableStoreEvent::Flush | DurableStoreEvent::Read { .. } => {}
            }
        }
    }

    // Host WAL execution: buffer WalAppend in memory; persist & sync_data on Fsync;
    // verify Respond(Ok) ONLY occurs for durably fsync'd LSNs!
    let mut wal_file = OpenOptions::new()
        .create(true)
        .write(true)
        .truncate(true)
        .open(wal_file_path)
        .map_err(|e| format!("open host WAL file {}: {e}", wal_file_path.display()))?;

    let mut uncommitted: Vec<(u32, u32, u32)> = Vec::new();
    let mut durable_lsn = 0u32;
    let mut durable_map: BTreeMap<u32, (u32, u32)> = BTreeMap::new();
    let mut responded_ok: Vec<(u32, u32, u32, u32)> = Vec::new();
    let mut highest_wal_lsn = 0u32;

    for &eff in &run.effects {
        match eff {
            DurableEffect::WalAppend { lsn, key, val } => {
                highest_wal_lsn = highest_wal_lsn.max(lsn);
                uncommitted.push((lsn, key, val));
            }
            DurableEffect::Fsync { upto_lsn } => {
                if upto_lsn > highest_wal_lsn {
                    return Err(format!(
                        "host WAL error: reordered Fsync({upto_lsn}) before WalAppend reached {upto_lsn}"
                    ));
                }
                let mut still_uncommitted = Vec::new();
                for (lsn, key, val) in uncommitted.drain(..) {
                    if lsn <= upto_lsn {
                        let mut frame = [0u8; 12];
                        frame[0..4].copy_from_slice(&lsn.to_le_bytes());
                        frame[4..8].copy_from_slice(&key.to_le_bytes());
                        frame[8..12].copy_from_slice(&val.to_le_bytes());
                        wal_file
                            .write_all(&frame)
                            .map_err(|e| format!("host WAL write failed: {e}"))?;
                        durable_map.insert(lsn, (key, val));
                    } else {
                        still_uncommitted.push((lsn, key, val));
                    }
                }
                uncommitted = still_uncommitted;
                wal_file
                    .sync_data()
                    .map_err(|e| format!("host WAL sync_data failed: {e}"))?;
                durable_lsn = durable_lsn.max(upto_lsn);
            }
            DurableEffect::Respond {
                req_id,
                status,
                lsn,
            } => {
                if status == 1 {
                    if crashed_uncommitted_reqs.contains(&req_id) {
                        return Err(format!(
                            "host crash-durability violation: premature Respond(Ok) for req_id={req_id} (lsn={lsn}) before fsync_done across crash"
                        ));
                    }
                    if lsn > durable_lsn {
                        return Err(format!(
                            "host durability violation: Respond(Ok) for req_id={req_id} at lsn={lsn} > durable_lsn={durable_lsn}"
                        ));
                    }
                    let Some(&(k, v)) = durable_map.get(&lsn) else {
                        return Err(format!(
                            "host durability violation: Respond(Ok) for req_id={req_id} at lsn={lsn} missing from synced WAL"
                        ));
                    };
                    responded_ok.push((req_id, lsn, k, v));
                }
            }
        }
    }
    drop(wal_file);

    // Simulated host crash recovery: drop all RAM buffers and replay persisted WAL file from disk!
    let disk_bytes = fs::read(wal_file_path)
        .map_err(|e| format!("read host WAL file for crash recovery: {e}"))?;
    if disk_bytes.len() % 12 != 0 {
        return Err(format!(
            "corrupt host WAL length {} (not multiple of 12)",
            disk_bytes.len()
        ));
    }
    let mut recovered_kv: BTreeMap<u32, u32> = BTreeMap::new();
    for chunk in disk_bytes.as_chunks::<12>().0 {
        let _lsn = u32::from_le_bytes(chunk[0..4].try_into().unwrap());
        let key = u32::from_le_bytes(chunk[4..8].try_into().unwrap());
        let val = u32::from_le_bytes(chunk[8..12].try_into().unwrap());
        recovered_kv.insert(key, val);
    }

    // Verify every acknowledged write's latest value survived disk crash recovery!
    let mut expected_latest: BTreeMap<u32, u32> = BTreeMap::new();
    for &(_, _, k, v) in &responded_ok {
        expected_latest.insert(k, v);
    }
    for (&k, &exp_v) in &expected_latest {
        let got = recovered_kv.get(&k).copied().unwrap_or(0);
        if got != exp_v {
            return Err(format!(
                "host crash-recovery mismatch on key {k}: acknowledged={exp_v}, disk_recovered={got}"
            ));
        }
    }
    // Verify the final post-crash Read(key) matches disk-recovered KV!
    if let Some(&(last_k, last_v)) = run.reads.last() {
        let got = recovered_kv.get(&last_k).copied().unwrap_or(0);
        if got != last_v {
            return Err(format!(
                "host final Read({last_k})={last_v} disagrees with disk-recovered WAL value {got}"
            ));
        }
    }

    Ok(DurableHostRunReport {
        plan_name: plan.name.clone(),
        wal_appends: run.wal_append_count,
        fsyncs: run.fsync_count,
        responds_ok: run.respond_ok_count,
        disk_wal_bytes: disk_bytes.len(),
        recovered_kv,
        reads: run.reads,
        fuel_used: run.fuel_used,
    })
}

// ============================================================================
// Thin Host Effect Runner 2: Renderer (Zero-Copy >4 MiB Framebuffer Inspection)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RendererHostRunReport {
    pub plan_name: String,
    pub mem_pages: u32,
    pub frames_presented: usize,
    pub framebuffer_bytes: usize,
    pub framebuffer_sha256: Hash,
    pub non_bg_pixels: usize,
    pub last_present: Option<PresentFrameEffect>,
    pub total_fuel: u64,
    pub avg_frame_fuel: u64,
    pub max_channel_diff: u32,
}

/// Executes a pure `Renderer` `DetWasm` module with PR-37 >4 MiB linear memory
/// (`RENDERER_MAX_MEM_PAGES = 96`) and inspects the **zero-copy** 5.0 MiB
/// framebuffer slice directly inside `DetVm`'s memory (outside `core/`!).
pub fn run_renderer_host_zero_copy(
    plan: &CompiledRendererPlan,
    bg_byte: u8,
    cmds: &[RendererFrameCmd],
    pixel_tolerance: u32,
    fuel: u64,
) -> Result<RendererHostRunReport, String> {
    let module = parse_det_wasm(&plan.wasm).map_err(|e| format!("parse renderer wasm: {e:?}"))?;
    let input = encode_renderer_trace(bg_byte, cmds, 1);
    let cfg = VmMemoryConfig::with_max_pages(RENDERER_MAX_MEM_PAGES);
    let run = eval_module_bytes_with_config(&module, &input, fuel, cfg);
    match run.outcome {
        VmOutcome::Ok(Some(Val::I32(_))) => {}
        other => {
            return Err(format!(
                "renderer `{}` failed in DetVm: {other:?} (fuel_used={})",
                plan.name, run.fuel_used
            ));
        }
    }

    let fb_end = RENDERER_FB_BASE + RENDERER_FB_BYTES;
    if run.memory.len() < fb_end {
        return Err("DetVm memory shorter than zero-copy framebuffer".to_owned());
    }
    // Zero-copy borrow straight out of DetVm linear memory!
    let fb_slice: &[u8] = &run.memory[RENDERER_FB_BASE..fb_end];

    let eb = RENDERER_EFFECT_OUT_BASE;
    let effect_count = u32::from_le_bytes(run.memory[eb..eb + 4].try_into().unwrap());
    let mut effects = Vec::with_capacity(effect_count as usize);
    for i in 0..effect_count as usize {
        let off = eb + 4 + i * 28;
        let ru = |d: usize| u32::from_le_bytes(run.memory[off + d..off + d + 4].try_into().unwrap());
        effects.push(PresentFrameEffect {
            frame_id: ru(0),
            width: ru(4),
            height: ru(8),
            dirty_x: ru(12),
            dirty_y: ru(16),
            dirty_w: ru(20),
            dirty_h: ru(24),
        });
    }

    let (_, ref_fb, _, _) = eval_renderer_reference(bg_byte, cmds);
    let audit = verify_dirty_rect_framebuffer(
        &ref_fb,
        fb_slice,
        RENDERER_WIDTH,
        RENDERER_HEIGHT,
        &to_policy_present_effects(&effects),
        pixel_tolerance,
    )
    .map_err(|e| format!("host framebuffer pixel check failed: {e}"))?;

    let bg_word = u32::from_le_bytes([bg_byte; 4]);
    let non_bg_pixels = fb_slice
        .as_chunks::<4>()
        .0
        .iter()
        .filter(|&&px| u32::from_le_bytes(px) != bg_word)
        .count();
    let framebuffer_sha256 = sha256(fb_slice);
    let frames = cmds.len().max(1) as u64;

    Ok(RendererHostRunReport {
        plan_name: plan.name.clone(),
        mem_pages: plan.mem_pages,
        frames_presented: effects.len(),
        framebuffer_bytes: fb_slice.len(),
        framebuffer_sha256,
        non_bg_pixels,
        last_present: effects.last().copied(),
        total_fuel: run.fuel_used,
        avg_frame_fuel: run.fuel_used / frames,
        max_channel_diff: audit.max_channel_diff,
    })
}

// ============================================================================
// End-to-End CAS Admission, Obligation Verification & CLI Handlers
// ============================================================================

#[derive(Debug, Clone)]
pub struct EffectDeployReport {
    pub machine_name: String,
    pub champion_name: String,
    pub champion_hash: Hash,
    pub declared_policy: EffectEquivPolicy,
    pub active_policy: EffectEquivPolicy,
    pub theory_hashes: EffectsTheoryHashes,
    pub verified: VerifiedEffectObligation,
    pub max_mem_pages: u32,
    pub wasm_modules: usize,
    pub ledger_entries: usize,
    pub durable_host: Option<DurableHostRunReport>,
    pub renderer_host: Option<RendererHostRunReport>,
}

pub fn deploy_durable_store_to_cas(
    ir: &MachineIr,
    declared_contract: EffectEquivContract,
    cas_dir: &Path,
    use_opt: bool,
) -> Result<EffectDeployReport, String> {
    let declared_policy = policy_from_ir(declared_contract);
    let exact_plan = lower_durable_store_exact(ir).map_err(|e| e.to_string())?;
    let trace = burst_durable_store_trace();
    let mut ref_model = DurableStoreRefModel::new();
    let (ref_effects, ref_reads, ref_exact_digest, ref_quot_digest) =
        ref_model.run_exact_trace(&trace);
    let fuel_cap = 5_000_000u64;

    let mut core = Core::open(cas_dir).map_err(|e| format!("open cas: {e}"))?;
    let theory_hashes =
        admit_effects_theory(&mut core).map_err(|e| format!("admit effects theory: {e}"))?;

    let (champion_plan, active_policy, verified) = if use_opt {
        let gc_plan =
            lower_durable_store_group_commit(ir, declared_contract).map_err(|e| e.to_string())?;
        let EffectEquivPolicy::DurableBeforeReply { max_batch_ticks } = declared_policy else {
            return Err("group commit requires durable_before_reply policy".to_owned());
        };
        let exact_run =
            run_durable_store_plan_wasm(&exact_plan, &trace, 1, fuel_cap).map_err(|e| e.to_string())?;
        let gc_run =
            run_durable_store_plan_wasm(&gc_plan, &trace, 1, fuel_cap).map_err(|e| e.to_string())?;
        if exact_run.digest != ref_quot_digest || gc_run.digest != ref_quot_digest {
            return Err("DurableStore quotient digest mismatch".to_owned());
        }
        verify_durable_before_reply_trace(
            &to_policy_durable_events(&trace),
            &to_policy_durable_effects(&gc_run.effects),
            &gc_run.reads,
            &ref_reads,
            max_batch_ticks,
        )
        .map_err(|e| e.to_string())?;

        let enc = encode_durable_store_trace(&trace, 1);
        let adm = admit_trace_pair_proofs(
            &mut core,
            C_DURABLE_STORE_QUOTIENT_SPEC,
            &exact_plan.wasm,
            exact_run.fuel_used,
            &gc_plan.wasm,
            gc_run.fuel_used,
            &enc,
            ref_quot_digest,
        )?;
        core.admit(
            &adm.refines_holb,
            Relationship::Refines {
                old_module_hash: adm.ref_hash,
                new_module_hash: adm.opt_hash,
                spec_hash: adm.spec_hash,
            },
        )
        .map_err(|e| format!("admit durable_store refines: {e}"))?;

        let ob_spec = EffectObligationSpec {
            contract_id: "durable_store".to_owned(),
            abi: WasmAbi::Mem,
            declared_policy,
            candidate_policy: declared_policy,
            spec_const_id: C_DURABLE_STORE_QUOTIENT_SPEC,
            input_bytes: &enc,
            expected_digest: ref_quot_digest,
            old_module_hash: Some(adm.ref_hash),
            old_fuel: Some(adm.ref_fuel),
            candidate_module_hash: adm.opt_hash,
            candidate_fuel: adm.opt_fuel,
            fuel_cap,
        };
        let verified = verify_effect_obligation(&core, &ob_spec).map_err(|e| e.to_string())?;
        (gc_plan, declared_policy, verified)
    } else {
        let exact_run =
            run_durable_store_plan_wasm(&exact_plan, &trace, 0, fuel_cap).map_err(|e| e.to_string())?;
        verify_exact_effect_trace(
            &durable_effects_to_records(&ref_effects),
            &durable_effects_to_records(&exact_run.effects),
        )
        .map_err(|e| e.to_string())?;
        let enc = encode_durable_store_trace(&trace, 0);
        let adm = admit_trace_single_proof(
            &mut core,
            C_DURABLE_STORE_EXACT_SPEC,
            &exact_plan.wasm,
            exact_run.fuel_used,
            &enc,
            ref_exact_digest,
        )?;
        let ob_spec = EffectObligationSpec {
            contract_id: "durable_store".to_owned(),
            abi: WasmAbi::Mem,
            declared_policy,
            candidate_policy: EffectEquivPolicy::Exact,
            spec_const_id: C_DURABLE_STORE_EXACT_SPEC,
            input_bytes: &enc,
            expected_digest: ref_exact_digest,
            old_module_hash: None,
            old_fuel: None,
            candidate_module_hash: adm.module_hash,
            candidate_fuel: adm.fuel,
            fuel_cap,
        };
        let verified = verify_effect_obligation(&core, &ob_spec).map_err(|e| e.to_string())?;
        (exact_plan, EffectEquivPolicy::Exact, verified)
    };

    // Execute via thin host effect runner outside core/ with disk WAL + crash recovery!
    let wal_path = cas_dir.join("host_durable_store.wal");
    let host_rep =
        run_durable_store_host_with_crash_recovery(&champion_plan, &trace, &wal_path, fuel_cap)?;

    // Verify clean-slate Core::replay!
    let replayed = Core::replay(cas_dir).map_err(|e| format!("Core::replay failed: {e}"))?;
    for entry in replayed.entries() {
        let bad = entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
        if bad != 0 {
            return Err(format!("forbidden axiom bits in replay: 0x{bad:x}"));
        }
    }

    Ok(EffectDeployReport {
        machine_name: ir.name.clone(),
        champion_name: champion_plan.name,
        champion_hash: sha256(&champion_plan.wasm),
        declared_policy,
        active_policy,
        theory_hashes,
        verified,
        max_mem_pages: holw_sdk::detwasm::DEFAULT_MAX_MEM_PAGES,
        wasm_modules: replayed.wasm_count(),
        ledger_entries: replayed.entries().len(),
        durable_host: Some(host_rep),
        renderer_host: None,
    })
}

pub fn deploy_renderer_to_cas(
    ir: &MachineIr,
    declared_contract: EffectEquivContract,
    cas_dir: &Path,
    use_opt: bool,
) -> Result<EffectDeployReport, String> {
    let declared_policy = policy_from_ir(declared_contract);
    let full_plan = lower_renderer_full_redraw(ir).map_err(|e| e.to_string())?;
    let (bg_byte, cmds) = sparse_renderer_trace();
    let (ref_effects, ref_fb, ref_exact_digest, ref_probe_digest) =
        eval_renderer_reference(bg_byte, &cmds);
    let fuel_cap = 100_000_000u64;

    let mut core = Core::open_with_max_mem_pages(cas_dir, RENDERER_MAX_MEM_PAGES)
        .map_err(|e| format!("open cas (max_mem_pages={RENDERER_MAX_MEM_PAGES}): {e}"))?;
    let theory_hashes =
        admit_effects_theory(&mut core).map_err(|e| format!("admit effects theory: {e}"))?;

    let (champion_plan, active_policy, verified, tol) = if use_opt {
        let dirty_plan =
            lower_renderer_dirty_rect(ir, declared_contract).map_err(|e| e.to_string())?;
        let EffectEquivPolicy::DirtyRect { pixel_tolerance } = declared_policy else {
            return Err("dirty_rect requires dirty_rect policy".to_owned());
        };
        let full_run = run_renderer_plan_wasm(&full_plan, bg_byte, &cmds, 1, fuel_cap)
            .map_err(|e| e.to_string())?;
        let dirty_run = run_renderer_plan_wasm(&dirty_plan, bg_byte, &cmds, 1, fuel_cap)
            .map_err(|e| e.to_string())?;
        if full_run.digest != ref_probe_digest || dirty_run.digest != ref_probe_digest {
            return Err("Renderer framebuffer probe digest mismatch".to_owned());
        }
        verify_dirty_rect_framebuffer(
            &ref_fb,
            &dirty_run.framebuffer,
            RENDERER_WIDTH,
            RENDERER_HEIGHT,
            &to_policy_present_effects(&dirty_run.effects),
            pixel_tolerance,
        )
        .map_err(|e| e.to_string())?;

        let enc = encode_renderer_trace(bg_byte, &cmds, 1);
        let adm = admit_trace_pair_proofs(
            &mut core,
            C_RENDERER_DIRTY_RECT_SPEC,
            &full_plan.wasm,
            full_run.total_fuel,
            &dirty_plan.wasm,
            dirty_run.total_fuel,
            &enc,
            ref_probe_digest,
        )?;
        core.admit(
            &adm.refines_holb,
            Relationship::Refines {
                old_module_hash: adm.ref_hash,
                new_module_hash: adm.opt_hash,
                spec_hash: adm.spec_hash,
            },
        )
        .map_err(|e| format!("admit renderer refines: {e}"))?;

        let ob_spec = EffectObligationSpec {
            contract_id: "renderer".to_owned(),
            abi: WasmAbi::Mem,
            declared_policy,
            candidate_policy: declared_policy,
            spec_const_id: C_RENDERER_DIRTY_RECT_SPEC,
            input_bytes: &enc,
            expected_digest: ref_probe_digest,
            old_module_hash: Some(adm.ref_hash),
            old_fuel: Some(adm.ref_fuel),
            candidate_module_hash: adm.opt_hash,
            candidate_fuel: adm.opt_fuel,
            fuel_cap,
        };
        let verified = verify_effect_obligation(&core, &ob_spec).map_err(|e| e.to_string())?;
        (dirty_plan, declared_policy, verified, pixel_tolerance)
    } else {
        let full_run = run_renderer_plan_wasm(&full_plan, bg_byte, &cmds, 0, fuel_cap)
            .map_err(|e| e.to_string())?;
        if full_run.effects != ref_effects || full_run.digest != ref_exact_digest {
            return Err("Renderer exact baseline mismatch".to_owned());
        }
        let enc = encode_renderer_trace(bg_byte, &cmds, 0);
        let adm = admit_trace_single_proof(
            &mut core,
            C_RENDERER_EXACT_SPEC,
            &full_plan.wasm,
            full_run.total_fuel,
            &enc,
            ref_exact_digest,
        )?;
        let ob_spec = EffectObligationSpec {
            contract_id: "renderer".to_owned(),
            abi: WasmAbi::Mem,
            declared_policy,
            candidate_policy: EffectEquivPolicy::Exact,
            spec_const_id: C_RENDERER_EXACT_SPEC,
            input_bytes: &enc,
            expected_digest: ref_exact_digest,
            old_module_hash: None,
            old_fuel: None,
            candidate_module_hash: adm.module_hash,
            candidate_fuel: adm.fuel,
            fuel_cap,
        };
        let verified = verify_effect_obligation(&core, &ob_spec).map_err(|e| e.to_string())?;
        (full_plan, EffectEquivPolicy::Exact, verified, 0)
    };

    // Execute via thin host effect runner outside core/ inspecting zero-copy 5.0 MiB framebuffer!
    let host_rep = run_renderer_host_zero_copy(&champion_plan, bg_byte, &cmds, tol, fuel_cap)?;

    // Verify clean-slate Core::replay_with_max_mem_pages!
    let replayed = Core::replay_with_max_mem_pages(cas_dir, RENDERER_MAX_MEM_PAGES)
        .map_err(|e| format!("Core::replay_with_max_mem_pages failed: {e}"))?;
    for entry in replayed.entries() {
        let bad = entry.used_axioms & !ALLOWED_FOUNDATIONAL_AXIOMS;
        if bad != 0 {
            return Err(format!("forbidden axiom bits in replay: 0x{bad:x}"));
        }
    }

    Ok(EffectDeployReport {
        machine_name: ir.name.clone(),
        champion_name: champion_plan.name,
        champion_hash: sha256(&champion_plan.wasm),
        declared_policy,
        active_policy,
        theory_hashes,
        verified,
        max_mem_pages: RENDERER_MAX_MEM_PAGES,
        wasm_modules: replayed.wasm_count(),
        ledger_entries: replayed.entries().len(),
        durable_host: None,
        renderer_host: Some(host_rep),
    })
}

pub fn compile_effect_machine_plans(
    ir: &MachineIr,
    prog: &ProgramIr,
    plan: PlanSelection,
) -> Result<Vec<(String, Vec<u8>, String)>, String> {
    let mut artifacts = Vec::new();
    match ir.name.as_str() {
        "DurableStore" => {
            let trace = burst_durable_store_trace();
            if matches!(plan, PlanSelection::Ref | PlanSelection::All) {
                let p = lower_durable_store_exact(ir).map_err(|e| e.to_string())?;
                let r = run_durable_store_plan_wasm(&p, &trace, 0, 5_000_000)
                    .map_err(|e| e.to_string())?;
                artifacts.push((
                    p.name,
                    p.wasm,
                    format!(
                        "exact: fsyncs={}, wal_appends={}, responds_ok={}, fuel={}",
                        r.fsync_count, r.wal_append_count, r.respond_ok_count, r.fuel_used
                    ),
                ));
            }
            if matches!(plan, PlanSelection::Opt | PlanSelection::All) {
                let contract = prog.effective_effect_equiv(&ir.name);
                if matches!(contract, EffectEquivContract::DurableBeforeReply { .. }) {
                    let p = lower_durable_store_group_commit(ir, contract)
                        .map_err(|e| e.to_string())?;
                    let r = run_durable_store_plan_wasm(&p, &trace, 1, 5_000_000)
                        .map_err(|e| e.to_string())?;
                    artifacts.push((
                        p.name,
                        p.wasm,
                        format!(
                            "group_commit({contract}): fsyncs={}, wal_appends={}, responds_ok={}, fuel={}",
                            r.fsync_count, r.wal_append_count, r.respond_ok_count, r.fuel_used
                        ),
                    ));
                }
            }
        }
        "Renderer" => {
            let (bg, cmds) = sparse_renderer_trace();
            if matches!(plan, PlanSelection::Ref | PlanSelection::All) {
                let p = lower_renderer_full_redraw(ir).map_err(|e| e.to_string())?;
                let r = run_renderer_plan_wasm(&p, bg, &cmds, 1, 100_000_000)
                    .map_err(|e| e.to_string())?;
                artifacts.push((
                    p.name,
                    p.wasm,
                    format!(
                        "full_redraw: fb={}B ({} pages), avg_frame_fuel={}, total_fuel={}",
                        r.framebuffer.len(),
                        p.mem_pages,
                        r.avg_frame_fuel,
                        r.total_fuel
                    ),
                ));
            }
            if matches!(plan, PlanSelection::Opt | PlanSelection::All) {
                let contract = prog.effective_effect_equiv(&ir.name);
                if matches!(contract, EffectEquivContract::DirtyRect { .. }) {
                    let p = lower_renderer_dirty_rect(ir, contract).map_err(|e| e.to_string())?;
                    let r = run_renderer_plan_wasm(&p, bg, &cmds, 1, 100_000_000)
                        .map_err(|e| e.to_string())?;
                    artifacts.push((
                        p.name,
                        p.wasm,
                        format!(
                            "dirty_rect({contract}): fb={}B ({} pages), avg_frame_fuel={}, total_fuel={}",
                            r.framebuffer.len(),
                            p.mem_pages,
                            r.avg_frame_fuel,
                            r.total_fuel
                        ),
                    ));
                }
            }
        }
        other => return Err(format!("not an effect machine: `{other}`")),
    }
    Ok(artifacts)
}

pub fn format_effect_deploy_report(rep: &EffectDeployReport, cas_dir: &Path) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "DEPLOYED_EFFECTS machine={} champion={} module_hash={} declared_policy={} active_policy={}",
        rep.machine_name,
        rep.champion_name,
        to_hex(&rep.champion_hash),
        rep.declared_policy,
        rep.active_policy,
    );
    let _ = writeln!(
        out,
        "obligation: theory_thm={} spec_hash={} implements_thm={} resource_bound_thm={} refines_thm={} fuel={}/{}",
        to_hex(&rep.verified.theory_thm_hash),
        to_hex(&rep.verified.spec_hash),
        to_hex(&rep.verified.implements_thm_hash),
        to_hex(&rep.verified.resource_bound_thm_hash),
        rep.verified
            .refines_thm_hash
            .as_ref()
            .map_or_else(|| "none".to_owned(), to_hex),
        rep.verified.candidate_fuel,
        rep.verified.fuel_cap,
    );
    if let Some(ref dh) = rep.durable_host {
        let _ = writeln!(
            out,
            "host_durable_store: plan={} wal_appends={} fsyncs={} responds_ok={} disk_wal_bytes={} recovered_keys={} reads={:?} fuel={}",
            dh.plan_name,
            dh.wal_appends,
            dh.fsyncs,
            dh.responds_ok,
            dh.disk_wal_bytes,
            dh.recovered_kv.len(),
            dh.reads,
            dh.fuel_used,
        );
    }
    if let Some(ref rh) = rep.renderer_host {
        let _ = writeln!(
            out,
            "host_renderer_zero_copy: plan={} mem_pages={} frames={} fb_bytes={} fb_sha256={} non_bg_pixels={} max_channel_diff={} avg_frame_fuel={} total_fuel={}",
            rh.plan_name,
            rh.mem_pages,
            rh.frames_presented,
            rh.framebuffer_bytes,
            &to_hex(&rh.framebuffer_sha256)[..16],
            rh.non_bg_pixels,
            rh.max_channel_diff,
            rh.avg_frame_fuel,
            rh.total_fuel,
        );
    }
    let _ = writeln!(
        out,
        "cas_replay: OK dir={} max_mem_pages={} wasm_modules={} ledger_entries={} non_foundational_axioms=0",
        cas_dir.display(),
        rep.max_mem_pages,
        rep.wasm_modules,
        rep.ledger_entries,
    );
    out
}

pub fn cmd_deploy_effect_machine(
    ir: &MachineIr,
    prog: &ProgramIr,
    cas_dir: &Path,
    optimizer: OptimizerMode,
) -> Result<String, String> {
    let contract = prog.effective_effect_equiv(&ir.name);
    let use_opt = matches!(optimizer, OptimizerMode::EGraph)
        && !matches!(contract, EffectEquivContract::Exact);
    let rep = match ir.name.as_str() {
        "DurableStore" => deploy_durable_store_to_cas(ir, contract, cas_dir, use_opt)?,
        "Renderer" => deploy_renderer_to_cas(ir, contract, cas_dir, use_opt)?,
        other => return Err(format!("unsupported effect machine `{other}`")),
    };
    Ok(format_effect_deploy_report(&rep, cas_dir))
}

pub fn cmd_explain_effect_machine(
    ir: &MachineIr,
    prog: &ProgramIr,
    optimizer: OptimizerMode,
) -> Result<String, String> {
    let mut out = explain_program(prog);
    out.push('\n');
    let contract = prog.effective_effect_equiv(&ir.name);
    let policy = policy_from_ir(contract);
    let _ = writeln!(out, "=== Effect Equivalence & Host Boundary ===");
    let _ = writeln!(out, "declared_effect_equiv: {policy}");
    let _ = writeln!(
        out,
        "required_holw_theory: {} ({})",
        policy.required_theory_name(),
        to_hex(&policy.required_theory_thm_hash().map_err(|e| e.to_string())?)
    );
    let use_opt = matches!(optimizer, OptimizerMode::EGraph)
        && !matches!(contract, EffectEquivContract::Exact);
    match ir.name.as_str() {
        "DurableStore" => {
            let trace = burst_durable_store_trace();
            let exact = lower_durable_store_exact(ir).map_err(|e| e.to_string())?;
            let er = run_durable_store_plan_wasm(&exact, &trace, 1, 5_000_000)
                .map_err(|e| e.to_string())?;
            let _ = writeln!(
                out,
                "baseline durable_store_exact: fsyncs={} fuel={} size={}B",
                er.fsync_count, er.fuel_used, exact.code_size
            );
            if use_opt {
                let gc = lower_durable_store_group_commit(ir, contract)
                    .map_err(|e| e.to_string())?;
                let gr = run_durable_store_plan_wasm(&gc, &trace, 1, 5_000_000)
                    .map_err(|e| e.to_string())?;
                let _ = writeln!(
                    out,
                    "opt-in durable_store_group_commit: fsyncs={} ({:.2}x reduction) fuel={} size={}B",
                    gr.fsync_count,
                    er.fsync_count as f64 / gr.fsync_count.max(1) as f64,
                    gr.fuel_used,
                    gc.code_size
                );
            }
        }
        "Renderer" => {
            let (bg, cmds) = sparse_renderer_trace();
            let full = lower_renderer_full_redraw(ir).map_err(|e| e.to_string())?;
            let fr = run_renderer_plan_wasm(&full, bg, &cmds, 1, 100_000_000)
                .map_err(|e| e.to_string())?;
            let _ = writeln!(
                out,
                "baseline renderer_full_redraw: mem_pages={} fb_bytes={} avg_frame_fuel={} size={}B",
                RENDERER_MEM_PAGES, RENDERER_FB_BYTES, fr.avg_frame_fuel, full.code_size
            );
            if use_opt {
                let dirty = lower_renderer_dirty_rect(ir, contract).map_err(|e| e.to_string())?;
                let dr = run_renderer_plan_wasm(&dirty, bg, &cmds, 1, 100_000_000)
                    .map_err(|e| e.to_string())?;
                let _ = writeln!(
                    out,
                    "opt-in renderer_dirty_rect: mem_pages={} fb_bytes={} avg_frame_fuel={} ({:.2}x reduction) size={}B",
                    RENDERER_MEM_PAGES,
                    RENDERER_FB_BYTES,
                    dr.avg_frame_fuel,
                    fr.avg_frame_fuel as f64 / dr.avg_frame_fuel.max(1) as f64,
                    dirty.code_size
                );
            }
        }
        _ => {}
    }
    Ok(out)
}

pub fn cmd_run_effects(
    machine_path: &Path,
    plan: PlanSelection,
    cas_dir: Option<&Path>,
) -> Result<String, String> {
    let prog = compile_wrela_file(machine_path).map_err(|e| e.to_string())?;
    let ir = prog
        .deploys
        .first()
        .and_then(|d| prog.machines.get(&d.machine))
        .or_else(|| prog.machines.values().next())
        .ok_or_else(|| "no machine found in .wrela file".to_owned())?;
    let contract = prog.effective_effect_equiv(&ir.name);
    let use_opt = !matches!(plan, PlanSelection::Ref)
        && !matches!(contract, EffectEquivContract::Exact);

    if let Some(dir) = cas_dir {
        let rep = match ir.name.as_str() {
            "DurableStore" => deploy_durable_store_to_cas(ir, contract, dir, use_opt)?,
            "Renderer" => deploy_renderer_to_cas(ir, contract, dir, use_opt)?,
            other => return Err(format!("unsupported effect machine `{other}`")),
        };
        return Ok(format_effect_deploy_report(&rep, dir));
    }

    match ir.name.as_str() {
        "DurableStore" => {
            let p = if use_opt {
                lower_durable_store_group_commit(ir, contract).map_err(|e| e.to_string())?
            } else {
                lower_durable_store_exact(ir).map_err(|e| e.to_string())?
            };
            let wal = std::env::temp_dir().join(format!(
                "wrela_host_wal_{}.bin",
                std::process::id()
            ));
            let rep = run_durable_store_host_with_crash_recovery(
                &p,
                &burst_durable_store_trace(),
                &wal,
                5_000_000,
            )?;
            let _ = fs::remove_file(&wal);
            Ok(format!(
                "HOST_EFFECTS_OK machine=DurableStore plan={} wal_appends={} fsyncs={} responds_ok={} disk_wal_bytes={} recovered_keys={} reads={:?} fuel={}\n",
                rep.plan_name,
                rep.wal_appends,
                rep.fsyncs,
                rep.responds_ok,
                rep.disk_wal_bytes,
                rep.recovered_kv.len(),
                rep.reads,
                rep.fuel_used
            ))
        }
        "Renderer" => {
            let p = if use_opt {
                lower_renderer_dirty_rect(ir, contract).map_err(|e| e.to_string())?
            } else {
                lower_renderer_full_redraw(ir).map_err(|e| e.to_string())?
            };
            let tol = match contract {
                EffectEquivContract::DirtyRect { pixel_tolerance } => pixel_tolerance,
                _ => 0,
            };
            let (bg, cmds) = sparse_renderer_trace();
            let rep = run_renderer_host_zero_copy(&p, bg, &cmds, tol, 100_000_000)?;
            Ok(format!(
                "HOST_EFFECTS_OK machine=Renderer plan={} mem_pages={} frames={} fb_bytes={} fb_sha256={} non_bg_pixels={} max_channel_diff={} avg_frame_fuel={} total_fuel={}\n",
                rep.plan_name,
                rep.mem_pages,
                rep.frames_presented,
                rep.framebuffer_bytes,
                &to_hex(&rep.framebuffer_sha256)[..16],
                rep.non_bg_pixels,
                rep.max_channel_diff,
                rep.avg_frame_fuel,
                rep.total_fuel
            ))
        }
        other => Err(format!("run-effects supports DurableStore and Renderer (got `{other}`)")),
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::time::Instant;

    use archive_policy::{audit_core_zero_host_io, EffectObligationError};
    use archive_provers::prove_trace_implements;
    use wrela_ir::compile_wrela_source;
    use wrela_lower::{
        lower_durable_store_buggy_drop_fsync, lower_durable_store_buggy_premature_respond,
        lower_durable_store_buggy_reorder_fsync, lower_renderer_buggy_stale_dirty_rect,
    };

    use super::*;

    static SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_dir(tag: &str) -> PathBuf {
        let n = SEQ.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("wrela_pr40_{tag}_{}_{n}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).expect("mkdir temp");
        d
    }

    fn machine_path(name: &str) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../specs/contracts")
            .join(name)
    }

    #[test]
    fn live_cas_deploy_host_runner_and_replay_for_durable_store_and_renderer() {
        // 1. DurableStore live CAS deploy + disk WAL crash recovery + Core::replay
        let ds_prog = compile_wrela_file(&machine_path("durable_store.wrela")).expect("compile ds");
        let ds_ir = &ds_prog.machines["DurableStore"];
        let ds_cas = temp_dir("ds_cas");
        let ds_rep = deploy_durable_store_to_cas(
            ds_ir,
            ds_prog.effective_effect_equiv("DurableStore"),
            &ds_cas,
            true,
        )
        .expect("deploy DurableStore group_commit");
        assert_eq!(ds_rep.champion_name, "durable_store_group_commit");
        let dh = ds_rep.durable_host.as_ref().expect("durable host report");
        assert_eq!(dh.fsyncs, 5);
        assert_eq!(dh.responds_ok, 33);
        assert_eq!(dh.reads[0], (3, 1028));
        assert_eq!(dh.reads[2], (3, 0xCAFE_BABE));
        assert!(ds_rep.verified.refines_thm_hash.is_some());
        let _ = fs::remove_dir_all(&ds_cas);

        // 2. Renderer live CAS deploy (>4 MiB, 82 pages) + zero-copy framebuffer check + Core::replay_with_max_mem_pages
        let r_prog = compile_wrela_file(&machine_path("renderer.wrela")).expect("compile renderer");
        let r_ir = &r_prog.machines["Renderer"];
        let r_cas = temp_dir("renderer_cas");
        let r_rep = deploy_renderer_to_cas(
            r_ir,
            r_prog.effective_effect_equiv("Renderer"),
            &r_cas,
            true,
        )
        .expect("deploy Renderer dirty_rect");
        assert_eq!(r_rep.champion_name, "renderer_dirty_rect");
        assert_eq!(r_rep.max_mem_pages, RENDERER_MAX_MEM_PAGES);
        let rh = r_rep.renderer_host.as_ref().expect("renderer host report");
        assert_eq!(rh.framebuffer_bytes, RENDERER_FB_BYTES);
        assert_eq!(rh.frames_presented, 10);
        assert_eq!(rh.non_bg_pixels, 64 * 64);
        assert_eq!(rh.max_channel_diff, 0);
        assert!(r_rep.verified.refines_thm_hash.is_some());
        let _ = fs::remove_dir_all(&r_cas);
    }

    #[test]
    fn all_four_pr40_negative_controls_and_opt_in_gates_reject_cleanly() {
        let ds_prog = compile_wrela_file(&machine_path("durable_store.wrela")).expect("compile ds");
        let ds_ir = &ds_prog.machines["DurableStore"];
        let trace = burst_durable_store_trace();
        let mut ref_model = DurableStoreRefModel::new();
        let (ref_effects, ref_reads, ref_exact_digest, ref_quot_digest) =
            ref_model.run_exact_trace(&trace);
        let enc_exact = encode_durable_store_trace(&trace, 0);
        let enc_quot = encode_durable_store_trace(&trace, 1);

        // Negative 1: Dropped OR reordered Fsync rejected under exact effect refinement
        // AND Core::admit rejects forged exact proof!
        let drop_plan = lower_durable_store_buggy_drop_fsync(ds_ir).expect("drop");
        let reord_plan = lower_durable_store_buggy_reorder_fsync(ds_ir).expect("reorder");
        let drop_run = run_durable_store_plan_wasm(&drop_plan, &trace, 0, 5_000_000).unwrap();
        let reord_run = run_durable_store_plan_wasm(&reord_plan, &trace, 0, 5_000_000).unwrap();
        assert!(verify_exact_effect_trace(
            &durable_effects_to_records(&ref_effects),
            &durable_effects_to_records(&drop_run.effects)
        )
        .is_err());
        assert!(verify_exact_effect_trace(
            &durable_effects_to_records(&ref_effects),
            &durable_effects_to_records(&reord_run.effects)
        )
        .is_err());

        let mut core = Core::in_memory();
        let _ = admit_effects_theory(&mut core).expect("admit effects theory");
        let exact_plan = lower_durable_store_exact(ds_ir).expect("exact");
        let exact_run = run_durable_store_plan_wasm(&exact_plan, &trace, 0, 5_000_000).unwrap();
        let exact_adm = admit_trace_single_proof(
            &mut core,
            C_DURABLE_STORE_EXACT_SPEC,
            &exact_plan.wasm,
            exact_run.fuel_used,
            &enc_exact,
            ref_exact_digest,
        )
        .expect("admit exact spec");
        let drop_hash = core.put_wasm(&drop_plan.wasm).unwrap();
        let forged_drop = prove_trace_implements(
            C_DURABLE_STORE_EXACT_SPEC,
            exact_adm.spec_hash,
            drop_hash,
            &enc_exact,
            ref_exact_digest,
            drop_run.fuel_used,
        )
        .unwrap();
        assert!(
            core.admit(
                &forged_drop,
                Relationship::Implements {
                    spec_hash: exact_adm.spec_hash,
                    module_hash: drop_hash,
                }
            )
            .is_err(),
            "Core::admit must reject forged dropped-Fsync proof"
        );
        let reord_hash = core.put_wasm(&reord_plan.wasm).unwrap();
        let forged_reord = prove_trace_implements(
            C_DURABLE_STORE_EXACT_SPEC,
            exact_adm.spec_hash,
            reord_hash,
            &enc_exact,
            ref_exact_digest,
            reord_run.fuel_used,
        )
        .unwrap();
        assert!(
            core.admit(
                &forged_reord,
                Relationship::Implements {
                    spec_hash: exact_adm.spec_hash,
                    module_hash: reord_hash,
                }
            )
            .is_err(),
            "Core::admit must reject forged reordered-Fsync proof"
        );

        // Negative 2: Premature Respond(Ok) before fsync_done across crash trace rejected by
        // obligation verifier, host crash-recovery runner, AND Core::admit!
        let prem_plan = lower_durable_store_buggy_premature_respond(ds_ir).expect("premature");
        let prem_run = run_durable_store_plan_wasm(&prem_plan, &trace, 1, 5_000_000).unwrap();
        assert!(matches!(
            verify_durable_before_reply_trace(
                &to_policy_durable_events(&trace),
                &to_policy_durable_effects(&prem_run.effects),
                &prem_run.reads,
                &ref_reads,
                8
            ),
            Err(EffectObligationError::PrematureRespondBeforeFsyncDone { .. })
        ));
        let tmp_dir = temp_dir("neg_premature");
        let host_err = run_durable_store_host_with_crash_recovery(
            &prem_plan,
            &trace,
            &tmp_dir.join("prem.wal"),
            5_000_000,
        )
        .expect_err("host crash-recovery runner must reject premature Respond(Ok)");
        assert!(host_err.contains("premature Respond(Ok)"));
        let _ = fs::remove_dir_all(&tmp_dir);

        let exact_q_run = run_durable_store_plan_wasm(&exact_plan, &trace, 1, 5_000_000).unwrap();
        let quot_adm = admit_trace_single_proof(
            &mut core,
            C_DURABLE_STORE_QUOTIENT_SPEC,
            &exact_plan.wasm,
            exact_q_run.fuel_used,
            &enc_quot,
            ref_quot_digest,
        )
        .expect("admit quotient spec");
        let prem_hash = core.put_wasm(&prem_plan.wasm).unwrap();
        let forged_prem = prove_trace_implements(
            C_DURABLE_STORE_QUOTIENT_SPEC,
            quot_adm.spec_hash,
            prem_hash,
            &enc_quot,
            ref_quot_digest,
            prem_run.fuel_used,
        )
        .unwrap();
        assert!(
            core.admit(
                &forged_prem,
                Relationship::Implements {
                    spec_hash: quot_adm.spec_hash,
                    module_hash: prem_hash,
                }
            )
            .is_err(),
            "Core::admit must reject forged premature-Respond proof"
        );

        // Negative 3: Stale dirty-rect pixel rejected by obligation verifier, host zero-copy
        // runner, AND Core::admit!
        let r_prog = compile_wrela_file(&machine_path("renderer.wrela")).expect("compile renderer");
        let r_ir = &r_prog.machines["Renderer"];
        let full_plan = lower_renderer_full_redraw(r_ir).unwrap();
        let stale_plan = lower_renderer_buggy_stale_dirty_rect(r_ir).unwrap();
        let (bg, cmds) = sparse_renderer_trace();
        let (_, ref_fb, _, ref_probe_digest) = eval_renderer_reference(bg, &cmds);
        let stale_run = run_renderer_plan_wasm(&stale_plan, bg, &cmds, 1, 100_000_000).unwrap();
        assert!(matches!(
            verify_dirty_rect_framebuffer(
                &ref_fb,
                &stale_run.framebuffer,
                RENDERER_WIDTH,
                RENDERER_HEIGHT,
                &to_policy_present_effects(&stale_run.effects),
                0
            ),
            Err(EffectObligationError::StaleFramebufferPixel { .. })
        ));
        assert!(
            run_renderer_host_zero_copy(&stale_plan, bg, &cmds, 0, 100_000_000).is_err(),
            "host zero-copy framebuffer runner must reject stale dirty-rect pixel"
        );

        let mut r_core = Core::with_max_mem_pages(RENDERER_MAX_MEM_PAGES);
        let _ = admit_effects_theory(&mut r_core).unwrap();
        let full_run = run_renderer_plan_wasm(&full_plan, bg, &cmds, 1, 100_000_000).unwrap();
        let enc_r = encode_renderer_trace(bg, &cmds, 1);
        let r_adm = admit_trace_single_proof(
            &mut r_core,
            C_RENDERER_DIRTY_RECT_SPEC,
            &full_plan.wasm,
            full_run.total_fuel,
            &enc_r,
            ref_probe_digest,
        )
        .unwrap();
        let stale_hash = r_core.put_wasm(&stale_plan.wasm).unwrap();
        let forged_stale = prove_trace_implements(
            C_RENDERER_DIRTY_RECT_SPEC,
            r_adm.spec_hash,
            stale_hash,
            &enc_r,
            ref_probe_digest,
            stale_run.total_fuel,
        )
        .unwrap();
        assert!(
            r_core
                .admit(
                    &forged_stale,
                    Relationship::Implements {
                        spec_hash: r_adm.spec_hash,
                        module_hash: stale_hash,
                    }
                )
                .is_err(),
            "Core::admit must reject forged stale dirty-rect proof"
        );

        // Negative 4: Confirm core/src/ remains 100% free of host I/O imports!
        let core_src = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../core/src");
        let io_audit =
            audit_core_zero_host_io(&core_src).expect("core/src/ must remain free of host I/O");
        assert_eq!(io_audit.files_audited, 3);
        assert_eq!(io_audit.pure_vm_kernel_files, 1);
        assert_eq!(io_audit.seed_kernel_files, 6);

        // Opt-in gate: strict machine without effect_equiv MUST reject group_commit!
        let strict_src = r#"
            machine StrictStore {
              state lsn: U32 = 0
              effect WalAppend(lsn: U32, key: U32, val: U32)
              effect Fsync(upto_lsn: U32)
              effect Respond(req_id: U32, status: U32)
              on write(req_id: U32, key: U32, val: U32) {
                next lsn = lsn + 1
                emit WalAppend(lsn + 1, key, val)
                emit Fsync(lsn + 1)
                reply Pending
              }
              on fsync_done(upto_lsn: U32) {
                emit Respond(upto_lsn, 1)
                reply Acked
              }
              on crash() { reply Recovered }
            }
        "#;
        let strict_prog = compile_wrela_source(strict_src).unwrap();
        let strict_ir = &strict_prog.machines["StrictStore"];
        assert!(lower_durable_store_group_commit(
            strict_ir,
            strict_prog.effective_effect_equiv("StrictStore")
        )
        .is_err());
    }

    #[test]
    fn perf_benchmark_durable_store_fsync_and_renderer_dirty_rect_over_7_runs() {
        let ds_prog = compile_wrela_file(&machine_path("durable_store.wrela")).unwrap();
        let ds_ir = &ds_prog.machines["DurableStore"];
        let exact_plan = lower_durable_store_exact(ds_ir).unwrap();
        let gc_plan = lower_durable_store_group_commit(
            ds_ir,
            ds_prog.effective_effect_equiv("DurableStore"),
        )
        .unwrap();
        let ds_trace = burst_durable_store_trace();

        let r_prog = compile_wrela_file(&machine_path("renderer.wrela")).unwrap();
        let r_ir = &r_prog.machines["Renderer"];
        let full_plan = lower_renderer_full_redraw(r_ir).unwrap();
        let dirty_plan = lower_renderer_dirty_rect(
            r_ir,
            r_prog.effective_effect_equiv("Renderer"),
        )
        .unwrap();
        let (bg, cmds) = sparse_renderer_trace();

        const RUNS: usize = 7;
        let mut ds_exact_ms = Vec::with_capacity(RUNS);
        let mut ds_gc_ms = Vec::with_capacity(RUNS);
        let mut r_full_ms = Vec::with_capacity(RUNS);
        let mut r_dirty_ms = Vec::with_capacity(RUNS);

        let mut exact_fsyncs = 0u32;
        let mut gc_fsyncs = 0u32;
        let mut exact_ds_fuel = 0u64;
        let mut gc_ds_fuel = 0u64;
        let mut full_avg_fuel = 0u64;
        let mut dirty_avg_fuel = 0u64;

        for round in 0..RUNS {
            let run_ds_exact = || {
                let t0 = Instant::now();
                let res = run_durable_store_plan_wasm(&exact_plan, &ds_trace, 1, 5_000_000).unwrap();
                (t0.elapsed().as_nanos() as f64 / 1e6, res)
            };
            let run_ds_gc = || {
                let t0 = Instant::now();
                let res = run_durable_store_plan_wasm(&gc_plan, &ds_trace, 1, 5_000_000).unwrap();
                (t0.elapsed().as_nanos() as f64 / 1e6, res)
            };
            if round % 2 == 0 {
                let (m1, r1) = run_ds_exact();
                let (m2, r2) = run_ds_gc();
                ds_exact_ms.push(m1);
                ds_gc_ms.push(m2);
                exact_fsyncs = r1.fsync_count;
                gc_fsyncs = r2.fsync_count;
                exact_ds_fuel = r1.fuel_used;
                gc_ds_fuel = r2.fuel_used;
            } else {
                let (m2, r2) = run_ds_gc();
                let (m1, r1) = run_ds_exact();
                ds_exact_ms.push(m1);
                ds_gc_ms.push(m2);
                exact_fsyncs = r1.fsync_count;
                gc_fsyncs = r2.fsync_count;
                exact_ds_fuel = r1.fuel_used;
                gc_ds_fuel = r2.fuel_used;
            }

            let run_r_full = || {
                let t0 = Instant::now();
                let res = run_renderer_plan_wasm(&full_plan, bg, &cmds, 1, 100_000_000).unwrap();
                (t0.elapsed().as_nanos() as f64 / 1e6, res)
            };
            let run_r_dirty = || {
                let t0 = Instant::now();
                let res = run_renderer_plan_wasm(&dirty_plan, bg, &cmds, 1, 100_000_000).unwrap();
                (t0.elapsed().as_nanos() as f64 / 1e6, res)
            };
            if round % 2 == 0 {
                let (m1, r1) = run_r_full();
                let (m2, r2) = run_r_dirty();
                r_full_ms.push(m1);
                r_dirty_ms.push(m2);
                full_avg_fuel = r1.avg_frame_fuel;
                dirty_avg_fuel = r2.avg_frame_fuel;
            } else {
                let (m2, r2) = run_r_dirty();
                let (m1, r1) = run_r_full();
                r_full_ms.push(m1);
                r_dirty_ms.push(m2);
                full_avg_fuel = r1.avg_frame_fuel;
                dirty_avg_fuel = r2.avg_frame_fuel;
            }
        }

        let stats = |v: &mut Vec<f64>| -> (f64, f64, f64) {
            v.sort_by(|a, b| a.total_cmp(b));
            (v[v.len() / 2], v[0], v[v.len() - 1])
        };
        let (de_med, de_lo, de_hi) = stats(&mut ds_exact_ms);
        let (dg_med, dg_lo, dg_hi) = stats(&mut ds_gc_ms);
        let (rf_med, rf_lo, rf_hi) = stats(&mut r_full_ms);
        let (rd_med, rd_lo, rd_hi) = stats(&mut r_dirty_ms);

        assert!(
            exact_fsyncs >= gc_fsyncs * 4,
            "DurableStore Fsync reduction gate (>=4x) failed: {exact_fsyncs} vs {gc_fsyncs}"
        );
        assert!(
            full_avg_fuel >= dirty_avg_fuel * 2,
            "Renderer avg_frame_fuel reduction gate (>=2x) failed: {full_avg_fuel} vs {dirty_avg_fuel}"
        );

        println!(
            "PR40_PERF_DURABLE_STORE runs={RUNS} exact_fsyncs={exact_fsyncs} gc_fsyncs={gc_fsyncs} fsync_reduction={:.2}x exact_fuel={exact_ds_fuel} gc_fuel={gc_ds_fuel} exact_wall_ms={de_med:.3}[{de_lo:.3}..{de_hi:.3}] gc_wall_ms={dg_med:.3}[{dg_lo:.3}..{dg_hi:.3}]",
            exact_fsyncs as f64 / gc_fsyncs as f64
        );
        println!(
            "PR40_PERF_RENDERER runs={RUNS} mem_pages={RENDERER_MEM_PAGES} fb_bytes={RENDERER_FB_BYTES} full_avg_fuel={full_avg_fuel} dirty_avg_fuel={dirty_avg_fuel} fuel_reduction={:.2}x full_wall_ms={rf_med:.3}[{rf_lo:.3}..{rf_hi:.3}] dirty_wall_ms={rd_med:.3}[{rd_lo:.3}..{rd_hi:.3}]",
            full_avg_fuel as f64 / dirty_avg_fuel as f64
        );
    }
}
