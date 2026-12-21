//! Lowering of pure effectful and zero-copy buffer `.wrela` machines
//! (`DurableStore` and `Renderer`) into deterministic `DetWasm` modules (PR-40).
//!
//! Zero host syscalls exist inside emitted Wasm:
//! - `DurableStore` writes pure `EffectOut` records (`WalAppend`, `Fsync`, `Respond`)
//!   and `Read` results into linear memory.
//! - `Renderer` updates a 5.0 MiB (`1280 x 1024 x 4` bytes = 80 Wasm pages,
//!   82 total pages > 4 MiB default!) zero-copy linear-memory `framebuffer` and
//!   emits `PresentFrame` effect records, exercising PR-37's `max_mem_pages`.

use std::collections::BTreeMap;

use holw_sdk::detwasm::{
    eval_module_bytes_with_config, parse_det_wasm, Val, VmMemoryConfig, VmOutcome,
};
use wrela_ir::{EffectEquivContract, MachineIr};

use crate::abi::LowerError;
use crate::wasm_mem::WasmMemBuilder;

const FNV_OFFSET_BASIS: u32 = 0x811c_9dc5;
const FNV_PRIME: u32 = 0x0100_0193;

// ============================================================================
// DurableStore ABI & Constants
// ============================================================================

pub const DURABLE_MAX_KEYS: u32 = 64;
pub const DURABLE_MEM_PAGES: u32 = 4;
pub const DURABLE_EFFECT_OUT_BASE: usize = 0x10000;
pub const DURABLE_DURABLE_KV_BASE: i32 = 0x20000;
pub const DURABLE_LIVE_KV_BASE: i32 = 0x20100;
pub const DURABLE_PENDING_BASE: i32 = 0x20400;
pub const DURABLE_READ_OUT_BASE: usize = 0x30000;

pub const EFFECT_TAG_WAL_APPEND: u32 = 1;
pub const EFFECT_TAG_FSYNC: u32 = 2;
pub const EFFECT_TAG_RESPOND: u32 = 3;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DurableStorePlanKind {
    Exact,
    GroupCommit { max_batch_ticks: u32 },
    BuggyDropFsync,
    BuggyReorderFsync,
    BuggyPrematureRespond,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledDurableStorePlan {
    pub name: String,
    pub plan_kind: DurableStorePlanKind,
    pub wasm: Vec<u8>,
    pub code_size: usize,
    pub mem_pages: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DurableStoreEvent {
    Write { req_id: u32, key: u32, val: u32 },
    /// `upto_lsn == 0` acknowledges all previously emitted `Fsync` records up to `last_fsync_lsn`.
    FsyncDone { upto_lsn: u32 },
    Crash,
    Flush,
    Read { key: u32 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DurableEffect {
    WalAppend { lsn: u32, key: u32, val: u32 },
    Fsync { upto_lsn: u32 },
    Respond { req_id: u32, status: u32, lsn: u32 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DurableStoreRunResult {
    pub effects: Vec<DurableEffect>,
    pub reads: Vec<(u32, u32)>,
    pub digest: u32,
    pub fsync_count: u32,
    pub wal_append_count: u32,
    pub respond_ok_count: u32,
    pub fuel_used: u64,
    pub code_size: usize,
}

fn validate_durable_store_ir(ir: &MachineIr) -> Result<(), LowerError> {
    for ef in ["WalAppend", "Fsync", "Respond"] {
        if !ir.effects.iter().any(|e| e.name == ef) {
            return Err(LowerError::new(format!(
                "DurableStore lowering requires `effect {ef}`"
            )));
        }
    }
    for ev in ["write", "fsync_done", "crash"] {
        if !ir.events.iter().any(|e| e.name == ev) {
            return Err(LowerError::new(format!(
                "DurableStore lowering requires event `{ev}`"
            )));
        }
    }
    Ok(())
}

pub fn encode_durable_store_trace(events: &[DurableStoreEvent], obs_mode: u32) -> Vec<u8> {
    let mut buf = Vec::with_capacity(16 + events.len() * 16);
    buf.extend_from_slice(&(events.len() as u32).to_le_bytes());
    buf.extend_from_slice(&obs_mode.to_le_bytes());
    buf.extend_from_slice(&0u32.to_le_bytes());
    buf.extend_from_slice(&0u32.to_le_bytes());
    for &ev in events {
        let (op, a0, a1, a2) = match ev {
            DurableStoreEvent::Write { req_id, key, val } => (0u32, req_id, key, val),
            DurableStoreEvent::FsyncDone { upto_lsn } => (1u32, upto_lsn, 0, 0),
            DurableStoreEvent::Crash => (2u32, 0, 0, 0),
            DurableStoreEvent::Flush => (3u32, 0, 0, 0),
            DurableStoreEvent::Read { key } => (4u32, key, 0, 0),
        };
        buf.extend_from_slice(&op.to_le_bytes());
        buf.extend_from_slice(&a0.to_le_bytes());
        buf.extend_from_slice(&a1.to_le_bytes());
        buf.extend_from_slice(&a2.to_le_bytes());
    }
    buf
}

fn fnv_word(h: u32, w: u32) -> u32 {
    (h ^ w).wrapping_mul(FNV_PRIME)
}

#[derive(Debug, Default, Clone)]
pub struct DurableStoreRefModel {
    pub lsn: u32,
    pub durable_lsn: u32,
    pub last_fsync_lsn: u32,
    pub durable_kv: BTreeMap<u32, u32>,
    pub live_kv: BTreeMap<u32, u32>,
    pub pending: Vec<(u32, u32, u32, u32)>,
}

impl DurableStoreRefModel {
    pub fn new() -> Self {
        Self::default()
    }

    /// Reference exact-mode execution (`Fsync` per write, responses held until `FsyncDone`).
    pub fn run_exact_trace(
        &mut self,
        events: &[DurableStoreEvent],
    ) -> (Vec<DurableEffect>, Vec<(u32, u32)>, u32, u32) {
        let mut effects = Vec::new();
        let mut reads = Vec::new();
        let mut exact_hash = FNV_OFFSET_BASIS;
        let mut quotient_hash = FNV_OFFSET_BASIS;

        let mut push_eff = |eff: DurableEffect, eh: &mut u32, qh: &mut u32| {
            let (tag, e0, e1, e2) = match eff {
                DurableEffect::WalAppend { lsn, key, val } => (EFFECT_TAG_WAL_APPEND, lsn, key, val),
                DurableEffect::Fsync { upto_lsn } => (EFFECT_TAG_FSYNC, upto_lsn, 0, 0),
                DurableEffect::Respond { req_id, status, lsn } => {
                    (EFFECT_TAG_RESPOND, req_id, status, lsn)
                }
            };
            *eh = fnv_word(fnv_word(fnv_word(fnv_word(*eh, tag), e0), e1), e2);
            if tag == EFFECT_TAG_RESPOND {
                *qh = fnv_word(fnv_word(fnv_word(fnv_word(*qh, tag), e0), e1), e2);
            }
            effects.push(eff);
        };

        for &ev in events {
            match ev {
                DurableStoreEvent::Write { req_id, key, val } => {
                    self.lsn += 1;
                    self.live_kv.insert(key, val);
                    self.pending.push((self.lsn, req_id, key, val));
                    push_eff(
                        DurableEffect::WalAppend {
                            lsn: self.lsn,
                            key,
                            val,
                        },
                        &mut exact_hash,
                        &mut quotient_hash,
                    );
                    push_eff(
                        DurableEffect::Fsync { upto_lsn: self.lsn },
                        &mut exact_hash,
                        &mut quotient_hash,
                    );
                    self.last_fsync_lsn = self.lsn;
                }
                DurableStoreEvent::FsyncDone { upto_lsn } => {
                    let target = if upto_lsn == 0 {
                        self.last_fsync_lsn
                    } else {
                        upto_lsn.min(self.last_fsync_lsn)
                    };
                    if target > self.durable_lsn {
                        self.durable_lsn = target;
                    }
                    let mut keep = Vec::new();
                    for (e_lsn, e_req, e_key, e_val) in self.pending.drain(..) {
                        if e_lsn <= self.durable_lsn {
                            self.durable_kv.insert(e_key, e_val);
                            push_eff(
                                DurableEffect::Respond {
                                    req_id: e_req,
                                    status: 1,
                                    lsn: e_lsn,
                                },
                                &mut exact_hash,
                                &mut quotient_hash,
                            );
                        } else {
                            keep.push((e_lsn, e_req, e_key, e_val));
                        }
                    }
                    self.pending = keep;
                }
                DurableStoreEvent::Crash => {
                    self.lsn = self.durable_lsn;
                    self.last_fsync_lsn = self.durable_lsn;
                    self.pending.clear();
                    self.live_kv = self.durable_kv.clone();
                }
                DurableStoreEvent::Flush => {}
                DurableStoreEvent::Read { key } => {
                    let val = self.durable_kv.get(&key).copied().unwrap_or(0);
                    reads.push((key, val));
                    exact_hash = fnv_word(fnv_word(fnv_word(exact_hash, 0x5245_4144), key), val);
                    quotient_hash =
                        fnv_word(fnv_word(fnv_word(quotient_hash, 0x5245_4144), key), val);
                }
            }
        }
        (effects, reads, exact_hash, quotient_hash)
    }
}

fn emit_fnv_mix_local(b: &mut WasmMemBuilder, hash_loc: u32, word_loc: u32) {
    b.local_get(hash_loc)
        .local_get(word_loc)
        .i32_xor()
        .i32_const(FNV_PRIME as i32)
        .i32_mul()
        .local_set(hash_loc);
}

fn emit_fnv_mix_const(b: &mut WasmMemBuilder, hash_loc: u32, word: u32) {
    b.local_get(hash_loc)
        .i32_const(word as i32)
        .i32_xor()
        .i32_const(FNV_PRIME as i32)
        .i32_mul()
        .local_set(hash_loc);
}

#[allow(clippy::too_many_arguments)]
fn emit_durable_effect_record(
    b: &mut WasmMemBuilder,
    tag: u32,
    e0_loc: u32,
    e1_loc: Option<u32>,
    e2_loc: Option<u32>,
    eff_ptr_loc: u32,
    eff_cnt_loc: u32,
    counter_loc: u32,
    exact_hash_loc: u32,
    quotient_hash_loc: Option<u32>,
) {
    b.local_get(eff_ptr_loc)
        .i32_const(tag as i32)
        .i32_store(2, 0);
    b.local_get(eff_ptr_loc)
        .local_get(e0_loc)
        .i32_store(2, 4);
    b.local_get(eff_ptr_loc);
    match e1_loc {
        Some(l) => b.local_get(l),
        None => b.i32_const(0),
    };
    b.i32_store(2, 8);
    b.local_get(eff_ptr_loc);
    match e2_loc {
        Some(l) => b.local_get(l),
        None => b.i32_const(0),
    };
    b.i32_store(2, 12);

    b.local_get(eff_ptr_loc)
        .i32_const(16)
        .i32_add()
        .local_set(eff_ptr_loc);
    b.local_get(eff_cnt_loc)
        .i32_const(1)
        .i32_add()
        .local_set(eff_cnt_loc);
    b.local_get(counter_loc)
        .i32_const(1)
        .i32_add()
        .local_set(counter_loc);

    emit_fnv_mix_const(b, exact_hash_loc, tag);
    emit_fnv_mix_local(b, exact_hash_loc, e0_loc);
    match e1_loc {
        Some(l) => emit_fnv_mix_local(b, exact_hash_loc, l),
        None => emit_fnv_mix_const(b, exact_hash_loc, 0),
    }
    match e2_loc {
        Some(l) => emit_fnv_mix_local(b, exact_hash_loc, l),
        None => emit_fnv_mix_const(b, exact_hash_loc, 0),
    }

    if let Some(qh) = quotient_hash_loc {
        emit_fnv_mix_const(b, qh, tag);
        emit_fnv_mix_local(b, qh, e0_loc);
        match e1_loc {
            Some(l) => emit_fnv_mix_local(b, qh, l),
            None => emit_fnv_mix_const(b, qh, 0),
        }
        match e2_loc {
            Some(l) => emit_fnv_mix_local(b, qh, l),
            None => emit_fnv_mix_const(b, qh, 0),
        }
    }
}

fn build_durable_store_plan(
    ir: &MachineIr,
    name: &str,
    plan_kind: DurableStorePlanKind,
) -> Result<CompiledDurableStorePlan, LowerError> {
    validate_durable_store_ir(ir)?;
    let mut b = WasmMemBuilder::new("check", 2, DURABLE_MEM_PAGES, Some(DURABLE_MEM_PAGES));
    // Params: 0=ptr, 1=len
    // Locals:
    //  2=num_events, 3=obs_mode, 4=ev_idx, 5=in_ptr
    //  6=eff_ptr, 7=eff_cnt, 8=fsync_cnt, 9=wal_cnt, 10=resp_cnt
    // 11=read_ptr, 12=read_cnt
    // 13=exact_hash, 14=quotient_hash
    // 15=lsn, 16=durable_lsn, 17=last_fsync_lsn, 18=unflushed
    // 19=pend_head, 20=pend_tail
    // 21=op, 22=a0, 23=a1, 24=a2
    // 25=tmp0, 26=tmp1, 27=tmp2, 28=tmp3, 29=tmp4
    b.local_i32s(28);

    b.i32_const(0).i32_load(2, 0).local_set(2);
    b.i32_const(4).i32_load(2, 0).local_set(3);
    b.i32_const(0).local_set(4);
    b.i32_const(16).local_set(5);
    b.i32_const((DURABLE_EFFECT_OUT_BASE + 16) as i32)
        .local_set(6);
    b.i32_const(0).local_set(7);
    b.i32_const(0).local_set(8);
    b.i32_const(0).local_set(9);
    b.i32_const(0).local_set(10);
    b.i32_const((DURABLE_READ_OUT_BASE + 4) as i32)
        .local_set(11);
    b.i32_const(0).local_set(12);
    b.i32_const(FNV_OFFSET_BASIS as i32).local_set(13);
    b.i32_const(FNV_OFFSET_BASIS as i32).local_set(14);
    b.i32_const(0).local_set(15);
    b.i32_const(0).local_set(16);
    b.i32_const(0).local_set(17);
    b.i32_const(0).local_set(18);
    b.i32_const(0).local_set(19);
    b.i32_const(0).local_set(20);

    b.block_void().loop_void();
    b.local_get(4).local_get(2).i32_ge_u().br_if(1);

    // Load (op, a0, a1, a2)
    b.local_get(5).i32_load(2, 0).local_set(21);
    b.local_get(5).i32_load(2, 4).local_set(22);
    b.local_get(5).i32_load(2, 8).local_set(23);
    b.local_get(5).i32_load(2, 12).local_set(24);
    b.local_get(5).i32_const(16).i32_add().local_set(5);

    // op == 0: Write(req_id=a0, key=a1, val=a2)
    b.local_get(21).i32_eqz().if_void();
    {
        // lsn += 1
        b.local_get(15).i32_const(1).i32_add().local_set(15);
        // live_kv[key] = val
        b.i32_const(DURABLE_LIVE_KV_BASE)
            .local_get(23)
            .i32_const(2)
            .i32_shl()
            .i32_add()
            .local_get(24)
            .i32_store(2, 0);
        // pending_wal[pend_tail] = (lsn, req_id, key, val)
        b.i32_const(DURABLE_PENDING_BASE)
            .local_get(20)
            .i32_const(4)
            .i32_shl()
            .i32_add()
            .local_set(25);
        b.local_get(25).local_get(15).i32_store(2, 0);
        b.local_get(25).local_get(22).i32_store(2, 4);
        b.local_get(25).local_get(23).i32_store(2, 8);
        b.local_get(25).local_get(24).i32_store(2, 12);
        b.local_get(20).i32_const(1).i32_add().local_set(20);

        match plan_kind {
            DurableStorePlanKind::Exact => {
                emit_durable_effect_record(
                    &mut b,
                    EFFECT_TAG_WAL_APPEND,
                    15,
                    Some(23),
                    Some(24),
                    6,
                    7,
                    9,
                    13,
                    None,
                );
                emit_durable_effect_record(
                    &mut b,
                    EFFECT_TAG_FSYNC,
                    15,
                    None,
                    None,
                    6,
                    7,
                    8,
                    13,
                    None,
                );
                b.local_get(15).local_set(17);
                b.i32_const(0).local_set(18);
            }
            DurableStorePlanKind::GroupCommit { max_batch_ticks } => {
                emit_durable_effect_record(
                    &mut b,
                    EFFECT_TAG_WAL_APPEND,
                    15,
                    Some(23),
                    Some(24),
                    6,
                    7,
                    9,
                    13,
                    None,
                );
                b.local_get(18).i32_const(1).i32_add().local_set(18);
                b.local_get(18)
                    .i32_const(max_batch_ticks as i32)
                    .i32_ge_u()
                    .if_void();
                {
                    emit_durable_effect_record(
                        &mut b,
                        EFFECT_TAG_FSYNC,
                        15,
                        None,
                        None,
                        6,
                        7,
                        8,
                        13,
                        None,
                    );
                    b.local_get(15).local_set(17);
                    b.i32_const(0).local_set(18);
                }
                b.end();
            }
            DurableStorePlanKind::BuggyDropFsync => {
                emit_durable_effect_record(
                    &mut b,
                    EFFECT_TAG_WAL_APPEND,
                    15,
                    Some(23),
                    Some(24),
                    6,
                    7,
                    9,
                    13,
                    None,
                );
                // Bug: drops Fsync on every odd LSN!
                b.local_get(15).i32_const(1).i32_and().i32_eqz().if_void();
                {
                    emit_durable_effect_record(
                        &mut b,
                        EFFECT_TAG_FSYNC,
                        15,
                        None,
                        None,
                        6,
                        7,
                        8,
                        13,
                        None,
                    );
                    b.local_get(15).local_set(17);
                }
                b.end();
            }
            DurableStorePlanKind::BuggyReorderFsync => {
                // Bug: emits Fsync BEFORE WalAppend!
                emit_durable_effect_record(
                    &mut b,
                    EFFECT_TAG_FSYNC,
                    15,
                    None,
                    None,
                    6,
                    7,
                    8,
                    13,
                    None,
                );
                emit_durable_effect_record(
                    &mut b,
                    EFFECT_TAG_WAL_APPEND,
                    15,
                    Some(23),
                    Some(24),
                    6,
                    7,
                    9,
                    13,
                    None,
                );
                b.local_get(15).local_set(17);
            }
            DurableStorePlanKind::BuggyPrematureRespond => {
                emit_durable_effect_record(
                    &mut b,
                    EFFECT_TAG_WAL_APPEND,
                    15,
                    Some(23),
                    Some(24),
                    6,
                    7,
                    9,
                    13,
                    None,
                );
                emit_durable_effect_record(
                    &mut b,
                    EFFECT_TAG_FSYNC,
                    15,
                    None,
                    None,
                    6,
                    7,
                    8,
                    13,
                    None,
                );
                // Bug: emits Respond(req_id, Ok=1, lsn) BEFORE fsync_done!
                b.i32_const(1).local_set(26);
                emit_durable_effect_record(
                    &mut b,
                    EFFECT_TAG_RESPOND,
                    22,
                    Some(26),
                    Some(15),
                    6,
                    7,
                    10,
                    13,
                    Some(14),
                );
                b.local_get(15).local_set(17);
            }
        }
    }
    b.else_();
    {
        // op == 1: FsyncDone(upto_lsn=a0)
        b.local_get(21).i32_const(1).i32_eq().if_void();
        {
            // target (tmp0=25) = if a0 == 0 { last_fsync_lsn } else { min(a0, last_fsync_lsn) }
            b.local_get(22).i32_eqz().if_void();
            {
                b.local_get(17).local_set(25);
            }
            b.else_();
            {
                b.local_get(22).local_get(17).i32_lt_u().if_void();
                {
                    b.local_get(22).local_set(25);
                }
                b.else_();
                {
                    b.local_get(17).local_set(25);
                }
                b.end();
            }
            b.end();

            // if target > durable_lsn { durable_lsn = target }
            b.local_get(25).local_get(16).i32_gt_u().if_void();
            {
                b.local_get(25).local_set(16);
            }
            b.end();

            // Drain pending entries with e_lsn <= durable_lsn
            b.block_void().loop_void();
            b.local_get(19).local_get(20).i32_ge_u().br_if(1);
            b.i32_const(DURABLE_PENDING_BASE)
                .local_get(19)
                .i32_const(4)
                .i32_shl()
                .i32_add()
                .local_set(25);
            b.local_get(25).i32_load(2, 0).local_set(26); // e_lsn
            b.local_get(26).local_get(16).i32_gt_u().br_if(1);
            b.local_get(25).i32_load(2, 4).local_set(27); // e_req
            b.local_get(25).i32_load(2, 8).local_set(28); // e_key
            b.local_get(25).i32_load(2, 12).local_set(29); // e_val
            // durable_kv[e_key] = e_val
            b.i32_const(DURABLE_DURABLE_KV_BASE)
                .local_get(28)
                .i32_const(2)
                .i32_shl()
                .i32_add()
                .local_get(29)
                .i32_store(2, 0);
            if plan_kind != DurableStorePlanKind::BuggyPrematureRespond {
                // Emit Respond(e_req, status=1, e_lsn)
                b.i32_const(1).local_set(25);
                emit_durable_effect_record(
                    &mut b,
                    EFFECT_TAG_RESPOND,
                    27,
                    Some(25),
                    Some(26),
                    6,
                    7,
                    10,
                    13,
                    Some(14),
                );
            }
            b.local_get(19).i32_const(1).i32_add().local_set(19);
            b.br(0);
            b.end().end();
        }
        b.else_();
        {
            // op == 2: Crash
            b.local_get(21).i32_const(2).i32_eq().if_void();
            {
                b.local_get(16).local_set(15);
                b.local_get(16).local_set(17);
                b.i32_const(0).local_set(18);
                b.local_get(19).local_set(20);
                // Restore live_kv from durable_kv (64 * 4 = 256 bytes)
                b.i32_const(DURABLE_LIVE_KV_BASE)
                    .i32_const(DURABLE_DURABLE_KV_BASE)
                    .i32_const((DURABLE_MAX_KEYS * 4) as i32)
                    .memory_copy();
            }
            b.else_();
            {
                // op == 3: Flush
                b.local_get(21).i32_const(3).i32_eq().if_void();
                {
                    b.local_get(18).if_void();
                    {
                        emit_durable_effect_record(
                            &mut b,
                            EFFECT_TAG_FSYNC,
                            15,
                            None,
                            None,
                            6,
                            7,
                            8,
                            13,
                            None,
                        );
                        b.local_get(15).local_set(17);
                        b.i32_const(0).local_set(18);
                    }
                    b.end();
                }
                b.else_();
                {
                    // op == 4: Read(key=a0)
                    b.i32_const(DURABLE_DURABLE_KV_BASE)
                        .local_get(22)
                        .i32_const(2)
                        .i32_shl()
                        .i32_add()
                        .i32_load(2, 0)
                        .local_set(25);
                    b.local_get(11).local_get(22).i32_store(2, 0);
                    b.local_get(11).local_get(25).i32_store(2, 4);
                    b.local_get(11).i32_const(8).i32_add().local_set(11);
                    b.local_get(12).i32_const(1).i32_add().local_set(12);
                    emit_fnv_mix_const(&mut b, 13, 0x5245_4144);
                    emit_fnv_mix_local(&mut b, 13, 22);
                    emit_fnv_mix_local(&mut b, 13, 25);
                    emit_fnv_mix_const(&mut b, 14, 0x5245_4144);
                    emit_fnv_mix_local(&mut b, 14, 22);
                    emit_fnv_mix_local(&mut b, 14, 25);
                }
                b.end();
            }
            b.end();
        }
        b.end();
    }
    b.end();

    b.local_get(4).i32_const(1).i32_add().local_set(4);
    b.br(0);
    b.end().end();

    // Write EffectOut header & ReadOut header
    b.i32_const(DURABLE_EFFECT_OUT_BASE as i32)
        .local_get(7)
        .i32_store(2, 0);
    b.i32_const(DURABLE_EFFECT_OUT_BASE as i32)
        .local_get(8)
        .i32_store(2, 4);
    b.i32_const(DURABLE_EFFECT_OUT_BASE as i32)
        .local_get(9)
        .i32_store(2, 8);
    b.i32_const(DURABLE_EFFECT_OUT_BASE as i32)
        .local_get(10)
        .i32_store(2, 12);
    b.i32_const(DURABLE_READ_OUT_BASE as i32)
        .local_get(12)
        .i32_store(2, 0);

    // Return exact_hash if obs_mode == 0 else quotient_hash
    b.local_get(13)
        .local_get(14)
        .local_get(3)
        .i32_eqz()
        .select();

    let wasm = b
        .finish_mem_verified()
        .map_err(|e| LowerError::new(format!("durable_store `{name}` wasm invalid: {e:?}")))?;
    let code_size = wasm.len();
    Ok(CompiledDurableStorePlan {
        name: name.to_owned(),
        plan_kind,
        wasm,
        code_size,
        mem_pages: DURABLE_MEM_PAGES,
    })
}

pub fn lower_durable_store_exact(ir: &MachineIr) -> Result<CompiledDurableStorePlan, LowerError> {
    build_durable_store_plan(ir, "durable_store_exact", DurableStorePlanKind::Exact)
}

/// Opt-in group-commit plan: allowed ONLY when `durable_before_reply(max_batch_ticks)`
/// is explicitly declared on the machine or deployment!
pub fn lower_durable_store_group_commit(
    ir: &MachineIr,
    declared_contract: EffectEquivContract,
) -> Result<CompiledDurableStorePlan, LowerError> {
    let max_batch_ticks = match declared_contract {
        EffectEquivContract::DurableBeforeReply { max_batch_ticks } => max_batch_ticks,
        other => {
            return Err(LowerError::new(format!(
                "durable_store_group_commit requires opt-in `effect_equiv durable_before_reply(...)`, found `{other}`"
            )));
        }
    };
    build_durable_store_plan(
        ir,
        "durable_store_group_commit",
        DurableStorePlanKind::GroupCommit { max_batch_ticks },
    )
}

pub fn lower_durable_store_buggy_drop_fsync(
    ir: &MachineIr,
) -> Result<CompiledDurableStorePlan, LowerError> {
    build_durable_store_plan(
        ir,
        "durable_store_buggy_drop_fsync",
        DurableStorePlanKind::BuggyDropFsync,
    )
}

pub fn lower_durable_store_buggy_reorder_fsync(
    ir: &MachineIr,
) -> Result<CompiledDurableStorePlan, LowerError> {
    build_durable_store_plan(
        ir,
        "durable_store_buggy_reorder_fsync",
        DurableStorePlanKind::BuggyReorderFsync,
    )
}

pub fn lower_durable_store_buggy_premature_respond(
    ir: &MachineIr,
) -> Result<CompiledDurableStorePlan, LowerError> {
    build_durable_store_plan(
        ir,
        "durable_store_buggy_premature_respond",
        DurableStorePlanKind::BuggyPrematureRespond,
    )
}

pub fn run_durable_store_plan_wasm(
    plan: &CompiledDurableStorePlan,
    events: &[DurableStoreEvent],
    obs_mode: u32,
    fuel: u64,
) -> Result<DurableStoreRunResult, LowerError> {
    let module = parse_det_wasm(&plan.wasm)
        .map_err(|e| LowerError::new(format!("parse durable_store wasm: {e:?}")))?;
    let input = encode_durable_store_trace(events, obs_mode);
    let run = eval_module_bytes_with_config(&module, &input, fuel, VmMemoryConfig::default_4mib());
    let digest = match run.outcome {
        VmOutcome::Ok(Some(Val::I32(v))) => v,
        other => {
            return Err(LowerError::new(format!(
                "durable_store `{}` trapped or bad return: {other:?} (fuel_used={})",
                plan.name, run.fuel_used
            )));
        }
    };

    let eb = DURABLE_EFFECT_OUT_BASE;
    let effect_count = u32::from_le_bytes(run.memory[eb..eb + 4].try_into().unwrap());
    let fsync_count = u32::from_le_bytes(run.memory[eb + 4..eb + 8].try_into().unwrap());
    let wal_append_count = u32::from_le_bytes(run.memory[eb + 8..eb + 12].try_into().unwrap());
    let respond_ok_count = u32::from_le_bytes(run.memory[eb + 12..eb + 16].try_into().unwrap());

    let mut effects = Vec::with_capacity(effect_count as usize);
    for i in 0..effect_count as usize {
        let off = eb + 16 + i * 16;
        let tag = u32::from_le_bytes(run.memory[off..off + 4].try_into().unwrap());
        let e0 = u32::from_le_bytes(run.memory[off + 4..off + 8].try_into().unwrap());
        let e1 = u32::from_le_bytes(run.memory[off + 8..off + 12].try_into().unwrap());
        let e2 = u32::from_le_bytes(run.memory[off + 12..off + 16].try_into().unwrap());
        let eff = match tag {
            EFFECT_TAG_WAL_APPEND => DurableEffect::WalAppend {
                lsn: e0,
                key: e1,
                val: e2,
            },
            EFFECT_TAG_FSYNC => DurableEffect::Fsync { upto_lsn: e0 },
            EFFECT_TAG_RESPOND => DurableEffect::Respond {
                req_id: e0,
                status: e1,
                lsn: e2,
            },
            other => {
                return Err(LowerError::new(format!(
                    "unknown DurableStore effect tag {other}"
                )));
            }
        };
        effects.push(eff);
    }

    let rb = DURABLE_READ_OUT_BASE;
    let read_count = u32::from_le_bytes(run.memory[rb..rb + 4].try_into().unwrap());
    let mut reads = Vec::with_capacity(read_count as usize);
    for i in 0..read_count as usize {
        let off = rb + 4 + i * 8;
        let k = u32::from_le_bytes(run.memory[off..off + 4].try_into().unwrap());
        let v = u32::from_le_bytes(run.memory[off + 4..off + 8].try_into().unwrap());
        reads.push((k, v));
    }

    Ok(DurableStoreRunResult {
        effects,
        reads,
        digest,
        fsync_count,
        wal_append_count,
        respond_ok_count,
        fuel_used: run.fuel_used,
        code_size: plan.code_size,
    })
}

/// Deterministic burst WAL workload with 4 bursts of 8 writes (32 writes),
/// an uncommitted write followed by `Crash`, post-crash read verification,
/// and a post-crash flushed write + read.
///
/// Exact baseline emits 34 `Fsync`s; group-commit (`max_batch_ticks = 8`)
/// emits 5 `Fsync`s (6.80x reduction, >= 4x gate) with identical responses
/// and crash-recovered KV state!
pub fn burst_durable_store_trace() -> Vec<DurableStoreEvent> {
    let mut trace = Vec::with_capacity(48);
    let mut req_id = 1u32;
    for burst in 0..4u32 {
        for j in 0..8u32 {
            let key = (burst * 8 + j) % DURABLE_MAX_KEYS;
            let val = 1000 + req_id * 7;
            trace.push(DurableStoreEvent::Write { req_id, key, val });
            req_id += 1;
        }
        trace.push(DurableStoreEvent::FsyncDone { upto_lsn: 0 });
    }
    // Uncommitted write right before crash — MUST NOT be acknowledged or survive crash!
    trace.push(DurableStoreEvent::Write {
        req_id: 900,
        key: 3,
        val: 0xDEAD_BEEF,
    });
    trace.push(DurableStoreEvent::Crash);
    // Verify key 3 rolled back to its committed pre-crash value (req_id 4 => 1028), not 0xDEADBEEF.
    trace.push(DurableStoreEvent::Read { key: 3 });
    trace.push(DurableStoreEvent::Read { key: 15 });
    // Post-crash committed write via Flush + FsyncDone.
    trace.push(DurableStoreEvent::Write {
        req_id: 901,
        key: 3,
        val: 0xCAFE_BABE,
    });
    trace.push(DurableStoreEvent::Flush);
    trace.push(DurableStoreEvent::FsyncDone { upto_lsn: 0 });
    trace.push(DurableStoreEvent::Read { key: 3 });
    trace
}

// ============================================================================
// Renderer ABI & Constants (> 4 MiB Zero-Copy Framebuffer, PR-37)
// ============================================================================

pub const RENDERER_WIDTH: u32 = 1280;
pub const RENDERER_HEIGHT: u32 = 1024;
pub const RENDERER_PIXELS: usize = (RENDERER_WIDTH as usize) * (RENDERER_HEIGHT as usize);
pub const RENDERER_FB_BYTES: usize = RENDERER_PIXELS * 4; // 5,242,880 bytes = 5.0 MiB = 80 pages
pub const RENDERER_EFFECT_OUT_BASE: usize = 0x10000;
pub const RENDERER_FB_BASE: usize = 0x20000; // Page 2
pub const RENDERER_MEM_PAGES: u32 = 82; // 2 control/effect pages + 80 framebuffer pages (> 64!)
pub const RENDERER_MAX_MEM_PAGES: u32 = 96; // 6 MiB config cap for DetVm & holw-core replay

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RendererPlanKind {
    FullRedraw,
    DirtyRect,
    BuggyStaleDirtyRect,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledRendererPlan {
    pub name: String,
    pub plan_kind: RendererPlanKind,
    pub wasm: Vec<u8>,
    pub code_size: usize,
    pub mem_pages: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RendererFrameCmd {
    DrawRect {
        x: u32,
        y: u32,
        w: u32,
        h: u32,
        color: u32,
    },
    Clear {
        bg_byte: u8,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PresentFrameEffect {
    pub frame_id: u32,
    pub width: u32,
    pub height: u32,
    pub dirty_x: u32,
    pub dirty_y: u32,
    pub dirty_w: u32,
    pub dirty_h: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RendererRunResult {
    pub effects: Vec<PresentFrameEffect>,
    pub framebuffer: Vec<u8>,
    pub digest: u32,
    pub total_fuel: u64,
    pub avg_frame_fuel: u64,
    pub code_size: usize,
}

fn validate_renderer_ir(ir: &MachineIr) -> Result<(), LowerError> {
    let fb = ir
        .buffers
        .iter()
        .find(|b| b.name == "framebuffer")
        .ok_or_else(|| LowerError::new("Renderer lowering requires `buffer framebuffer`"))?;
    if fb.size_bytes != RENDERER_FB_BYTES as u64 {
        return Err(LowerError::new(format!(
            "Renderer framebuffer size {} bytes != expected {} bytes",
            fb.size_bytes, RENDERER_FB_BYTES
        )));
    }
    if !ir.effects.iter().any(|e| e.name == "PresentFrame") {
        return Err(LowerError::new(
            "Renderer lowering requires `effect PresentFrame`",
        ));
    }
    Ok(())
}

pub fn encode_renderer_trace(
    bg_byte: u8,
    cmds: &[RendererFrameCmd],
    obs_mode: u32,
) -> Vec<u8> {
    let mut buf = Vec::with_capacity(16 + cmds.len() * 24);
    buf.extend_from_slice(&(cmds.len() as u32).to_le_bytes());
    buf.extend_from_slice(&u32::from(bg_byte).to_le_bytes());
    buf.extend_from_slice(&obs_mode.to_le_bytes());
    buf.extend_from_slice(&0u32.to_le_bytes());
    for &cmd in cmds {
        let (op, x, y, w, h, color) = match cmd {
            RendererFrameCmd::DrawRect { x, y, w, h, color } => (0u32, x, y, w, h, color),
            RendererFrameCmd::Clear { bg_byte } => (1u32, u32::from(bg_byte), 0, 0, 0, 0),
        };
        buf.extend_from_slice(&op.to_le_bytes());
        buf.extend_from_slice(&x.to_le_bytes());
        buf.extend_from_slice(&y.to_le_bytes());
        buf.extend_from_slice(&w.to_le_bytes());
        buf.extend_from_slice(&h.to_le_bytes());
        buf.extend_from_slice(&color.to_le_bytes());
    }
    buf
}

fn read_fb_pixel_u32(fb: &[u8], x: u32, y: u32) -> u32 {
    let off = ((y as usize) * (RENDERER_WIDTH as usize) + (x as usize)) * 4;
    u32::from_le_bytes(fb[off..off + 4].try_into().unwrap())
}

/// Pure Rust reference full-redraw model computing exact zero-copy framebuffer
/// bytes, exact effect digest (`obs_mode = 0`), and framebuffer probe digest (`obs_mode = 1`).
pub fn eval_renderer_reference(
    bg_byte: u8,
    cmds: &[RendererFrameCmd],
) -> (Vec<PresentFrameEffect>, Vec<u8>, u32, u32) {
    let mut fb = vec![bg_byte; RENDERER_FB_BYTES];
    let mut cur_bg = bg_byte;
    let mut effects = Vec::with_capacity(cmds.len());
    let mut exact_hash = FNV_OFFSET_BASIS;
    let mut probe_hash = FNV_OFFSET_BASIS;
    let mut prev_x = 0u32;
    let mut prev_y = 0u32;
    let mut prev_w = 0u32;
    let mut prev_h = 0u32;

    for (idx, &cmd) in cmds.iter().enumerate() {
        let frame_id = (idx as u32) + 1;
        let (x, y, w, h) = match cmd {
            RendererFrameCmd::DrawRect { x, y, w, h, color } => {
                fb.fill(cur_bg);
                let cbytes = color.to_le_bytes();
                for ry in 0..h {
                    let row_start = ((y + ry) as usize * RENDERER_WIDTH as usize + x as usize) * 4;
                    for rx in 0..w as usize {
                        let off = row_start + rx * 4;
                        fb[off..off + 4].copy_from_slice(&cbytes);
                    }
                }
                (x, y, w, h)
            }
            RendererFrameCmd::Clear { bg_byte: nb } => {
                cur_bg = nb;
                fb.fill(cur_bg);
                (0, 0, 0, 0)
            }
        };

        let eff = PresentFrameEffect {
            frame_id,
            width: RENDERER_WIDTH,
            height: RENDERER_HEIGHT,
            dirty_x: 0,
            dirty_y: 0,
            dirty_w: RENDERER_WIDTH,
            dirty_h: RENDERER_HEIGHT,
        };
        effects.push(eff);

        let p0 = read_fb_pixel_u32(&fb, 0, 0);
        let p1 = read_fb_pixel_u32(&fb, RENDERER_WIDTH - 1, RENDERER_HEIGHT - 1);
        let p2 = read_fb_pixel_u32(&fb, x, y);
        let p3 = read_fb_pixel_u32(&fb, x + (w >> 1), y + (h >> 1));
        let p4 = read_fb_pixel_u32(&fb, prev_x, prev_y);
        let p5 = read_fb_pixel_u32(&fb, prev_x + (prev_w >> 1), prev_y + (prev_h >> 1));

        for wv in [
            frame_id,
            RENDERER_WIDTH,
            RENDERER_HEIGHT,
            eff.dirty_x,
            eff.dirty_y,
            eff.dirty_w,
            eff.dirty_h,
            p0,
            p1,
            p2,
            p3,
            p4,
            p5,
        ] {
            exact_hash = fnv_word(exact_hash, wv);
        }
        for wv in [
            frame_id,
            RENDERER_WIDTH,
            RENDERER_HEIGHT,
            p0,
            p1,
            p2,
            p3,
            p4,
            p5,
        ] {
            probe_hash = fnv_word(probe_hash, wv);
        }

        prev_x = x;
        prev_y = y;
        prev_w = w;
        prev_h = h;
    }

    (effects, fb, exact_hash, probe_hash)
}

fn emit_probe_pixel_load(
    b: &mut WasmMemBuilder,
    px_expr: impl FnOnce(&mut WasmMemBuilder),
    py_expr: impl FnOnce(&mut WasmMemBuilder),
    out_loc: u32,
) {
    // addr = RENDERER_FB_BASE + (py * 1280 + px) * 4
    py_expr(b);
    b.i32_const(RENDERER_WIDTH as i32).i32_mul();
    px_expr(b);
    b.i32_add()
        .i32_const(2)
        .i32_shl()
        .i32_const(RENDERER_FB_BASE as i32)
        .i32_add()
        .i32_load(2, 0)
        .local_set(out_loc);
}

#[allow(clippy::too_many_arguments)]
fn emit_draw_rect_loop(
    b: &mut WasmMemBuilder,
    x_loc: u32,
    y_loc: u32,
    w_loc: u32,
    h_loc: u32,
    color_loc: u32,
    ry_loc: u32,
    rx_loc: u32,
    row_ptr_loc: u32,
) {
    // row_ptr = FB_BASE + (y * 1280 + x) * 4
    b.local_get(y_loc)
        .i32_const(RENDERER_WIDTH as i32)
        .i32_mul()
        .local_get(x_loc)
        .i32_add()
        .i32_const(2)
        .i32_shl()
        .i32_const(RENDERER_FB_BASE as i32)
        .i32_add()
        .local_set(row_ptr_loc);
    b.i32_const(0).local_set(ry_loc);
    b.block_void().loop_void();
    b.local_get(ry_loc).local_get(h_loc).i32_ge_u().br_if(1);
    b.i32_const(0).local_set(rx_loc);
    b.block_void().loop_void();
    b.local_get(rx_loc).local_get(w_loc).i32_ge_u().br_if(1);
    b.local_get(row_ptr_loc)
        .local_get(rx_loc)
        .i32_const(2)
        .i32_shl()
        .i32_add()
        .local_get(color_loc)
        .i32_store(2, 0);
    b.local_get(rx_loc).i32_const(1).i32_add().local_set(rx_loc);
    b.br(0);
    b.end().end();
    b.local_get(row_ptr_loc)
        .i32_const((RENDERER_WIDTH * 4) as i32)
        .i32_add()
        .local_set(row_ptr_loc);
    b.local_get(ry_loc).i32_const(1).i32_add().local_set(ry_loc);
    b.br(0);
    b.end().end();
}

#[allow(clippy::too_many_arguments)]
fn emit_erase_rect_rows(
    b: &mut WasmMemBuilder,
    x_loc: u32,
    y_loc: u32,
    w_loc: u32,
    h_loc: u32,
    bg_loc: u32,
    ry_loc: u32,
    row_ptr_loc: u32,
    row_bytes_loc: u32,
) {
    b.local_get(w_loc)
        .i32_const(2)
        .i32_shl()
        .local_set(row_bytes_loc);
    b.local_get(y_loc)
        .i32_const(RENDERER_WIDTH as i32)
        .i32_mul()
        .local_get(x_loc)
        .i32_add()
        .i32_const(2)
        .i32_shl()
        .i32_const(RENDERER_FB_BASE as i32)
        .i32_add()
        .local_set(row_ptr_loc);
    b.i32_const(0).local_set(ry_loc);
    b.block_void().loop_void();
    b.local_get(ry_loc).local_get(h_loc).i32_ge_u().br_if(1);
    b.local_get(row_ptr_loc)
        .local_get(bg_loc)
        .local_get(row_bytes_loc)
        .memory_fill();
    b.local_get(row_ptr_loc)
        .i32_const((RENDERER_WIDTH * 4) as i32)
        .i32_add()
        .local_set(row_ptr_loc);
    b.local_get(ry_loc).i32_const(1).i32_add().local_set(ry_loc);
    b.br(0);
    b.end().end();
}

fn build_renderer_plan(
    ir: &MachineIr,
    name: &str,
    plan_kind: RendererPlanKind,
) -> Result<CompiledRendererPlan, LowerError> {
    validate_renderer_ir(ir)?;
    let mut b = WasmMemBuilder::new("check", 2, RENDERER_MEM_PAGES, Some(RENDERER_MEM_PAGES));
    // Params: 0=ptr, 1=len
    // Locals:
    //  2=num_frames, 3=bg_byte, 4=obs_mode, 5=f_idx, 6=in_ptr, 7=eff_ptr
    //  8=exact_hash, 9=probe_hash
    // 10=initialized, 11=has_prev, 12=prev_x, 13=prev_y, 14=prev_w, 15=prev_h
    // 16=op, 17=x, 18=y, 19=w, 20=h, 21=color
    // 22=dirty_x, 23=dirty_y, 24=dirty_w, 25=dirty_h
    // 26=ry, 27=rx, 28=row_ptr, 29=row_bytes, 30=tmp, 31=frame_id
    b.local_i32s(30);

    b.i32_const(0).i32_load(2, 0).local_set(2);
    b.i32_const(4).i32_load(2, 0).local_set(3);
    b.i32_const(8).i32_load(2, 0).local_set(4);
    b.i32_const(0).local_set(5);
    b.i32_const(16).local_set(6);
    b.i32_const((RENDERER_EFFECT_OUT_BASE + 4) as i32)
        .local_set(7);
    b.i32_const(FNV_OFFSET_BASIS as i32).local_set(8);
    b.i32_const(FNV_OFFSET_BASIS as i32).local_set(9);
    b.i32_const(0).local_set(10);
    b.i32_const(0).local_set(11);
    b.i32_const(0).local_set(12);
    b.i32_const(0).local_set(13);
    b.i32_const(0).local_set(14);
    b.i32_const(0).local_set(15);

    b.block_void().loop_void();
    b.local_get(5).local_get(2).i32_ge_u().br_if(1);

    // frame_id = f_idx + 1
    b.local_get(5).i32_const(1).i32_add().local_set(31);

    // Load (op, x, y, w, h, color)
    b.local_get(6).i32_load(2, 0).local_set(16);
    b.local_get(6).i32_load(2, 4).local_set(17);
    b.local_get(6).i32_load(2, 8).local_set(18);
    b.local_get(6).i32_load(2, 12).local_set(19);
    b.local_get(6).i32_load(2, 16).local_set(20);
    b.local_get(6).i32_load(2, 20).local_set(21);
    b.local_get(6).i32_const(24).i32_add().local_set(6);

    // Default dirty rect = full screen (0, 0, W, H)
    b.i32_const(0).local_set(22);
    b.i32_const(0).local_set(23);
    b.i32_const(RENDERER_WIDTH as i32).local_set(24);
    b.i32_const(RENDERER_HEIGHT as i32).local_set(25);

    // op == 0: DrawRect
    b.local_get(16).i32_eqz().if_void();
    {
        match plan_kind {
            RendererPlanKind::FullRedraw => {
                // Full-screen fill + draw rect on every frame!
                b.i32_const(RENDERER_FB_BASE as i32)
                    .local_get(3)
                    .i32_const(RENDERER_FB_BYTES as i32)
                    .memory_fill();
                emit_draw_rect_loop(&mut b, 17, 18, 19, 20, 21, 26, 27, 28);
            }
            RendererPlanKind::DirtyRect | RendererPlanKind::BuggyStaleDirtyRect => {
                b.local_get(10).i32_eqz().if_void();
                {
                    // Initial frame: fill full framebuffer once, then draw rect.
                    b.i32_const(RENDERER_FB_BASE as i32)
                        .local_get(3)
                        .i32_const(RENDERER_FB_BYTES as i32)
                        .memory_fill();
                    emit_draw_rect_loop(&mut b, 17, 18, 19, 20, 21, 26, 27, 28);
                    b.i32_const(1).local_set(10);
                }
                b.else_();
                {
                    // Sparse frame: erase ONLY prev_rect (omitted in BuggyStaleDirtyRect!)
                    if plan_kind == RendererPlanKind::DirtyRect {
                        b.local_get(11).if_void();
                        {
                            emit_erase_rect_rows(&mut b, 12, 13, 14, 15, 3, 26, 28, 29);
                        }
                        b.end();
                    }
                    // Draw ONLY new rect
                    emit_draw_rect_loop(&mut b, 17, 18, 19, 20, 21, 26, 27, 28);

                    // Compute dirty bounding box = union(prev_rect, new_rect) if has_prev else new_rect
                    b.local_get(11).if_void();
                    {
                        // dirty_x = min(prev_x, x)
                        b.local_get(12)
                            .local_get(17)
                            .local_get(12)
                            .local_get(17)
                            .i32_lt_u()
                            .select()
                            .local_set(22);
                        // dirty_y = min(prev_y, y)
                        b.local_get(13)
                            .local_get(18)
                            .local_get(13)
                            .local_get(18)
                            .i32_lt_u()
                            .select()
                            .local_set(23);
                        // max_x2 = max(prev_x + prev_w, x + w); dirty_w = max_x2 - dirty_x
                        b.local_get(12).local_get(14).i32_add().local_set(29);
                        b.local_get(17).local_get(19).i32_add().local_set(30);
                        b.local_get(29)
                            .local_get(30)
                            .local_get(29)
                            .local_get(30)
                            .i32_gt_u()
                            .select()
                            .local_get(22)
                            .i32_sub()
                            .local_set(24);
                        // max_y2 = max(prev_y + prev_h, y + h); dirty_h = max_y2 - dirty_y
                        b.local_get(13).local_get(15).i32_add().local_set(29);
                        b.local_get(18).local_get(20).i32_add().local_set(30);
                        b.local_get(29)
                            .local_get(30)
                            .local_get(29)
                            .local_get(30)
                            .i32_gt_u()
                            .select()
                            .local_get(23)
                            .i32_sub()
                            .local_set(25);
                    }
                    b.else_();
                    {
                        b.local_get(17).local_set(22);
                        b.local_get(18).local_set(23);
                        b.local_get(19).local_set(24);
                        b.local_get(20).local_set(25);
                    }
                    b.end();
                }
                b.end();
            }
        }
    }
    b.else_();
    {
        // op == 1: Clear(bg_byte=x)
        b.local_get(17).local_set(3);
        b.i32_const(RENDERER_FB_BASE as i32)
            .local_get(3)
            .i32_const(RENDERER_FB_BYTES as i32)
            .memory_fill();
        b.i32_const(1).local_set(10);
        b.i32_const(0).local_set(11);
        b.i32_const(0).local_set(17);
        b.i32_const(0).local_set(18);
        b.i32_const(0).local_set(19);
        b.i32_const(0).local_set(20);
    }
    b.end();

    // Emit PresentFrame(frame_id, W, H, dirty_x, dirty_y, dirty_w, dirty_h)
    b.local_get(7).local_get(31).i32_store(2, 0);
    b.local_get(7)
        .i32_const(RENDERER_WIDTH as i32)
        .i32_store(2, 4);
    b.local_get(7)
        .i32_const(RENDERER_HEIGHT as i32)
        .i32_store(2, 8);
    b.local_get(7).local_get(22).i32_store(2, 12);
    b.local_get(7).local_get(23).i32_store(2, 16);
    b.local_get(7).local_get(24).i32_store(2, 20);
    b.local_get(7).local_get(25).i32_store(2, 24);
    b.local_get(7).i32_const(28).i32_add().local_set(7);

    // Mix PresentFrame header into exact_hash & probe_hash
    emit_fnv_mix_local(&mut b, 8, 31);
    emit_fnv_mix_const(&mut b, 8, RENDERER_WIDTH);
    emit_fnv_mix_const(&mut b, 8, RENDERER_HEIGHT);
    emit_fnv_mix_local(&mut b, 8, 22);
    emit_fnv_mix_local(&mut b, 8, 23);
    emit_fnv_mix_local(&mut b, 8, 24);
    emit_fnv_mix_local(&mut b, 8, 25);

    emit_fnv_mix_local(&mut b, 9, 31);
    emit_fnv_mix_const(&mut b, 9, RENDERER_WIDTH);
    emit_fnv_mix_const(&mut b, 9, RENDERER_HEIGHT);

    // Read 6 zero-copy framebuffer probe pixels directly from linear memory!
    // p0 = fb(0, 0)
    emit_probe_pixel_load(&mut b, |b| { b.i32_const(0); }, |b| { b.i32_const(0); }, 30);
    emit_fnv_mix_local(&mut b, 8, 30);
    emit_fnv_mix_local(&mut b, 9, 30);

    // p1 = fb(W-1, H-1)
    emit_probe_pixel_load(
        &mut b,
        |b| { b.i32_const((RENDERER_WIDTH - 1) as i32); },
        |b| { b.i32_const((RENDERER_HEIGHT - 1) as i32); },
        30,
    );
    emit_fnv_mix_local(&mut b, 8, 30);
    emit_fnv_mix_local(&mut b, 9, 30);

    // p2 = fb(x, y)
    emit_probe_pixel_load(&mut b, |b| { b.local_get(17); }, |b| { b.local_get(18); }, 30);
    emit_fnv_mix_local(&mut b, 8, 30);
    emit_fnv_mix_local(&mut b, 9, 30);

    // p3 = fb(x + w/2, y + h/2)
    emit_probe_pixel_load(
        &mut b,
        |b| { b.local_get(17).local_get(19).i32_const(1).i32_shr_u().i32_add(); },
        |b| { b.local_get(18).local_get(20).i32_const(1).i32_shr_u().i32_add(); },
        30,
    );
    emit_fnv_mix_local(&mut b, 8, 30);
    emit_fnv_mix_local(&mut b, 9, 30);

    // p4 = fb(prev_x, prev_y) — directly detects stale pixels if prev_rect was not erased!
    emit_probe_pixel_load(&mut b, |b| { b.local_get(12); }, |b| { b.local_get(13); }, 30);
    emit_fnv_mix_local(&mut b, 8, 30);
    emit_fnv_mix_local(&mut b, 9, 30);

    // p5 = fb(prev_x + prev_w/2, prev_y + prev_h/2)
    emit_probe_pixel_load(
        &mut b,
        |b| { b.local_get(12).local_get(14).i32_const(1).i32_shr_u().i32_add(); },
        |b| { b.local_get(13).local_get(15).i32_const(1).i32_shr_u().i32_add(); },
        30,
    );
    emit_fnv_mix_local(&mut b, 8, 30);
    emit_fnv_mix_local(&mut b, 9, 30);

    // Update prev_rect tracking
    b.local_get(16).i32_eqz().if_void();
    {
        b.i32_const(1).local_set(11);
        b.local_get(17).local_set(12);
        b.local_get(18).local_set(13);
        b.local_get(19).local_set(14);
        b.local_get(20).local_set(15);
    }
    b.else_();
    {
        b.i32_const(0).local_set(11);
        b.i32_const(0).local_set(12);
        b.i32_const(0).local_set(13);
        b.i32_const(0).local_set(14);
        b.i32_const(0).local_set(15);
    }
    b.end();

    b.local_get(5).i32_const(1).i32_add().local_set(5);
    b.br(0);
    b.end().end();

    // Store effect_count = num_frames
    b.i32_const(RENDERER_EFFECT_OUT_BASE as i32)
        .local_get(2)
        .i32_store(2, 0);

    // Return exact_hash if obs_mode == 0 else probe_hash
    b.local_get(8)
        .local_get(9)
        .local_get(4)
        .i32_eqz()
        .select();

    let wasm = b
        .finish_mem_verified()
        .map_err(|e| LowerError::new(format!("renderer `{name}` wasm invalid: {e:?}")))?;
    let code_size = wasm.len();
    Ok(CompiledRendererPlan {
        name: name.to_owned(),
        plan_kind,
        wasm,
        code_size,
        mem_pages: RENDERER_MEM_PAGES,
    })
}

pub fn lower_renderer_full_redraw(ir: &MachineIr) -> Result<CompiledRendererPlan, LowerError> {
    build_renderer_plan(ir, "renderer_full_redraw", RendererPlanKind::FullRedraw)
}

/// Opt-in dirty-rect plan: allowed ONLY when `effect_equiv dirty_rect(...)` is declared!
pub fn lower_renderer_dirty_rect(
    ir: &MachineIr,
    declared_contract: EffectEquivContract,
) -> Result<CompiledRendererPlan, LowerError> {
    if !matches!(declared_contract, EffectEquivContract::DirtyRect { .. }) {
        return Err(LowerError::new(format!(
            "renderer_dirty_rect requires opt-in `effect_equiv dirty_rect(...)`, found `{declared_contract}`"
        )));
    }
    build_renderer_plan(ir, "renderer_dirty_rect", RendererPlanKind::DirtyRect)
}

pub fn lower_renderer_buggy_stale_dirty_rect(
    ir: &MachineIr,
) -> Result<CompiledRendererPlan, LowerError> {
    build_renderer_plan(
        ir,
        "renderer_buggy_stale_dirty_rect",
        RendererPlanKind::BuggyStaleDirtyRect,
    )
}

pub fn run_renderer_plan_wasm(
    plan: &CompiledRendererPlan,
    bg_byte: u8,
    cmds: &[RendererFrameCmd],
    obs_mode: u32,
    fuel: u64,
) -> Result<RendererRunResult, LowerError> {
    let module = parse_det_wasm(&plan.wasm)
        .map_err(|e| LowerError::new(format!("parse renderer wasm: {e:?}")))?;
    let input = encode_renderer_trace(bg_byte, cmds, obs_mode);
    let cfg = VmMemoryConfig::with_max_pages(RENDERER_MAX_MEM_PAGES);
    let run = eval_module_bytes_with_config(&module, &input, fuel, cfg);
    let digest = match run.outcome {
        VmOutcome::Ok(Some(Val::I32(v))) => v,
        other => {
            return Err(LowerError::new(format!(
                "renderer `{}` trapped or bad return: {other:?} (fuel_used={})",
                plan.name, run.fuel_used
            )));
        }
    };

    let eb = RENDERER_EFFECT_OUT_BASE;
    let effect_count = u32::from_le_bytes(run.memory[eb..eb + 4].try_into().unwrap());
    let mut effects = Vec::with_capacity(effect_count as usize);
    for i in 0..effect_count as usize {
        let off = eb + 4 + i * 28;
        let read_u32 = |d: usize| u32::from_le_bytes(run.memory[off + d..off + d + 4].try_into().unwrap());
        effects.push(PresentFrameEffect {
            frame_id: read_u32(0),
            width: read_u32(4),
            height: read_u32(8),
            dirty_x: read_u32(12),
            dirty_y: read_u32(16),
            dirty_w: read_u32(20),
            dirty_h: read_u32(24),
        });
    }

    let fb_end = RENDERER_FB_BASE + RENDERER_FB_BYTES;
    if run.memory.len() < fb_end {
        return Err(LowerError::new("renderer linear memory smaller than framebuffer"));
    }
    let framebuffer = run.memory[RENDERER_FB_BASE..fb_end].to_vec();
    let frame_count = cmds.len().max(1) as u64;

    Ok(RendererRunResult {
        effects,
        framebuffer,
        digest,
        total_fuel: run.fuel_used,
        avg_frame_fuel: run.fuel_used / frame_count,
        code_size: plan.code_size,
    })
}

/// Deterministic 10-frame sparse-update benchmark workload (moving 64x64 sprite
/// across a 1280x1024 = 5.0 MiB zero-copy framebuffer).
pub fn sparse_renderer_trace() -> (u8, Vec<RendererFrameCmd>) {
    let bg_byte = 0x10u8;
    let mut cmds = Vec::with_capacity(10);
    for i in 0..10u32 {
        cmds.push(RendererFrameCmd::DrawRect {
            x: 80 + i * 96,
            y: 64 + i * 72,
            w: 64,
            h: 64,
            color: 0xFF00_0000 | ((i + 1) * 0x0015_2311),
        });
    }
    (bg_byte, cmds)
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use holw_sdk::detwasm::{eval_module_bytes_with_config, parse_det_wasm, Trap, VmMemoryConfig, VmOutcome};
    use wrela_ir::{compile_wrela_file, EffectEquivContract};

    use super::*;

    fn machine_path(file: &str) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../specs/contracts")
            .join(file)
    }

    #[test]
    fn durable_store_exact_vs_group_commit_and_negative_controls() {
        let prog = compile_wrela_file(&machine_path("durable_store.wrela"))
            .expect("compile durable_store.wrela");
        let ir = &prog.machines["DurableStore"];

        // Opt-in gate: group commit rejected under strict Exact default!
        assert!(lower_durable_store_group_commit(ir, EffectEquivContract::Exact).is_err());

        let exact_plan = lower_durable_store_exact(ir).expect("lower exact");
        let gc_plan = lower_durable_store_group_commit(
            ir,
            prog.effective_effect_equiv("DurableStore"),
        )
        .expect("lower group commit");
        let drop_plan = lower_durable_store_buggy_drop_fsync(ir).expect("lower drop");
        let reord_plan = lower_durable_store_buggy_reorder_fsync(ir).expect("lower reorder");
        let prem_plan = lower_durable_store_buggy_premature_respond(ir).expect("lower premature");

        let trace = burst_durable_store_trace();
        let mut ref_model = DurableStoreRefModel::new();
        let (ref_effects, ref_reads, ref_exact_digest, ref_quot_digest) =
            ref_model.run_exact_trace(&trace);

        let exact_obs0 =
            run_durable_store_plan_wasm(&exact_plan, &trace, 0, 5_000_000).expect("exact obs0");
        let exact_obs1 =
            run_durable_store_plan_wasm(&exact_plan, &trace, 1, 5_000_000).expect("exact obs1");
        assert_eq!(exact_obs0.effects, ref_effects);
        assert_eq!(exact_obs0.reads, ref_reads);
        assert_eq!(exact_obs0.digest, ref_exact_digest);
        assert_eq!(exact_obs1.digest, ref_quot_digest);

        let gc_obs0 = run_durable_store_plan_wasm(&gc_plan, &trace, 0, 5_000_000).expect("gc obs0");
        let gc_obs1 = run_durable_store_plan_wasm(&gc_plan, &trace, 1, 5_000_000).expect("gc obs1");
        // Under exact effect trace refinement (obs_mode=0), group_commit differs from exact!
        assert_ne!(gc_obs0.digest, ref_exact_digest);
        // Under opt-in durable_before_reply quotient (obs_mode=1), responses & post-crash reads match!
        assert_eq!(gc_obs1.digest, ref_quot_digest);
        assert_eq!(gc_obs1.reads, ref_reads);
        assert_eq!(gc_obs1.reads[0], (3, 1028), "key 3 must recover committed value after crash");
        assert_eq!(gc_obs1.reads[2], (3, 0xCAFE_BABE), "post-crash write must persist");

        // Perf gate: >= 4x Fsync count reduction!
        assert_eq!(exact_obs0.fsync_count, 34);
        assert_eq!(gc_obs0.fsync_count, 5);
        assert!(
            exact_obs0.fsync_count >= gc_obs0.fsync_count * 4,
            "Fsync reduction must be >= 4x: exact={} vs group_commit={}",
            exact_obs0.fsync_count,
            gc_obs0.fsync_count
        );

        // Negative controls: drop, reorder, and premature respond all fail exact digest;
        // premature respond ALSO fails quotient digest!
        let drop_res = run_durable_store_plan_wasm(&drop_plan, &trace, 0, 5_000_000).unwrap();
        assert_ne!(drop_res.digest, ref_exact_digest);
        let reord_res = run_durable_store_plan_wasm(&reord_plan, &trace, 0, 5_000_000).unwrap();
        assert_ne!(reord_res.digest, ref_exact_digest);
        let prem_res = run_durable_store_plan_wasm(&prem_plan, &trace, 1, 5_000_000).unwrap();
        assert_ne!(
            prem_res.digest, ref_quot_digest,
            "premature Respond(Ok) before fsync_done across crash must fail quotient check"
        );

        println!(
            "DURABLE_STORE_LOWER exact_fsyncs={} gc_fsyncs={} reduction={:.2}x exact_fuel={} gc_fuel={} exact_bytes={} gc_bytes={}",
            exact_obs0.fsync_count,
            gc_obs0.fsync_count,
            exact_obs0.fsync_count as f64 / gc_obs0.fsync_count as f64,
            exact_obs0.fuel_used,
            gc_obs0.fuel_used,
            exact_plan.code_size,
            gc_plan.code_size
        );
    }

    #[test]
    fn renderer_5mib_zero_copy_full_redraw_vs_dirty_rect_and_stale_pixel_control() {
        let prog =
            compile_wrela_file(&machine_path("renderer.wrela")).expect("compile renderer.wrela");
        let ir = &prog.machines["Renderer"];

        // Opt-in gate: dirty_rect rejected under strict Exact default!
        assert!(lower_renderer_dirty_rect(ir, EffectEquivContract::Exact).is_err());

        let full_plan = lower_renderer_full_redraw(ir).expect("lower full_redraw");
        let dirty_plan =
            lower_renderer_dirty_rect(ir, prog.effective_effect_equiv("Renderer"))
                .expect("lower dirty_rect");
        let stale_plan = lower_renderer_buggy_stale_dirty_rect(ir).expect("lower stale");

        let (bg_byte, cmds) = sparse_renderer_trace();
        let (ref_effects, ref_fb, ref_exact_digest, ref_probe_digest) =
            eval_renderer_reference(bg_byte, &cmds);

        // Verify PR-37 > 4 MiB linear memory: default 4 MiB (64 pages) rejects the 82-page module!
        let mod_dirty = parse_det_wasm(&dirty_plan.wasm).expect("parse dirty wasm");
        let enc_probe = encode_renderer_trace(bg_byte, &cmds, 1);
        let too_small = eval_module_bytes_with_config(
            &mod_dirty,
            &enc_probe,
            100_000_000,
            VmMemoryConfig::default_4mib(),
        );
        assert_eq!(
            too_small.outcome,
            VmOutcome::Trap(Trap::OutOfBounds),
            "82-page (>4 MiB) Renderer must require PR-37 max_mem_pages > 64"
        );

        let full_obs0 =
            run_renderer_plan_wasm(&full_plan, bg_byte, &cmds, 0, 100_000_000).expect("full obs0");
        let full_obs1 =
            run_renderer_plan_wasm(&full_plan, bg_byte, &cmds, 1, 100_000_000).expect("full obs1");
        assert_eq!(full_obs0.effects, ref_effects);
        assert_eq!(full_obs0.digest, ref_exact_digest);
        assert_eq!(full_obs1.digest, ref_probe_digest);
        assert_eq!(full_obs0.framebuffer, ref_fb);

        let dirty_obs0 =
            run_renderer_plan_wasm(&dirty_plan, bg_byte, &cmds, 0, 100_000_000).expect("dirty obs0");
        let dirty_obs1 =
            run_renderer_plan_wasm(&dirty_plan, bg_byte, &cmds, 1, 100_000_000).expect("dirty obs1");
        // Under strict exact effect refinement (obs_mode=0), dirty_rect differs from full_redraw!
        assert_ne!(dirty_obs0.digest, ref_exact_digest);
        // Under opt-in dirty_rect (obs_mode=1), probe digest AND all 5,242,880 zero-copy framebuffer bytes match!
        assert_eq!(dirty_obs1.digest, ref_probe_digest);
        assert_eq!(dirty_obs1.framebuffer, ref_fb);
        assert_eq!(dirty_obs1.framebuffer.len(), RENDERER_FB_BYTES);

        // Perf gate: >= 2x average frame fuel reduction!
        assert!(
            full_obs1.avg_frame_fuel >= dirty_obs1.avg_frame_fuel * 2,
            "dirty_rect avg_frame_fuel ({}) must beat full_redraw ({}) by >= 2x",
            dirty_obs1.avg_frame_fuel,
            full_obs1.avg_frame_fuel
        );

        // Negative control 3: stale dirty-rect leaves stale pixels -> fails probe digest AND pixel diff!
        let stale_obs1 =
            run_renderer_plan_wasm(&stale_plan, bg_byte, &cmds, 1, 100_000_000).expect("stale obs1");
        assert_ne!(stale_obs1.digest, ref_probe_digest);
        assert_ne!(stale_obs1.framebuffer, ref_fb);

        println!(
            "RENDERER_LOWER fb_bytes={} mem_pages={} full_avg_fuel={} dirty_avg_fuel={} speedup={:.2}x full_bytes={} dirty_bytes={}",
            RENDERER_FB_BYTES,
            RENDERER_MEM_PAGES,
            full_obs1.avg_frame_fuel,
            dirty_obs1.avg_frame_fuel,
            full_obs1.avg_frame_fuel as f64 / dirty_obs1.avg_frame_fuel as f64,
            full_plan.code_size,
            dirty_plan.code_size
        );
    }
}
