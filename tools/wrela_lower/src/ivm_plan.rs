use std::collections::{BTreeMap, BTreeSet};

use holw_sdk::detwasm::{eval_module_bytes, parse_det_wasm, Val, VmOutcome};
use wrela_ir::MachineIr;

use crate::abi::LowerError;
use crate::wasm_mem::WasmMemBuilder;

pub const STORE_MAX_IDS: u32 = 64;
pub const STORE_MAX_USERS: u32 = 8;

const STORE_TABLE_BASE: i32 = 0x10000;
const STORE_INDEX_BASE: i32 = 0x10400;
const STORE_OUT_BASE: i32 = 0x11000;

const FNV_OFFSET_BASIS: u32 = 0x811c_9dc5;
const FNV_PRIME: u32 = 0x0100_0193;

pub const STORE_REPLY_STORED: u32 = 0;
pub const STORE_REPLY_REMOVED: u32 = 1;
pub const STORE_REPLY_ASSIGNED: u32 = 2;
pub const STORE_REPLY_COMPLETED: u32 = 3;
pub const STORE_REPLY_MISSING: u32 = 4;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StorePlanKind {
    FullScan,
    IvmIndexed,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledStorePlan {
    pub name: String,
    pub plan_kind: StorePlanKind,
    pub wasm: Vec<u8>,
    pub code_size: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StoreEvent {
    Put { id: u32, owner: u32, done: bool },
    Remove { id: u32 },
    Assign { id: u32, owner: u32 },
    Complete { id: u32 },
    QueryOpen { owner: u32 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StoreOutput {
    pub w0: u32,
    pub w1: u32,
    pub w2: u32,
}

impl StoreOutput {
    pub fn reply(tag: u32) -> Self {
        Self {
            w0: tag,
            w1: 0,
            w2: 0,
        }
    }

    pub fn open_view(count: u32, lo: u32, hi: u32) -> Self {
        Self {
            w0: count,
            w1: lo,
            w2: hi,
        }
    }

    pub fn open_ids(&self) -> BTreeSet<u32> {
        let mut set = BTreeSet::new();
        for i in 0..32u32 {
            if (self.w1 & (1u32 << i)) != 0 {
                set.insert(i);
            }
            if (self.w2 & (1u32 << i)) != 0 {
                set.insert(32 + i);
            }
        }
        set
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoreTraceResult {
    pub outputs: Vec<StoreOutput>,
    pub digest: u32,
    pub fuel_used: u64,
    pub code_size: usize,
}

pub fn encode_store_trace(events: &[StoreEvent]) -> Vec<u8> {
    let mut buf = Vec::with_capacity(4 + events.len() * 16);
    buf.extend_from_slice(&(events.len() as u32).to_le_bytes());
    for &ev in events {
        let (op, id, owner, done) = match ev {
            StoreEvent::Put { id, owner, done } => (0u32, id, owner, u32::from(done)),
            StoreEvent::Remove { id } => (1u32, id, 0u32, 0u32),
            StoreEvent::Assign { id, owner } => (2u32, id, owner, 0u32),
            StoreEvent::Complete { id } => (3u32, id, 0u32, 0u32),
            StoreEvent::QueryOpen { owner } => (4u32, 0u32, owner, 0u32),
        };
        buf.extend_from_slice(&op.to_le_bytes());
        buf.extend_from_slice(&id.to_le_bytes());
        buf.extend_from_slice(&owner.to_le_bytes());
        buf.extend_from_slice(&done.to_le_bytes());
    }
    buf
}

fn fnv_mix(mut hash: u32, out: StoreOutput) -> u32 {
    hash = (hash ^ out.w0).wrapping_mul(FNV_PRIME);
    hash = (hash ^ out.w1).wrapping_mul(FNV_PRIME);
    hash = (hash ^ out.w2).wrapping_mul(FNV_PRIME);
    hash
}

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct StoreRefModel {
    pub tasks: BTreeMap<u32, (u32, bool)>,
}

impl StoreRefModel {
    pub fn new() -> Self {
        Self {
            tasks: BTreeMap::new(),
        }
    }

    pub fn step(&mut self, ev: StoreEvent) -> StoreOutput {
        match ev {
            StoreEvent::Put { id, owner, done } => {
                debug_assert!(id < STORE_MAX_IDS && owner < STORE_MAX_USERS);
                self.tasks.insert(id, (owner, done));
                StoreOutput::reply(STORE_REPLY_STORED)
            }
            StoreEvent::Remove { id } => {
                debug_assert!(id < STORE_MAX_IDS);
                self.tasks.remove(&id);
                StoreOutput::reply(STORE_REPLY_REMOVED)
            }
            StoreEvent::Assign { id, owner } => {
                debug_assert!(id < STORE_MAX_IDS && owner < STORE_MAX_USERS);
                if let Some(entry) = self.tasks.get_mut(&id) {
                    entry.0 = owner;
                    StoreOutput::reply(STORE_REPLY_ASSIGNED)
                } else {
                    StoreOutput::reply(STORE_REPLY_MISSING)
                }
            }
            StoreEvent::Complete { id } => {
                debug_assert!(id < STORE_MAX_IDS);
                if let Some(entry) = self.tasks.get_mut(&id) {
                    entry.1 = true;
                    StoreOutput::reply(STORE_REPLY_COMPLETED)
                } else {
                    StoreOutput::reply(STORE_REPLY_MISSING)
                }
            }
            StoreEvent::QueryOpen { owner } => {
                debug_assert!(owner < STORE_MAX_USERS);
                let mut count = 0u32;
                let mut lo = 0u32;
                let mut hi = 0u32;
                for (&id, &(row_owner, done)) in &self.tasks {
                    if row_owner == owner && !done {
                        count += 1;
                        if id < 32 {
                            lo |= 1u32 << id;
                        } else {
                            hi |= 1u32 << (id - 32);
                        }
                    }
                }
                StoreOutput::open_view(count, lo, hi)
            }
        }
    }

    pub fn run_trace(&mut self, events: &[StoreEvent]) -> (Vec<StoreOutput>, u32) {
        let mut outs = Vec::with_capacity(events.len());
        let mut hash = FNV_OFFSET_BASIS;
        for &ev in events {
            let o = self.step(ev);
            hash = fnv_mix(hash, o);
            outs.push(o);
        }
        (outs, hash)
    }
}

fn validate_store_ir(ir: &MachineIr) -> Result<(), LowerError> {
    if !ir.state_fields.iter().any(|f| f.name == "tasks") {
        return Err(LowerError::new("Store lowering requires state field `tasks`"));
    }
    if !ir.views.iter().any(|v| v.name == "open" && v.params.len() == 1) {
        return Err(LowerError::new("Store lowering requires `view open(owner)`"));
    }
    for ev in ["put", "remove", "assign", "complete"] {
        if !ir.events.iter().any(|e| e.name == ev) {
            return Err(LowerError::new(format!(
                "Store lowering requires event `{ev}`"
            )));
        }
    }
    Ok(())
}

fn emit_store_output_and_hash(
    b: &mut WasmMemBuilder,
    out_ptr_loc: u32,
    w0_loc: u32,
    w1_loc: u32,
    w2_loc: u32,
    hash_loc: u32,
) {
    b.local_get(out_ptr_loc).local_get(w0_loc).i32_store(2, 0);
    b.local_get(out_ptr_loc).local_get(w1_loc).i32_store(2, 4);
    b.local_get(out_ptr_loc).local_get(w2_loc).i32_store(2, 8);
    b.local_get(out_ptr_loc)
        .i32_const(12)
        .i32_add()
        .local_set(out_ptr_loc);

    for w_loc in [w0_loc, w1_loc, w2_loc] {
        b.local_get(hash_loc)
            .local_get(w_loc)
            .i32_xor()
            .i32_const(FNV_PRIME as i32)
            .i32_mul()
            .local_set(hash_loc);
    }
}

/// Baseline plan: linear table in `wasm.mem`; `QueryOpen(owner)` scans all 64 table slots.
pub fn lower_store_full_scan(ir: &MachineIr) -> Result<CompiledStorePlan, LowerError> {
    validate_store_ir(ir)?;
    let mut b = WasmMemBuilder::new("check", 2, 2, Some(2));
    // Params: 0=ptr, 1=len
    // Locals:
    //  2=num_events, 3=ev_idx, 4=in_ptr, 5=out_ptr, 6=hash
    //  7=op, 8=id, 9=owner, 10=done
    // 11=row_addr, 12=w0, 13=w1, 14=w2
    // 15=scan_i, 16=scan_addr
    b.local_i32s(15);

    b.i32_const(0).i32_load(2, 0).local_set(2);
    b.i32_const(0).local_set(3);
    b.i32_const(4).local_set(4);
    b.i32_const(STORE_OUT_BASE).local_set(5);
    b.i32_const(FNV_OFFSET_BASIS as i32).local_set(6);

    b.block_void().loop_void();
    b.local_get(3).local_get(2).i32_ge_u().br_if(1);

    // Load (op, id, owner, done)
    b.local_get(4).i32_load(2, 0).local_set(7);
    b.local_get(4).i32_load(2, 4).local_set(8);
    b.local_get(4).i32_load(2, 8).local_set(9);
    b.local_get(4).i32_load(2, 12).local_set(10);
    b.local_get(4).i32_const(16).i32_add().local_set(4);

    // Default outputs w1 = 0, w2 = 0
    b.i32_const(0).local_set(13);
    b.i32_const(0).local_set(14);

    // row_addr = STORE_TABLE_BASE + (id << 4)
    b.i32_const(STORE_TABLE_BASE)
        .local_get(8)
        .i32_const(4)
        .i32_shl()
        .i32_add()
        .local_set(11);

    // Dispatch on op
    b.local_get(7).i32_eqz().if_void();
    {
        // op 0: Put(id, owner, done)
        b.local_get(11).i32_const(1).i32_store(2, 0);
        b.local_get(11).local_get(9).i32_store(2, 4);
        b.local_get(11).local_get(10).i32_store(2, 8);
        b.i32_const(STORE_REPLY_STORED as i32).local_set(12);
    }
    b.else_();
    {
        b.local_get(7).i32_const(1).i32_eq().if_void();
        {
            // op 1: Remove(id)
            b.local_get(11).i32_const(0).i32_store(2, 0);
            b.i32_const(STORE_REPLY_REMOVED as i32).local_set(12);
        }
        b.else_();
        {
            b.local_get(7).i32_const(2).i32_eq().if_void();
            {
                // op 2: Assign(id, owner)
                b.local_get(11).i32_load(2, 0).if_void();
                {
                    b.local_get(11).local_get(9).i32_store(2, 4);
                    b.i32_const(STORE_REPLY_ASSIGNED as i32).local_set(12);
                }
                b.else_();
                {
                    b.i32_const(STORE_REPLY_MISSING as i32).local_set(12);
                }
                b.end();
            }
            b.else_();
            {
                b.local_get(7).i32_const(3).i32_eq().if_void();
                {
                    // op 3: Complete(id)
                    b.local_get(11).i32_load(2, 0).if_void();
                    {
                        b.local_get(11).i32_const(1).i32_store(2, 8);
                        b.i32_const(STORE_REPLY_COMPLETED as i32).local_set(12);
                    }
                    b.else_();
                    {
                        b.i32_const(STORE_REPLY_MISSING as i32).local_set(12);
                    }
                    b.end();
                }
                b.else_();
                {
                    // op 4: QueryOpen(owner) -> full linear scan over all 64 slots
                    b.i32_const(0).local_set(12);
                    b.i32_const(0).local_set(15);
                    b.i32_const(STORE_TABLE_BASE).local_set(16);
                    b.block_void().loop_void();
                    b.local_get(15)
                        .i32_const(STORE_MAX_IDS as i32)
                        .i32_ge_u()
                        .br_if(1);
                    // if present != 0 && row.owner == owner && row.done == 0
                    b.local_get(16).i32_load(2, 0).if_void();
                    {
                        b.local_get(16)
                            .i32_load(2, 4)
                            .local_get(9)
                            .i32_eq()
                            .if_void();
                        {
                            b.local_get(16).i32_load(2, 8).i32_eqz().if_void();
                            {
                                b.local_get(12).i32_const(1).i32_add().local_set(12);
                                b.local_get(15).i32_const(32).i32_lt_u().if_void();
                                {
                                    b.local_get(13)
                                        .i32_const(1)
                                        .local_get(15)
                                        .i32_shl()
                                        .i32_or()
                                        .local_set(13);
                                }
                                b.else_();
                                {
                                    b.local_get(14)
                                        .i32_const(1)
                                        .local_get(15)
                                        .i32_const(32)
                                        .i32_sub()
                                        .i32_shl()
                                        .i32_or()
                                        .local_set(14);
                                }
                                b.end();
                            }
                            b.end();
                        }
                        b.end();
                    }
                    b.end();
                    b.local_get(15).i32_const(1).i32_add().local_set(15);
                    b.local_get(16).i32_const(16).i32_add().local_set(16);
                    b.br(0);
                    b.end().end();
                }
                b.end();
            }
            b.end();
        }
        b.end();
    }
    b.end();

    emit_store_output_and_hash(&mut b, 5, 12, 13, 14, 6);
    b.local_get(3).i32_const(1).i32_add().local_set(3);
    b.br(0);
    b.end().end();

    b.local_get(6);

    let wasm = b
        .finish_mem_verified()
        .map_err(|e| LowerError::new(format!("store full-scan wasm failed: {e:?}")))?;
    let code_size = wasm.len();
    Ok(CompiledStorePlan {
        name: "store_full_scan".to_owned(),
        plan_kind: StorePlanKind::FullScan,
        wasm,
        code_size,
    })
}

fn emit_ivm_index_remove(
    b: &mut WasmMemBuilder,
    owner_loc: u32,
    id_loc: u32,
    idx_addr_loc: u32,
) {
    // idx_addr = STORE_INDEX_BASE + (owner_loc << 4)
    b.i32_const(STORE_INDEX_BASE)
        .local_get(owner_loc)
        .i32_const(4)
        .i32_shl()
        .i32_add()
        .local_tee(idx_addr_loc);
    // open_count -= 1
    b.local_get(idx_addr_loc)
        .i32_load(2, 0)
        .i32_const(1)
        .i32_sub()
        .i32_store(2, 0);
    // Clear bit in open_lo or open_hi
    b.local_get(id_loc).i32_const(32).i32_lt_u().if_void();
    {
        b.local_get(idx_addr_loc)
            .local_get(idx_addr_loc)
            .i32_load(2, 4)
            .i32_const(1)
            .local_get(id_loc)
            .i32_shl()
            .i32_const(-1)
            .i32_xor()
            .i32_and()
            .i32_store(2, 4);
    }
    b.else_();
    {
        b.local_get(idx_addr_loc)
            .local_get(idx_addr_loc)
            .i32_load(2, 8)
            .i32_const(1)
            .local_get(id_loc)
            .i32_const(32)
            .i32_sub()
            .i32_shl()
            .i32_const(-1)
            .i32_xor()
            .i32_and()
            .i32_store(2, 8);
    }
    b.end();
}

fn emit_ivm_index_insert(
    b: &mut WasmMemBuilder,
    owner_loc: u32,
    id_loc: u32,
    idx_addr_loc: u32,
) {
    b.i32_const(STORE_INDEX_BASE)
        .local_get(owner_loc)
        .i32_const(4)
        .i32_shl()
        .i32_add()
        .local_tee(idx_addr_loc);
    // open_count += 1
    b.local_get(idx_addr_loc)
        .i32_load(2, 0)
        .i32_const(1)
        .i32_add()
        .i32_store(2, 0);
    // Set bit in open_lo or open_hi
    b.local_get(id_loc).i32_const(32).i32_lt_u().if_void();
    {
        b.local_get(idx_addr_loc)
            .local_get(idx_addr_loc)
            .i32_load(2, 4)
            .i32_const(1)
            .local_get(id_loc)
            .i32_shl()
            .i32_or()
            .i32_store(2, 4);
    }
    b.else_();
    {
        b.local_get(idx_addr_loc)
            .local_get(idx_addr_loc)
            .i32_load(2, 8)
            .i32_const(1)
            .local_get(id_loc)
            .i32_const(32)
            .i32_sub()
            .i32_shl()
            .i32_or()
            .i32_store(2, 8);
    }
    b.end();
}

/// DBSP-style IVM plan: incrementally maintains `owner -> (open_count, open_lo, open_hi)` on every
/// insert, update, delete, and owner-change; `QueryOpen(owner)` executes in O(1) with 3 loads.
pub fn lower_store_ivm_indexed(ir: &MachineIr) -> Result<CompiledStorePlan, LowerError> {
    validate_store_ir(ir)?;
    let mut b = WasmMemBuilder::new("check", 2, 2, Some(2));
    // Params: 0=ptr, 1=len
    // Locals:
    //  2=num_events, 3=ev_idx, 4=in_ptr, 5=out_ptr, 6=hash
    //  7=op, 8=id, 9=owner, 10=done
    // 11=row_addr, 12=w0, 13=w1, 14=w2
    // 15=old_present, 16=old_owner, 17=old_done, 18=idx_addr
    b.local_i32s(17);

    b.i32_const(0).i32_load(2, 0).local_set(2);
    b.i32_const(0).local_set(3);
    b.i32_const(4).local_set(4);
    b.i32_const(STORE_OUT_BASE).local_set(5);
    b.i32_const(FNV_OFFSET_BASIS as i32).local_set(6);

    b.block_void().loop_void();
    b.local_get(3).local_get(2).i32_ge_u().br_if(1);

    // Load (op, id, owner, done)
    b.local_get(4).i32_load(2, 0).local_set(7);
    b.local_get(4).i32_load(2, 4).local_set(8);
    b.local_get(4).i32_load(2, 8).local_set(9);
    b.local_get(4).i32_load(2, 12).local_set(10);
    b.local_get(4).i32_const(16).i32_add().local_set(4);

    // Fast path: op == 4 (QueryOpen) in O(1) without computing row_addr!
    b.local_get(7).i32_const(4).i32_eq().if_void();
    {
        b.i32_const(STORE_INDEX_BASE)
            .local_get(9)
            .i32_const(4)
            .i32_shl()
            .i32_add()
            .local_tee(18);
        b.i32_load(2, 0).local_set(12);
        b.local_get(18).i32_load(2, 4).local_set(13);
        b.local_get(18).i32_load(2, 8).local_set(14);
    }
    b.else_();
    {
        b.i32_const(0).local_set(13);
        b.i32_const(0).local_set(14);

        b.i32_const(STORE_TABLE_BASE)
            .local_get(8)
            .i32_const(4)
            .i32_shl()
            .i32_add()
            .local_tee(11);
        b.i32_load(2, 0).local_set(15);
        b.local_get(11).i32_load(2, 4).local_set(16);
        b.local_get(11).i32_load(2, 8).local_set(17);

        b.local_get(7).i32_eqz().if_void();
        {
            // op 0: Put(id, owner, done) -> retract old open delta, write row, apply new open delta
            b.local_get(15).if_void();
            {
                b.local_get(17).i32_eqz().if_void();
                {
                    emit_ivm_index_remove(&mut b, 16, 8, 18);
                }
                b.end();
            }
            b.end();
            b.local_get(11).i32_const(1).i32_store(2, 0);
            b.local_get(11).local_get(9).i32_store(2, 4);
            b.local_get(11).local_get(10).i32_store(2, 8);
            b.local_get(10).i32_eqz().if_void();
            {
                emit_ivm_index_insert(&mut b, 9, 8, 18);
            }
            b.end();
            b.i32_const(STORE_REPLY_STORED as i32).local_set(12);
        }
        b.else_();
        {
            b.local_get(7).i32_const(1).i32_eq().if_void();
            {
                // op 1: Remove(id) -> retract old open delta if present & open, mark absent
                b.local_get(15).if_void();
                {
                    b.local_get(17).i32_eqz().if_void();
                    {
                        emit_ivm_index_remove(&mut b, 16, 8, 18);
                    }
                    b.end();
                    b.local_get(11).i32_const(0).i32_store(2, 0);
                }
                b.end();
                b.i32_const(STORE_REPLY_REMOVED as i32).local_set(12);
            }
            b.else_();
            {
                b.local_get(7).i32_const(2).i32_eq().if_void();
                {
                    // op 2: Assign(id, new_owner) -> move open entry from old_owner to new_owner!
                    b.local_get(15).if_void();
                    {
                        b.local_get(17).i32_eqz().if_void();
                        {
                            b.local_get(16).local_get(9).i32_ne().if_void();
                            {
                                emit_ivm_index_remove(&mut b, 16, 8, 18);
                                emit_ivm_index_insert(&mut b, 9, 8, 18);
                            }
                            b.end();
                        }
                        b.end();
                        b.local_get(11).local_get(9).i32_store(2, 4);
                        b.i32_const(STORE_REPLY_ASSIGNED as i32).local_set(12);
                    }
                    b.else_();
                    {
                        b.i32_const(STORE_REPLY_MISSING as i32).local_set(12);
                    }
                    b.end();
                }
                b.else_();
                {
                    // op 3: Complete(id) -> retract old open delta if currently open
                    b.local_get(15).if_void();
                    {
                        b.local_get(17).i32_eqz().if_void();
                        {
                            emit_ivm_index_remove(&mut b, 16, 8, 18);
                            b.local_get(11).i32_const(1).i32_store(2, 8);
                        }
                        b.end();
                        b.i32_const(STORE_REPLY_COMPLETED as i32).local_set(12);
                    }
                    b.else_();
                    {
                        b.i32_const(STORE_REPLY_MISSING as i32).local_set(12);
                    }
                    b.end();
                }
                b.end();
            }
            b.end();
        }
        b.end();
    }
    b.end();

    emit_store_output_and_hash(&mut b, 5, 12, 13, 14, 6);
    b.local_get(3).i32_const(1).i32_add().local_set(3);
    b.br(0);
    b.end().end();

    b.local_get(6);

    let wasm = b
        .finish_mem_verified()
        .map_err(|e| LowerError::new(format!("store ivm wasm failed: {e:?}")))?;
    let code_size = wasm.len();
    Ok(CompiledStorePlan {
        name: "store_ivm_indexed".to_owned(),
        plan_kind: StorePlanKind::IvmIndexed,
        wasm,
        code_size,
    })
}

pub fn run_store_plan_wasm(
    plan: &CompiledStorePlan,
    events: &[StoreEvent],
    fuel: u64,
) -> Result<StoreTraceResult, LowerError> {
    let module = parse_det_wasm(&plan.wasm)
        .map_err(|e| LowerError::new(format!("parse store wasm failed: {e:?}")))?;
    let input = encode_store_trace(events);
    let run = eval_module_bytes(&module, &input, fuel);
    let digest = match run.outcome {
        VmOutcome::Ok(Some(Val::I32(v))) => v,
        other => {
            return Err(LowerError::new(format!(
                "store plan `{}` trapped or returned unexpected outcome: {other:?} (fuel_used={})",
                plan.name, run.fuel_used
            )));
        }
    };

    let base = STORE_OUT_BASE as usize;
    let mut outputs = Vec::with_capacity(events.len());
    for i in 0..events.len() {
        let off = base + i * 12;
        if off + 12 > run.memory.len() {
            return Err(LowerError::new("store output buffer out of bounds"));
        }
        let w0 = u32::from_le_bytes(run.memory[off..off + 4].try_into().unwrap());
        let w1 = u32::from_le_bytes(run.memory[off + 4..off + 8].try_into().unwrap());
        let w2 = u32::from_le_bytes(run.memory[off + 8..off + 12].try_into().unwrap());
        outputs.push(StoreOutput { w0, w1, w2 });
    }

    Ok(StoreTraceResult {
        outputs,
        digest,
        fuel_used: run.fuel_used,
        code_size: plan.code_size,
    })
}

/// Deterministic read-heavy benchmark trace: populates tasks, performs updates/owner-changes/deletes,
/// and issues heavy `QueryOpen` read traffic.
pub fn read_heavy_store_trace() -> Vec<StoreEvent> {
    let mut trace = Vec::with_capacity(320);
    for id in 0..48u32 {
        trace.push(StoreEvent::Put {
            id,
            owner: id % STORE_MAX_USERS,
            done: id % 5 == 0,
        });
    }
    for i in 0..16u32 {
        trace.push(StoreEvent::Assign {
            id: i * 2,
            owner: (i + 3) % STORE_MAX_USERS,
        });
    }
    for i in 0..8u32 {
        trace.push(StoreEvent::Complete { id: i * 3 + 1 });
    }
    for i in 0..8u32 {
        trace.push(StoreEvent::Remove { id: 40 + i });
    }
    for r in 0..240u32 {
        trace.push(StoreEvent::QueryOpen {
            owner: r % STORE_MAX_USERS,
        });
    }
    trace
}
