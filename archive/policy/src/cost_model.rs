use std::collections::BTreeMap;
use std::fmt;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use holw_core::isa::{decode_alu, eval_alu, AluOp};
use holw_core::sha256::{sha256, Hash};
use holw_core::wasm::{
    eval_module_bytes, parse_det_wasm, ParseError, Trap, Val, ValType, VmOutcome,
    DEFAULT_MAX_MEM_PAGES, MAX_MEM_PAGES, PAGE_ALLOC_FUEL,
};

const PAGE_SIZE: usize = 65_536;
const MAX_CALL_DEPTH: usize = 256;
const MAX_TABLE_ELEMS: u32 = 16_384;
const MAX_LOCALS: usize = 4096;

static CALIB_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CostModel {
    pub name: String,
    pub alu_cheap_weight: u64,
    pub alu_mul_weight: u64,
    pub alu_div_rem_weight: u64,
    pub control_flow_weight: u64,
    pub mem_load_weight: u64,
    pub mem_store_weight: u64,
    pub mem_bulk_per_byte_weight: u64,
    pub mem_bulk_stride_bytes: u64,
    pub cache_line_bytes: u64,
    pub stride_sequential_penalty: u64,
    pub stride_miss_penalty: u64,
    pub simd_v128_op_weight: u64,
    pub simd_scalar_lane_factor: u64,
    pub lane_divergence_penalty: u64,
    pub branch_mispredict_penalty: u64,
    pub branch_flip_penalty: u64,
    pub code_size_weight_per_byte: u64,
}

impl CostModel {
    pub fn unit_fuel() -> Self {
        Self {
            name: "unit_fuel".to_owned(),
            alu_cheap_weight: 1,
            alu_mul_weight: 1,
            alu_div_rem_weight: 1,
            control_flow_weight: 1,
            mem_load_weight: 1,
            mem_store_weight: 1,
            mem_bulk_per_byte_weight: 1,
            mem_bulk_stride_bytes: 1,
            cache_line_bytes: 64,
            stride_sequential_penalty: 0,
            stride_miss_penalty: 0,
            simd_v128_op_weight: 1,
            simd_scalar_lane_factor: 1,
            lane_divergence_penalty: 0,
            branch_mispredict_penalty: 0,
            branch_flip_penalty: 0,
            code_size_weight_per_byte: 0,
        }
    }

    pub fn throughput_x86() -> Self {
        Self {
            name: "throughput_x86".to_owned(),
            alu_cheap_weight: 1,
            alu_mul_weight: 3,
            alu_div_rem_weight: 18,
            control_flow_weight: 2,
            mem_load_weight: 4,
            mem_store_weight: 3,
            mem_bulk_per_byte_weight: 1,
            mem_bulk_stride_bytes: 8,
            cache_line_bytes: 64,
            stride_sequential_penalty: 0,
            stride_miss_penalty: 6,
            simd_v128_op_weight: 1,
            simd_scalar_lane_factor: 1,
            lane_divergence_penalty: 6,
            branch_mispredict_penalty: 12,
            branch_flip_penalty: 2,
            code_size_weight_per_byte: 0,
        }
    }

    pub fn memory_locality() -> Self {
        Self {
            name: "memory_locality".to_owned(),
            alu_cheap_weight: 1,
            alu_mul_weight: 3,
            alu_div_rem_weight: 12,
            control_flow_weight: 2,
            mem_load_weight: 3,
            mem_store_weight: 3,
            mem_bulk_per_byte_weight: 1,
            mem_bulk_stride_bytes: 8,
            cache_line_bytes: 64,
            stride_sequential_penalty: 1,
            stride_miss_penalty: 40,
            simd_v128_op_weight: 1,
            simd_scalar_lane_factor: 1,
            lane_divergence_penalty: 4,
            branch_mispredict_penalty: 6,
            branch_flip_penalty: 1,
            code_size_weight_per_byte: 0,
        }
    }

    pub fn simd_weighted() -> Self {
        Self {
            name: "simd_weighted".to_owned(),
            alu_cheap_weight: 4,
            alu_mul_weight: 12,
            alu_div_rem_weight: 32,
            control_flow_weight: 6,
            mem_load_weight: 4,
            mem_store_weight: 4,
            mem_bulk_per_byte_weight: 1,
            mem_bulk_stride_bytes: 16,
            cache_line_bytes: 64,
            stride_sequential_penalty: 0,
            stride_miss_penalty: 12,
            simd_v128_op_weight: 1,
            simd_scalar_lane_factor: 4,
            lane_divergence_penalty: 24,
            branch_mispredict_penalty: 16,
            branch_flip_penalty: 6,
            code_size_weight_per_byte: 0,
        }
    }

    pub fn code_size_constrained() -> Self {
        Self {
            name: "code_size_constrained".to_owned(),
            alu_cheap_weight: 1,
            alu_mul_weight: 2,
            alu_div_rem_weight: 6,
            control_flow_weight: 1,
            mem_load_weight: 2,
            mem_store_weight: 2,
            mem_bulk_per_byte_weight: 1,
            mem_bulk_stride_bytes: 4,
            cache_line_bytes: 64,
            stride_sequential_penalty: 0,
            stride_miss_penalty: 4,
            simd_v128_op_weight: 1,
            simd_scalar_lane_factor: 1,
            lane_divergence_penalty: 2,
            branch_mispredict_penalty: 4,
            branch_flip_penalty: 1,
            code_size_weight_per_byte: 8,
        }
    }

    pub fn from_preset_name(name: &str) -> Result<Self, String> {
        match name {
            "unit" | "unit_fuel" => Ok(Self::unit_fuel()),
            "throughput" | "throughput_x86" => Ok(Self::throughput_x86()),
            "locality" | "memory_locality" => Ok(Self::memory_locality()),
            "simd" | "simd_weighted" => Ok(Self::simd_weighted()),
            "compact" | "code_size_constrained" => Ok(Self::code_size_constrained()),
            other => Err(format!(
                "unknown cost model `{other}` (expected unit|throughput|locality|simd|compact)"
            )),
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CostScoreBreakdown {
    pub total_cost: u64,
    pub unit_fuel: u64,
    pub alu_cost: u64,
    pub memory_cost: u64,
    pub stride_penalty: u64,
    pub simd_cost: u64,
    pub branch_divergence_penalty: u64,
    pub code_size_penalty: u64,
    pub code_size_bytes: usize,
    pub mem_ops: u64,
    pub cache_misses: u64,
    pub simd_ops: u64,
    pub branch_mispredicts: u64,
    pub branch_flips: u64,
}

impl CostScoreBreakdown {
    pub fn recompute_total(&mut self) {
        self.total_cost = self
            .alu_cost
            .saturating_add(self.memory_cost)
            .saturating_add(self.stride_penalty)
            .saturating_add(self.simd_cost)
            .saturating_add(self.branch_divergence_penalty)
            .saturating_add(self.code_size_penalty);
    }

    pub fn accumulate_runtime(&mut self, step: &CostScoreBreakdown) {
        self.unit_fuel = self.unit_fuel.saturating_add(step.unit_fuel);
        self.alu_cost = self.alu_cost.saturating_add(step.alu_cost);
        self.memory_cost = self.memory_cost.saturating_add(step.memory_cost);
        self.stride_penalty = self.stride_penalty.saturating_add(step.stride_penalty);
        self.simd_cost = self.simd_cost.saturating_add(step.simd_cost);
        self.branch_divergence_penalty = self
            .branch_divergence_penalty
            .saturating_add(step.branch_divergence_penalty);
        self.mem_ops = self.mem_ops.saturating_add(step.mem_ops);
        self.cache_misses = self.cache_misses.saturating_add(step.cache_misses);
        self.simd_ops = self.simd_ops.saturating_add(step.simd_ops);
        self.branch_mispredicts = self
            .branch_mispredicts
            .saturating_add(step.branch_mispredicts);
        self.branch_flips = self.branch_flips.saturating_add(step.branch_flips);
        self.recompute_total();
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScoredRun {
    pub outcome: VmOutcome,
    pub fuel_used: u64,
    pub breakdown: CostScoreBreakdown,
    pub memory: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CachedProofRecord {
    pub module_hash: Hash,
    pub sound_thm_hash: Hash,
    pub resource_bound_thm_hash: Hash,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RescoredProofPreserving {
    pub cost_model_name: String,
    pub breakdown: CostScoreBreakdown,
    pub peak_input_cost: u64,
    pub proof: CachedProofRecord,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CostEvalError {
    Parse(ParseError),
    SemanticParityMismatch {
        det_outcome: VmOutcome,
        trace_outcome: VmOutcome,
        det_fuel: u64,
        trace_fuel: u64,
    },
    ModuleHashMismatch {
        expected: Hash,
        actual: Hash,
    },
    Calibration(String),
}

impl fmt::Display for CostEvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Parse(e) => write!(f, "wasm parse error: {e:?}"),
            Self::SemanticParityMismatch {
                det_outcome,
                trace_outcome,
                det_fuel,
                trace_fuel,
            } => write!(
                f,
                "trace evaluator diverged from DetVm: outcome {trace_outcome:?} vs {det_outcome:?}, fuel {trace_fuel} vs {det_fuel}"
            ),
            Self::ModuleHashMismatch { expected, actual } => write!(
                f,
                "module hash mismatch: expected {:02x?}, got {:02x?}",
                &expected[..4],
                &actual[..4]
            ),
            Self::Calibration(msg) => write!(f, "calibration error: {msg}"),
        }
    }
}

impl std::error::Error for CostEvalError {}

impl From<ParseError> for CostEvalError {
    fn from(e: ParseError) -> Self {
        Self::Parse(e)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SimdV128Op {
    V128Const,
    V128Load { effective_addr: u64 },
    V128Store { effective_addr: u64 },
    I32x4Splat,
    I32x4Add,
    I32x4Sub,
    I32x4Mul,
    V128And,
    V128Or,
    V128Xor,
    I32x4Eq,
    I32x4ExtractLane,
    I32x4ReplaceLane,
    LaneDivergentBranch { mispredicted: bool, flipped: bool },
}

pub fn score_simd_v128_stream(
    ops: &[SimdV128Op],
    code_size_bytes: usize,
    model: &CostModel,
) -> CostScoreBreakdown {
    let mut b = CostScoreBreakdown {
        code_size_bytes,
        code_size_penalty: (code_size_bytes as u64)
            .saturating_mul(model.code_size_weight_per_byte),
        ..CostScoreBreakdown::default()
    };
    let mut last_addr: Option<u64> = None;

    for &op in ops {
        b.unit_fuel = b.unit_fuel.saturating_add(1);
        match op {
            SimdV128Op::V128Load { effective_addr } => {
                b.memory_cost = b.memory_cost.saturating_add(model.mem_load_weight);
                b.mem_ops = b.mem_ops.saturating_add(1);
                if let Some(prev) = last_addr {
                    if effective_addr.abs_diff(prev) <= model.cache_line_bytes {
                        b.stride_penalty = b
                            .stride_penalty
                            .saturating_add(model.stride_sequential_penalty);
                    } else {
                        b.stride_penalty = b.stride_penalty.saturating_add(model.stride_miss_penalty);
                        b.cache_misses = b.cache_misses.saturating_add(1);
                    }
                }
                last_addr = Some(effective_addr);
                b.simd_ops = b.simd_ops.saturating_add(1);
            }
            SimdV128Op::V128Store { effective_addr } => {
                b.memory_cost = b.memory_cost.saturating_add(model.mem_store_weight);
                b.mem_ops = b.mem_ops.saturating_add(1);
                if let Some(prev) = last_addr {
                    if effective_addr.abs_diff(prev) <= model.cache_line_bytes {
                        b.stride_penalty = b
                            .stride_penalty
                            .saturating_add(model.stride_sequential_penalty);
                    } else {
                        b.stride_penalty = b.stride_penalty.saturating_add(model.stride_miss_penalty);
                        b.cache_misses = b.cache_misses.saturating_add(1);
                    }
                }
                last_addr = Some(effective_addr);
                b.simd_ops = b.simd_ops.saturating_add(1);
            }
            SimdV128Op::LaneDivergentBranch {
                mispredicted,
                flipped,
            } => {
                b.alu_cost = b.alu_cost.saturating_add(model.control_flow_weight);
                b.branch_divergence_penalty = b
                    .branch_divergence_penalty
                    .saturating_add(model.lane_divergence_penalty);
                if mispredicted {
                    b.branch_mispredicts = b.branch_mispredicts.saturating_add(1);
                    b.branch_divergence_penalty = b
                        .branch_divergence_penalty
                        .saturating_add(model.branch_mispredict_penalty);
                }
                if flipped {
                    b.branch_flips = b.branch_flips.saturating_add(1);
                    b.branch_divergence_penalty = b
                        .branch_divergence_penalty
                        .saturating_add(model.branch_flip_penalty);
                }
            }
            SimdV128Op::V128Const
            | SimdV128Op::I32x4Splat
            | SimdV128Op::I32x4Add
            | SimdV128Op::I32x4Sub
            | SimdV128Op::I32x4Mul
            | SimdV128Op::V128And
            | SimdV128Op::V128Or
            | SimdV128Op::V128Xor
            | SimdV128Op::I32x4Eq
            | SimdV128Op::I32x4ExtractLane
            | SimdV128Op::I32x4ReplaceLane => {
                b.simd_ops = b.simd_ops.saturating_add(1);
                b.simd_cost = b.simd_cost.saturating_add(model.simd_v128_op_weight);
            }
        }
    }
    b.recompute_total();
    b
}

pub fn decode_simd_v128_preview_ops(wasm: &[u8]) -> Result<Vec<SimdV128Op>, ParseError> {
    if wasm.len() < 8 || &wasm[..8] != b"\0asm\x01\0\0\0" {
        return Err(ParseError::BadHeader);
    }
    let mut r = Reader::new(&wasm[8..]);
    let mut ops = Vec::new();
    while !r.is_eof() {
        let sec_id = r.read_u8()?;
        let sec_len = r.read_u32()? as usize;
        let payload = r.read_slice(sec_len)?;
        if sec_id != 10 {
            continue;
        }
        let mut sr = Reader::new(payload);
        let func_count = sr.read_u32()? as usize;
        for _ in 0..func_count {
            let body_len = sr.read_u32()? as usize;
            let body = sr.read_slice(body_len)?;
            let mut br = Reader::new(body);
            let local_groups = br.read_u32()? as usize;
            for _ in 0..local_groups {
                let _rep = br.read_u32()?;
                let _ty = br.read_u8()?;
            }
            let mut synthetic_ea = 0u64;
            while !br.is_eof() {
                let b = br.read_u8()?;
                if b == 0xfd {
                    let sub = br.read_u32()?;
                    match sub {
                        0x00 => {
                            let _align = br.read_u32()?;
                            let off = br.read_u32()?;
                            ops.push(SimdV128Op::V128Load {
                                effective_addr: synthetic_ea + u64::from(off),
                            });
                            synthetic_ea += 16;
                        }
                        0x0b => {
                            let _align = br.read_u32()?;
                            let off = br.read_u32()?;
                            ops.push(SimdV128Op::V128Store {
                                effective_addr: synthetic_ea + u64::from(off),
                            });
                            synthetic_ea += 16;
                        }
                        0x0c => {
                            let _imm = br.read_slice(16)?;
                            ops.push(SimdV128Op::V128Const);
                        }
                        0x11 => ops.push(SimdV128Op::I32x4Splat),
                        0x1b => {
                            let _lane = br.read_u8()?;
                            ops.push(SimdV128Op::I32x4ExtractLane);
                        }
                        0x1c => {
                            let _lane = br.read_u8()?;
                            ops.push(SimdV128Op::I32x4ReplaceLane);
                        }
                        0x37 => ops.push(SimdV128Op::I32x4Eq),
                        0x4e => ops.push(SimdV128Op::V128And),
                        0x50 => ops.push(SimdV128Op::V128Or),
                        0x51 => ops.push(SimdV128Op::V128Xor),
                        0xae => ops.push(SimdV128Op::I32x4Add),
                        0xb1 => ops.push(SimdV128Op::I32x4Sub),
                        0xb5 => ops.push(SimdV128Op::I32x4Mul),
                        _ => ops.push(SimdV128Op::I32x4Add),
                    }
                } else if b == 0x41 {
                    let _ = br.read_signed(32)?;
                } else if b == 0x42 {
                    let _ = br.read_signed(64)?;
                } else if matches!(b, 0x02..=0x04) {
                    let _ = br.read_u8()?;
                } else if matches!(b, 0x0c | 0x0d | 0x10 | 0x20..=0x24) {
                    let _ = br.read_u32()?;
                } else if matches!(b, 0x28 | 0x29 | 0x2c..=0x37 | 0x3a..=0x3e) {
                    let _ = br.read_u32()?;
                    let _ = br.read_u32()?;
                }
            }
        }
    }
    Ok(ops)
}

#[derive(Debug, Clone, Copy)]
struct FuncType {
    params_start: u32,
    params_len: u16,
    result: Option<ValType>,
}

#[derive(Debug, Clone, Copy)]
struct GlobalDef {
    mutable: bool,
    init: Val,
}

#[derive(Debug, Clone)]
struct DataSegment {
    offset: usize,
    bytes: Vec<u8>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExportKind {
    Func,
    Table,
    Memory,
    Global,
}

#[derive(Debug, Clone)]
struct Export {
    name: String,
    kind: ExportKind,
    index: u32,
}

#[derive(Debug, Clone, Copy)]
enum LoadKind {
    I32,
    I64,
    I32S8,
    I32U8,
    I32S16,
    I32U16,
    I64S8,
    I64U8,
    I64S16,
    I64U16,
    I64S32,
    I64U32,
}

#[derive(Debug, Clone, Copy)]
enum StoreKind {
    I32,
    I64,
    I32_8,
    I32_16,
    I64_8,
    I64_16,
    I64_32,
}

#[derive(Debug, Clone, Copy)]
enum Op {
    Unreachable,
    Nop,
    Block { end_pc: u32, result: Option<ValType> },
    Loop { result: Option<ValType> },
    If { else_pc: u32, end_pc: u32, result: Option<ValType> },
    Else { end_pc: u32 },
    End,
    Br(u32),
    BrIf(u32),
    BrTable { start: u32, len: u32, default: u32 },
    Return,
    Call(u32),
    CallIndirect(u32),
    Drop,
    Select,
    LocalGet(u32),
    LocalSet(u32),
    LocalTee(u32),
    GlobalGet(u32),
    GlobalSet(u32),
    Load(LoadKind, u32),
    Store(StoreKind, u32),
    MemSize,
    MemGrow,
    MemCopy,
    MemFill,
    I32Const(u32),
    I64Const(u64),
    Alu(AluOp),
}

#[derive(Debug, Clone, Copy)]
struct CompiledFunc {
    type_idx: u32,
    ops_start: u32,
    ops_len: u32,
    locals_start: u32,
    locals_len: u16,
}

#[derive(Debug, Clone)]
pub struct TraceModule {
    code_size_bytes: usize,
    types: Vec<FuncType>,
    type_params: Vec<ValType>,
    funcs: Vec<CompiledFunc>,
    func_locals: Vec<ValType>,
    ops: Vec<Op>,
    br_tables: Vec<u32>,
    globals: Vec<GlobalDef>,
    exports: Vec<Export>,
    table: Vec<Option<u32>>,
    has_memory: bool,
    mem_min: u32,
    mem_max: u32,
    data_segments: Vec<DataSegment>,
}

impl TraceModule {
    fn params_of(&self, ft: FuncType) -> &[ValType] {
        let s = ft.params_start as usize;
        &self.type_params[s..s + ft.params_len as usize]
    }

    fn ops_of(&self, f: CompiledFunc) -> &[Op] {
        let s = f.ops_start as usize;
        &self.ops[s..s + f.ops_len as usize]
    }

    fn locals_of(&self, f: CompiledFunc) -> &[ValType] {
        let s = f.locals_start as usize;
        &self.func_locals[s..s + f.locals_len as usize]
    }

    fn types_equal(&self, a: usize, b: usize) -> bool {
        let (ta, tb) = (self.types[a], self.types[b]);
        ta.result == tb.result && self.params_of(ta) == self.params_of(tb)
    }

    pub fn has_memory(&self) -> bool {
        self.has_memory
    }

    pub fn entry_export_and_arity(&self) -> Option<(&str, usize)> {
        let find = |n: &str| {
            self.exports
                .iter()
                .find(|e| e.kind == ExportKind::Func && e.name == n)
        };
        let exp = find("check")
            .or_else(|| find("run"))
            .or_else(|| find("search"))
            .or_else(|| self.exports.iter().find(|e| e.kind == ExportKind::Func))?;
        let fidx = exp.index as usize;
        let params = self.params_of(self.types[self.funcs[fidx].type_idx as usize]);
        Some((exp.name.as_str(), params.len()))
    }
}

fn ensure(cond: bool, msg: &'static str) -> Result<(), ParseError> {
    if cond {
        Ok(())
    } else {
        Err(ParseError::BadModule(msg))
    }
}

fn ensure_trap(cond: bool, trap: Trap) -> Result<(), Trap> {
    if cond {
        Ok(())
    } else {
        Err(trap)
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }
    fn remaining(&self) -> usize {
        self.bytes.len() - self.pos
    }
    fn is_eof(&self) -> bool {
        self.pos >= self.bytes.len()
    }

    fn read_u8(&mut self) -> Result<u8, ParseError> {
        let b = *self.bytes.get(self.pos).ok_or(ParseError::UnexpectedEof)?;
        self.pos += 1;
        Ok(b)
    }

    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], ParseError> {
        let end = self.pos.checked_add(len).ok_or(ParseError::UnexpectedEof)?;
        if end > self.bytes.len() {
            return Err(ParseError::UnexpectedEof);
        }
        let s = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(s)
    }

    fn read_u32(&mut self) -> Result<u32, ParseError> {
        let b0 = self.read_u8()?;
        if b0 & 0x80 == 0 {
            return Ok(u32::from(b0));
        }
        let (mut res, mut shift) = (u32::from(b0 & 0x7f), 7u32);
        for _ in 1..5 {
            let b = self.read_u8()?;
            ensure(!(shift == 28 && b > 0x0f), "u32 leb128 overflow")?;
            res |= u32::from(b & 0x7f) << shift;
            if b & 0x80 == 0 {
                return Ok(res);
            }
            shift += 7;
        }
        Err(ParseError::BadModule("u32 leb128 too long"))
    }

    fn read_signed(&mut self, bits: u32) -> Result<i64, ParseError> {
        let b0 = self.read_u8()?;
        if b0 & 0x80 == 0 {
            let mut v = u64::from(b0 & 0x7f);
            if b0 & 0x40 != 0 {
                v |= !0u64 << 7;
            }
            return Ok(v as i64);
        }
        let max_bytes = bits.div_ceil(7);
        let (mut res, mut shift) = (u64::from(b0 & 0x7f), 7u32);
        for idx in 1..max_bytes {
            let b = self.read_u8()?;
            if idx + 1 == max_bytes {
                let rem = bits - shift;
                let sign_mask = 1u8 << (rem - 1);
                let unused = 0x7fu8 & !((1u8 << rem) - 1);
                let (sign, upper) = (b & sign_mask, b & unused);
                ensure(
                    (b & 0x80) == 0 && ((sign == 0 && upper == 0) || (sign != 0 && upper == unused)),
                    "signed leb128 overflow",
                )?;
            }
            res |= u64::from(b & 0x7f) << shift;
            shift += 7;
            if b & 0x80 == 0 {
                if shift < 64 && (b & 0x40) != 0 {
                    res |= !0u64 << shift;
                }
                return Ok(res as i64);
            }
        }
        Err(ParseError::BadModule("signed leb128 too long"))
    }

    fn read_val_type(&mut self) -> Result<ValType, ParseError> {
        match self.read_u8()? {
            0x7f => Ok(ValType::I32),
            0x7e => Ok(ValType::I64),
            0x7d | 0x7c => Err(ParseError::ForbiddenFloat),
            0x7b => Err(ParseError::ForbiddenExtension(0xfd)),
            _ => Err(ParseError::BadModule("unsupported value type")),
        }
    }

    fn read_limits(&mut self) -> Result<(u32, Option<u32>), ParseError> {
        match self.read_u8()? {
            0x00 => Ok((self.read_u32()?, None)),
            0x01 => {
                let (min, max) = (self.read_u32()?, self.read_u32()?);
                ensure(max >= min, "limits max < min")?;
                Ok((min, Some(max)))
            }
            0x02 | 0x03 => Err(ParseError::ForbiddenExtension(0xfe)),
            _ => Err(ParseError::BadModule("invalid limits flags")),
        }
    }

    fn read_memarg(&mut self, max_align: u32) -> Result<u32, ParseError> {
        let (align, offset) = (self.read_u32()?, self.read_u32()?);
        ensure(align <= max_align, "memarg alignment exceeds width")?;
        Ok(offset)
    }

    fn read_name(&mut self) -> Result<String, ParseError> {
        let len = self.read_u32()? as usize;
        std::str::from_utf8(self.read_slice(len)?)
            .map(str::to_owned)
            .map_err(|_| ParseError::BadModule("invalid utf8 name"))
    }
}

fn eval_const_expr(
    r: &mut Reader<'_>,
    globals: &[GlobalDef],
    expected: ValType,
) -> Result<Val, ParseError> {
    let val = match r.read_u8()? {
        0x41 => Val::I32(r.read_signed(32)? as u32),
        0x42 => Val::I64(r.read_signed(64)? as u64),
        0x23 => {
            let g = globals
                .get(r.read_u32()? as usize)
                .ok_or(ParseError::BadModule("const global out of range"))?;
            ensure(!g.mutable, "const expr references mutable global")?;
            g.init
        }
        0x43 | 0x44 => return Err(ParseError::ForbiddenFloat),
        _ => return Err(ParseError::BadModule("unsupported const expr opcode")),
    };
    ensure(r.read_u8()? == 0x0b, "const expr missing end")?;
    ensure(val.val_type() == expected, "const expr type mismatch")?;
    Ok(val)
}

fn is_forbidden_float_op(op: u8) -> bool {
    matches!(
        op,
        0x2a | 0x2b | 0x38 | 0x39 | 0x43 | 0x44 | 0x5b..=0x66 | 0x8b..=0xa6 | 0xa8..=0xab | 0xae..=0xbf
    )
}

#[derive(Clone, Copy)]
enum CtrlKind {
    Func,
    Block,
    Loop,
    If,
}

#[derive(Clone, Copy)]
struct CtrlFrame {
    kind: CtrlKind,
    op_idx: usize,
    else_idx: Option<usize>,
    result: Option<ValType>,
}

fn read_block_type(r: &mut Reader<'_>, types: &[FuncType]) -> Result<Option<ValType>, ParseError> {
    match r.read_u8()? {
        0x40 => Ok(None),
        0x7f => Ok(Some(ValType::I32)),
        0x7e => Ok(Some(ValType::I64)),
        0x7d | 0x7c => Err(ParseError::ForbiddenFloat),
        0x7b => Err(ParseError::ForbiddenExtension(0xfd)),
        _ => {
            r.pos -= 1;
            let idx = r.read_signed(33)?;
            ensure(idx >= 0, "invalid block type")?;
            let ft = types
                .get(idx as usize)
                .ok_or(ParseError::BadModule("block type out of range"))?;
            ensure(ft.params_len == 0, "block parameters unsupported")?;
            Ok(ft.result)
        }
    }
}

struct ParsePools {
    ops: Vec<Op>,
    func_locals: Vec<ValType>,
    br_tables: Vec<u32>,
    ctrl: Vec<CtrlFrame>,
}

struct ParseCtx<'a> {
    types: &'a [FuncType],
    func_count: usize,
    globals: &'a [GlobalDef],
    has_table: bool,
    has_memory: bool,
}

fn parse_func_body(
    body: &[u8],
    type_idx: u32,
    ctx: &ParseCtx<'_>,
    pools: &mut ParsePools,
) -> Result<CompiledFunc, ParseError> {
    let mut r = Reader::new(body);
    let func_type = ctx.types[type_idx as usize];
    let locals_start = pools.func_locals.len() as u32;
    let mut local_cnt = 0usize;
    for _ in 0..r.read_u32()? {
        let repeat = r.read_u32()? as usize;
        let ty = r.read_val_type()?;
        ensure(
            (func_type.params_len as usize)
                .saturating_add(local_cnt)
                .saturating_add(repeat)
                <= MAX_LOCALS,
            "too many locals",
        )?;
        pools.func_locals.resize(pools.func_locals.len() + repeat, ty);
        local_cnt += repeat;
    }
    let total_locals = func_type.params_len as u32 + local_cnt as u32;
    let ops_start = pools.ops.len();
    pools.ctrl.clear();
    pools.ctrl.push(CtrlFrame {
        kind: CtrlKind::Func,
        op_idx: 0,
        else_idx: None,
        result: func_type.result,
    });

    while !pools.ctrl.is_empty() {
        let byte = r.read_u8()?;
        if is_forbidden_float_op(byte) {
            return Err(ParseError::ForbiddenFloat);
        }
        match byte {
            0x00 => pools.ops.push(Op::Unreachable),
            0x01 => pools.ops.push(Op::Nop),
            0x02..=0x04 => {
                let result = read_block_type(&mut r, ctx.types)?;
                let op_idx = pools.ops.len() - ops_start;
                let (kind, op) = match byte {
                    0x02 => (CtrlKind::Block, Op::Block { end_pc: 0, result }),
                    0x03 => (CtrlKind::Loop, Op::Loop { result }),
                    _ => (
                        CtrlKind::If,
                        Op::If {
                            else_pc: 0,
                            end_pc: 0,
                            result,
                        },
                    ),
                };
                pools.ops.push(op);
                pools.ctrl.push(CtrlFrame {
                    kind,
                    op_idx,
                    else_idx: None,
                    result,
                });
            }
            0x05 => {
                let top = pools
                    .ctrl
                    .last_mut()
                    .ok_or(ParseError::BadModule("unexpected else"))?;
                ensure(
                    matches!(top.kind, CtrlKind::If) && top.else_idx.is_none(),
                    "unexpected else",
                )?;
                top.else_idx = Some(pools.ops.len() - ops_start);
                pools.ops.push(Op::Else { end_pc: 0 });
            }
            0x0b => {
                let frame = pools
                    .ctrl
                    .pop()
                    .ok_or(ParseError::BadModule("unexpected end"))?;
                let end_pc = (pools.ops.len() - ops_start) as u32;
                match frame.kind {
                    CtrlKind::Block => {
                        pools.ops[ops_start + frame.op_idx] = Op::Block {
                            end_pc,
                            result: frame.result,
                        };
                    }
                    CtrlKind::If => {
                        ensure(
                            frame.else_idx.is_some() || frame.result.is_none(),
                            "if without else cannot return value",
                        )?;
                        pools.ops[ops_start + frame.op_idx] = Op::If {
                            else_pc: frame.else_idx.unwrap_or(0) as u32,
                            end_pc,
                            result: frame.result,
                        };
                        if let Some(ep) = frame.else_idx {
                            pools.ops[ops_start + ep] = Op::Else { end_pc };
                        }
                    }
                    CtrlKind::Loop | CtrlKind::Func => {}
                }
                pools.ops.push(Op::End);
            }
            0x0c | 0x0d => {
                let depth = r.read_u32()?;
                ensure((depth as usize) < pools.ctrl.len(), "invalid branch depth")?;
                pools
                    .ops
                    .push(if byte == 0x0c { Op::Br(depth) } else { Op::BrIf(depth) });
            }
            0x0e => {
                let count = r.read_u32()? as usize;
                if count > r.remaining() {
                    return Err(ParseError::UnexpectedEof);
                }
                let start = pools.br_tables.len() as u32;
                for _ in 0..count {
                    let d = r.read_u32()?;
                    ensure((d as usize) < pools.ctrl.len(), "invalid br_table depth")?;
                    pools.br_tables.push(d);
                }
                let default = r.read_u32()?;
                ensure(
                    (default as usize) < pools.ctrl.len(),
                    "invalid br_table default depth",
                )?;
                pools.ops.push(Op::BrTable {
                    start,
                    len: count as u32,
                    default,
                });
            }
            0x0f => pools.ops.push(Op::Return),
            0x10 => {
                let idx = r.read_u32()?;
                ensure((idx as usize) < ctx.func_count, "call index out of range")?;
                pools.ops.push(Op::Call(idx));
            }
            0x11 => {
                let (tidx, table_idx) = (r.read_u32()?, r.read_u8()?);
                ensure(
                    ctx.has_table && table_idx == 0 && (tidx as usize) < ctx.types.len(),
                    "invalid call_indirect",
                )?;
                pools.ops.push(Op::CallIndirect(tidx));
            }
            0x1a => pools.ops.push(Op::Drop),
            0x1b => pools.ops.push(Op::Select),
            0x20..=0x22 => {
                let idx = r.read_u32()?;
                ensure(idx < total_locals, "local index out of range")?;
                pools.ops.push(match byte {
                    0x20 => Op::LocalGet(idx),
                    0x21 => Op::LocalSet(idx),
                    _ => Op::LocalTee(idx),
                });
            }
            0x23 | 0x24 => {
                let idx = r.read_u32()?;
                let g = ctx
                    .globals
                    .get(idx as usize)
                    .ok_or(ParseError::BadModule("global index out of range"))?;
                ensure(byte == 0x23 || g.mutable, "cannot set immutable global")?;
                pools.ops.push(if byte == 0x23 {
                    Op::GlobalGet(idx)
                } else {
                    Op::GlobalSet(idx)
                });
            }
            0x28 | 0x29 | 0x2c..=0x35 => {
                ensure(ctx.has_memory, "memory load without memory")?;
                let (kind, align) = match byte {
                    0x28 => (LoadKind::I32, 2),
                    0x29 => (LoadKind::I64, 3),
                    0x2c => (LoadKind::I32S8, 0),
                    0x2d => (LoadKind::I32U8, 0),
                    0x2e => (LoadKind::I32S16, 1),
                    0x2f => (LoadKind::I32U16, 1),
                    0x30 => (LoadKind::I64S8, 0),
                    0x31 => (LoadKind::I64U8, 0),
                    0x32 => (LoadKind::I64S16, 1),
                    0x33 => (LoadKind::I64U16, 1),
                    0x34 => (LoadKind::I64S32, 2),
                    _ => (LoadKind::I64U32, 2),
                };
                pools.ops.push(Op::Load(kind, r.read_memarg(align)?));
            }
            0x36 | 0x37 | 0x3a..=0x3e => {
                ensure(ctx.has_memory, "memory store without memory")?;
                let (kind, align) = match byte {
                    0x36 => (StoreKind::I32, 2),
                    0x37 => (StoreKind::I64, 3),
                    0x3a => (StoreKind::I32_8, 0),
                    0x3b => (StoreKind::I32_16, 1),
                    0x3c => (StoreKind::I64_8, 0),
                    0x3d => (StoreKind::I64_16, 1),
                    _ => (StoreKind::I64_32, 2),
                };
                pools.ops.push(Op::Store(kind, r.read_memarg(align)?));
            }
            0x3f | 0x40 => {
                ensure(
                    ctx.has_memory && r.read_u8()? == 0x00,
                    "invalid memory.size/grow",
                )?;
                pools.ops.push(if byte == 0x3f {
                    Op::MemSize
                } else {
                    Op::MemGrow
                });
            }
            0x41 => pools.ops.push(Op::I32Const(r.read_signed(32)? as u32)),
            0x42 => pools.ops.push(Op::I64Const(r.read_signed(64)? as u64)),
            0xfc => match r.read_u32()? {
                0x00..=0x07 => return Err(ParseError::ForbiddenFloat),
                0x0a => {
                    ensure(
                        ctx.has_memory && r.read_u8()? == 0x00 && r.read_u8()? == 0x00,
                        "invalid memory.copy",
                    )?;
                    pools.ops.push(Op::MemCopy);
                }
                0x0b => {
                    ensure(ctx.has_memory && r.read_u8()? == 0x00, "invalid memory.fill")?;
                    pools.ops.push(Op::MemFill);
                }
                _ => return Err(ParseError::ForbiddenExtension(0xfc)),
            },
            0xfd => return Err(ParseError::ForbiddenExtension(0xfd)),
            0xfe => return Err(ParseError::ForbiddenExtension(0xfe)),
            other => pools
                .ops
                .push(Op::Alu(decode_alu(other).ok_or(ParseError::UnsupportedOpcode(other))?)),
        }
    }

    ensure(r.is_eof(), "trailing bytes in function body")?;
    Ok(CompiledFunc {
        type_idx,
        ops_start: ops_start as u32,
        ops_len: (pools.ops.len() - ops_start) as u32,
        locals_start,
        locals_len: local_cnt as u16,
    })
}

pub fn parse_trace_module(bytes: &[u8]) -> Result<TraceModule, ParseError> {
    if bytes.len() < 8 || &bytes[..8] != b"\0asm\x01\0\0\0" {
        return Err(ParseError::BadHeader);
    }
    let mut r = Reader::new(&bytes[8..]);
    let (mut types, mut type_params, mut func_types, mut funcs) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let (mut globals, mut exports, mut table, mut data_segments) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let mut pools = ParsePools {
        ops: Vec::new(),
        func_locals: Vec::new(),
        br_tables: Vec::new(),
        ctrl: Vec::new(),
    };
    let (mut has_table, mut has_memory, mut mem_min, mut mem_max, mut last_section) =
        (false, false, 0u32, 0u32, 0u8);

    while !r.is_eof() {
        let sec_id = r.read_u8()?;
        let sec_len = r.read_u32()? as usize;
        let payload = r.read_slice(sec_len)?;
        if sec_id == 0 {
            continue;
        }
        if sec_id == 2 {
            return Err(ParseError::ForbiddenImport);
        }
        ensure(sec_id > last_section, "out-of-order or duplicate section")?;
        last_section = sec_id;
        let mut sr = Reader::new(payload);

        match sec_id {
            1 => {
                let count = sr.read_u32()? as usize;
                types.reserve(count.min(sr.remaining()));
                for _ in 0..count {
                    ensure(sr.read_u8()? == 0x60, "expected func type 0x60")?;
                    let p_cnt = sr.read_u32()? as usize;
                    ensure(p_cnt <= MAX_LOCALS, "too many params")?;
                    let params_start = type_params.len() as u32;
                    for _ in 0..p_cnt {
                        type_params.push(sr.read_val_type()?);
                    }
                    let r_cnt = sr.read_u32()? as usize;
                    ensure(r_cnt <= 1, "multi-value return unsupported")?;
                    let result = if r_cnt == 1 {
                        Some(sr.read_val_type()?)
                    } else {
                        None
                    };
                    types.push(FuncType {
                        params_start,
                        params_len: p_cnt as u16,
                        result,
                    });
                }
            }
            3 => {
                let count = sr.read_u32()? as usize;
                func_types.reserve(count.min(sr.remaining()));
                for _ in 0..count {
                    let tidx = sr.read_u32()?;
                    ensure((tidx as usize) < types.len(), "function type index out of range")?;
                    func_types.push(tidx);
                }
            }
            4 => {
                let count = sr.read_u32()?;
                ensure(count <= 1, "multiple tables unsupported")?;
                if count == 1 {
                    ensure(sr.read_u8()? == 0x70, "table elemtype must be funcref")?;
                    let (min, _) = sr.read_limits()?;
                    ensure(min <= MAX_TABLE_ELEMS, "table exceeds limit")?;
                    table = vec![None; min as usize];
                    has_table = true;
                }
            }
            5 => {
                let count = sr.read_u32()?;
                ensure(count <= 1, "multiple memories unsupported")?;
                if count == 1 {
                    let (min, max) = sr.read_limits()?;
                    ensure(min <= MAX_MEM_PAGES, "memory min exceeds MAX_MEM_PAGES")?;
                    has_memory = true;
                    mem_min = min;
                    mem_max = max.map_or(MAX_MEM_PAGES, |m| m.min(MAX_MEM_PAGES));
                }
            }
            6 => {
                let count = sr.read_u32()? as usize;
                globals.reserve(count.min(sr.remaining()));
                for _ in 0..count {
                    let ty = sr.read_val_type()?;
                    let mutable = match sr.read_u8()? {
                        0x00 => false,
                        0x01 => true,
                        _ => return Err(ParseError::BadModule("invalid global mutability")),
                    };
                    let init = eval_const_expr(&mut sr, &globals, ty)?;
                    globals.push(GlobalDef { mutable, init });
                }
            }
            7 => {
                let count = sr.read_u32()? as usize;
                exports.reserve(count.min(sr.remaining()));
                for _ in 0..count {
                    let name = sr.read_name()?;
                    let kind = match sr.read_u8()? {
                        0x00 => ExportKind::Func,
                        0x01 => ExportKind::Table,
                        0x02 => ExportKind::Memory,
                        0x03 => ExportKind::Global,
                        _ => return Err(ParseError::BadModule("invalid export kind")),
                    };
                    exports.push(Export {
                        name,
                        kind,
                        index: sr.read_u32()?,
                    });
                }
            }
            9 => {
                for _ in 0..sr.read_u32()? {
                    ensure(has_table && sr.read_u32()? == 0, "invalid element segment")?;
                    let Val::I32(off) = eval_const_expr(&mut sr, &globals, ValType::I32)? else {
                        return Err(ParseError::BadModule("element offset must be i32"));
                    };
                    let n = sr.read_u32()? as usize;
                    let end = (off as usize)
                        .checked_add(n)
                        .ok_or(ParseError::BadModule("element overflow"))?;
                    ensure(end <= table.len(), "element segment out of bounds")?;
                    for i in 0..n {
                        let fidx = sr.read_u32()?;
                        ensure(
                            (fidx as usize) < func_types.len(),
                            "element func index out of range",
                        )?;
                        table[off as usize + i] = Some(fidx);
                    }
                }
            }
            10 => {
                let count = sr.read_u32()? as usize;
                ensure(count == func_types.len(), "code count mismatch")?;
                funcs.reserve(count);
                pools.ops.reserve(sr.remaining());
                pools.ctrl.reserve(8);
                let ctx = ParseCtx {
                    types: &types,
                    func_count: func_types.len(),
                    globals: &globals,
                    has_table,
                    has_memory,
                };
                for &tidx in &func_types {
                    let body_len = sr.read_u32()? as usize;
                    let body = sr.read_slice(body_len)?;
                    funcs.push(parse_func_body(body, tidx, &ctx, &mut pools)?);
                }
            }
            11 => {
                let count = sr.read_u32()? as usize;
                data_segments.reserve(count.min(sr.remaining()));
                let mem_bytes = (mem_min as usize) * PAGE_SIZE;
                for _ in 0..count {
                    ensure(has_memory && sr.read_u32()? == 0, "invalid data segment")?;
                    let Val::I32(off) = eval_const_expr(&mut sr, &globals, ValType::I32)? else {
                        return Err(ParseError::BadModule("data offset must be i32"));
                    };
                    let len = sr.read_u32()? as usize;
                    let raw = sr.read_slice(len)?;
                    let end = (off as usize)
                        .checked_add(len)
                        .ok_or(ParseError::BadModule("data overflow"))?;
                    ensure(end <= mem_bytes, "data segment out of bounds")?;
                    data_segments.push(DataSegment {
                        offset: off as usize,
                        bytes: raw.to_vec(),
                    });
                }
            }
            other => return Err(ParseError::UnsupportedSection(other)),
        }
        ensure(sr.is_eof(), "trailing bytes in section")?;
    }

    ensure(funcs.len() == func_types.len(), "missing code section")?;
    for exp in &exports {
        let valid = match exp.kind {
            ExportKind::Func => (exp.index as usize) < funcs.len(),
            ExportKind::Table => has_table && exp.index == 0,
            ExportKind::Memory => has_memory && exp.index == 0,
            ExportKind::Global => (exp.index as usize) < globals.len(),
        };
        ensure(valid, "export index out of range")?;
    }
    Ok(TraceModule {
        code_size_bytes: bytes.len(),
        types,
        type_params,
        funcs,
        func_locals: pools.func_locals,
        ops: pools.ops,
        br_tables: pools.br_tables,
        globals,
        exports,
        table,
        has_memory,
        mem_min,
        mem_max,
        data_segments,
    })
}

#[derive(Clone, Copy)]
struct Label {
    target_pc: u32,
    stack_height: u32,
    br_type: Option<ValType>,
    result_type: Option<ValType>,
    is_loop: bool,
}

impl Label {
    fn block(target_pc: u32, stack_height: usize, result: Option<ValType>) -> Self {
        Self {
            target_pc,
            stack_height: stack_height as u32,
            br_type: result,
            result_type: result,
            is_loop: false,
        }
    }

    fn loop_label(target_pc: u32, stack_height: usize, result: Option<ValType>) -> Self {
        Self {
            target_pc,
            stack_height: stack_height as u32,
            br_type: None,
            result_type: result,
            is_loop: true,
        }
    }
}

#[derive(Clone, Copy)]
struct Frame {
    func_idx: u32,
    pc: u32,
    locals_base: u32,
    label_base: u32,
    stack_base: u32,
}

#[derive(Debug, Clone, Copy)]
struct BranchPredState {
    counter: u8,
    last_taken: Option<bool>,
}

impl Default for BranchPredState {
    fn default() -> Self {
        Self {
            counter: 1,
            last_taken: None,
        }
    }
}

#[derive(Debug, Default, Clone)]
pub struct TraceScoringState {
    predictors: BTreeMap<(u32, u32), BranchPredState>,
    last_mem_addr: Option<u64>,
}

impl TraceScoringState {
    pub fn new() -> Self {
        Self::default()
    }
}

fn pop_i32(stack: &mut Vec<Val>, lanes: &mut Vec<u8>) -> Result<(u32, u8), Trap> {
    let lane = lanes.pop().unwrap_or(1);
    match stack.pop() {
        Some(Val::I32(v)) => Ok((v, lane)),
        Some(_) => Err(Trap::TypeMismatch),
        None => Err(Trap::StackUnderflow),
    }
}

fn pop_i64(stack: &mut Vec<Val>, lanes: &mut Vec<u8>) -> Result<(u64, u8), Trap> {
    let lane = lanes.pop().unwrap_or(1);
    match stack.pop() {
        Some(Val::I64(v)) => Ok((v, lane)),
        Some(_) => Err(Trap::TypeMismatch),
        None => Err(Trap::StackUnderflow),
    }
}

fn read_bytes<const N: usize>(mem: &[u8], base: u32, offset: u32) -> Result<([u8; N], u64), Trap> {
    let ea = u64::from(base) + u64::from(offset);
    ensure_trap(ea + (N as u64) <= mem.len() as u64, Trap::OutOfBounds)?;
    let mut out = [0u8; N];
    out.copy_from_slice(&mem[ea as usize..ea as usize + N]);
    Ok((out, ea))
}

fn write_bytes<const N: usize>(
    mem: &mut [u8],
    base: u32,
    offset: u32,
    bytes: [u8; N],
) -> Result<u64, Trap> {
    let ea = u64::from(base) + u64::from(offset);
    ensure_trap(ea + (N as u64) <= mem.len() as u64, Trap::OutOfBounds)?;
    mem[ea as usize..ea as usize + N].copy_from_slice(&bytes);
    Ok(ea)
}

fn exec_load(
    kind: LoadKind,
    offset: u32,
    stack: &mut Vec<Val>,
    lanes: &mut Vec<u8>,
    mem: &[u8],
) -> Result<u64, Trap> {
    let (b, _) = pop_i32(stack, lanes)?;
    let (val, ea) = match kind {
        LoadKind::I32 => {
            let (raw, ea) = read_bytes(mem, b, offset)?;
            (Val::I32(u32::from_le_bytes(raw)), ea)
        }
        LoadKind::I64 => {
            let (raw, ea) = read_bytes(mem, b, offset)?;
            (Val::I64(u64::from_le_bytes(raw)), ea)
        }
        LoadKind::I32S8 => {
            let (raw, ea) = read_bytes::<1>(mem, b, offset)?;
            (Val::I32((raw[0] as i8 as i32) as u32), ea)
        }
        LoadKind::I32U8 => {
            let (raw, ea) = read_bytes::<1>(mem, b, offset)?;
            (Val::I32(u32::from(raw[0])), ea)
        }
        LoadKind::I32S16 => {
            let (raw, ea) = read_bytes(mem, b, offset)?;
            (Val::I32((i16::from_le_bytes(raw) as i32) as u32), ea)
        }
        LoadKind::I32U16 => {
            let (raw, ea) = read_bytes(mem, b, offset)?;
            (Val::I32(u32::from(u16::from_le_bytes(raw))), ea)
        }
        LoadKind::I64S8 => {
            let (raw, ea) = read_bytes::<1>(mem, b, offset)?;
            (Val::I64((raw[0] as i8 as i64) as u64), ea)
        }
        LoadKind::I64U8 => {
            let (raw, ea) = read_bytes::<1>(mem, b, offset)?;
            (Val::I64(u64::from(raw[0])), ea)
        }
        LoadKind::I64S16 => {
            let (raw, ea) = read_bytes(mem, b, offset)?;
            (Val::I64((i16::from_le_bytes(raw) as i64) as u64), ea)
        }
        LoadKind::I64U16 => {
            let (raw, ea) = read_bytes(mem, b, offset)?;
            (Val::I64(u64::from(u16::from_le_bytes(raw))), ea)
        }
        LoadKind::I64S32 => {
            let (raw, ea) = read_bytes(mem, b, offset)?;
            (Val::I64((i32::from_le_bytes(raw) as i64) as u64), ea)
        }
        LoadKind::I64U32 => {
            let (raw, ea) = read_bytes(mem, b, offset)?;
            (Val::I64(u64::from(u32::from_le_bytes(raw))), ea)
        }
    };
    stack.push(val);
    lanes.push(1);
    Ok(ea)
}

fn exec_store(
    kind: StoreKind,
    offset: u32,
    stack: &mut Vec<Val>,
    lanes: &mut Vec<u8>,
    mem: &mut [u8],
) -> Result<u64, Trap> {
    match kind {
        StoreKind::I32 => {
            let (v, _) = pop_i32(stack, lanes)?;
            let (b, _) = pop_i32(stack, lanes)?;
            write_bytes(mem, b, offset, v.to_le_bytes())
        }
        StoreKind::I64 => {
            let (v, _) = pop_i64(stack, lanes)?;
            let (b, _) = pop_i32(stack, lanes)?;
            write_bytes(mem, b, offset, v.to_le_bytes())
        }
        StoreKind::I32_8 => {
            let (v, _) = pop_i32(stack, lanes)?;
            let (b, _) = pop_i32(stack, lanes)?;
            write_bytes(mem, b, offset, [v as u8])
        }
        StoreKind::I32_16 => {
            let (v, _) = pop_i32(stack, lanes)?;
            let (b, _) = pop_i32(stack, lanes)?;
            write_bytes(mem, b, offset, (v as u16).to_le_bytes())
        }
        StoreKind::I64_8 => {
            let (v, _) = pop_i64(stack, lanes)?;
            let (b, _) = pop_i32(stack, lanes)?;
            write_bytes(mem, b, offset, [v as u8])
        }
        StoreKind::I64_16 => {
            let (v, _) = pop_i64(stack, lanes)?;
            let (b, _) = pop_i32(stack, lanes)?;
            write_bytes(mem, b, offset, (v as u16).to_le_bytes())
        }
        StoreKind::I64_32 => {
            let (v, _) = pop_i64(stack, lanes)?;
            let (b, _) = pop_i32(stack, lanes)?;
            write_bytes(mem, b, offset, (v as u32).to_le_bytes())
        }
    }
}

fn check_block_end(stack: &[Val], label: Label) -> Result<(), Trap> {
    let base = label.stack_height as usize;
    match label.result_type {
        Some(_) if stack.len() < base + 1 => Err(Trap::StackUnderflow),
        Some(ty) if stack.len() != base + 1 || stack[base].val_type() != ty => {
            Err(Trap::TypeMismatch)
        }
        None if stack.len() != base => Err(Trap::TypeMismatch),
        _ => Ok(()),
    }
}

fn write_slot(slots: &mut [Val], idx: usize, v: Val, missing: Trap) -> Result<(), Trap> {
    let slot = slots.get_mut(idx).ok_or(missing)?;
    ensure_trap(v.val_type() == slot.val_type(), Trap::TypeMismatch)?;
    *slot = v;
    Ok(())
}

fn charge_bulk_fuel(used: &mut u64, fuel: u64, n: u32) -> Result<u64, Trap> {
    let n64 = u64::from(n);
    if used.saturating_add(n64) > fuel {
        *used = fuel;
        return Err(Trap::OutOfFuel);
    }
    *used += n64;
    Ok(n64)
}

fn swar_const_lanes(v: u32) -> u8 {
    match v {
        0x0001_0101
        | 0x0003_0303
        | 0x0007_0707
        | 0x0008_0808
        | 0x000c_0c0c
        | 0x000f_0f0f => 3,
        0x0101_0101 | 0x0f0f_0f0f | 0x00ff_00ff | 0x3333_3333 | 0x5555_5555 => 4,
        _ => 1,
    }
}

fn alu_arity(op: AluOp) -> usize {
    match op {
        AluOp::I32Eqz
        | AluOp::I64Eqz
        | AluOp::I32Clz
        | AluOp::I32Ctz
        | AluOp::I32Popcnt
        | AluOp::I64Clz
        | AluOp::I64Ctz
        | AluOp::I64Popcnt
        | AluOp::I32WrapI64
        | AluOp::I64ExtendI32S
        | AluOp::I64ExtendI32U
        | AluOp::I32Extend8S
        | AluOp::I32Extend16S
        | AluOp::I64Extend8S
        | AluOp::I64Extend16S
        | AluOp::I64Extend32S => 1,
        _ => 2,
    }
}

fn is_swar_propagating_alu(op: AluOp) -> bool {
    matches!(
        op,
        AluOp::I32Add
            | AluOp::I32Sub
            | AluOp::I32And
            | AluOp::I32Or
            | AluOp::I32Xor
            | AluOp::I32Shl
            | AluOp::I32ShrU
            | AluOp::I64Add
            | AluOp::I64Sub
            | AluOp::I64And
            | AluOp::I64Or
            | AluOp::I64Xor
            | AluOp::I64Shl
            | AluOp::I64ShrU
    )
}

fn alu_weight(op: AluOp, model: &CostModel) -> u64 {
    match op {
        AluOp::I32Mul | AluOp::I64Mul => model.alu_mul_weight,
        AluOp::I32DivS
        | AluOp::I32DivU
        | AluOp::I32RemS
        | AluOp::I32RemU
        | AluOp::I64DivS
        | AluOp::I64DivU
        | AluOp::I64RemS
        | AluOp::I64RemU => model.alu_div_rem_weight,
        _ => model.alu_cheap_weight,
    }
}

fn record_branch(
    state: &mut TraceScoringState,
    breakdown: &mut CostScoreBreakdown,
    model: &CostModel,
    site: (u32, u32),
    taken: bool,
    lane_active: bool,
) {
    let pred = state.predictors.entry(site).or_default();
    let predicted_taken = pred.counter >= 2;
    if predicted_taken != taken {
        breakdown.branch_mispredicts = breakdown.branch_mispredicts.saturating_add(1);
        breakdown.branch_divergence_penalty = breakdown
            .branch_divergence_penalty
            .saturating_add(model.branch_mispredict_penalty);
    }
    if let Some(prev) = pred.last_taken {
        if prev != taken {
            breakdown.branch_flips = breakdown.branch_flips.saturating_add(1);
            breakdown.branch_divergence_penalty = breakdown
                .branch_divergence_penalty
                .saturating_add(model.branch_flip_penalty);
        }
    }
    if lane_active {
        breakdown.branch_divergence_penalty = breakdown
            .branch_divergence_penalty
            .saturating_add(model.lane_divergence_penalty);
    }
    if taken {
        pred.counter = (pred.counter + 1).min(3);
    } else {
        pred.counter = pred.counter.saturating_sub(1);
    }
    pred.last_taken = Some(taken);
}

fn record_mem_access(
    state: &mut TraceScoringState,
    breakdown: &mut CostScoreBreakdown,
    model: &CostModel,
    ea: u64,
    is_store: bool,
) {
    breakdown.mem_ops = breakdown.mem_ops.saturating_add(1);
    breakdown.memory_cost = breakdown.memory_cost.saturating_add(if is_store {
        model.mem_store_weight
    } else {
        model.mem_load_weight
    });
    if let Some(prev) = state.last_mem_addr {
        if ea.abs_diff(prev) <= model.cache_line_bytes {
            breakdown.stride_penalty = breakdown
                .stride_penalty
                .saturating_add(model.stride_sequential_penalty);
        } else {
            breakdown.stride_penalty = breakdown
                .stride_penalty
                .saturating_add(model.stride_miss_penalty);
            breakdown.cache_misses = breakdown.cache_misses.saturating_add(1);
        }
    }
    state.last_mem_addr = Some(ea);
}

#[allow(clippy::too_many_arguments)]
fn run_trace_vm(
    module: &TraceModule,
    entry_func: usize,
    args: &[Val],
    init_mem: Option<&[u8]>,
    memory: &mut Vec<u8>,
    fuel: u64,
    model: &CostModel,
    scoring: &mut TraceScoringState,
    breakdown: &mut CostScoreBreakdown,
) -> Result<Option<Val>, Trap> {
    for seg in &module.data_segments {
        let end = seg
            .offset
            .checked_add(seg.bytes.len())
            .ok_or(Trap::OutOfBounds)?;
        ensure_trap(end <= memory.len(), Trap::OutOfBounds)?;
        memory[seg.offset..end].copy_from_slice(&seg.bytes);
    }
    if let Some(input) = init_mem {
        if !input.is_empty() {
            ensure_trap(
                module.has_memory && input.len() <= memory.len(),
                Trap::OutOfBounds,
            )?;
            memory[..input.len()].copy_from_slice(input);
        }
    }

    let func = *module.funcs.get(entry_func).ok_or(Trap::BadFunc)?;
    let entry_type = module.types[func.type_idx as usize];
    let entry_params = module.params_of(entry_type);
    ensure_trap(
        args.len() == entry_params.len()
            && args
                .iter()
                .zip(entry_params)
                .all(|(v, &ty)| v.val_type() == ty),
        Trap::TypeMismatch,
    )?;

    let mut globals: Vec<Val> = module.globals.iter().map(|g| g.init).collect();
    let mut stack = Vec::with_capacity(32);
    let mut lanes = Vec::with_capacity(32);
    let mut locals = Vec::with_capacity(args.len() + func.locals_len as usize + 8);
    let mut local_lanes = Vec::with_capacity(args.len() + func.locals_len as usize + 8);
    locals.extend_from_slice(args);
    local_lanes.resize(args.len(), 1);
    for &ty in module.locals_of(func) {
        locals.push(Val::zero(ty));
        local_lanes.push(1);
    }

    let mut frames: Vec<Frame> = Vec::with_capacity(8);
    let mut labels: Vec<Label> = Vec::with_capacity(16);
    let (mut cur_func, mut pc, mut locals_base, mut label_base, mut stack_base) =
        (entry_func, 0, 0, 0, 0);
    let mut ops = module.ops_of(func);
    labels.push(Label::block(ops.len() as u32, 0, entry_type.result));
    let mut used = breakdown.unit_fuel;

    macro_rules! finish_frame {
        () => {
            locals.truncate(locals_base);
            local_lanes.truncate(locals_base);
            labels.truncate(label_base);
            if let Some(c) = frames.pop() {
                cur_func = c.func_idx as usize;
                ops = module.ops_of(module.funcs[cur_func]);
                pc = c.pc as usize;
                locals_base = c.locals_base as usize;
                label_base = c.label_base as usize;
                stack_base = c.stack_base as usize;
            } else {
                breakdown.unit_fuel = used;
                return Ok(if entry_type.result.is_some() {
                    let _ = lanes.pop();
                    stack.pop()
                } else {
                    None
                });
            }
        };
    }

    macro_rules! do_branch {
        ($depth:expr) => {{
            let label_idx = labels
                .len()
                .checked_sub(1 + $depth as usize)
                .ok_or(Trap::Unreachable)?;
            ensure_trap(label_idx >= label_base, Trap::Unreachable)?;
            let target = labels[label_idx];
            let sh = target.stack_height as usize;
            if let Some(ty) = target.br_type {
                ensure_trap(stack.len() > sh, Trap::StackUnderflow)?;
                let val = stack.pop().ok_or(Trap::StackUnderflow)?;
                let lane = lanes.pop().unwrap_or(1);
                ensure_trap(val.val_type() == ty, Trap::TypeMismatch)?;
                stack.truncate(sh);
                lanes.truncate(sh);
                stack.push(val);
                lanes.push(lane);
            } else {
                stack.truncate(sh);
                lanes.truncate(sh);
            }
            if target.is_loop {
                labels.truncate(label_idx + 1);
                pc = target.target_pc as usize;
            } else {
                labels.truncate(label_idx);
                if label_idx == label_base {
                    finish_frame!();
                } else {
                    pc = target.target_pc as usize;
                }
            }
        }};
    }

    macro_rules! do_call {
        ($callee_idx:expr) => {{
            ensure_trap(frames.len() + 1 < MAX_CALL_DEPTH, Trap::CallDepthExceeded)?;
            let callee = *module.funcs.get($callee_idx).ok_or(Trap::BadFunc)?;
            let ct = module.types[callee.type_idx as usize];
            let cparams = module.params_of(ct);
            let p_cnt = cparams.len();
            ensure_trap(stack.len() >= stack_base + p_cnt, Trap::StackUnderflow)?;
            let arg_start = stack.len() - p_cnt;
            ensure_trap(
                stack[arg_start..]
                    .iter()
                    .zip(cparams)
                    .all(|(v, &ty)| v.val_type() == ty),
                Trap::TypeMismatch,
            )?;
            let new_locals_base = locals.len();
            locals.extend_from_slice(&stack[arg_start..]);
            local_lanes.extend_from_slice(&lanes[arg_start..]);
            stack.truncate(arg_start);
            lanes.truncate(arg_start);
            for &ty in module.locals_of(callee) {
                locals.push(Val::zero(ty));
                local_lanes.push(1);
            }
            frames.push(Frame {
                func_idx: cur_func as u32,
                pc: pc as u32,
                locals_base: locals_base as u32,
                label_base: label_base as u32,
                stack_base: stack_base as u32,
            });
            cur_func = $callee_idx;
            ops = module.ops_of(callee);
            pc = 0;
            locals_base = new_locals_base;
            label_base = labels.len();
            stack_base = stack.len();
            labels.push(Label::block(ops.len() as u32, stack_base, ct.result));
        }};
    }

    let res: Result<Option<Val>, Trap> = (|| loop {
        ensure_trap(used < fuel, Trap::OutOfFuel)?;
        used += 1;
        let op_pc = pc as u32;
        let op = ops[pc];
        pc += 1;

        match op {
            Op::Unreachable => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
                return Err(Trap::Unreachable);
            }
            Op::Nop => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
            }
            Op::Block { end_pc, result } => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.control_flow_weight);
                labels.push(Label::block(end_pc + 1, stack.len(), result));
            }
            Op::Loop { result } => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.control_flow_weight);
                labels.push(Label::loop_label(pc as u32, stack.len(), result));
            }
            Op::If {
                else_pc,
                end_pc,
                result,
            } => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.control_flow_weight);
                let (cond, lane) = pop_i32(&mut stack, &mut lanes)?;
                let taken = cond != 0;
                record_branch(
                    scoring,
                    breakdown,
                    model,
                    (cur_func as u32, op_pc),
                    taken,
                    lane > 1,
                );
                if taken || else_pc != 0 {
                    labels.push(Label::block(end_pc + 1, stack.len(), result));
                    if !taken {
                        pc = (else_pc as usize) + 1;
                    }
                } else {
                    pc = (end_pc as usize) + 1;
                }
            }
            Op::Else { end_pc } => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.control_flow_weight);
                let label = labels.pop().ok_or(Trap::Unreachable)?;
                check_block_end(&stack, label)?;
                pc = (end_pc as usize) + 1;
            }
            Op::End => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.control_flow_weight);
                let label = labels.pop().ok_or(Trap::Unreachable)?;
                check_block_end(&stack, label)?;
                if labels.len() == label_base {
                    finish_frame!();
                }
            }
            Op::Br(depth) => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.control_flow_weight);
                do_branch!(depth);
            }
            Op::BrIf(depth) => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.control_flow_weight);
                let (cond, lane) = pop_i32(&mut stack, &mut lanes)?;
                let taken = cond != 0;
                record_branch(
                    scoring,
                    breakdown,
                    model,
                    (cur_func as u32, op_pc),
                    taken,
                    lane > 1,
                );
                if taken {
                    do_branch!(depth);
                }
            }
            Op::BrTable {
                start,
                len,
                default,
            } => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.control_flow_weight);
                let (idx, lane) = pop_i32(&mut stack, &mut lanes)?;
                let depth = if idx < len {
                    module.br_tables[(start + idx) as usize]
                } else {
                    default
                };
                record_branch(
                    scoring,
                    breakdown,
                    model,
                    (cur_func as u32, op_pc),
                    idx < len,
                    lane > 1,
                );
                do_branch!(depth);
            }
            Op::Return => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.control_flow_weight);
                do_branch!((labels.len() - 1 - label_base) as u32);
            }
            Op::Call(idx) => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.control_flow_weight);
                do_call!(idx as usize);
            }
            Op::CallIndirect(type_idx) => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.control_flow_weight);
                let (elem_idx, _) = pop_i32(&mut stack, &mut lanes)?;
                let fidx = module
                    .table
                    .get(elem_idx as usize)
                    .copied()
                    .flatten()
                    .ok_or(Trap::BadIndirectCall)?;
                ensure_trap(
                    module.types_equal(module.funcs[fidx as usize].type_idx as usize, type_idx as usize),
                    Trap::BadIndirectCall,
                )?;
                do_call!(fidx as usize);
            }
            Op::Drop => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
                let _ = lanes.pop();
                stack.pop().ok_or(Trap::StackUnderflow)?;
            }
            Op::Select => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.control_flow_weight);
                let (cond, _) = pop_i32(&mut stack, &mut lanes)?;
                let l2 = lanes.pop().unwrap_or(1);
                let v2 = stack.pop().ok_or(Trap::StackUnderflow)?;
                let l1 = lanes.pop().unwrap_or(1);
                let v1 = stack.pop().ok_or(Trap::StackUnderflow)?;
                ensure_trap(v1.val_type() == v2.val_type(), Trap::TypeMismatch)?;
                if cond != 0 {
                    stack.push(v1);
                    lanes.push(l1);
                } else {
                    stack.push(v2);
                    lanes.push(l2);
                }
            }
            Op::LocalGet(idx) => {
                let slot = locals_base + idx as usize;
                let v = *locals.get(slot).ok_or(Trap::BadLocal)?;
                let lane = *local_lanes.get(slot).unwrap_or(&1);
                if lane > 1 {
                    breakdown.simd_ops = breakdown.simd_ops.saturating_add(1);
                    breakdown.simd_cost = breakdown.simd_cost.saturating_add(model.simd_v128_op_weight);
                } else {
                    breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
                }
                stack.push(v);
                lanes.push(lane);
            }
            Op::LocalSet(idx) => {
                let slot = locals_base + idx as usize;
                let v = stack.pop().ok_or(Trap::StackUnderflow)?;
                let lane = lanes.pop().unwrap_or(1);
                write_slot(&mut locals, slot, v, Trap::BadLocal)?;
                if let Some(ll) = local_lanes.get_mut(slot) {
                    *ll = lane;
                }
                if lane > 1 {
                    breakdown.simd_ops = breakdown.simd_ops.saturating_add(1);
                    breakdown.simd_cost = breakdown.simd_cost.saturating_add(model.simd_v128_op_weight);
                } else {
                    breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
                }
            }
            Op::LocalTee(idx) => {
                let slot = locals_base + idx as usize;
                let &v = stack.last().ok_or(Trap::StackUnderflow)?;
                let lane = *lanes.last().unwrap_or(&1);
                write_slot(&mut locals, slot, v, Trap::BadLocal)?;
                if let Some(ll) = local_lanes.get_mut(slot) {
                    *ll = lane;
                }
                if lane > 1 {
                    breakdown.simd_ops = breakdown.simd_ops.saturating_add(1);
                    breakdown.simd_cost = breakdown.simd_cost.saturating_add(model.simd_v128_op_weight);
                } else {
                    breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
                }
            }
            Op::GlobalGet(idx) => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
                stack.push(*globals.get(idx as usize).ok_or(Trap::BadGlobal)?);
                lanes.push(1);
            }
            Op::GlobalSet(idx) => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
                let v = stack.pop().ok_or(Trap::StackUnderflow)?;
                let _ = lanes.pop();
                ensure_trap(
                    module
                        .globals
                        .get(idx as usize)
                        .is_some_and(|g| g.mutable),
                    Trap::BadGlobal,
                )?;
                write_slot(&mut globals, idx as usize, v, Trap::BadGlobal)?;
            }
            Op::Load(kind, offset) => {
                let ea = exec_load(kind, offset, &mut stack, &mut lanes, memory)?;
                record_mem_access(scoring, breakdown, model, ea, false);
            }
            Op::Store(kind, offset) => {
                let ea = exec_store(kind, offset, &mut stack, &mut lanes, memory)?;
                record_mem_access(scoring, breakdown, model, ea, true);
            }
            Op::MemSize => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
                stack.push(Val::I32((memory.len() / PAGE_SIZE) as u32));
                lanes.push(1);
            }
            Op::MemGrow => {
                breakdown.memory_cost = breakdown.memory_cost.saturating_add(model.mem_store_weight);
                let (delta, _) = pop_i32(&mut stack, &mut lanes)?;
                let cur = (memory.len() / PAGE_SIZE) as u32;
                let eff_max = module.mem_max.min(DEFAULT_MAX_MEM_PAGES);
                match cur.checked_add(delta) {
                    Some(new_p) if new_p <= eff_max => {
                        if delta > 0 {
                            let grow_fuel = u64::from(delta).saturating_mul(PAGE_ALLOC_FUEL);
                            if used.saturating_add(grow_fuel) > fuel {
                                used = fuel;
                                return Err(Trap::OutOfFuel);
                            }
                            used += grow_fuel;
                            breakdown.memory_cost = breakdown.memory_cost.saturating_add(grow_fuel);
                        }
                        memory.resize((new_p as usize) * PAGE_SIZE, 0);
                        stack.push(Val::I32(cur));
                    }
                    _ => stack.push(Val::I32(u32::MAX)),
                }
                lanes.push(1);
            }
            Op::MemCopy => {
                let (n, _) = pop_i32(&mut stack, &mut lanes)?;
                let (src, _) = pop_i32(&mut stack, &mut lanes)?;
                let (dst, _) = pop_i32(&mut stack, &mut lanes)?;
                let n64 = charge_bulk_fuel(&mut used, fuel, n)?;
                let ml = memory.len() as u64;
                ensure_trap(
                    u64::from(src) + n64 <= ml && u64::from(dst) + n64 <= ml,
                    Trap::OutOfBounds,
                )?;
                memory.copy_within(src as usize..(src as usize + n as usize), dst as usize);
                breakdown.mem_ops = breakdown.mem_ops.saturating_add(1);
                let bulk_chunks = if n64 == 0 {
                    0
                } else if model.mem_bulk_stride_bytes <= 1 {
                    n64
                } else {
                    n64.div_ceil(model.mem_bulk_stride_bytes)
                };
                breakdown.memory_cost = breakdown
                    .memory_cost
                    .saturating_add(model.mem_store_weight)
                    .saturating_add(bulk_chunks.saturating_mul(model.mem_bulk_per_byte_weight));
                if let Some(prev) = scoring.last_mem_addr {
                    if u64::from(src).abs_diff(prev) > model.cache_line_bytes {
                        breakdown.stride_penalty = breakdown
                            .stride_penalty
                            .saturating_add(model.stride_miss_penalty);
                        breakdown.cache_misses = breakdown.cache_misses.saturating_add(1);
                    }
                }
                scoring.last_mem_addr = Some(u64::from(dst).saturating_add(n64));
            }
            Op::MemFill => {
                let (n, _) = pop_i32(&mut stack, &mut lanes)?;
                let (val, _) = pop_i32(&mut stack, &mut lanes)?;
                let (dst, _) = pop_i32(&mut stack, &mut lanes)?;
                let n64 = charge_bulk_fuel(&mut used, fuel, n)?;
                ensure_trap(
                    u64::from(dst) + n64 <= memory.len() as u64,
                    Trap::OutOfBounds,
                )?;
                memory[dst as usize..(dst as usize + n as usize)].fill(val as u8);
                breakdown.mem_ops = breakdown.mem_ops.saturating_add(1);
                let bulk_chunks = if n64 == 0 {
                    0
                } else if model.mem_bulk_stride_bytes <= 1 {
                    n64
                } else {
                    n64.div_ceil(model.mem_bulk_stride_bytes)
                };
                breakdown.memory_cost = breakdown
                    .memory_cost
                    .saturating_add(model.mem_store_weight)
                    .saturating_add(bulk_chunks.saturating_mul(model.mem_bulk_per_byte_weight));
                scoring.last_mem_addr = Some(u64::from(dst).saturating_add(n64));
            }
            Op::I32Const(v) => {
                let lane = swar_const_lanes(v);
                if lane > 1 {
                    breakdown.simd_ops = breakdown.simd_ops.saturating_add(1);
                    breakdown.simd_cost = breakdown.simd_cost.saturating_add(model.simd_v128_op_weight);
                } else {
                    breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
                }
                stack.push(Val::I32(v));
                lanes.push(lane);
            }
            Op::I64Const(v) => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
                stack.push(Val::I64(v));
                lanes.push(1);
            }
            Op::Alu(alu) => {
                let arity = alu_arity(alu);
                let mut max_lane = 1u8;
                for _ in 0..arity {
                    let l = lanes.pop().unwrap_or(1);
                    if l > max_lane {
                        max_lane = l;
                    }
                }
                eval_alu(alu, &mut stack)?;
                let out_lane = if max_lane > 1 && is_swar_propagating_alu(alu) {
                    max_lane
                } else {
                    1
                };
                lanes.push(out_lane);
                if max_lane > 1 && is_swar_propagating_alu(alu) {
                    breakdown.simd_ops = breakdown.simd_ops.saturating_add(1);
                    breakdown.simd_cost = breakdown.simd_cost.saturating_add(model.simd_v128_op_weight);
                } else {
                    breakdown.alu_cost = breakdown.alu_cost.saturating_add(alu_weight(alu, model));
                }
            }
        }
    })();
    breakdown.unit_fuel = used;
    res
}

fn eval_trace_module_with_state(
    module: &TraceModule,
    input_bytes: &[u8],
    fuel: u64,
    model: &CostModel,
    scoring: &mut TraceScoringState,
    charge_code_size: bool,
) -> ScoredRun {
    let find = |n: &str| {
        module
            .exports
            .iter()
            .find(|e| e.kind == ExportKind::Func && e.name == n)
    };
    let target = find("check")
        .or_else(|| find("run"))
        .or_else(|| find("search"))
        .or_else(|| module.exports.iter().find(|e| e.kind == ExportKind::Func));
    let mut breakdown = CostScoreBreakdown {
        code_size_bytes: module.code_size_bytes,
        code_size_penalty: if charge_code_size {
            (module.code_size_bytes as u64).saturating_mul(model.code_size_weight_per_byte)
        } else {
            0
        },
        ..CostScoreBreakdown::default()
    };
    let Some(exp) = target else {
        breakdown.recompute_total();
        return ScoredRun {
            outcome: VmOutcome::Trap(Trap::BadFunc),
            fuel_used: 0,
            breakdown,
            memory: Vec::new(),
        };
    };

    let fidx = exp.index as usize;
    let params = module.params_of(module.types[module.funcs[fidx].type_idx as usize]);
    if module.has_memory {
        if module.mem_min > DEFAULT_MAX_MEM_PAGES {
            breakdown.recompute_total();
            return ScoredRun {
                outcome: VmOutcome::Trap(Trap::OutOfBounds),
                fuel_used: 0,
                breakdown,
                memory: Vec::new(),
            };
        }
        if module.mem_min > 0 {
            let alloc_fuel = u64::from(module.mem_min).saturating_mul(PAGE_ALLOC_FUEL);
            if alloc_fuel > fuel {
                breakdown.unit_fuel = fuel;
                breakdown.memory_cost = breakdown.memory_cost.saturating_add(fuel);
                breakdown.recompute_total();
                return ScoredRun {
                    outcome: VmOutcome::Trap(Trap::OutOfFuel),
                    fuel_used: fuel,
                    breakdown,
                    memory: Vec::new(),
                };
            }
            breakdown.unit_fuel = alloc_fuel;
            breakdown.memory_cost = breakdown.memory_cost.saturating_add(alloc_fuel);
        }
    }
    let mut memory = if module.has_memory && module.mem_min > 0 {
        vec![0u8; (module.mem_min as usize) * PAGE_SIZE]
    } else {
        Vec::new()
    };
    let (args, init_mem): (Vec<Val>, Option<&[u8]>) = if module.has_memory {
        let len = Val::I32(input_bytes.len() as u32);
        match params {
            [] => (Vec::new(), Some(input_bytes)),
            [ValType::I32, ValType::I32] => (vec![Val::I32(0), len], Some(input_bytes)),
            _ => (vec![len], Some(input_bytes)),
        }
    } else if input_bytes.len() == 4 {
        let v = u32::from_le_bytes([
            input_bytes[0],
            input_bytes[1],
            input_bytes[2],
            input_bytes[3],
        ]);
        (vec![Val::I32(v)], None)
    } else {
        (Vec::new(), None)
    };

    let outcome = match run_trace_vm(
        module,
        fidx,
        &args,
        init_mem,
        &mut memory,
        fuel,
        model,
        scoring,
        &mut breakdown,
    ) {
        Ok(v) => VmOutcome::Ok(v),
        Err(t) => VmOutcome::Trap(t),
    };
    breakdown.recompute_total();
    ScoredRun {
        outcome,
        fuel_used: breakdown.unit_fuel,
        breakdown,
        memory,
    }
}

/// Decoupled holistic scoring: executes via `holw_core::wasm` for authoritative semantics
/// and traces via the pluggable `CostModel`, asserting exact `VmOutcome` & `unit_fuel` parity.
pub fn score_module_bytes(
    wasm: &[u8],
    input_bytes: &[u8],
    fuel: u64,
    model: &CostModel,
) -> Result<ScoredRun, CostEvalError> {
    let det_module = parse_det_wasm(wasm)?;
    let det_run = eval_module_bytes(&det_module, input_bytes, fuel);

    let trace_module = parse_trace_module(wasm)?;
    let mut state = TraceScoringState::new();
    let scored = eval_trace_module_with_state(&trace_module, input_bytes, fuel, model, &mut state, true);

    if det_run.outcome != scored.outcome || det_run.fuel_used != scored.fuel_used {
        return Err(CostEvalError::SemanticParityMismatch {
            det_outcome: det_run.outcome,
            trace_outcome: scored.outcome,
            det_fuel: det_run.fuel_used,
            trace_fuel: scored.fuel_used,
        });
    }
    Ok(scored)
}

/// Scores a sequence of concrete inputs (preserving branch predictor & cache-line state
/// deterministically across the workload, charging `code_size_penalty` once for the module).
pub fn score_module_trace(
    wasm: &[u8],
    inputs: &[Vec<u8>],
    fuel_per_input: u64,
    model: &CostModel,
) -> Result<(CostScoreBreakdown, u64, Vec<VmOutcome>), CostEvalError> {
    let det_module = parse_det_wasm(wasm)?;
    let trace_module = parse_trace_module(wasm)?;
    let mut state = TraceScoringState::new();
    let mut total = CostScoreBreakdown {
        code_size_bytes: wasm.len(),
        code_size_penalty: (wasm.len() as u64).saturating_mul(model.code_size_weight_per_byte),
        ..CostScoreBreakdown::default()
    };
    let mut peak_input_cost = 0u64;
    let mut outcomes = Vec::with_capacity(inputs.len());

    for inp in inputs {
        let det_run = eval_module_bytes(&det_module, inp, fuel_per_input);
        let scored =
            eval_trace_module_with_state(&trace_module, inp, fuel_per_input, model, &mut state, false);
        if det_run.outcome != scored.outcome || det_run.fuel_used != scored.fuel_used {
            return Err(CostEvalError::SemanticParityMismatch {
                det_outcome: det_run.outcome,
                trace_outcome: scored.outcome,
                det_fuel: det_run.fuel_used,
                trace_fuel: scored.fuel_used,
            });
        }
        peak_input_cost = peak_input_cost.max(scored.breakdown.total_cost);
        total.accumulate_runtime(&scored.breakdown);
        outcomes.push(det_run.outcome);
    }
    total.recompute_total();
    Ok((total, peak_input_cost, outcomes))
}

/// Re-scores an archived module under multiple `CostModel`s while preserving its exact
/// content-addressed `CachedProofRecord` (never invalidating cached soundness/resource proofs).
pub fn rescore_preserving_proofs(
    wasm: &[u8],
    inputs: &[Vec<u8>],
    fuel_per_input: u64,
    cached_proof: &CachedProofRecord,
    models: &[CostModel],
) -> Result<Vec<RescoredProofPreserving>, CostEvalError> {
    let actual_hash = sha256(wasm);
    if actual_hash != cached_proof.module_hash {
        return Err(CostEvalError::ModuleHashMismatch {
            expected: cached_proof.module_hash,
            actual: actual_hash,
        });
    }
    let mut out = Vec::with_capacity(models.len());
    for model in models {
        let (breakdown, peak_input_cost, _) =
            score_module_trace(wasm, inputs, fuel_per_input, model)?;
        out.push(RescoredProofPreserving {
            cost_model_name: model.name.clone(),
            breakdown,
            peak_input_cost,
            proof: cached_proof.clone(),
        });
    }
    Ok(out)
}

#[derive(Debug, Clone)]
pub struct CalibrationCase {
    pub name: String,
    pub family: String,
    pub wasm: Vec<u8>,
    pub inputs: Vec<Vec<u8>>,
    pub fuel_cap: u64,
    pub native_iters_per_round: usize,
}

#[derive(Debug, Clone)]
pub struct CalibrationEntry {
    pub name: String,
    pub family: String,
    pub code_size_bytes: usize,
    pub unit_fuel: u64,
    pub cost_model_score: u64,
    pub breakdown: CostScoreBreakdown,
    pub native_median_ms: f64,
    pub native_min_ms: f64,
    pub native_max_ms: f64,
    pub native_ns_per_workload: f64,
    pub native_iters_per_round: usize,
    pub parity_errors: usize,
}

#[derive(Debug, Clone)]
pub struct CalibrationReport {
    pub backend: String,
    pub cost_model_name: String,
    pub rounds: usize,
    pub entries: Vec<CalibrationEntry>,
    pub total_parity_errors: usize,
    pub pearson_r: f64,
    pub spearman_rho: f64,
}

impl CalibrationReport {
    pub fn format_table(&self) -> String {
        use std::fmt::Write as _;
        let mut out = String::new();
        let _ = writeln!(
            out,
            "=== Holistic Wasm CostModel Calibration ({}, {} interleaved rounds, cost_model={}) ===",
            self.backend, self.rounds, self.cost_model_name
        );
        let _ = writeln!(
            out,
            "{:<26} {:<10} {:>6} {:>10} {:>12} {:>10} {:>18} {:>9} {:>4}",
            "module", "family", "bytes", "unit_fuel", "model_score", "med_ms", "min..max_ms", "ns/run", "err"
        );
        for e in &self.entries {
            let _ = writeln!(
                out,
                "{:<26} {:<10} {:>6} {:>10} {:>12} {:>10.3} {:>8.3}..{:<8.3} {:>9.1} {:>4}",
                e.name,
                e.family,
                e.code_size_bytes,
                e.unit_fuel,
                e.cost_model_score,
                e.native_median_ms,
                e.native_min_ms,
                e.native_max_ms,
                e.native_ns_per_workload,
                e.parity_errors
            );
        }
        let _ = writeln!(
            out,
            "Summary: parity_errors={} | pearson_r={:.4} | spearman_rho={:.4}",
            self.total_parity_errors, self.pearson_r, self.spearman_rho
        );
        out
    }
}

fn detect_command_exists(cmd: &str) -> bool {
    Command::new("which")
        .arg(cmd)
        .output()
        .is_ok_and(|o| o.status.success())
}

fn pearson_correlation(xs: &[f64], ys: &[f64]) -> f64 {
    if xs.len() < 2 || xs.len() != ys.len() {
        return 0.0;
    }
    let n = xs.len() as f64;
    let mx = xs.iter().sum::<f64>() / n;
    let my = ys.iter().sum::<f64>() / n;
    let mut num = 0.0;
    let mut dx2 = 0.0;
    let mut dy2 = 0.0;
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        let dx = x - mx;
        let dy = y - my;
        num += dx * dy;
        dx2 += dx * dx;
        dy2 += dy * dy;
    }
    let den = (dx2 * dy2).sqrt();
    if den == 0.0 {
        0.0
    } else {
        num / den
    }
}

fn fractional_ranks(vals: &[f64]) -> Vec<f64> {
    let mut indexed: Vec<(usize, f64)> = vals.iter().copied().enumerate().collect();
    indexed.sort_by(|a, b| a.1.total_cmp(&b.1));
    let mut ranks = vec![0.0; vals.len()];
    let mut i = 0usize;
    while i < indexed.len() {
        let mut j = i + 1;
        while j < indexed.len() && (indexed[j].1 - indexed[i].1).abs() <= f64::EPSILON {
            j += 1;
        }
        let avg_rank = (i + j + 1) as f64 / 2.0;
        for &(orig_idx, _) in &indexed[i..j] {
            ranks[orig_idx] = avg_rank;
        }
        i = j;
    }
    ranks
}

fn spearman_rank_correlation(xs: &[f64], ys: &[f64]) -> f64 {
    if xs.len() < 2 || xs.len() != ys.len() {
        return 0.0;
    }
    let rx = fractional_ranks(xs);
    let ry = fractional_ranks(ys);
    pearson_correlation(&rx, &ry)
}

type NativeCalibrationOutput = (String, Vec<(Vec<f64>, Vec<u32>)>);

fn run_wasmtime_calibration(
    cases: &[CalibrationCase],
    rounds: usize,
) -> Result<Option<NativeCalibrationOutput>, CostEvalError> {
    if !detect_command_exists("wasmtime") {
        return Ok(None);
    }
    // `wasmtime` CLI supports pure scalar narrow modules directly; memory-input modules
    // require a linear-memory host loader, so fall back cleanly to node-v8-wasm-jit when
    // any case uses linear memory.
    for c in cases {
        let tm = parse_trace_module(&c.wasm)?;
        if tm.has_memory() {
            return Ok(None);
        }
    }

    let seq = CALIB_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("wrela_wasmtime_calib_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| CostEvalError::Calibration(e.to_string()))?;

    let mut wasm_paths = Vec::with_capacity(cases.len());
    let mut exports = Vec::with_capacity(cases.len());
    for (idx, c) in cases.iter().enumerate() {
        let tm = parse_trace_module(&c.wasm)?;
        let (exp_name, _) = tm
            .entry_export_and_arity()
            .ok_or_else(|| CostEvalError::Calibration(format!("no exported func in {}", c.name)))?;
        let p = dir.join(format!("mod_{idx}.wasm"));
        fs::write(&p, &c.wasm).map_err(|e| CostEvalError::Calibration(e.to_string()))?;
        wasm_paths.push(p);
        exports.push(exp_name.to_owned());
    }

    let mut round_ms: Vec<Vec<f64>> = vec![Vec::with_capacity(rounds); cases.len()];
    let mut outputs: Vec<Vec<u32>> = vec![Vec::new(); cases.len()];

    for r in 0..rounds {
        let order: Vec<usize> = if r % 2 == 0 {
            (0..cases.len()).collect()
        } else {
            (0..cases.len()).rev().collect()
        };
        for idx in order {
            let c = &cases[idx];
            let t0 = std::time::Instant::now();
            let mut last_outs = Vec::with_capacity(c.inputs.len());
            for inp in &c.inputs {
                let arg = if inp.len() == 4 {
                    u32::from_le_bytes([inp[0], inp[1], inp[2], inp[3]]) as i32
                } else {
                    0
                };
                let out = Command::new("wasmtime")
                    .arg("--invoke")
                    .arg(&exports[idx])
                    .arg(&wasm_paths[idx])
                    .arg(arg.to_string())
                    .output()
                    .map_err(|e| CostEvalError::Calibration(format!("wasmtime failed: {e}")))?;
                if !out.status.success() {
                    let _ = fs::remove_dir_all(&dir);
                    return Err(CostEvalError::Calibration(format!(
                        "wasmtime non-zero exit: {}",
                        String::from_utf8_lossy(&out.stderr)
                    )));
                }
                let s = String::from_utf8_lossy(&out.stdout).trim().to_owned();
                let val: i32 = s.lines().last().unwrap_or("0").trim().parse().unwrap_or(0);
                last_outs.push(val as u32);
            }
            round_ms[idx].push(t0.elapsed().as_nanos() as f64 / 1e6);
            if outputs[idx].is_empty() {
                outputs[idx] = last_outs;
            }
        }
    }

    let _ = fs::remove_dir_all(&dir);
    let combined = round_ms.into_iter().zip(outputs).collect();
    Ok(Some(("wasmtime".to_owned(), combined)))
}

fn run_node_v8_calibration(
    cases: &[CalibrationCase],
    rounds: usize,
) -> Result<NativeCalibrationOutput, CostEvalError> {
    if !detect_command_exists("node") {
        return Err(CostEvalError::Calibration(
            "neither `wasmtime` nor `node` found in PATH for native Wasm calibration".to_owned(),
        ));
    }

    let seq = CALIB_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("wrela_node_calib_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| CostEvalError::Calibration(e.to_string()))?;

    let mut manifest = String::from("{\"rounds\":");
    manifest.push_str(&rounds.to_string());
    manifest.push_str(",\"cases\":[");

    for (idx, c) in cases.iter().enumerate() {
        let tm = parse_trace_module(&c.wasm)?;
        let (exp_name, arity) = tm
            .entry_export_and_arity()
            .ok_or_else(|| CostEvalError::Calibration(format!("no exported func in {}", c.name)))?;
        let wasm_path = dir.join(format!("case_{idx}.wasm"));
        fs::write(&wasm_path, &c.wasm).map_err(|e| CostEvalError::Calibration(e.to_string()))?;

        let mut inp_paths = Vec::with_capacity(c.inputs.len());
        for (j, inp) in c.inputs.iter().enumerate() {
            let p = dir.join(format!("case_{idx}_in_{j}.bin"));
            fs::write(&p, inp).map_err(|e| CostEvalError::Calibration(e.to_string()))?;
            inp_paths.push(p);
        }

        if idx > 0 {
            manifest.push(',');
        }
        use std::fmt::Write as _;
        let _ = write!(
            manifest,
            "{{\"wasm\":{:?},\"export\":{:?},\"arity\":{},\"has_memory\":{},\"iters\":{},\"inputs\":[",
            wasm_path.to_string_lossy(),
            exp_name,
            arity,
            tm.has_memory(),
            c.native_iters_per_round.max(1),
        );
        for (j, p) in inp_paths.iter().enumerate() {
            if j > 0 {
                manifest.push(',');
            }
            let _ = write!(manifest, "{:?}", p.to_string_lossy());
        }
        manifest.push_str("]}");
    }
    manifest.push_str("]}");

    let manifest_path = dir.join("manifest.json");
    fs::write(&manifest_path, &manifest).map_err(|e| CostEvalError::Calibration(e.to_string()))?;

    let js_script = r#"
const fs = require('fs');
const manifest = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
const prepared = manifest.cases.map((c) => {
  const wasmBytes = fs.readFileSync(c.wasm);
  const mod = new WebAssembly.Module(wasmBytes);
  const inst = new WebAssembly.Instance(mod);
  const fn = inst.exports[c.export];
  const mem = inst.exports.memory || null;
  const initMem = mem ? new Uint8Array(mem.buffer).slice() : null;
  const inputs = c.inputs.map((p) => fs.readFileSync(p));
  const args32 = inputs.map((buf) => (buf.length === 4 ? buf.readInt32LE(0) : 0));
  return { c, fn, mem, initMem, inputs, args32, roundMs: [], outputs: [] };
});

function runOnce(p, collect) {
  let acc = 0;
  for (let i = 0; i < p.inputs.length; i++) {
    let res;
    if (p.c.has_memory && p.mem) {
      const u8 = new Uint8Array(p.mem.buffer);
      u8.set(p.initMem);
      u8.set(p.inputs[i], 0);
      if (p.c.arity === 0) res = p.fn();
      else if (p.c.arity === 2) res = p.fn(0, p.inputs[i].length);
      else res = p.fn(p.inputs[i].length);
    } else if (p.inputs[i].length === 4) {
      res = p.fn(p.args32[i]);
    } else {
      res = p.fn();
    }
    if (collect) p.outputs.push(res >>> 0);
    acc ^= (res | 0);
  }
  return acc;
}

// Parity + JIT warmup
let sink = 0;
for (const p of prepared) {
  sink ^= runOnce(p, true);
  const warm = Math.max(5, Math.min(200, Math.floor(p.c.iters / 4)));
  for (let k = 0; k < warm; k++) sink ^= runOnce(p, false);
}

// Interleaved rounds (even forward, odd reverse)
for (let r = 0; r < manifest.rounds; r++) {
  const indices = prepared.map((_, i) => i);
  if (r % 2 === 1) indices.reverse();
  for (const idx of indices) {
    const p = prepared[idx];
    const t0 = process.hrtime.bigint();
    for (let k = 0; k < p.c.iters; k++) {
      sink ^= runOnce(p, false);
    }
    const t1 = process.hrtime.bigint();
    p.roundMs.push(Number(t1 - t0) / 1e6);
  }
}

for (const p of prepared) {
  process.stdout.write('CASE ' + p.roundMs.map((v) => v.toFixed(6)).join(',') + ' | ' + p.outputs.join(',') + '\n');
}
if (sink === 0x7fffffff) process.stderr.write('');
"#;

    let script_path = dir.join("calib.js");
    fs::write(&script_path, js_script).map_err(|e| CostEvalError::Calibration(e.to_string()))?;

    let output = Command::new("node")
        .arg(&script_path)
        .arg(&manifest_path)
        .output()
        .map_err(|e| CostEvalError::Calibration(format!("failed to execute node: {e}")))?;

    let _ = fs::remove_dir_all(&dir);

    if !output.status.success() {
        return Err(CostEvalError::Calibration(format!(
            "node calibration failed: {}",
            String::from_utf8_lossy(&output.stderr)
        )));
    }

    let stdout = String::from_utf8(output.stdout)
        .map_err(|e| CostEvalError::Calibration(format!("invalid utf8 from node: {e}")))?;

    let mut parsed = Vec::with_capacity(cases.len());
    for line in stdout.lines() {
        let Some(rest) = line.strip_prefix("CASE ") else {
            continue;
        };
        let (ms_str, out_str) = rest
            .split_once(" | ")
            .ok_or_else(|| CostEvalError::Calibration(format!("malformed node line: {line}")))?;
        let ms: Vec<f64> = ms_str
            .split(',')
            .filter(|s| !s.is_empty())
            .map(|s| {
                s.parse::<f64>()
                    .map_err(|e| CostEvalError::Calibration(format!("parse ms `{s}`: {e}")))
            })
            .collect::<Result<_, _>>()?;
        let outs: Vec<u32> = out_str
            .split(',')
            .filter(|s| !s.is_empty())
            .map(|s| {
                s.parse::<u32>()
                    .map_err(|e| CostEvalError::Calibration(format!("parse out `{s}`: {e}")))
            })
            .collect::<Result<_, _>>()?;
        parsed.push((ms, outs));
    }
    if parsed.len() != cases.len() {
        return Err(CostEvalError::Calibration(format!(
            "expected {} calibration rows from node, got {}",
            cases.len(),
            parsed.len()
        )));
    }

    Ok(("node-v8-wasm-jit".to_owned(), parsed))
}

/// Runs 7-round (configurable) interleaved native Wasm calibration via `wasmtime` CLI if available
/// (and compatible with all cases) or `node` V8 TurboFan Wasm JIT, verifies 100% output parity with
/// `holw_core::wasm`, and computes Pearson & Spearman rank correlation against deterministic `CostModel`.
pub fn calibrate_cost_model_native(
    cases: &[CalibrationCase],
    model: &CostModel,
    rounds: usize,
) -> Result<CalibrationReport, CostEvalError> {
    if cases.is_empty() {
        return Err(CostEvalError::Calibration(
            "calibration suite cannot be empty".to_owned(),
        ));
    }
    let rounds = rounds.max(1);

    let (backend, native_results) = match run_wasmtime_calibration(cases, rounds)? {
        Some(res) => res,
        None => run_node_v8_calibration(cases, rounds)?,
    };

    let mut entries = Vec::with_capacity(cases.len());
    let mut total_parity_errors = 0usize;
    let mut model_scores = Vec::with_capacity(cases.len());
    let mut native_ns = Vec::with_capacity(cases.len());

    for (case, (mut round_ms, native_outs)) in cases.iter().zip(native_results) {
        let (breakdown, _peak, det_outcomes) =
            score_module_trace(&case.wasm, &case.inputs, case.fuel_cap, model)?;

        let mut parity_errors = 0usize;
        if det_outcomes.len() != native_outs.len() {
            parity_errors += det_outcomes.len().abs_diff(native_outs.len());
        }
        for (det_out, &nat_val) in det_outcomes.iter().zip(native_outs.iter()) {
            match *det_out {
                VmOutcome::Ok(Some(Val::I32(v))) if v == nat_val => {}
                _ => parity_errors += 1,
            }
        }
        total_parity_errors += parity_errors;

        round_ms.sort_by(|a, b| a.total_cmp(b));
        let med_ms = round_ms[round_ms.len() / 2];
        let min_ms = round_ms[0];
        let max_ms = *round_ms.last().unwrap_or(&med_ms);
        let iters = if backend == "wasmtime" {
            1
        } else {
            case.native_iters_per_round.max(1)
        };
        let ns_per_workload = (med_ms * 1e6) / (iters as f64);

        model_scores.push(breakdown.total_cost as f64);
        native_ns.push(ns_per_workload);

        entries.push(CalibrationEntry {
            name: case.name.clone(),
            family: case.family.clone(),
            code_size_bytes: case.wasm.len(),
            unit_fuel: breakdown.unit_fuel,
            cost_model_score: breakdown.total_cost,
            breakdown,
            native_median_ms: med_ms,
            native_min_ms: min_ms,
            native_max_ms: max_ms,
            native_ns_per_workload: ns_per_workload,
            native_iters_per_round: iters,
            parity_errors,
        });
    }

    let pearson_r = pearson_correlation(&model_scores, &native_ns);
    let spearman_rho = spearman_rank_correlation(&model_scores, &native_ns);

    Ok(CalibrationReport {
        backend,
        cost_model_name: model.name.clone(),
        rounds,
        entries,
        total_parity_errors,
        pearson_r,
        spearman_rho,
    })
}

/// Builds a default Prog2 calibration suite (`v0`, `unrolled_sep3`, `swar3`, `singleton_bitmask_lut6`, `class_lut64`).
pub fn default_prog2_calibration_cases() -> Result<Vec<CalibrationCase>, String> {
    use crate::domain::{held_out_pairs, CHECKER_FUEL};
    use crate::miner::{
        analyze_prog2_classes, emit_class_lut64_wasm, emit_singleton_bitmask_lut6_wasm,
        emit_swar3_wasm, emit_unrolled_sep3_wasm, SEP_BASES,
    };
    use mini_rust_to_wasm::compile_file_to_wasm;
    use std::path::PathBuf;

    let pairs = held_out_pairs();
    let inputs: Vec<Vec<u8>> = pairs
        .iter()
        .map(|p| p.packed16().to_le_bytes().to_vec())
        .collect();
    let analysis = analyze_prog2_classes();
    let v0_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../archive/checkers/eq_checker_v0.rs");
    let v0_wasm = compile_file_to_wasm(&v0_path).map_err(|e| format!("compile v0: {e}"))?;
    let sep3_wasm = emit_unrolled_sep3_wasm(SEP_BASES[0], true)?;
    let swar3_wasm = emit_swar3_wasm(SEP_BASES[0], true, false)?;
    let lut6_wasm = emit_singleton_bitmask_lut6_wasm(&analysis, false)?;
    let lut64_wasm = emit_class_lut64_wasm(&analysis, true, false)?;

    Ok(vec![
        CalibrationCase {
            name: "prog2_eq_checker_v0".to_owned(),
            family: "prog2".to_owned(),
            wasm: v0_wasm,
            inputs: inputs.clone(),
            fuel_cap: CHECKER_FUEL,
            native_iters_per_round: 2_000,
        },
        CalibrationCase {
            name: "prog2_unrolled_sep3".to_owned(),
            family: "prog2".to_owned(),
            wasm: sep3_wasm,
            inputs: inputs.clone(),
            fuel_cap: CHECKER_FUEL,
            native_iters_per_round: 4_000,
        },
        CalibrationCase {
            name: "prog2_swar3_fast".to_owned(),
            family: "prog2".to_owned(),
            wasm: swar3_wasm,
            inputs: inputs.clone(),
            fuel_cap: CHECKER_FUEL,
            native_iters_per_round: 4_000,
        },
        CalibrationCase {
            name: "prog2_singleton_lut6".to_owned(),
            family: "prog2".to_owned(),
            wasm: lut6_wasm,
            inputs: inputs.clone(),
            fuel_cap: CHECKER_FUEL,
            native_iters_per_round: 4_000,
        },
        CalibrationCase {
            name: "prog2_class_lut64".to_owned(),
            family: "prog2".to_owned(),
            wasm: lut64_wasm,
            inputs,
            fuel_cap: CHECKER_FUEL,
            native_iters_per_round: 4_000,
        },
    ])
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use archive_prelude::admit_prelude;
    use holw_core::core::Core;
    use holw_core::sha256::sha256;
    use holw_core::wasm::{eval_module_bytes, parse_det_wasm};
    use holw_sdk::WasmBuilder;
    use mini_rust_to_wasm::{admit_eq_checker_spec, load_eq_checker_spec};

    use super::{
        calibrate_cost_model_native, decode_simd_v128_preview_ops, default_prog2_calibration_cases,
        rescore_preserving_proofs, score_module_bytes, score_simd_v128_stream,
        CachedProofRecord, CostModel, SimdV128Op,
    };
    use crate::domain::{held_out_pairs, training_pairs, CHECKER_FUEL};
    use crate::horizon::{certify_and_admit_checker, prepare_verification_domain, CertContext};
    use crate::miner::{
        analyze_prog2_classes, emit_class_lut64_wasm, emit_singleton_bitmask_lut6_wasm,
        emit_swar3_wasm, emit_unrolled_sep3_wasm, SEP_BASES,
    };

    static TEST_CAS_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_cas(tag: &str) -> PathBuf {
        let n = TEST_CAS_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "archive_policy_cost_model_{tag}_{}_{n}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        dir
    }

    fn write_u32_leb(out: &mut Vec<u8>, mut v: u32) {
        loop {
            let mut b = (v & 0x7f) as u8;
            v >>= 7;
            if v != 0 {
                b |= 0x80;
            }
            out.push(b);
            if v == 0 {
                break;
            }
        }
    }

    fn write_i32_leb(out: &mut Vec<u8>, mut v: i32) {
        loop {
            let b = (v & 0x7f) as u8;
            let sign = (b & 0x40) != 0;
            v >>= 7;
            let done = (v == 0 && !sign) || (v == -1 && sign);
            out.push(if done { b } else { b | 0x80 });
            if done {
                break;
            }
        }
    }

    /// Emits a standalone `wasm.mem` module that sums `count` i32 elements at `stride_bytes` apart,
    /// using identical instruction counts regardless of stride (plus optional `memory.copy` warmup).
    fn emit_strided_mem_sum_wasm(count: i32, stride_bytes: i32, use_bulk_copy: bool) -> Vec<u8> {
        let mut body = Vec::new();
        // 3 extra i32 locals: 2=i, 3=sum, 4=addr
        body.push(1);
        write_u32_leb(&mut body, 3);
        body.push(0x7f);

        if use_bulk_copy {
            // memory.copy dst=4096 src=0 len=64
            body.push(0x41);
            write_i32_leb(&mut body, 4096);
            body.push(0x41);
            write_i32_leb(&mut body, 0);
            body.push(0x41);
            write_i32_leb(&mut body, 64);
            body.extend_from_slice(&[0xfc, 0x0a, 0x00, 0x00]);
        }

        // i = 0; sum = 0; addr = 0;
        body.extend_from_slice(&[0x41, 0x00, 0x21, 0x02]);
        body.extend_from_slice(&[0x41, 0x00, 0x21, 0x03]);
        body.extend_from_slice(&[0x41, 0x00, 0x21, 0x04]);

        // block { loop { if i >= count br 1; sum += mem[addr]; addr += stride; i += 1; br 0 } }
        body.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
        body.extend_from_slice(&[0x20, 0x02, 0x41]);
        write_i32_leb(&mut body, count);
        body.extend_from_slice(&[0x4f, 0x0d, 0x01]);
        // sum = sum + i32.load(addr)
        body.extend_from_slice(&[0x20, 0x03, 0x20, 0x04, 0x28, 0x02, 0x00, 0x6a, 0x21, 0x03]);
        // addr += stride
        body.extend_from_slice(&[0x20, 0x04, 0x41]);
        write_i32_leb(&mut body, stride_bytes);
        body.extend_from_slice(&[0x6a, 0x21, 0x04]);
        // i += 1
        body.extend_from_slice(&[0x20, 0x02, 0x41, 0x01, 0x6a, 0x21, 0x02]);
        body.extend_from_slice(&[0x0c, 0x00, 0x0b, 0x0b]);
        body.extend_from_slice(&[0x20, 0x03, 0x0b]);

        let mut wasm = b"\0asm\x01\0\0\0".to_vec();
        // Type section: (i32, i32) -> i32
        let type_sec = vec![1, 0x60, 2, 0x7f, 0x7f, 1, 0x7f];
        wasm.push(1);
        write_u32_leb(&mut wasm, type_sec.len() as u32);
        wasm.extend_from_slice(&type_sec);
        // Function section
        wasm.extend_from_slice(&[3, 2, 1, 0]);
        // Memory section: 1 page min, 1 page max
        wasm.extend_from_slice(&[5, 4, 1, 0x01, 1, 1]);
        // Export section: "check" func 0, "memory" mem 0
        let mut exp_sec = vec![2];
        exp_sec.push(5);
        exp_sec.extend_from_slice(b"check");
        exp_sec.extend_from_slice(&[0x00, 0]);
        exp_sec.push(6);
        exp_sec.extend_from_slice(b"memory");
        exp_sec.extend_from_slice(&[0x02, 0]);
        wasm.push(7);
        write_u32_leb(&mut wasm, exp_sec.len() as u32);
        wasm.extend_from_slice(&exp_sec);
        // Code section
        let mut code_sec = vec![1];
        write_u32_leb(&mut code_sec, body.len() as u32);
        code_sec.extend_from_slice(&body);
        wasm.push(10);
        write_u32_leb(&mut wasm, code_sec.len() as u32);
        wasm.extend_from_slice(&code_sec);
        wasm
    }

    /// Emits a narrow Wasm module looping 32 times with an `if` that is either always taken
    /// (`alternating = false`) or flips every iteration (`alternating = true`).
    fn emit_branch_pattern_wasm(alternating: bool) -> Vec<u8> {
        let mut wb = WasmBuilder::with_export("check");
        // locals: 0=arg, 1=i, 2=acc
        wb.local_i32s(2);
        wb.i32_const(0).local_set(1);
        wb.i32_const(0).local_set(2);
        wb.block_void().loop_void();
        wb.local_get(1).i32_const(32).i32_ge_u().br_if(1);
        if alternating {
            wb.local_get(1).i32_const(1).i32_and();
        } else {
            wb.local_get(1).i32_const(1).i32_or();
        }
        wb.if_void()
            .local_get(2)
            .i32_const(3)
            .i32_add()
            .local_set(2)
            .else_()
            .local_get(2)
            .i32_const(3)
            .i32_add()
            .local_set(2)
            .end();
        wb.local_get(1).i32_const(1).i32_add().local_set(1);
        wb.br(0);
        wb.end().end();
        wb.local_get(2);
        wb.finish_narrow_verified().expect("valid branch wasm")
    }

    #[test]
    fn unit_fuel_cost_model_matches_det_vm_exactly_across_narrow_and_mem_modules() {
        let analysis = analyze_prog2_classes();
        let modules = vec![
            emit_unrolled_sep3_wasm(SEP_BASES[0], true).expect("sep3"),
            emit_swar3_wasm(SEP_BASES[0], true, false).expect("swar3"),
            emit_singleton_bitmask_lut6_wasm(&analysis, false).expect("lut6"),
            emit_class_lut64_wasm(&analysis, true, false).expect("lut64"),
        ];
        let pairs = held_out_pairs();
        let unit = CostModel::unit_fuel();

        for wasm in &modules {
            let det_mod = parse_det_wasm(wasm).expect("parse det");
            for pair in &pairs {
                let inp = pair.packed16().to_le_bytes();
                let det = eval_module_bytes(&det_mod, &inp, CHECKER_FUEL);
                let scored = score_module_bytes(wasm, &inp, CHECKER_FUEL, &unit).expect("score");
                assert_eq!(scored.outcome, det.outcome);
                assert_eq!(scored.fuel_used, det.fuel_used);
                assert_eq!(scored.breakdown.unit_fuel, det.fuel_used);
                assert_eq!(
                    scored.breakdown.total_cost, det.fuel_used,
                    "unit_fuel CostModel must equal exact DetVm fuel"
                );
            }
        }

        // Also test wasm.mem module with memory.copy and loads!
        let mem_wasm = emit_strided_mem_sum_wasm(16, 4, true);
        let input = vec![1u8; 256];
        let det_mod = parse_det_wasm(&mem_wasm).expect("parse mem");
        let det = eval_module_bytes(&det_mod, &input, 100_000);
        let scored = score_module_bytes(&mem_wasm, &input, 100_000, &unit).expect("score mem");
        assert_eq!(scored.outcome, det.outcome);
        assert_eq!(scored.fuel_used, det.fuel_used);
        assert_eq!(scored.breakdown.total_cost, det.fuel_used);
        assert!(scored.breakdown.mem_ops > 0);
    }

    #[test]
    fn memory_stride_branch_divergence_and_simd_v128_models_behave_accurately() {
        // 1. Memory stride / cache locality
        let seq_wasm = emit_strided_mem_sum_wasm(32, 4, false);
        let strided_wasm = emit_strided_mem_sum_wasm(32, 256, false);
        let inp = vec![0u8; 16_384];
        let unit = CostModel::unit_fuel();
        let loc = CostModel::memory_locality();

        let seq_unit = score_module_bytes(&seq_wasm, &inp, 100_000, &unit).expect("seq unit");
        let str_unit = score_module_bytes(&strided_wasm, &inp, 100_000, &unit).expect("str unit");
        assert_eq!(
            seq_unit.breakdown.unit_fuel, str_unit.breakdown.unit_fuel,
            "identical loop structure has identical unit fuel"
        );

        let seq_loc = score_module_bytes(&seq_wasm, &inp, 100_000, &loc).expect("seq loc");
        let str_loc = score_module_bytes(&strided_wasm, &inp, 100_000, &loc).expect("str loc");
        assert_eq!(seq_loc.breakdown.cache_misses, 0);
        assert_eq!(str_loc.breakdown.cache_misses, 31);
        assert!(
            str_loc.breakdown.stride_penalty > seq_loc.breakdown.stride_penalty,
            "strided >64B accesses must incur cache-miss stride penalty"
        );
        assert!(str_loc.breakdown.total_cost > seq_loc.breakdown.total_cost);

        // 2. Branch divergence (2-bit predictor + direction flip penalty)
        let pred_wasm = emit_branch_pattern_wasm(false);
        let alt_wasm = emit_branch_pattern_wasm(true);
        let x86 = CostModel::throughput_x86();
        let pred_s = score_module_bytes(&pred_wasm, &0u32.to_le_bytes(), 100_000, &x86)
            .expect("pred branch");
        let alt_s = score_module_bytes(&alt_wasm, &0u32.to_le_bytes(), 100_000, &x86)
            .expect("alt branch");
        assert_eq!(pred_s.breakdown.unit_fuel, alt_s.breakdown.unit_fuel);
        assert_eq!(pred_s.breakdown.branch_flips, 1); // only the final loop-exit br_if flips once
        assert!(alt_s.breakdown.branch_flips >= 31);
        assert!(alt_s.breakdown.branch_mispredicts > pred_s.breakdown.branch_mispredicts);
        assert!(
            alt_s.breakdown.branch_divergence_penalty > pred_s.breakdown.branch_divergence_penalty
        );

        // 3. SIMD v128 prefix decoding + lane divergence scoring
        // Minimal synthetic Wasm binary with a 0xfd v128 code section: v128.load, i32x4.add, v128.store
        let simd_body: Vec<u8> = vec![
            0, // 0 local groups
            0xfd, 0x00, 0x02, 0x00, // v128.load align=2 offset=0
            0xfd, 0x11, // i32x4.splat
            0xfd, 0xae, 0x01, // i32x4.add (u32 LEB 0xae -> 0xae, 0x01)
            0xfd, 0x0b, 0x02, 0x00, // v128.store align=2 offset=0
            0x0b,
        ];
        let mut simd_wasm = b"\0asm\x01\0\0\0".to_vec();
        let mut code_sec = vec![1];
        write_u32_leb(&mut code_sec, simd_body.len() as u32);
        code_sec.extend_from_slice(&simd_body);
        simd_wasm.push(10);
        write_u32_leb(&mut simd_wasm, code_sec.len() as u32);
        simd_wasm.extend_from_slice(&code_sec);

        let decoded = decode_simd_v128_preview_ops(&simd_wasm).expect("decode v128 preview");
        assert_eq!(decoded.len(), 4);
        let simd_model = CostModel::simd_weighted();
        let clean_score = score_simd_v128_stream(&decoded, simd_wasm.len(), &simd_model);
        let mut divergent = decoded;
        divergent.push(SimdV128Op::LaneDivergentBranch {
            mispredicted: true,
            flipped: true,
        });
        let div_score = score_simd_v128_stream(&divergent, simd_wasm.len(), &simd_model);
        assert_eq!(clean_score.simd_ops, 4);
        assert!(div_score.branch_divergence_penalty >= simd_model.lane_divergence_penalty);
        assert!(div_score.total_cost > clean_score.total_cost);
    }

    #[test]
    fn cost_model_switches_never_invalidate_cached_correctness_proofs() {
        let train = training_pairs();
        let spec_path =
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../archive/specs/eq_checker.rs");
        let spec = load_eq_checker_spec(&spec_path).expect("load spec");

        let cas_dir = temp_cas("proof_cache_invariance");
        let mut core = Core::open(&cas_dir).expect("open cas");
        let prelude = admit_prelude(&mut core).expect("admit prelude");
        admit_eq_checker_spec(&mut core, &spec).expect("admit spec");
        let prepared = prepare_verification_domain(&mut core, &train).expect("prepare domain");
        let ctx = CertContext {
            prelude: &prelude,
            spec: &spec,
            prepared: &prepared,
        };

        let swar_wasm = emit_swar3_wasm(SEP_BASES[0], true, false).expect("swar3");
        let verified = certify_and_admit_checker(
            &mut core,
            &ctx,
            "swar3_cached".to_owned(),
            swar_wasm.clone(),
            None,
        )
        .expect("certify swar3");
        let entries_before = core.entries().len();

        let cached = CachedProofRecord {
            module_hash: verified.module_hash,
            sound_thm_hash: verified.sound_thm_hash,
            resource_bound_thm_hash: verified.resource_bound_thm_hash,
        };
        assert_eq!(cached.module_hash, sha256(&swar_wasm));

        let inputs: Vec<Vec<u8>> = train
            .iter()
            .map(|p| p.packed16().to_le_bytes().to_vec())
            .collect();
        let models = vec![
            CostModel::unit_fuel(),
            CostModel::throughput_x86(),
            CostModel::memory_locality(),
            CostModel::simd_weighted(),
            CostModel::code_size_constrained(),
        ];

        let rescored =
            rescore_preserving_proofs(&swar_wasm, &inputs, CHECKER_FUEL, &cached, &models)
                .expect("rescore across all 5 cost models");
        assert_eq!(rescored.len(), 5);

        for r in &rescored {
            assert_eq!(r.proof.module_hash, cached.module_hash);
            assert_eq!(r.proof.sound_thm_hash, cached.sound_thm_hash);
            assert_eq!(
                r.proof.resource_bound_thm_hash,
                cached.resource_bound_thm_hash
            );
            assert_eq!(r.breakdown.unit_fuel, rescored[0].breakdown.unit_fuel);
        }
        assert_ne!(
            rescored[0].breakdown.total_cost, rescored[1].breakdown.total_cost,
            "throughput_x86 must yield different cost than unit_fuel"
        );
        assert_ne!(
            rescored[0].breakdown.total_cost, rescored[4].breakdown.total_cost,
            "code_size_constrained must yield different cost than unit_fuel"
        );

        // Zero new CAS proof entries were needed, and clean-slate replay preserves exact hashes!
        assert_eq!(core.entries().len(), entries_before);
        let replayed = Core::replay(&cas_dir).expect("clean-slate CAS replay");
        assert_eq!(replayed.entries().len(), entries_before);
        assert!(replayed.by_thm(&cached.sound_thm_hash).is_some());
        assert!(replayed.by_thm(&cached.resource_bound_thm_hash).is_some());

        let _ = fs::remove_dir_all(&cas_dir);
    }

    #[test]
    fn native_calibration_harness_verifies_zero_parity_errors_and_correlation() {
        let cases = default_prog2_calibration_cases().expect("prog2 calibration cases");
        let report = calibrate_cost_model_native(&cases, &CostModel::throughput_x86(), 7)
            .expect("native calibration");
        assert_eq!(report.rounds, 7);
        assert_eq!(report.total_parity_errors, 0);
        assert!(
            report.backend == "wasmtime" || report.backend == "node-v8-wasm-jit",
            "unexpected backend: {}",
            report.backend
        );
        assert_eq!(report.entries.len(), cases.len());
        for entry in &report.entries {
            assert_eq!(entry.parity_errors, 0);
            assert!(entry.native_median_ms > 0.0);
        }
        assert!(
            report.spearman_rho > 0.4,
            "expected positive rank correlation between CostModel and native wall time, got {:.3}\n{}",
            report.spearman_rho,
            report.format_table()
        );
    }
}
