use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use holw_core::isa::{decode_alu, eval_alu, AluOp};
use holw_core::sha256::{from_hex, sha256, to_hex, Hash};
use holw_core::wasm::{
    eval_module_bytes, parse_det_wasm, ParseError, Trap, Val, ValType, VmOutcome,
    DEFAULT_MAX_MEM_PAGES, MAX_MEM_PAGES, PAGE_ALLOC_FUEL,
};

const PAGE_SIZE: usize = 65_536;
const MAX_CALL_DEPTH: usize = 256;
const MAX_TABLE_ELEMS: u32 = 16_384;
const MAX_LOCALS: usize = 4096;

pub const L1_CACHE_BYTES: u64 = 32 * 1024;
pub const L2_CACHE_BYTES: u64 = 256 * 1024;
pub const L1_CACHE_LINES: u64 = 512;
pub const L2_CACHE_LINES: u64 = 4_096;
pub const ALPHA_BPS_SCALE: u64 = 10_000;
pub const CALIBRATION_MANIFEST_SCHEMA_VERSION: u32 = 1;
pub const DEFAULT_IQR_CUTOFF_BPS: u32 = 500;
pub const DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS: u32 = 5_000;
pub const DEFAULT_DRIFT_THRESHOLD_BPS: u32 = 250;
pub const COLD_SCRATCH_FLUSH_BYTES: usize = 32 * 1024 * 1024;
pub const DEFAULT_COLD_BATCHES_PER_ROUND: usize = 64;
pub const COLD_SCALAR_BATCH_REPS: u64 = 16;
pub const DEFAULT_BAND_MANIFEST_JSON: &str = include_str!("../calibration/default_band.json");

static CALIB_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CostModel {
    pub name: String,
    pub alu_cheap_weight: u64,
    pub alu_mul_weight: u64,
    pub alu_div_rem_weight: u64,
    pub alu_const_div_rem_weight: u64,
    pub control_flow_weight: u64,
    pub struct_ctrl_weight: u64,
    pub mem_load_weight: u64,
    pub mem_store_weight: u64,
    pub mem_bulk_per_byte_weight: u64,
    pub mem_bulk_stride_bytes: u64,
    pub cache_line_bytes: u64,
    pub stride_sequential_penalty: u64,
    pub stride_miss_penalty: u64,
    pub stride_miss_only_on_l1_miss: bool,
    pub l1_capacity_lines: u64,
    pub l2_capacity_lines: u64,
    pub l1_capacity_miss_penalty: u64,
    pub l2_capacity_miss_penalty: u64,
    pub simd_v128_op_weight: u64,
    pub simd_scalar_lane_factor: u64,
    pub lane_divergence_penalty: u64,
    pub branch_mispredict_penalty: u64,
    pub loop_branch_mispredict_penalty: u64,
    pub branch_flip_penalty: u64,
    pub code_size_weight_per_byte: u64,
    pub call_entry_cost: u64,
    pub charge_page_alloc_fuel: bool,
    pub model_jit_licm: bool,
    pub cache_mode: CacheMode,
    pub cold_flush_entry_penalty: u64,
    pub cold_flush_line_fill_weight: u64,
}

impl CostModel {
    pub fn unit_fuel() -> Self {
        Self {
            name: "unit_fuel".to_owned(),
            alu_cheap_weight: 1,
            alu_mul_weight: 1,
            alu_div_rem_weight: 1,
            alu_const_div_rem_weight: 1,
            control_flow_weight: 1,
            struct_ctrl_weight: 1,
            mem_load_weight: 1,
            mem_store_weight: 1,
            mem_bulk_per_byte_weight: 1,
            mem_bulk_stride_bytes: 1,
            cache_line_bytes: 64,
            stride_sequential_penalty: 0,
            stride_miss_penalty: 0,
            stride_miss_only_on_l1_miss: false,
            l1_capacity_lines: L1_CACHE_LINES,
            l2_capacity_lines: L2_CACHE_LINES,
            l1_capacity_miss_penalty: 0,
            l2_capacity_miss_penalty: 0,
            simd_v128_op_weight: 1,
            simd_scalar_lane_factor: 1,
            lane_divergence_penalty: 0,
            branch_mispredict_penalty: 0,
            loop_branch_mispredict_penalty: 0,
            branch_flip_penalty: 0,
            code_size_weight_per_byte: 0,
            call_entry_cost: 0,
            charge_page_alloc_fuel: true,
            model_jit_licm: false,
            cache_mode: CacheMode::Warm,
            cold_flush_entry_penalty: 0,
            cold_flush_line_fill_weight: 0,
        }
    }

    pub fn throughput_x86() -> Self {
        Self {
            name: "throughput_x86".to_owned(),
            alu_cheap_weight: 1,
            alu_mul_weight: 3,
            alu_div_rem_weight: 18,
            alu_const_div_rem_weight: 14,
            control_flow_weight: 2,
            struct_ctrl_weight: 1,
            mem_load_weight: 4,
            mem_store_weight: 3,
            mem_bulk_per_byte_weight: 1,
            mem_bulk_stride_bytes: 8,
            cache_line_bytes: 64,
            stride_sequential_penalty: 0,
            stride_miss_penalty: 6,
            stride_miss_only_on_l1_miss: true,
            l1_capacity_lines: L1_CACHE_LINES,
            l2_capacity_lines: L2_CACHE_LINES,
            l1_capacity_miss_penalty: 12,
            l2_capacity_miss_penalty: 48,
            simd_v128_op_weight: 1,
            simd_scalar_lane_factor: 1,
            lane_divergence_penalty: 6,
            branch_mispredict_penalty: 5,
            loop_branch_mispredict_penalty: 0,
            branch_flip_penalty: 1,
            code_size_weight_per_byte: 0,
            call_entry_cost: 30,
            charge_page_alloc_fuel: false,
            model_jit_licm: true,
            cache_mode: CacheMode::Warm,
            cold_flush_entry_penalty: 20_000,
            cold_flush_line_fill_weight: 140,
        }
    }

    pub fn memory_locality() -> Self {
        Self {
            name: "memory_locality".to_owned(),
            alu_cheap_weight: 1,
            alu_mul_weight: 3,
            alu_div_rem_weight: 12,
            alu_const_div_rem_weight: 4,
            control_flow_weight: 2,
            struct_ctrl_weight: 2,
            mem_load_weight: 3,
            mem_store_weight: 3,
            mem_bulk_per_byte_weight: 1,
            mem_bulk_stride_bytes: 8,
            cache_line_bytes: 64,
            stride_sequential_penalty: 1,
            stride_miss_penalty: 40,
            stride_miss_only_on_l1_miss: false,
            l1_capacity_lines: L1_CACHE_LINES,
            l2_capacity_lines: L2_CACHE_LINES,
            l1_capacity_miss_penalty: 24,
            l2_capacity_miss_penalty: 96,
            simd_v128_op_weight: 1,
            simd_scalar_lane_factor: 1,
            lane_divergence_penalty: 4,
            branch_mispredict_penalty: 6,
            loop_branch_mispredict_penalty: 6,
            branch_flip_penalty: 1,
            code_size_weight_per_byte: 0,
            call_entry_cost: 0,
            charge_page_alloc_fuel: true,
            model_jit_licm: false,
            cache_mode: CacheMode::Warm,
            cold_flush_entry_penalty: 28_000,
            cold_flush_line_fill_weight: 160,
        }
    }

    pub fn simd_weighted() -> Self {
        Self {
            name: "simd_weighted".to_owned(),
            alu_cheap_weight: 4,
            alu_mul_weight: 12,
            alu_div_rem_weight: 32,
            alu_const_div_rem_weight: 12,
            control_flow_weight: 6,
            struct_ctrl_weight: 6,
            mem_load_weight: 4,
            mem_store_weight: 4,
            mem_bulk_per_byte_weight: 1,
            mem_bulk_stride_bytes: 16,
            cache_line_bytes: 64,
            stride_sequential_penalty: 0,
            stride_miss_penalty: 12,
            stride_miss_only_on_l1_miss: false,
            l1_capacity_lines: L1_CACHE_LINES,
            l2_capacity_lines: L2_CACHE_LINES,
            l1_capacity_miss_penalty: 16,
            l2_capacity_miss_penalty: 64,
            simd_v128_op_weight: 1,
            simd_scalar_lane_factor: 4,
            lane_divergence_penalty: 24,
            branch_mispredict_penalty: 16,
            loop_branch_mispredict_penalty: 16,
            branch_flip_penalty: 6,
            code_size_weight_per_byte: 0,
            call_entry_cost: 0,
            charge_page_alloc_fuel: true,
            model_jit_licm: false,
            cache_mode: CacheMode::Warm,
            cold_flush_entry_penalty: 28_000,
            cold_flush_line_fill_weight: 120,
        }
    }

    pub fn code_size_constrained() -> Self {
        Self {
            name: "code_size_constrained".to_owned(),
            alu_cheap_weight: 1,
            alu_mul_weight: 2,
            alu_div_rem_weight: 6,
            alu_const_div_rem_weight: 3,
            control_flow_weight: 1,
            struct_ctrl_weight: 1,
            mem_load_weight: 2,
            mem_store_weight: 2,
            mem_bulk_per_byte_weight: 1,
            mem_bulk_stride_bytes: 4,
            cache_line_bytes: 64,
            stride_sequential_penalty: 0,
            stride_miss_penalty: 4,
            stride_miss_only_on_l1_miss: false,
            l1_capacity_lines: L1_CACHE_LINES,
            l2_capacity_lines: L2_CACHE_LINES,
            l1_capacity_miss_penalty: 8,
            l2_capacity_miss_penalty: 32,
            simd_v128_op_weight: 1,
            simd_scalar_lane_factor: 1,
            lane_divergence_penalty: 2,
            branch_mispredict_penalty: 4,
            loop_branch_mispredict_penalty: 4,
            branch_flip_penalty: 1,
            code_size_weight_per_byte: 8,
            call_entry_cost: 0,
            charge_page_alloc_fuel: true,
            model_jit_licm: false,
            cache_mode: CacheMode::Warm,
            cold_flush_entry_penalty: 28_000,
            cold_flush_line_fill_weight: 120,
        }
    }

    pub fn for_cache_mode(&self, cache_mode: CacheMode) -> Self {
        let mut out = self.clone();
        out.cache_mode = if self.cold_flush_entry_penalty == 0
            && self.cold_flush_line_fill_weight == 0
        {
            CacheMode::Warm
        } else {
            cache_mode
        };
        out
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

    pub fn interval_for(&self, point_cost: u64, band: &CalibratedErrorBand) -> CostInterval {
        band.interval_for(point_cost)
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CostScoreBreakdown {
    pub total_cost: u64,
    pub unit_fuel: u64,
    pub alu_cost: u64,
    pub memory_cost: u64,
    pub stride_penalty: u64,
    pub working_set_bytes: u64,
    pub l1_capacity_misses: u64,
    pub l2_capacity_misses: u64,
    pub capacity_miss_penalty: u64,
    pub cold_fill_penalty: u64,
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
            .saturating_add(self.capacity_miss_penalty)
            .saturating_add(self.cold_fill_penalty)
            .saturating_add(self.simd_cost)
            .saturating_add(self.branch_divergence_penalty)
            .saturating_add(self.code_size_penalty);
    }

    pub fn accumulate_runtime(&mut self, step: &CostScoreBreakdown) {
        self.unit_fuel = self.unit_fuel.saturating_add(step.unit_fuel);
        self.alu_cost = self.alu_cost.saturating_add(step.alu_cost);
        self.memory_cost = self.memory_cost.saturating_add(step.memory_cost);
        self.stride_penalty = self.stride_penalty.saturating_add(step.stride_penalty);
        self.working_set_bytes = self.working_set_bytes.max(step.working_set_bytes);
        self.l1_capacity_misses = self
            .l1_capacity_misses
            .saturating_add(step.l1_capacity_misses);
        self.l2_capacity_misses = self
            .l2_capacity_misses
            .saturating_add(step.l2_capacity_misses);
        self.capacity_miss_penalty = self
            .capacity_miss_penalty
            .saturating_add(step.capacity_miss_penalty);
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

    pub fn cost_interval(&self, band: &CalibratedErrorBand) -> CostInterval {
        band.interval_for(self.total_cost)
    }
}

/// Conservative integer fixed-point interval bounds `[lower, upper]` for a cost score
/// under calibrated multiplicative distortion `alpha = alpha_bps / 10_000`:
/// `lower = max(1, floor(point * 10_000 / (10_000 + alpha_bps)))` (0 when point == 0),
/// `upper = ceil(point * (10_000 + alpha_bps) / 10_000)`.
pub const fn cost_interval_bounds(point: u64, alpha_bps: u32) -> (u64, u64) {
    if point == 0 {
        return (0, 0);
    }
    if alpha_bps == 0 {
        return (point, point);
    }
    let scale = ALPHA_BPS_SCALE as u128;
    let factor = scale + (alpha_bps as u128);
    let p = point as u128;
    let lo_raw = (p * scale) / factor;
    let lower = if lo_raw == 0 { 1 } else { lo_raw as u64 };
    let hi_raw = (p * factor).div_ceil(scale);
    let upper = if hi_raw > u64::MAX as u128 {
        u64::MAX
    } else {
        hi_raw as u64
    };
    (lower, upper)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CostInterval {
    pub point: u64,
    pub lower: u64,
    pub upper: u64,
    pub alpha_bps: u32,
    pub snapshot_hash: Hash,
}

impl CostInterval {
    pub const fn from_point(point: u64, alpha_bps: u32, snapshot_hash: Hash) -> Self {
        let (lower, upper) = cost_interval_bounds(point, alpha_bps);
        Self {
            point,
            lower,
            upper,
            alpha_bps,
            snapshot_hash,
        }
    }

    pub const fn exact(point: u64) -> Self {
        Self {
            point,
            lower: point,
            upper: point,
            alpha_bps: 0,
            snapshot_hash: [0u8; 32],
        }
    }

    /// Strict lower-cost interval dominance: worst-case cost of `self` is strictly
    /// lower than best-case cost of `incumbent`.
    pub const fn strictly_dominates_cost(&self, incumbent: &Self) -> bool {
        self.upper < incumbent.lower
    }

    pub fn alpha_f64(&self) -> f64 {
        f64::from(self.alpha_bps) / (ALPHA_BPS_SCALE as f64)
    }

    pub fn min_speedup_ratio(&self) -> f64 {
        let one_plus = 1.0 + self.alpha_f64();
        one_plus * one_plus
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CalibratedErrorBand {
    pub schema_version: u32,
    pub cost_model_name: String,
    pub alpha_bps: u32,
    pub snapshot_hash: Hash,
}

impl CalibratedErrorBand {
    pub fn new(cost_model_name: impl Into<String>, alpha_bps: u32, snapshot_hash: Hash) -> Self {
        Self {
            schema_version: CALIBRATION_MANIFEST_SCHEMA_VERSION,
            cost_model_name: cost_model_name.into(),
            alpha_bps,
            snapshot_hash,
        }
    }

    pub fn pinned_synthetic(cost_model_name: impl Into<String>, alpha_bps: u32) -> Self {
        let cost_model_name = cost_model_name.into();
        let mut buf = Vec::with_capacity(64 + cost_model_name.len());
        buf.extend_from_slice(b"wrela.calibrated_error_band.v1");
        buf.extend_from_slice(&CALIBRATION_MANIFEST_SCHEMA_VERSION.to_le_bytes());
        buf.extend_from_slice(&(cost_model_name.len() as u64).to_le_bytes());
        buf.extend_from_slice(cost_model_name.as_bytes());
        buf.extend_from_slice(&alpha_bps.to_le_bytes());
        let snapshot_hash = sha256(&buf);
        Self {
            schema_version: CALIBRATION_MANIFEST_SCHEMA_VERSION,
            cost_model_name,
            alpha_bps,
            snapshot_hash,
        }
    }

    pub const fn interval_for(&self, point_cost: u64) -> CostInterval {
        CostInterval::from_point(point_cost, self.alpha_bps, self.snapshot_hash)
    }

    pub const fn cost_lower(&self, point_cost: u64) -> u64 {
        cost_interval_bounds(point_cost, self.alpha_bps).0
    }

    pub const fn cost_upper(&self, point_cost: u64) -> u64 {
        cost_interval_bounds(point_cost, self.alpha_bps).1
    }

    pub fn alpha_f64(&self) -> f64 {
        f64::from(self.alpha_bps) / (ALPHA_BPS_SCALE as f64)
    }

    pub fn min_speedup_ratio(&self) -> f64 {
        let one_plus = 1.0 + self.alpha_f64();
        one_plus * one_plus
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CacheMode {
    Warm,
    ColdFlush,
}

impl CacheMode {
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::Warm => "warm",
            Self::ColdFlush => "cold_flush",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "warm" => Ok(Self::Warm),
            "cold" | "cold_flush" | "cold-flush" => Ok(Self::ColdFlush),
            other => Err(format!(
                "unknown cache mode `{other}` (expected warm|cold|cold_flush)"
            )),
        }
    }
}

impl fmt::Display for CacheMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CalibrationJit {
    Auto,
    Wasmtime,
    NodeV8,
}

impl CalibrationJit {
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Wasmtime => "wasmtime",
            Self::NodeV8 => "v8",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "auto" => Ok(Self::Auto),
            "wasmtime" | "wasmtime-cranelift" => Ok(Self::Wasmtime),
            "v8" | "node" | "node-v8" | "node-v8-wasm-jit" => Ok(Self::NodeV8),
            other => Err(format!(
                "unknown calibration JIT `{other}` (expected auto|wasmtime|v8)"
            )),
        }
    }
}

impl fmt::Display for CalibrationJit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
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
    let mut working_set = CacheWorkingSet::default();
    let line_bytes = model.cache_line_bytes.max(1);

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
                working_set.record_line(effective_addr / line_bytes, model, &mut b);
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
                working_set.record_line(effective_addr / line_bytes, model, &mut b);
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
    Loop { end_pc: u32, result: Option<ValType> },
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
    op_licm_hoistable: Vec<bool>,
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
        self.entry_export_signature()
            .map(|(name, arity, _)| (name, arity))
    }

    fn entry_export_signature(&self) -> Option<(&str, usize, Option<ValType>)> {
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
        let ft = self.types[self.funcs[fidx].type_idx as usize];
        let params = self.params_of(ft);
        Some((exp.name.as_str(), params.len(), ft.result))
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
    op_licm_hoistable: Vec<bool>,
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
                    0x03 => (CtrlKind::Loop, Op::Loop { end_pc: 0, result }),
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
                    CtrlKind::Loop => {
                        pools.ops[ops_start + frame.op_idx] = Op::Loop {
                            end_pc,
                            result: frame.result,
                        };
                    }
                    CtrlKind::Func => {}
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
    let ops_len = pools.ops.len() - ops_start;
    mark_licm_hoistable(
        &pools.ops[ops_start..],
        total_locals as usize,
        &mut pools.op_licm_hoistable,
    );
    Ok(CompiledFunc {
        type_idx,
        ops_start: ops_start as u32,
        ops_len: ops_len as u32,
        locals_start,
        locals_len: local_cnt as u16,
    })
}

/// Conservative static intra-loop LICM analysis modeling optimizing Wasm JITs (Cranelift, V8 TurboFan).
/// Marks pure, non-trapping ALU/Const/Local ops inside innermost straight-line loops whose operands
/// depend solely on loop-invariant locals and constants.
fn mark_licm_hoistable(ops: &[Op], total_locals: usize, out: &mut Vec<bool>) {
    let base = out.len();
    out.resize(base + ops.len(), false);
    for (lpc, &op) in ops.iter().enumerate() {
        let Op::Loop { end_pc, .. } = op else {
            continue;
        };
        let end_idx = end_pc as usize;
        if end_idx <= lpc + 1 || end_idx > ops.len() {
            continue;
        }
        let body = &ops[lpc + 1..end_idx];
        // Stay strictly conservative: only analyze straight-line innermost loops with no nested
        // control flow, calls, globals mutations, or bulk memory ops.
        let has_complex = body.iter().any(|x| {
            matches!(
                x,
                Op::Block { .. }
                    | Op::Loop { .. }
                    | Op::If { .. }
                    | Op::Else { .. }
                    | Op::Call(_)
                    | Op::CallIndirect(_)
                    | Op::BrTable { .. }
                    | Op::MemCopy
                    | Op::MemFill
                    | Op::MemGrow
                    | Op::GlobalSet(_)
                    | Op::Return
                    | Op::Unreachable
            )
        });
        if has_complex {
            continue;
        }

        let mut write_count = vec![0u32; total_locals];
        let mut seen_write = vec![false; total_locals];
        let mut read_before_write = vec![false; total_locals];
        for &x in body {
            match x {
                Op::LocalGet(idx) => {
                    if let Some(&sw) = seen_write.get(idx as usize) {
                        if !sw {
                            read_before_write[idx as usize] = true;
                        }
                    }
                }
                Op::LocalSet(idx) | Op::LocalTee(idx) => {
                    if let Some(wc) = write_count.get_mut(idx as usize) {
                        *wc = wc.saturating_add(1);
                        seen_write[idx as usize] = true;
                    }
                }
                _ => {}
            }
        }

        let mut inv_local: Vec<bool> = write_count.iter().map(|&c| c == 0).collect();
        for _ in 0..4 {
            let mut next_inv = inv_local.clone();
            let mut stk: Vec<(bool, Vec<usize>)> = Vec::with_capacity(16);
            let mut mark: Vec<usize> = Vec::new();
            for (rel_pc, &x) in body.iter().enumerate() {
                match x {
                    Op::I32Const(_) | Op::I64Const(_) => stk.push((true, vec![rel_pc])),
                    Op::LocalGet(idx) => {
                        let inv = inv_local.get(idx as usize).copied().unwrap_or(false);
                        stk.push((inv, if inv { vec![rel_pc] } else { Vec::new() }));
                    }
                    Op::LocalSet(idx) => {
                        let (v_inv, pcs) = stk.pop().unwrap_or((false, Vec::new()));
                        let i = idx as usize;
                        if v_inv
                            && write_count.get(i).copied() == Some(1)
                            && !read_before_write.get(i).copied().unwrap_or(true)
                        {
                            next_inv[i] = true;
                            mark.extend(pcs);
                            mark.push(rel_pc);
                        }
                    }
                    Op::LocalTee(idx) => {
                        let (v_inv, pcs) = stk
                            .last()
                            .cloned()
                            .unwrap_or((false, Vec::new()));
                        let i = idx as usize;
                        if v_inv
                            && write_count.get(i).copied() == Some(1)
                            && !read_before_write.get(i).copied().unwrap_or(true)
                        {
                            next_inv[i] = true;
                            mark.extend(pcs);
                            mark.push(rel_pc);
                        }
                    }
                    Op::Drop => {
                        let _ = stk.pop();
                    }
                    Op::Select => {
                        let _ = stk.pop();
                        let _ = stk.pop();
                        let _ = stk.pop();
                        stk.push((false, Vec::new()));
                    }
                    Op::GlobalGet(_) | Op::MemSize => stk.push((false, Vec::new())),
                    Op::Load(..) => {
                        let _ = stk.pop();
                        stk.push((false, Vec::new()));
                    }
                    Op::Store(..) => {
                        let _ = stk.pop();
                        let _ = stk.pop();
                    }
                    Op::BrIf(_) => {
                        let _ = stk.pop();
                    }
                    Op::Alu(alu) => {
                        let pure = !matches!(
                            alu,
                            AluOp::I32DivS
                                | AluOp::I32DivU
                                | AluOp::I32RemS
                                | AluOp::I32RemU
                                | AluOp::I64DivS
                                | AluOp::I64DivU
                                | AluOp::I64RemS
                                | AluOp::I64RemU
                        );
                        if alu_arity(alu) == 1 {
                            let (a_inv, mut a_pcs) = stk.pop().unwrap_or((false, Vec::new()));
                            if pure && a_inv {
                                a_pcs.push(rel_pc);
                                mark.extend(a_pcs.iter().copied());
                                stk.push((true, a_pcs));
                            } else {
                                stk.push((false, Vec::new()));
                            }
                        } else {
                            let (b_inv, b_pcs) = stk.pop().unwrap_or((false, Vec::new()));
                            let (a_inv, mut a_pcs) = stk.pop().unwrap_or((false, Vec::new()));
                            if pure && a_inv && b_inv {
                                a_pcs.extend(b_pcs);
                                a_pcs.push(rel_pc);
                                mark.extend(a_pcs.iter().copied());
                                stk.push((true, a_pcs));
                            } else {
                                stk.push((false, Vec::new()));
                            }
                        }
                    }
                    Op::Nop | Op::Br(_) | Op::End => {}
                    _ => {}
                }
            }
            if next_inv == inv_local {
                for rel_pc in mark {
                    out[base + lpc + 1 + rel_pc] = true;
                }
                break;
            }
            inv_local = next_inv;
        }
    }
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
        op_licm_hoistable: Vec::new(),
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
        op_licm_hoistable: pools.op_licm_hoistable,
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
    loop_iters: u64,
}

impl Label {
    fn block(target_pc: u32, stack_height: usize, result: Option<ValType>) -> Self {
        Self {
            target_pc,
            stack_height: stack_height as u32,
            br_type: result,
            result_type: result,
            is_loop: false,
            loop_iters: 0,
        }
    }

    fn loop_label(target_pc: u32, stack_height: usize, result: Option<ValType>) -> Self {
        Self {
            target_pc,
            stack_height: stack_height as u32,
            br_type: None,
            result_type: result,
            is_loop: true,
            loop_iters: 0,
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

const BITSET_MAX_LINES: u64 = 1_048_576;

#[derive(Debug, Default, Clone)]
struct LineSet {
    bits: Vec<u64>,
    overflow: BTreeSet<u64>,
    count: u64,
}

impl LineSet {
    fn contains(&self, line: u64) -> bool {
        if line < BITSET_MAX_LINES {
            let word = (line >> 6) as usize;
            let bit = 1u64 << (line & 63);
            self.bits.get(word).is_some_and(|&w| (w & bit) != 0)
        } else {
            self.overflow.contains(&line)
        }
    }

    fn insert(&mut self, line: u64) -> bool {
        if line < BITSET_MAX_LINES {
            let word = (line >> 6) as usize;
            if word >= self.bits.len() {
                self.bits.resize(word + 1, 0);
            }
            let bit = 1u64 << (line & 63);
            if (self.bits[word] & bit) == 0 {
                self.bits[word] |= bit;
                self.count += 1;
                true
            } else {
                false
            }
        } else if self.overflow.insert(line) {
            self.count += 1;
            true
        } else {
            false
        }
    }

    fn remove(&mut self, line: u64) -> bool {
        if line < BITSET_MAX_LINES {
            let word = (line >> 6) as usize;
            let bit = 1u64 << (line & 63);
            if let Some(slot) = self.bits.get_mut(word) {
                if (*slot & bit) != 0 {
                    *slot &= !bit;
                    self.count -= 1;
                    return true;
                }
            }
            false
        } else if self.overflow.remove(&line) {
            self.count -= 1;
            true
        } else {
            false
        }
    }

    fn len(&self) -> u64 {
        self.count
    }
}

#[derive(Debug, Default, Clone)]
struct FifoCache {
    ring: Vec<u64>,
    head: usize,
    present: LineSet,
}

impl FifoCache {
    /// Returns `(hit, capacity_miss)` for accessing `line` under a fixed capacity `cap`.
    fn access(&mut self, line: u64, cap: usize) -> (bool, bool) {
        if cap == 0 {
            return (true, false);
        }
        if self.present.contains(line) {
            return (true, false);
        }
        let evicted = if self.ring.len() < cap {
            self.ring.push(line);
            false
        } else {
            let old = self.ring[self.head];
            self.present.remove(old);
            self.ring[self.head] = line;
            self.head += 1;
            if self.head == cap {
                self.head = 0;
            }
            true
        };
        self.present.insert(line);
        (false, evicted)
    }
}

#[derive(Debug, Default, Clone)]
struct CacheWorkingSet {
    distinct: LineSet,
    l1: FifoCache,
    l2: FifoCache,
}

impl CacheWorkingSet {
    /// Records an access to cache line `line` and returns whether it was an L1 hit.
    fn record_line(
        &mut self,
        line: u64,
        model: &CostModel,
        breakdown: &mut CostScoreBreakdown,
    ) -> bool {
        let line_bytes = model.cache_line_bytes.max(1);
        self.distinct.insert(line);
        breakdown.working_set_bytes = breakdown
            .working_set_bytes
            .max(self.distinct.len().saturating_mul(line_bytes));

        let l1_cap = model.l1_capacity_lines as usize;
        let l2_cap = model.l2_capacity_lines as usize;
        let (l1_hit, l1_cap_miss) = self.l1.access(line, l1_cap);
        if l1_cap_miss {
            breakdown.l1_capacity_misses = breakdown.l1_capacity_misses.saturating_add(1);
            breakdown.capacity_miss_penalty = breakdown
                .capacity_miss_penalty
                .saturating_add(model.l1_capacity_miss_penalty);
        }
        if l1_cap == 0 || !l1_hit {
            let (_l2_hit, l2_cap_miss) = self.l2.access(line, l2_cap);
            if l2_cap_miss {
                breakdown.l2_capacity_misses = breakdown.l2_capacity_misses.saturating_add(1);
                breakdown.capacity_miss_penalty = breakdown
                    .capacity_miss_penalty
                    .saturating_add(model.l2_capacity_miss_penalty);
            }
        }
        l1_hit
    }

    fn record_range(
        &mut self,
        start_ea: u64,
        len: u64,
        model: &CostModel,
        breakdown: &mut CostScoreBreakdown,
    ) {
        if len == 0 {
            return;
        }
        let line_bytes = model.cache_line_bytes.max(1);
        let first_line = start_ea / line_bytes;
        let last_line = start_ea.saturating_add(len - 1) / line_bytes;
        for line in first_line..=last_line {
            let _ = self.record_line(line, model, breakdown);
        }
    }
}

#[derive(Debug, Default, Clone)]
pub struct TraceScoringState {
    predictors: BTreeMap<(u32, u32), BranchPredState>,
    last_mem_addr: Option<u64>,
    working_set: CacheWorkingSet,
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

fn alu_weight(op: AluOp, rhs_is_const: bool, model: &CostModel) -> u64 {
    match op {
        AluOp::I32Mul | AluOp::I64Mul => model.alu_mul_weight,
        AluOp::I32DivS
        | AluOp::I32DivU
        | AluOp::I32RemS
        | AluOp::I32RemU
        | AluOp::I64DivS
        | AluOp::I64DivU
        | AluOp::I64RemS
        | AluOp::I64RemU => {
            if rhs_is_const {
                model.alu_const_div_rem_weight
            } else {
                model.alu_div_rem_weight
            }
        }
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
    is_loop_branch: bool,
) {
    let pred = state.predictors.entry(site).or_default();
    let predicted_taken = pred.counter >= 2;
    if predicted_taken != taken {
        breakdown.branch_mispredicts = breakdown.branch_mispredicts.saturating_add(1);
        let pen = if is_loop_branch {
            model.loop_branch_mispredict_penalty
        } else {
            model.branch_mispredict_penalty
        };
        breakdown.branch_divergence_penalty =
            breakdown.branch_divergence_penalty.saturating_add(pen);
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
    let line_bytes = model.cache_line_bytes.max(1);
    let l1_hit = state
        .working_set
        .record_line(ea / line_bytes, model, breakdown);
    if let Some(prev) = state.last_mem_addr {
        if ea.abs_diff(prev) <= model.cache_line_bytes {
            breakdown.stride_penalty = breakdown
                .stride_penalty
                .saturating_add(model.stride_sequential_penalty);
        } else if !model.stride_miss_only_on_l1_miss || !l1_hit {
            breakdown.stride_penalty = breakdown
                .stride_penalty
                .saturating_add(model.stride_miss_penalty);
            breakdown.cache_misses = breakdown.cache_misses.saturating_add(1);
        }
    }
    state.last_mem_addr = Some(ea);
}

fn load_width(kind: LoadKind) -> usize {
    match kind {
        LoadKind::I32S8 | LoadKind::I32U8 | LoadKind::I64S8 | LoadKind::I64U8 => 1,
        LoadKind::I32S16 | LoadKind::I32U16 | LoadKind::I64S16 | LoadKind::I64U16 => 2,
        LoadKind::I32 | LoadKind::I64S32 | LoadKind::I64U32 => 4,
        LoadKind::I64 => 8,
    }
}

fn store_width(kind: StoreKind) -> usize {
    match kind {
        StoreKind::I32_8 | StoreKind::I64_8 => 1,
        StoreKind::I32_16 | StoreKind::I64_16 => 2,
        StoreKind::I32 | StoreKind::I64_32 => 4,
        StoreKind::I64 => 8,
    }
}

struct MemReadAudit {
    dirty_from_prev: Vec<bool>,
    written_this_run: Vec<bool>,
    rbw_min: usize,
    rbw_max: usize,
    grew_memory: bool,
}

impl MemReadAudit {
    fn new(dirty_from_prev: Vec<bool>) -> Self {
        let len = dirty_from_prev.len();
        Self {
            dirty_from_prev,
            written_this_run: vec![false; len],
            rbw_min: usize::MAX,
            rbw_max: 0,
            grew_memory: false,
        }
    }

    fn record_read(&mut self, start: usize, len: usize) {
        let end = start.saturating_add(len).min(self.dirty_from_prev.len());
        for a in start..end {
            if self.dirty_from_prev[a] && !self.written_this_run[a] {
                if a < self.rbw_min {
                    self.rbw_min = a;
                }
                if a + 1 > self.rbw_max {
                    self.rbw_max = a + 1;
                }
            }
        }
    }

    fn record_write(&mut self, start: usize, len: usize) {
        let end = start.saturating_add(len).min(self.written_this_run.len());
        for slot in &mut self.written_this_run[start..end] {
            *slot = true;
        }
    }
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
    mut mem_audit: Option<&mut MemReadAudit>,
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
                labels[label_idx].loop_iters = labels[label_idx].loop_iters.saturating_add(1);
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
        let licm_hoisted = model.model_jit_licm
            && module.op_licm_hoistable[(module.funcs[cur_func].ops_start + op_pc) as usize]
            && labels[label_base..]
                .iter()
                .rev()
                .find(|lb| lb.is_loop)
                .is_some_and(|lb| lb.loop_iters > 0);

        match op {
            Op::Unreachable => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
                return Err(Trap::Unreachable);
            }
            Op::Nop => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
            }
            Op::Block { end_pc, result } => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.struct_ctrl_weight);
                labels.push(Label::block(end_pc + 1, stack.len(), result));
            }
            Op::Loop { result, .. } => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.struct_ctrl_weight);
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
                    false,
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
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.struct_ctrl_weight);
                let label = labels.pop().ok_or(Trap::Unreachable)?;
                check_block_end(&stack, label)?;
                pc = (end_pc as usize) + 1;
            }
            Op::End => {
                breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.struct_ctrl_weight);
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
                let in_loop = labels[label_base..].iter().any(|lb| lb.is_loop);
                record_branch(
                    scoring,
                    breakdown,
                    model,
                    (cur_func as u32, op_pc),
                    taken,
                    lane > 1,
                    in_loop,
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
                    false,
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
                if !licm_hoisted {
                    if lane > 1 {
                        breakdown.simd_ops = breakdown.simd_ops.saturating_add(1);
                        breakdown.simd_cost =
                            breakdown.simd_cost.saturating_add(model.simd_v128_op_weight);
                    } else {
                        breakdown.alu_cost =
                            breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
                    }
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
                if !licm_hoisted {
                    if lane > 1 {
                        breakdown.simd_ops = breakdown.simd_ops.saturating_add(1);
                        breakdown.simd_cost =
                            breakdown.simd_cost.saturating_add(model.simd_v128_op_weight);
                    } else {
                        breakdown.alu_cost =
                            breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
                    }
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
                if !licm_hoisted {
                    if lane > 1 {
                        breakdown.simd_ops = breakdown.simd_ops.saturating_add(1);
                        breakdown.simd_cost =
                            breakdown.simd_cost.saturating_add(model.simd_v128_op_weight);
                    } else {
                        breakdown.alu_cost =
                            breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
                    }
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
                if let Some(audit) = mem_audit.as_deref_mut() {
                    audit.record_read(ea as usize, load_width(kind));
                }
                record_mem_access(scoring, breakdown, model, ea, false);
            }
            Op::Store(kind, offset) => {
                let ea = exec_store(kind, offset, &mut stack, &mut lanes, memory)?;
                if let Some(audit) = mem_audit.as_deref_mut() {
                    audit.record_write(ea as usize, store_width(kind));
                }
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
                            if let Some(audit) = mem_audit.as_deref_mut() {
                                audit.grew_memory = true;
                            }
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
                if let Some(audit) = mem_audit.as_deref_mut() {
                    audit.record_read(src as usize, n as usize);
                    audit.record_write(dst as usize, n as usize);
                }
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
                scoring
                    .working_set
                    .record_range(u64::from(src), n64, model, breakdown);
                scoring
                    .working_set
                    .record_range(u64::from(dst), n64, model, breakdown);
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
                if let Some(audit) = mem_audit.as_deref_mut() {
                    audit.record_write(dst as usize, n as usize);
                }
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
                scoring
                    .working_set
                    .record_range(u64::from(dst), n64, model, breakdown);
            }
            Op::I32Const(v) => {
                let lane = swar_const_lanes(v);
                if !licm_hoisted {
                    if lane > 1 {
                        breakdown.simd_ops = breakdown.simd_ops.saturating_add(1);
                        breakdown.simd_cost =
                            breakdown.simd_cost.saturating_add(model.simd_v128_op_weight);
                    } else {
                        breakdown.alu_cost =
                            breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
                    }
                }
                stack.push(Val::I32(v));
                lanes.push(lane);
            }
            Op::I64Const(v) => {
                if !licm_hoisted {
                    breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.alu_cheap_weight);
                }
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
                if !licm_hoisted {
                    if max_lane > 1 && is_swar_propagating_alu(alu) {
                        breakdown.simd_ops = breakdown.simd_ops.saturating_add(1);
                        breakdown.simd_cost =
                            breakdown.simd_cost.saturating_add(model.simd_v128_op_weight);
                    } else {
                        let rhs_is_const = op_pc > 0
                            && matches!(
                                ops[(op_pc - 1) as usize],
                                Op::I32Const(_) | Op::I64Const(_)
                            );
                        breakdown.alu_cost = breakdown
                            .alu_cost
                            .saturating_add(alu_weight(alu, rhs_is_const, model));
                    }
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
            if model.charge_page_alloc_fuel {
                breakdown.memory_cost = breakdown.memory_cost.saturating_add(alloc_fuel);
            }
        }
    }
    breakdown.alu_cost = breakdown.alu_cost.saturating_add(model.call_entry_cost);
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
        None,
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

fn apply_cold_fill_penalty(
    breakdown: &mut CostScoreBreakdown,
    model: &CostModel,
    cold_burst_reps: u64,
) {
    if model.cache_mode == CacheMode::ColdFlush
        && (model.cold_flush_entry_penalty > 0 || model.cold_flush_line_fill_weight > 0)
    {
        let cold_bytes =
            (breakdown.code_size_bytes as u64).saturating_add(breakdown.working_set_bytes);
        let cold_lines = cold_bytes.div_ceil(model.cache_line_bytes.max(1));
        let burst_penalty = model
            .cold_flush_entry_penalty
            .saturating_add(cold_lines.saturating_mul(model.cold_flush_line_fill_weight));
        breakdown.cold_fill_penalty = burst_penalty.div_ceil(cold_burst_reps.max(1));
        breakdown.recompute_total();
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
    let mut scored =
        eval_trace_module_with_state(&trace_module, input_bytes, fuel, model, &mut state, true);
    apply_cold_fill_penalty(&mut scored.breakdown, model, 1);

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
    let cold_burst_reps = if !trace_module.has_memory && inputs.len() > 1 {
        COLD_SCALAR_BATCH_REPS
    } else {
        1
    };
    apply_cold_fill_penalty(&mut total, model, cold_burst_reps);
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
    pub native_iqr_ms: f64,
    pub iqr_ratio_bps: u32,
    pub native_ns_per_workload: f64,
    pub native_iters_per_round: usize,
    pub round_ms: Vec<f64>,
    pub parity_errors: usize,
}

#[derive(Debug, Clone)]
pub struct CalibrationReport {
    pub cpu: String,
    pub backend: String,
    pub cache_mode: CacheMode,
    pub cost_model_name: String,
    pub rounds: usize,
    pub entries: Vec<CalibrationEntry>,
    pub total_parity_errors: usize,
    pub pearson_r: f64,
    pub spearman_rho: f64,
}

pub fn default_host_cpu_label() -> String {
    format!("{}-{}", std::env::consts::ARCH, std::env::consts::OS)
}

fn percentile_sorted(sorted: &[f64], p: f64) -> f64 {
    if sorted.is_empty() {
        return 0.0;
    }
    if sorted.len() == 1 {
        return sorted[0];
    }
    let pos = p.clamp(0.0, 1.0) * ((sorted.len() - 1) as f64);
    let lo = pos.floor() as usize;
    let hi = pos.ceil() as usize;
    let frac = pos - (lo as f64);
    sorted[lo] + frac * (sorted[hi] - sorted[lo])
}

/// Computes `(median_ms, min_ms, max_ms, iqr_ms, iqr_ratio_bps)` deterministically from `round_ms`.
pub fn compute_round_stats(round_ms: &[f64]) -> (f64, f64, f64, f64, u32) {
    if round_ms.is_empty() {
        return (0.0, 0.0, 0.0, 0.0, 0);
    }
    let mut sorted = round_ms.to_vec();
    sorted.sort_by(|a, b| a.total_cmp(b));
    let min_ms = sorted[0];
    let max_ms = *sorted.last().unwrap_or(&min_ms);
    let med_ms = percentile_sorted(&sorted, 0.50);
    let q1 = percentile_sorted(&sorted, 0.25);
    let q3 = percentile_sorted(&sorted, 0.75);
    let iqr_ms = (q3 - q1).max(0.0);
    let iqr_ratio_bps = if med_ms > 0.0 && med_ms.is_finite() {
        let ratio = (iqr_ms / med_ms) * (ALPHA_BPS_SCALE as f64);
        if ratio.is_finite() && ratio > 0.0 {
            ratio.ceil().min(f64::from(u32::MAX)) as u32
        } else {
            0
        }
    } else {
        u32::MAX
    };
    (med_ms, min_ms, max_ms, iqr_ms, iqr_ratio_bps)
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[derive(Debug, Clone, PartialEq)]
enum JsonValue {
    Null,
    Bool(bool),
    Number(String),
    String(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

impl JsonValue {
    fn as_object(&self) -> Result<&BTreeMap<String, JsonValue>, String> {
        match self {
            Self::Object(map) => Ok(map),
            _ => Err("expected JSON object".to_owned()),
        }
    }

    fn as_array(&self) -> Result<&[JsonValue], String> {
        match self {
            Self::Array(arr) => Ok(arr),
            _ => Err("expected JSON array".to_owned()),
        }
    }

    fn as_str(&self) -> Result<&str, String> {
        match self {
            Self::String(s) => Ok(s.as_str()),
            _ => Err("expected JSON string".to_owned()),
        }
    }

    fn as_u64(&self) -> Result<u64, String> {
        match self {
            Self::Number(s) => s
                .parse::<u64>()
                .map_err(|_| format!("expected integer u64, got `{s}`")),
            _ => Err("expected JSON integer".to_owned()),
        }
    }

    fn as_u32(&self) -> Result<u32, String> {
        let v = self.as_u64()?;
        u32::try_from(v).map_err(|_| format!("integer `{v}` overflows u32"))
    }

    fn as_usize(&self) -> Result<usize, String> {
        let v = self.as_u64()?;
        usize::try_from(v).map_err(|_| format!("integer `{v}` overflows usize"))
    }

    fn as_f64(&self) -> Result<f64, String> {
        match self {
            Self::Number(s) => s
                .parse::<f64>()
                .ok()
                .filter(|v| v.is_finite())
                .ok_or_else(|| format!("expected finite JSON number, got `{s}`")),
            _ => Err("expected JSON number".to_owned()),
        }
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\n' | b'\r' | b'\t') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_root(&mut self) -> Result<JsonValue, String> {
        let val = self.parse_value()?;
        self.skip_ws();
        if self.pos != self.bytes.len() {
            return Err(format!("trailing JSON bytes at offset {}", self.pos));
        }
        Ok(val)
    }

    fn parse_value(&mut self) -> Result<JsonValue, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_object(),
            Some(b'[') => self.parse_array(),
            Some(b'"') => self.parse_string().map(JsonValue::String),
            Some(b't') => self.expect_lit(b"true", JsonValue::Bool(true)),
            Some(b'f') => self.expect_lit(b"false", JsonValue::Bool(false)),
            Some(b'n') => self.expect_lit(b"null", JsonValue::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            Some(other) => Err(format!(
                "unexpected byte 0x{other:02x} at JSON offset {}",
                self.pos
            )),
            None => Err("unexpected EOF while parsing JSON".to_owned()),
        }
    }

    fn expect_lit(&mut self, lit: &[u8], val: JsonValue) -> Result<JsonValue, String> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid JSON literal at offset {}", self.pos))
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err(format!("expected '\"' at JSON offset {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self
                        .bytes
                        .get(self.pos)
                        .ok_or_else(|| "unterminated JSON escape".to_owned())?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000C}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let hex = self
                                .bytes
                                .get(self.pos..self.pos + 4)
                                .ok_or_else(|| "truncated \\u escape".to_owned())?;
                            let hex_s = std::str::from_utf8(hex)
                                .map_err(|_| "invalid utf8 in \\u escape".to_owned())?;
                            let code = u32::from_str_radix(hex_s, 16)
                                .map_err(|_| format!("invalid \\u hex `{hex_s}`"))?;
                            let ch = char::from_u32(code)
                                .ok_or_else(|| format!("invalid unicode scalar 0x{code:x}"))?;
                            out.push(ch);
                            self.pos += 4;
                        }
                        other => return Err(format!("invalid JSON escape `\\{}`", other as char)),
                    }
                }
                _ => {
                    let start = self.pos - 1;
                    let s = std::str::from_utf8(&self.bytes[start..])
                        .map_err(|_| "invalid utf8 in JSON string".to_owned())?;
                    let ch = s
                        .chars()
                        .next()
                        .ok_or_else(|| "unexpected EOF in JSON string".to_owned())?;
                    out.push(ch);
                    self.pos = start + ch.len_utf8();
                }
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    fn parse_number(&mut self) -> Result<JsonValue, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let digits_start = self.pos;
        while let Some(b'0'..=b'9') = self.peek() {
            self.pos += 1;
        }
        if self.pos == digits_start {
            return Err(format!("invalid JSON number at offset {start}"));
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            let frac_start = self.pos;
            while let Some(b'0'..=b'9') = self.peek() {
                self.pos += 1;
            }
            if self.pos == frac_start {
                return Err(format!("invalid JSON fraction at offset {start}"));
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            let exp_start = self.pos;
            while let Some(b'0'..=b'9') = self.peek() {
                self.pos += 1;
            }
            if self.pos == exp_start {
                return Err(format!("invalid JSON exponent at offset {start}"));
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| "invalid utf8 in JSON number".to_owned())?;
        Ok(JsonValue::Number(s.to_owned()))
    }

    fn parse_array(&mut self) -> Result<JsonValue, String> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonValue::Array(items));
                }
                _ => {
                    return Err(format!(
                        "expected ',' or ']' in JSON array at offset {}",
                        self.pos
                    ))
                }
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonValue, String> {
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(format!(
                    "expected ':' after JSON key `{key}` at offset {}",
                    self.pos
                ));
            }
            self.pos += 1;
            let val = self.parse_value()?;
            if map.insert(key.clone(), val).is_some() {
                return Err(format!("duplicate JSON key `{key}`"));
            }
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(map));
                }
                _ => {
                    return Err(format!(
                        "expected ',' or '}}' in JSON object at offset {}",
                        self.pos
                    ))
                }
            }
        }
    }
}

fn parse_json(input: &str) -> Result<JsonValue, String> {
    JsonParser::new(input).parse_root()
}

fn req_field<'a>(obj: &'a BTreeMap<String, JsonValue>, key: &str) -> Result<&'a JsonValue, String> {
    obj.get(key)
        .ok_or_else(|| format!("missing JSON field `{key}`"))
}

impl CalibrationReport {
    pub fn format_table(&self) -> String {
        use std::fmt::Write as _;
        let mut out = String::new();
        let _ = writeln!(
            out,
            "=== Holistic Wasm CostModel Calibration ({}, cpu={}, cache_mode={}, {} interleaved rounds, cost_model={}) ===",
            self.backend, self.cpu, self.cache_mode, self.rounds, self.cost_model_name
        );
        let _ = writeln!(
            out,
            "{:<26} {:<10} {:>6} {:>10} {:>12} {:>10} {:>18} {:>7} {:>9} {:>4}",
            "module",
            "family",
            "bytes",
            "unit_fuel",
            "model_score",
            "med_ms",
            "min..max_ms",
            "iqr%",
            "ns/run",
            "err"
        );
        for e in &self.entries {
            let _ = writeln!(
                out,
                "{:<26} {:<10} {:>6} {:>10} {:>12} {:>10.3} {:>8.3}..{:<8.3} {:>6.2}% {:>9.1} {:>4}",
                e.name,
                e.family,
                e.code_size_bytes,
                e.unit_fuel,
                e.cost_model_score,
                e.native_median_ms,
                e.native_min_ms,
                e.native_max_ms,
                f64::from(e.iqr_ratio_bps) / 100.0,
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

    pub fn to_json(&self) -> String {
        use std::fmt::Write as _;
        let mut out = String::new();
        let _ = writeln!(out, "{{");
        let _ = writeln!(
            out,
            "  \"schema_version\": {CALIBRATION_MANIFEST_SCHEMA_VERSION},"
        );
        let _ = writeln!(out, "  \"cpu\": {},", json_escape(&self.cpu));
        let _ = writeln!(out, "  \"jit\": {},", json_escape(&self.backend));
        let _ = writeln!(
            out,
            "  \"cache_mode\": {},",
            json_escape(self.cache_mode.as_str())
        );
        let _ = writeln!(
            out,
            "  \"cost_model_name\": {},",
            json_escape(&self.cost_model_name)
        );
        let _ = writeln!(out, "  \"rounds\": {},", self.rounds);
        let _ = writeln!(
            out,
            "  \"total_parity_errors\": {},",
            self.total_parity_errors
        );
        let _ = writeln!(out, "  \"pearson_r\": {:.6},", self.pearson_r);
        let _ = writeln!(out, "  \"spearman_rho\": {:.6},", self.spearman_rho);
        let _ = writeln!(out, "  \"entries\": [");
        for (idx, e) in self.entries.iter().enumerate() {
            let _ = writeln!(out, "    {{");
            let _ = writeln!(out, "      \"name\": {},", json_escape(&e.name));
            let _ = writeln!(out, "      \"family\": {},", json_escape(&e.family));
            let _ = writeln!(out, "      \"code_size_bytes\": {},", e.code_size_bytes);
            let _ = writeln!(out, "      \"unit_fuel\": {},", e.unit_fuel);
            let _ = writeln!(out, "      \"cost_model_score\": {},", e.cost_model_score);
            let _ = writeln!(
                out,
                "      \"working_set_bytes\": {},",
                e.breakdown.working_set_bytes
            );
            let _ = writeln!(
                out,
                "      \"l1_capacity_misses\": {},",
                e.breakdown.l1_capacity_misses
            );
            let _ = writeln!(
                out,
                "      \"l2_capacity_misses\": {},",
                e.breakdown.l2_capacity_misses
            );
            let _ = writeln!(
                out,
                "      \"capacity_miss_penalty\": {},",
                e.breakdown.capacity_miss_penalty
            );
            let _ = writeln!(
                out,
                "      \"cold_fill_penalty\": {},",
                e.breakdown.cold_fill_penalty
            );
            let _ = writeln!(
                out,
                "      \"native_iters_per_round\": {},",
                e.native_iters_per_round
            );
            let _ = writeln!(
                out,
                "      \"native_median_ms\": {:.6},",
                e.native_median_ms
            );
            let _ = writeln!(out, "      \"native_min_ms\": {:.6},", e.native_min_ms);
            let _ = writeln!(out, "      \"native_max_ms\": {:.6},", e.native_max_ms);
            let _ = writeln!(out, "      \"native_iqr_ms\": {:.6},", e.native_iqr_ms);
            let _ = writeln!(out, "      \"iqr_ratio_bps\": {},", e.iqr_ratio_bps);
            let _ = writeln!(
                out,
                "      \"native_ns_per_workload\": {:.6},",
                e.native_ns_per_workload
            );
            let _ = writeln!(out, "      \"parity_errors\": {},", e.parity_errors);
            let rounds_str = e
                .round_ms
                .iter()
                .map(|v| format!("{v:.6}"))
                .collect::<Vec<_>>()
                .join(", ");
            let _ = writeln!(out, "      \"round_ms\": [{rounds_str}]");
            let comma = if idx + 1 < self.entries.len() { "," } else { "" };
            let _ = writeln!(out, "    }}{comma}");
        }
        let _ = writeln!(out, "  ]");
        let _ = writeln!(out, "}}");
        out
    }

    pub fn from_json(json: &str) -> Result<Self, String> {
        let root = parse_json(json)?;
        let obj = root.as_object()?;
        let schema_version = obj
            .get("schema_version")
            .map(JsonValue::as_u32)
            .transpose()?
            .unwrap_or(CALIBRATION_MANIFEST_SCHEMA_VERSION);
        if schema_version != CALIBRATION_MANIFEST_SCHEMA_VERSION {
            return Err(format!(
                "unsupported calibration report schema_version {schema_version} (expected {CALIBRATION_MANIFEST_SCHEMA_VERSION})"
            ));
        }
        let cpu = req_field(obj, "cpu")?.as_str()?.to_owned();
        let backend = obj
            .get("jit")
            .or_else(|| obj.get("backend"))
            .ok_or_else(|| "missing JSON field `jit`".to_owned())?
            .as_str()?
            .to_owned();
        let cache_mode = CacheMode::parse(req_field(obj, "cache_mode")?.as_str()?)?;
        let cost_model_name = req_field(obj, "cost_model_name")?.as_str()?.to_owned();
        let rounds = req_field(obj, "rounds")?.as_usize()?;
        let total_parity_errors = obj
            .get("total_parity_errors")
            .map(JsonValue::as_usize)
            .transpose()?
            .unwrap_or(0);
        let pearson_r = obj
            .get("pearson_r")
            .map(JsonValue::as_f64)
            .transpose()?
            .unwrap_or(0.0);
        let spearman_rho = obj
            .get("spearman_rho")
            .map(JsonValue::as_f64)
            .transpose()?
            .unwrap_or(0.0);

        let raw_entries = req_field(obj, "entries")?.as_array()?;
        let mut entries = Vec::with_capacity(raw_entries.len());
        let mut sum_parity = 0usize;
        for item in raw_entries {
            let e = item.as_object()?;
            let name = req_field(e, "name")?.as_str()?.to_owned();
            let family = req_field(e, "family")?.as_str()?.to_owned();
            let code_size_bytes = e
                .get("code_size_bytes")
                .map(JsonValue::as_usize)
                .transpose()?
                .unwrap_or(0);
            let unit_fuel = e
                .get("unit_fuel")
                .map(JsonValue::as_u64)
                .transpose()?
                .unwrap_or(0);
            let cost_model_score = req_field(e, "cost_model_score")?.as_u64()?;
            let working_set_bytes = e
                .get("working_set_bytes")
                .map(JsonValue::as_u64)
                .transpose()?
                .unwrap_or(0);
            let l1_capacity_misses = e
                .get("l1_capacity_misses")
                .map(JsonValue::as_u64)
                .transpose()?
                .unwrap_or(0);
            let l2_capacity_misses = e
                .get("l2_capacity_misses")
                .map(JsonValue::as_u64)
                .transpose()?
                .unwrap_or(0);
            let capacity_miss_penalty = e
                .get("capacity_miss_penalty")
                .map(JsonValue::as_u64)
                .transpose()?
                .unwrap_or(0);
            let cold_fill_penalty = e
                .get("cold_fill_penalty")
                .map(JsonValue::as_u64)
                .transpose()?
                .unwrap_or(0);
            let native_iters_per_round = e
                .get("native_iters_per_round")
                .map(JsonValue::as_usize)
                .transpose()?
                .unwrap_or(1)
                .max(1);
            let parity_errors = e
                .get("parity_errors")
                .map(JsonValue::as_usize)
                .transpose()?
                .unwrap_or(0);
            sum_parity = sum_parity.saturating_add(parity_errors);

            let round_ms: Vec<f64> = match e.get("round_ms") {
                Some(v) => v
                    .as_array()?
                    .iter()
                    .map(JsonValue::as_f64)
                    .collect::<Result<_, _>>()?,
                None => Vec::new(),
            };

            let (native_median_ms, native_min_ms, native_max_ms, native_iqr_ms, iqr_ratio_bps) =
                if !round_ms.is_empty() {
                    compute_round_stats(&round_ms)
                } else {
                    let med = req_field(e, "native_median_ms")?.as_f64()?;
                    let min_v = e
                        .get("native_min_ms")
                        .map(JsonValue::as_f64)
                        .transpose()?
                        .unwrap_or(med);
                    let max_v = e
                        .get("native_max_ms")
                        .map(JsonValue::as_f64)
                        .transpose()?
                        .unwrap_or(med);
                    let iqr = e
                        .get("native_iqr_ms")
                        .map(JsonValue::as_f64)
                        .transpose()?
                        .unwrap_or(0.0);
                    let ratio_bps = if let Some(raw_bps) = e.get("iqr_ratio_bps") {
                        raw_bps.as_u32()?
                    } else if med > 0.0 {
                        ((iqr / med) * (ALPHA_BPS_SCALE as f64))
                            .ceil()
                            .min(f64::from(u32::MAX)) as u32
                    } else {
                        u32::MAX
                    };
                    (med, min_v, max_v, iqr, ratio_bps)
                };

            let native_ns_per_workload = if !round_ms.is_empty() {
                (native_median_ms * 1e6) / (native_iters_per_round as f64)
            } else {
                e.get("native_ns_per_workload")
                    .map(JsonValue::as_f64)
                    .transpose()?
                    .unwrap_or_else(|| (native_median_ms * 1e6) / (native_iters_per_round as f64))
            };

            let breakdown = CostScoreBreakdown {
                total_cost: cost_model_score,
                unit_fuel,
                working_set_bytes,
                l1_capacity_misses,
                l2_capacity_misses,
                capacity_miss_penalty,
                cold_fill_penalty,
                code_size_bytes,
                ..CostScoreBreakdown::default()
            };

            entries.push(CalibrationEntry {
                name,
                family,
                code_size_bytes,
                unit_fuel,
                cost_model_score,
                breakdown,
                native_median_ms,
                native_min_ms,
                native_max_ms,
                native_iqr_ms,
                iqr_ratio_bps,
                native_ns_per_workload,
                native_iters_per_round,
                round_ms,
                parity_errors,
            });
        }

        Ok(Self {
            cpu,
            backend,
            cache_mode,
            cost_model_name,
            rounds,
            entries,
            total_parity_errors: total_parity_errors.max(sum_parity),
            pearson_r,
            spearman_rho,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CalibrationCellSummary {
    pub cpu: String,
    pub jit: String,
    pub cache_mode: CacheMode,
    pub entries_total: usize,
    pub entries_kept: usize,
    pub entries_rejected_iqr: usize,
    pub pairs_evaluated: usize,
    pub pairs_discarded_iqr: usize,
    pub cell_p99_alpha_bps: u32,
    pub goodhart_violations: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GoodhartViolation {
    pub cpu: String,
    pub jit: String,
    pub cache_mode: CacheMode,
    pub family: String,
    pub baseline_name: String,
    pub candidate_name: String,
    pub baseline_model_cost: u64,
    pub candidate_model_cost: u64,
    pub predicted_speedup_bps: u64,
    pub baseline_native_ns_x1000: u64,
    pub candidate_native_ns_x1000: u64,
}

impl fmt::Display for GoodhartViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Goodhart regression on ({}/{}/{}) family={}: `{}` vs baseline `{}` predicted {:.2}x speedup (cost {} -> {}), but real native time regressed ({:.3}ns -> {:.3}ns)",
            self.cpu,
            self.jit,
            self.cache_mode,
            self.family,
            self.candidate_name,
            self.baseline_name,
            (self.predicted_speedup_bps as f64) / (ALPHA_BPS_SCALE as f64),
            self.baseline_model_cost,
            self.candidate_model_cost,
            (self.baseline_native_ns_x1000 as f64) / 1000.0,
            (self.candidate_native_ns_x1000 as f64) / 1000.0,
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GoodhartCellObservation {
    pub cpu: String,
    pub jit: String,
    pub cache_mode: CacheMode,
    pub baseline_native_ns_x1000: u64,
    pub candidate_native_ns_x1000: u64,
}

/// Optional promotion-time sanity check that rejects out-of-band Goodhart candidates
/// (candidates predicted to beat baseline by > 50% while regressing on any real calibration cell).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GoodhartSanityCheck {
    pub violations: Vec<GoodhartViolation>,
}

impl GoodhartSanityCheck {
    pub fn from_manifest(
        manifest: &CalibrationBandManifest,
        candidate_name: Option<&str>,
    ) -> Self {
        let violations = manifest
            .goodhart_violations
            .iter()
            .filter(|v| candidate_name.is_none_or(|name| v.candidate_name == name))
            .cloned()
            .collect();
        Self { violations }
    }

    pub fn from_observations(
        family: impl Into<String>,
        baseline_name: impl Into<String>,
        candidate_name: impl Into<String>,
        baseline_model_cost: u64,
        candidate_model_cost: u64,
        observations: &[GoodhartCellObservation],
        min_predicted_gain_bps: u32,
    ) -> Self {
        let family = family.into();
        let baseline_name = baseline_name.into();
        let candidate_name = candidate_name.into();
        let mut violations = Vec::new();
        if candidate_model_cost > 0
            && u128::from(baseline_model_cost) * u128::from(ALPHA_BPS_SCALE)
                > u128::from(candidate_model_cost)
                    * (u128::from(ALPHA_BPS_SCALE) + u128::from(min_predicted_gain_bps))
        {
            let predicted_speedup_bps = ((u128::from(baseline_model_cost)
                * u128::from(ALPHA_BPS_SCALE))
                / u128::from(candidate_model_cost))
            .min(u128::from(u64::MAX)) as u64;
            for obs in observations {
                if obs.candidate_native_ns_x1000 > obs.baseline_native_ns_x1000 {
                    violations.push(GoodhartViolation {
                        cpu: obs.cpu.clone(),
                        jit: obs.jit.clone(),
                        cache_mode: obs.cache_mode,
                        family: family.clone(),
                        baseline_name: baseline_name.clone(),
                        candidate_name: candidate_name.clone(),
                        baseline_model_cost,
                        candidate_model_cost,
                        predicted_speedup_bps,
                        baseline_native_ns_x1000: obs.baseline_native_ns_x1000,
                        candidate_native_ns_x1000: obs.candidate_native_ns_x1000,
                    });
                }
            }
        }
        Self { violations }
    }

    pub fn verify(&self) -> Result<(), Box<GoodhartViolation>> {
        if let Some(first) = self.violations.first() {
            Err(Box::new(first.clone()))
        } else {
            Ok(())
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CalibrationBandManifest {
    pub schema_version: u32,
    pub cost_model_name: String,
    pub alpha_bps: u32,
    pub iqr_cutoff_bps: u32,
    pub goodhart_min_predicted_gain_bps: u32,
    pub total_cells: usize,
    pub total_pairs_evaluated: usize,
    pub discarded_noisy_pairs: usize,
    pub cells: Vec<CalibrationCellSummary>,
    pub goodhart_violations: Vec<GoodhartViolation>,
    pub snapshot_hash: Hash,
}

fn nearest_rank_p99(sorted: &[u32]) -> u32 {
    if sorted.is_empty() {
        return 0;
    }
    let n = sorted.len();
    let idx = (99 * n).div_ceil(100).saturating_sub(1).min(n - 1);
    sorted[idx]
}

fn push_len_str(buf: &mut Vec<u8>, s: &str) {
    buf.extend_from_slice(&(s.len() as u64).to_le_bytes());
    buf.extend_from_slice(s.as_bytes());
}

impl CalibrationBandManifest {
    pub fn aggregate(
        reports: &[CalibrationReport],
        iqr_cutoff_bps: u32,
        goodhart_min_predicted_gain_bps: u32,
    ) -> Result<Self, String> {
        if reports.is_empty() {
            return Err("cannot calibrate error band from zero cell reports".to_owned());
        }

        let mut ordered: Vec<&CalibrationReport> = reports.iter().collect();
        ordered.sort_by(|a, b| {
            (&a.cpu, &a.backend, a.cache_mode, &a.cost_model_name).cmp(&(
                &b.cpu,
                &b.backend,
                b.cache_mode,
                &b.cost_model_name,
            ))
        });

        let cost_model_name = ordered[0].cost_model_name.clone();
        for rep in &ordered {
            if rep.cost_model_name != cost_model_name {
                return Err(format!(
                    "mismatched cost_model_name across calibration reports: `{}` vs `{}`",
                    rep.cost_model_name, cost_model_name
                ));
            }
            if rep.total_parity_errors > 0 || rep.entries.iter().any(|e| e.parity_errors > 0) {
                return Err(format!(
                    "cell ({}/{}/{}) reported non-zero Wasm parity errors",
                    rep.cpu, rep.backend, rep.cache_mode
                ));
            }
        }

        let mut all_pair_alphas: Vec<u32> = Vec::new();
        let mut cells = Vec::with_capacity(ordered.len());
        let mut goodhart_violations: Vec<GoodhartViolation> = Vec::new();
        let mut total_pairs_evaluated = 0usize;
        let mut discarded_noisy_pairs = 0usize;

        for rep in &ordered {
            let mut by_family: BTreeMap<&str, Vec<&CalibrationEntry>> = BTreeMap::new();
            for entry in &rep.entries {
                by_family
                    .entry(entry.family.as_str())
                    .or_default()
                    .push(entry);
            }

            let mut entries_kept = 0usize;
            let mut entries_rejected_iqr = 0usize;
            let mut cell_pairs_evaluated = 0usize;
            let mut cell_pairs_discarded_iqr = 0usize;
            let mut cell_pair_alphas: Vec<u32> = Vec::new();
            let mut cell_goodhart_count = 0usize;

            for (family, mut fam_entries) in by_family {
                fam_entries.sort_by(|a, b| a.name.cmp(&b.name));

                struct EvaluatedEntry<'a> {
                    entry: &'a CalibrationEntry,
                    clean: bool,
                    ns_per_workload: f64,
                }

                let mut evaluated = Vec::with_capacity(fam_entries.len());
                for e in fam_entries {
                    let (med_ms, iqr_ms, ratio_bps, ns_per_wl) = if !e.round_ms.is_empty() {
                        let (med, _, _, iqr, bps) = compute_round_stats(&e.round_ms);
                        let ns = (med * 1e6) / (e.native_iters_per_round.max(1) as f64);
                        (med, iqr, bps, ns)
                    } else {
                        let med = e.native_median_ms;
                        let iqr = e.native_iqr_ms;
                        let bps = if e.iqr_ratio_bps > 0 || iqr == 0.0 {
                            e.iqr_ratio_bps
                        } else if med > 0.0 {
                            ((iqr / med) * (ALPHA_BPS_SCALE as f64))
                                .ceil()
                                .min(f64::from(u32::MAX)) as u32
                        } else {
                            u32::MAX
                        };
                        (med, iqr, bps, e.native_ns_per_workload)
                    };

                    let clean = e.cost_model_score > 0
                        && med_ms > 0.0
                        && ns_per_wl > 0.0
                        && ns_per_wl.is_finite()
                        && iqr_ms >= 0.0
                        && (iqr_ms * (ALPHA_BPS_SCALE as f64)
                            <= med_ms * f64::from(iqr_cutoff_bps))
                        && ratio_bps <= iqr_cutoff_bps;

                    if clean {
                        entries_kept += 1;
                    } else {
                        entries_rejected_iqr += 1;
                    }
                    evaluated.push(EvaluatedEntry {
                        entry: e,
                        clean,
                        ns_per_workload: ns_per_wl,
                    });
                }

                for i in 0..evaluated.len() {
                    for j in (i + 1)..evaluated.len() {
                        let a = &evaluated[i];
                        let b = &evaluated[j];
                        if !a.clean || !b.clean {
                            cell_pairs_discarded_iqr += 1;
                            discarded_noisy_pairs += 1;
                            continue;
                        }

                        let rate_a = a.ns_per_workload / (a.entry.cost_model_score as f64);
                        let rate_b = b.ns_per_workload / (b.entry.cost_model_score as f64);
                        let distortion = if rate_a >= rate_b {
                            rate_a / rate_b
                        } else {
                            rate_b / rate_a
                        };
                        let pair_alpha = (distortion.sqrt() - 1.0).max(0.0);
                        let pair_alpha_bps = (pair_alpha * (ALPHA_BPS_SCALE as f64))
                            .ceil()
                            .min(f64::from(u32::MAX))
                            as u32;
                        cell_pair_alphas.push(pair_alpha_bps);
                        all_pair_alphas.push(pair_alpha_bps);
                        cell_pairs_evaluated += 1;
                        total_pairs_evaluated += 1;

                        // Goodhart check: if model predicts one entry beats the other by > 50%
                        // (default goodhart_min_predicted_gain_bps = 5000), check for real-cell regression.
                        let (slow, fast) = if a.entry.cost_model_score > b.entry.cost_model_score {
                            (a, b)
                        } else if b.entry.cost_model_score > a.entry.cost_model_score {
                            (b, a)
                        } else {
                            continue;
                        };
                        let slow_c = u128::from(slow.entry.cost_model_score);
                        let fast_c = u128::from(fast.entry.cost_model_score);
                        let scale = u128::from(ALPHA_BPS_SCALE);
                        let threshold = scale + u128::from(goodhart_min_predicted_gain_bps);
                        if slow_c * scale > fast_c * threshold
                            && fast.ns_per_workload > slow.ns_per_workload
                        {
                            let predicted_speedup_bps =
                                ((slow_c * scale) / fast_c).min(u128::from(u64::MAX)) as u64;
                            let slow_ns_x1000 = (slow.ns_per_workload * 1000.0).round() as u64;
                            let fast_ns_x1000 = (fast.ns_per_workload * 1000.0).round() as u64;
                            goodhart_violations.push(GoodhartViolation {
                                cpu: rep.cpu.clone(),
                                jit: rep.backend.clone(),
                                cache_mode: rep.cache_mode,
                                family: family.to_owned(),
                                baseline_name: slow.entry.name.clone(),
                                candidate_name: fast.entry.name.clone(),
                                baseline_model_cost: slow.entry.cost_model_score,
                                candidate_model_cost: fast.entry.cost_model_score,
                                predicted_speedup_bps,
                                baseline_native_ns_x1000: slow_ns_x1000,
                                candidate_native_ns_x1000: fast_ns_x1000,
                            });
                            cell_goodhart_count += 1;
                        }
                    }
                }
            }

            cell_pair_alphas.sort_unstable();
            let cell_p99_alpha_bps = nearest_rank_p99(&cell_pair_alphas);
            cells.push(CalibrationCellSummary {
                cpu: rep.cpu.clone(),
                jit: rep.backend.clone(),
                cache_mode: rep.cache_mode,
                entries_total: rep.entries.len(),
                entries_kept,
                entries_rejected_iqr,
                pairs_evaluated: cell_pairs_evaluated,
                pairs_discarded_iqr: cell_pairs_discarded_iqr,
                cell_p99_alpha_bps,
                goodhart_violations: cell_goodhart_count,
            });
        }

        if all_pair_alphas.is_empty() {
            return Err(format!(
                "no clean workload pairs remained after IQR <= {:.2}% filtering (discarded_noisy_pairs={discarded_noisy_pairs})",
                f64::from(iqr_cutoff_bps) / 100.0
            ));
        }

        all_pair_alphas.sort_unstable();
        let alpha_bps = nearest_rank_p99(&all_pair_alphas);

        let mut manifest = Self {
            schema_version: CALIBRATION_MANIFEST_SCHEMA_VERSION,
            cost_model_name,
            alpha_bps,
            iqr_cutoff_bps,
            goodhart_min_predicted_gain_bps,
            total_cells: cells.len(),
            total_pairs_evaluated,
            discarded_noisy_pairs,
            cells,
            goodhart_violations,
            snapshot_hash: [0u8; 32],
        };
        manifest.snapshot_hash = manifest.compute_snapshot_hash();
        Ok(manifest)
    }

    pub fn compute_snapshot_hash(&self) -> Hash {
        let mut buf = Vec::with_capacity(512);
        buf.extend_from_slice(b"wrela.calibration_band_manifest.v1");
        buf.extend_from_slice(&self.schema_version.to_le_bytes());
        push_len_str(&mut buf, &self.cost_model_name);
        buf.extend_from_slice(&self.alpha_bps.to_le_bytes());
        buf.extend_from_slice(&self.iqr_cutoff_bps.to_le_bytes());
        buf.extend_from_slice(&self.goodhart_min_predicted_gain_bps.to_le_bytes());
        buf.extend_from_slice(&(self.total_cells as u64).to_le_bytes());
        buf.extend_from_slice(&(self.total_pairs_evaluated as u64).to_le_bytes());
        buf.extend_from_slice(&(self.discarded_noisy_pairs as u64).to_le_bytes());
        buf.extend_from_slice(&(self.cells.len() as u64).to_le_bytes());
        for c in &self.cells {
            push_len_str(&mut buf, &c.cpu);
            push_len_str(&mut buf, &c.jit);
            push_len_str(&mut buf, c.cache_mode.as_str());
            buf.extend_from_slice(&(c.entries_total as u64).to_le_bytes());
            buf.extend_from_slice(&(c.entries_kept as u64).to_le_bytes());
            buf.extend_from_slice(&(c.entries_rejected_iqr as u64).to_le_bytes());
            buf.extend_from_slice(&(c.pairs_evaluated as u64).to_le_bytes());
            buf.extend_from_slice(&(c.pairs_discarded_iqr as u64).to_le_bytes());
            buf.extend_from_slice(&c.cell_p99_alpha_bps.to_le_bytes());
            buf.extend_from_slice(&(c.goodhart_violations as u64).to_le_bytes());
        }
        buf.extend_from_slice(&(self.goodhart_violations.len() as u64).to_le_bytes());
        for v in &self.goodhart_violations {
            push_len_str(&mut buf, &v.cpu);
            push_len_str(&mut buf, &v.jit);
            push_len_str(&mut buf, v.cache_mode.as_str());
            push_len_str(&mut buf, &v.family);
            push_len_str(&mut buf, &v.baseline_name);
            push_len_str(&mut buf, &v.candidate_name);
            buf.extend_from_slice(&v.baseline_model_cost.to_le_bytes());
            buf.extend_from_slice(&v.candidate_model_cost.to_le_bytes());
            buf.extend_from_slice(&v.predicted_speedup_bps.to_le_bytes());
            buf.extend_from_slice(&v.baseline_native_ns_x1000.to_le_bytes());
            buf.extend_from_slice(&v.candidate_native_ns_x1000.to_le_bytes());
        }
        sha256(&buf)
    }

    pub fn verify_integrity(&self) -> Result<(), String> {
        if self.schema_version != CALIBRATION_MANIFEST_SCHEMA_VERSION {
            return Err(format!(
                "unsupported calibration manifest schema_version {}",
                self.schema_version
            ));
        }
        if self.total_cells != self.cells.len() {
            return Err(format!(
                "calibration manifest total_cells ({}) != cells.len() ({})",
                self.total_cells,
                self.cells.len()
            ));
        }
        let expected = self.compute_snapshot_hash();
        if self.snapshot_hash != expected {
            return Err(format!(
                "calibration manifest snapshot_hash mismatch: expected {}, got {}",
                to_hex(&expected),
                to_hex(&self.snapshot_hash)
            ));
        }
        Ok(())
    }

    pub fn has_goodhart_violation(&self) -> bool {
        !self.goodhart_violations.is_empty()
    }

    pub fn band(&self) -> CalibratedErrorBand {
        CalibratedErrorBand {
            schema_version: self.schema_version,
            cost_model_name: self.cost_model_name.clone(),
            alpha_bps: self.alpha_bps,
            snapshot_hash: self.snapshot_hash,
        }
    }

    pub fn alpha_f64(&self) -> f64 {
        f64::from(self.alpha_bps) / (ALPHA_BPS_SCALE as f64)
    }

    pub fn min_speedup_ratio(&self) -> f64 {
        let one_plus = 1.0 + self.alpha_f64();
        one_plus * one_plus
    }

    pub fn to_json(&self) -> String {
        use std::fmt::Write as _;
        let mut out = String::new();
        let _ = writeln!(out, "{{");
        let _ = writeln!(out, "  \"schema_version\": {},", self.schema_version);
        let _ = writeln!(
            out,
            "  \"cost_model_name\": {},",
            json_escape(&self.cost_model_name)
        );
        let _ = writeln!(out, "  \"alpha\": {:.4},", self.alpha_f64());
        let _ = writeln!(out, "  \"alpha_bps\": {},", self.alpha_bps);
        let _ = writeln!(out, "  \"iqr_cutoff_bps\": {},", self.iqr_cutoff_bps);
        let _ = writeln!(
            out,
            "  \"goodhart_min_predicted_gain_bps\": {},",
            self.goodhart_min_predicted_gain_bps
        );
        let _ = writeln!(out, "  \"total_cells\": {},", self.total_cells);
        let _ = writeln!(
            out,
            "  \"total_pairs_evaluated\": {},",
            self.total_pairs_evaluated
        );
        let _ = writeln!(
            out,
            "  \"discarded_noisy_pairs\": {},",
            self.discarded_noisy_pairs
        );
        let _ = writeln!(out, "  \"cells\": [");
        for (idx, c) in self.cells.iter().enumerate() {
            let _ = writeln!(out, "    {{");
            let _ = writeln!(out, "      \"cpu\": {},", json_escape(&c.cpu));
            let _ = writeln!(out, "      \"jit\": {},", json_escape(&c.jit));
            let _ = writeln!(
                out,
                "      \"cache_mode\": {},",
                json_escape(c.cache_mode.as_str())
            );
            let _ = writeln!(out, "      \"entries_total\": {},", c.entries_total);
            let _ = writeln!(out, "      \"entries_kept\": {},", c.entries_kept);
            let _ = writeln!(
                out,
                "      \"entries_rejected_iqr\": {},",
                c.entries_rejected_iqr
            );
            let _ = writeln!(out, "      \"pairs_evaluated\": {},", c.pairs_evaluated);
            let _ = writeln!(
                out,
                "      \"pairs_discarded_iqr\": {},",
                c.pairs_discarded_iqr
            );
            let _ = writeln!(
                out,
                "      \"cell_p99_alpha_bps\": {},",
                c.cell_p99_alpha_bps
            );
            let _ = writeln!(
                out,
                "      \"goodhart_violations\": {}",
                c.goodhart_violations
            );
            let comma = if idx + 1 < self.cells.len() { "," } else { "" };
            let _ = writeln!(out, "    }}{comma}");
        }
        let _ = writeln!(out, "  ],");
        let _ = writeln!(out, "  \"goodhart_violations\": [");
        for (idx, v) in self.goodhart_violations.iter().enumerate() {
            let _ = writeln!(out, "    {{");
            let _ = writeln!(out, "      \"cpu\": {},", json_escape(&v.cpu));
            let _ = writeln!(out, "      \"jit\": {},", json_escape(&v.jit));
            let _ = writeln!(
                out,
                "      \"cache_mode\": {},",
                json_escape(v.cache_mode.as_str())
            );
            let _ = writeln!(out, "      \"family\": {},", json_escape(&v.family));
            let _ = writeln!(
                out,
                "      \"baseline_name\": {},",
                json_escape(&v.baseline_name)
            );
            let _ = writeln!(
                out,
                "      \"candidate_name\": {},",
                json_escape(&v.candidate_name)
            );
            let _ = writeln!(
                out,
                "      \"baseline_model_cost\": {},",
                v.baseline_model_cost
            );
            let _ = writeln!(
                out,
                "      \"candidate_model_cost\": {},",
                v.candidate_model_cost
            );
            let _ = writeln!(
                out,
                "      \"predicted_speedup_bps\": {},",
                v.predicted_speedup_bps
            );
            let _ = writeln!(
                out,
                "      \"baseline_native_ns_x1000\": {},",
                v.baseline_native_ns_x1000
            );
            let _ = writeln!(
                out,
                "      \"candidate_native_ns_x1000\": {}",
                v.candidate_native_ns_x1000
            );
            let comma = if idx + 1 < self.goodhart_violations.len() {
                ","
            } else {
                ""
            };
            let _ = writeln!(out, "    }}{comma}");
        }
        let _ = writeln!(out, "  ],");
        let _ = writeln!(
            out,
            "  \"snapshot_hash\": {}",
            json_escape(&to_hex(&self.snapshot_hash))
        );
        let _ = writeln!(out, "}}");
        out
    }

    pub fn from_json(json: &str) -> Result<Self, String> {
        let root = parse_json(json)?;
        let obj = root.as_object()?;
        let schema_version = req_field(obj, "schema_version")?.as_u32()?;
        let cost_model_name = req_field(obj, "cost_model_name")?.as_str()?.to_owned();
        let alpha_bps = req_field(obj, "alpha_bps")?.as_u32()?;
        let iqr_cutoff_bps = req_field(obj, "iqr_cutoff_bps")?.as_u32()?;
        let goodhart_min_predicted_gain_bps =
            req_field(obj, "goodhart_min_predicted_gain_bps")?.as_u32()?;
        let total_cells = req_field(obj, "total_cells")?.as_usize()?;
        let total_pairs_evaluated = req_field(obj, "total_pairs_evaluated")?.as_usize()?;
        let discarded_noisy_pairs = req_field(obj, "discarded_noisy_pairs")?.as_usize()?;

        let mut cells = Vec::new();
        for item in req_field(obj, "cells")?.as_array()? {
            let c = item.as_object()?;
            cells.push(CalibrationCellSummary {
                cpu: req_field(c, "cpu")?.as_str()?.to_owned(),
                jit: req_field(c, "jit")?.as_str()?.to_owned(),
                cache_mode: CacheMode::parse(req_field(c, "cache_mode")?.as_str()?)?,
                entries_total: req_field(c, "entries_total")?.as_usize()?,
                entries_kept: req_field(c, "entries_kept")?.as_usize()?,
                entries_rejected_iqr: req_field(c, "entries_rejected_iqr")?.as_usize()?,
                pairs_evaluated: req_field(c, "pairs_evaluated")?.as_usize()?,
                pairs_discarded_iqr: req_field(c, "pairs_discarded_iqr")?.as_usize()?,
                cell_p99_alpha_bps: req_field(c, "cell_p99_alpha_bps")?.as_u32()?,
                goodhart_violations: req_field(c, "goodhart_violations")?.as_usize()?,
            });
        }

        let mut goodhart_violations = Vec::new();
        for item in req_field(obj, "goodhart_violations")?.as_array()? {
            let v = item.as_object()?;
            goodhart_violations.push(GoodhartViolation {
                cpu: req_field(v, "cpu")?.as_str()?.to_owned(),
                jit: req_field(v, "jit")?.as_str()?.to_owned(),
                cache_mode: CacheMode::parse(req_field(v, "cache_mode")?.as_str()?)?,
                family: req_field(v, "family")?.as_str()?.to_owned(),
                baseline_name: req_field(v, "baseline_name")?.as_str()?.to_owned(),
                candidate_name: req_field(v, "candidate_name")?.as_str()?.to_owned(),
                baseline_model_cost: req_field(v, "baseline_model_cost")?.as_u64()?,
                candidate_model_cost: req_field(v, "candidate_model_cost")?.as_u64()?,
                predicted_speedup_bps: req_field(v, "predicted_speedup_bps")?.as_u64()?,
                baseline_native_ns_x1000: req_field(v, "baseline_native_ns_x1000")?.as_u64()?,
                candidate_native_ns_x1000: req_field(v, "candidate_native_ns_x1000")?.as_u64()?,
            });
        }

        let snap_hex = req_field(obj, "snapshot_hash")?.as_str()?;
        let snapshot_hash = from_hex(snap_hex)
            .ok_or_else(|| format!("invalid hex snapshot_hash `{snap_hex}`"))?;

        let manifest = Self {
            schema_version,
            cost_model_name,
            alpha_bps,
            iqr_cutoff_bps,
            goodhart_min_predicted_gain_bps,
            total_cells,
            total_pairs_evaluated,
            discarded_noisy_pairs,
            cells,
            goodhart_violations,
            snapshot_hash,
        };
        manifest.verify_integrity()?;
        Ok(manifest)
    }

    pub fn load_from_file(path: &Path) -> Result<Self, String> {
        let raw = fs::read_to_string(path)
            .map_err(|e| format!("read calibration manifest {}: {e}", path.display()))?;
        Self::from_json(&raw)
    }

    pub fn format_summary(&self) -> String {
        use std::fmt::Write as _;
        let mut out = String::new();
        let _ = writeln!(
            out,
            "CALIBRATE_BAND_OK schema_v={} cost_model={} alpha={:.4} ({}bps) min_speedup={:.4}x cells={} pairs_evaluated={} discarded_noisy_pairs={} iqr_cutoff={:.2}% goodhart_violations={} snapshot_hash={}",
            self.schema_version,
            self.cost_model_name,
            self.alpha_f64(),
            self.alpha_bps,
            self.min_speedup_ratio(),
            self.total_cells,
            self.total_pairs_evaluated,
            self.discarded_noisy_pairs,
            f64::from(self.iqr_cutoff_bps) / 100.0,
            self.goodhart_violations.len(),
            to_hex(&self.snapshot_hash),
        );
        for c in &self.cells {
            let _ = writeln!(
                out,
                "  cell: cpu={} jit={} cache_mode={} entries={}/{} (iqr_rej={}) pairs={} (iqr_disc={}) cell_p99_alpha={:.4} ({}bps) goodhart={}",
                c.cpu,
                c.jit,
                c.cache_mode,
                c.entries_kept,
                c.entries_total,
                c.entries_rejected_iqr,
                c.pairs_evaluated,
                c.pairs_discarded_iqr,
                f64::from(c.cell_p99_alpha_bps) / (ALPHA_BPS_SCALE as f64),
                c.cell_p99_alpha_bps,
                c.goodhart_violations,
            );
        }
        for v in &self.goodhart_violations {
            let _ = writeln!(out, "  GOODHART_ALERT: {v}");
        }
        out
    }

    pub fn distinct_cell_count(&self) -> usize {
        let mut seen = BTreeSet::new();
        for c in &self.cells {
            seen.insert((c.cpu.as_str(), c.jit.as_str(), c.cache_mode));
        }
        seen.len()
    }

    pub fn distinct_valid_cell_count(&self) -> usize {
        let mut seen = BTreeSet::new();
        for c in &self.cells {
            if c.pairs_evaluated > 0 {
                seen.insert((c.cpu.as_str(), c.jit.as_str(), c.cache_mode));
            }
        }
        seen.len()
    }

    pub fn compare_drift(&self, baseline: &Self, threshold_bps: u32) -> CalibrationDriftReport {
        let alpha_delta_bps = self.alpha_bps.abs_diff(baseline.alpha_bps);
        let signed_alpha_delta_bps = i64::from(self.alpha_bps) - i64::from(baseline.alpha_bps);
        let cost_model_changed = self.cost_model_name != baseline.cost_model_name;
        let snapshot_hash_changed = self.snapshot_hash != baseline.snapshot_hash;
        let drifted = cost_model_changed || alpha_delta_bps > threshold_bps;
        CalibrationDriftReport {
            baseline_cost_model_name: baseline.cost_model_name.clone(),
            current_cost_model_name: self.cost_model_name.clone(),
            baseline_alpha_bps: baseline.alpha_bps,
            current_alpha_bps: self.alpha_bps,
            alpha_delta_bps,
            signed_alpha_delta_bps,
            threshold_bps,
            cost_model_changed,
            snapshot_hash_changed,
            drifted,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CalibrationDriftReport {
    pub baseline_cost_model_name: String,
    pub current_cost_model_name: String,
    pub baseline_alpha_bps: u32,
    pub current_alpha_bps: u32,
    pub alpha_delta_bps: u32,
    pub signed_alpha_delta_bps: i64,
    pub threshold_bps: u32,
    pub cost_model_changed: bool,
    pub snapshot_hash_changed: bool,
    pub drifted: bool,
}

impl CalibrationDriftReport {
    pub fn format_line(&self) -> String {
        format!(
            "DRIFT_STATUS drifted={} baseline_alpha_bps={} current_alpha_bps={} alpha_delta_bps={} signed_alpha_delta_bps={} threshold_bps={} cost_model_changed={} snapshot_hash_changed={}",
            self.drifted,
            self.baseline_alpha_bps,
            self.current_alpha_bps,
            self.alpha_delta_bps,
            self.signed_alpha_delta_bps,
            self.threshold_bps,
            self.cost_model_changed,
            self.snapshot_hash_changed,
        )
    }
}

/// Loads and verifies the bundled versioned calibration manifest from `archive/policy/calibration/default_band.json`.
pub fn default_calibration_band_manifest() -> Result<CalibrationBandManifest, String> {
    CalibrationBandManifest::from_json(DEFAULT_BAND_MANIFEST_JSON)
}

/// Returns the pinned `CalibratedErrorBand` for `cost_model` backed by `archive/policy/calibration/default_band.json`.
pub fn default_calibrated_band_for(cost_model: &CostModel) -> CalibratedErrorBand {
    match default_calibration_band_manifest() {
        Ok(manifest) => manifest.band(),
        Err(_) => CalibratedErrorBand::pinned_synthetic(cost_model.name.clone(), 2_500),
    }
}

fn detect_command_exists(cmd: &str) -> bool {
    Command::new("which")
        .arg(cmd)
        .output()
        .is_ok_and(|o| o.status.success())
}

fn resolve_wasmtime_runner() -> Result<Option<PathBuf>, CostEvalError> {
    if let Some(raw) = std::env::var_os("WRELA_WASMTIME_RUNNER") {
        if !raw.is_empty() {
            let p = PathBuf::from(raw);
            if !p.is_file() {
                return Err(CostEvalError::Calibration(format!(
                    "WRELA_WASMTIME_RUNNER points to missing file: {}",
                    p.display()
                )));
            }
            return Ok(Some(p));
        }
    }
    if detect_command_exists("wrela-wasmtime-runner") {
        return Ok(Some(PathBuf::from("wrela-wasmtime-runner")));
    }
    Ok(None)
}

fn configured_cold_batches_per_round() -> usize {
    std::env::var("WRELA_COLD_BATCHES_PER_ROUND")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok())
        .map_or(DEFAULT_COLD_BATCHES_PER_ROUND, |n| n.clamp(1, 1024))
}

fn seed_for_attempt(attempt: usize, rounds: usize) -> u32 {
    let raw = 0x5752_454du32
        ^ (attempt as u32).wrapping_mul(0x9e37_79b9)
        ^ (rounds as u32).wrapping_mul(0x85eb_ca6b);
    if raw == 0 { 1 } else { raw }
}

fn xorshift32(state: &mut u32) -> u32 {
    let mut x = *state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *state = x;
    x
}

fn randomized_round_orders(case_count: usize, rounds: usize, seed: u32) -> Vec<Vec<usize>> {
    let mut rng = if seed == 0 { 1 } else { seed };
    let mut out = Vec::with_capacity(rounds);
    let mut last_shuffled: Vec<usize> = (0..case_count).collect();
    for r in 0..rounds {
        if r % 2 == 0 {
            let mut order: Vec<usize> = (0..case_count).collect();
            for i in (1..order.len()).rev() {
                let j = (xorshift32(&mut rng) as usize) % (i + 1);
                order.swap(i, j);
            }
            last_shuffled.clone_from(&order);
            out.push(order);
        } else {
            let mut rev = last_shuffled.clone();
            rev.reverse();
            out.push(rev);
        }
    }
    out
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

type NativeCaseMeasurement = (Vec<f64>, Vec<u32>, usize);
type NativeCalibrationOutput = (String, Vec<NativeCaseMeasurement>);

fn flush_host_caches(scratch: &mut [u8], salt: u8) -> u8 {
    let mut acc = salt;
    let mut i = 0usize;
    while i < scratch.len() {
        let next = scratch[i].wrapping_add(acc.wrapping_add(1));
        scratch[i] = next;
        acc ^= next;
        i += 64;
    }
    std::hint::black_box(acc)
}

fn write_u32_leb_raw(out: &mut Vec<u8>, mut v: u32) {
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

fn write_i32_leb_raw(out: &mut Vec<u8>, mut v: i32) {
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

fn parse_wasm_sections(wasm: &[u8]) -> Result<BTreeMap<u8, Vec<u8>>, CostEvalError> {
    if wasm.len() < 8 || &wasm[..8] != b"\0asm\x01\0\0\0" {
        return Err(CostEvalError::Parse(ParseError::BadHeader));
    }
    let mut r = Reader::new(&wasm[8..]);
    let mut secs = BTreeMap::new();
    while !r.is_eof() {
        let sid = r.read_u8()?;
        let slen = r.read_u32()? as usize;
        let payload = r.read_slice(slen)?;
        if sid != 0 {
            secs.insert(sid, payload.to_vec());
        }
    }
    Ok(secs)
}

fn encode_wasm_sections(secs: &BTreeMap<u8, Vec<u8>>) -> Vec<u8> {
    let mut out = b"\0asm\x01\0\0\0".to_vec();
    for (&sid, payload) in secs {
        out.push(sid);
        write_u32_leb_raw(&mut out, payload.len() as u32);
        out.extend_from_slice(payload);
    }
    out
}

fn find_export_func_index(export_sec: &[u8], export_name: &str) -> Result<(u32, usize, u32), CostEvalError> {
    let mut r = Reader::new(export_sec);
    let count = r.read_u32()?;
    let after_count = r.pos;
    for _ in 0..count {
        let name = r.read_name()?;
        let kind = r.read_u8()?;
        let idx = r.read_u32()?;
        if kind == 0x00 && name == export_name {
            return Ok((count, after_count, idx));
        }
    }
    Err(CostEvalError::Calibration(format!(
        "export `{export_name}` not found when wrapping calibration batch module"
    )))
}

/// Wraps a pure scalar Wasm module (`!has_memory`, entry `(i32) -> i32`) in a deterministic
/// in-Wasm batch loop exporting `__wrela_batch(ptr: i32, count: i32, reps: i32, scratch_ptr: i32) -> i32`
/// and linear memory `"memory"` pre-populated with `inputs_u32` at offset `0`.
/// Eliminates N-fold host-to-Wasm FFI trampoline pollution while keeping the target function
/// body 100% unmodified and preventing cross-rep hoisting via a runtime-aliased `i32.store`.
fn wrap_scalar_batch_wasm(
    wasm: &[u8],
    export_name: &str,
    inputs_u32: &[u32],
) -> Result<Vec<u8>, CostEvalError> {
    let mut secs = parse_wasm_sections(wasm)?;
    if secs.contains_key(&5) || secs.contains_key(&11) {
        return Err(CostEvalError::Calibration(
            "wrap_scalar_batch_wasm requires memory-less module".to_owned(),
        ));
    }
    let type_sec = secs
        .get(&1)
        .ok_or_else(|| CostEvalError::Calibration("missing type section".to_owned()))?;
    let mut tr = Reader::new(type_sec);
    let tcnt = tr.read_u32()?;
    let new_type_idx = tcnt;
    let mut new_type_sec = Vec::with_capacity(type_sec.len() + 16);
    write_u32_leb_raw(&mut new_type_sec, tcnt + 1);
    new_type_sec.extend_from_slice(&type_sec[tr.pos..]);
    // (param i32 i32 i32 i32) (result i32)
    new_type_sec.extend_from_slice(&[0x60, 4, 0x7f, 0x7f, 0x7f, 0x7f, 1, 0x7f]);

    let func_sec = secs
        .get(&3)
        .ok_or_else(|| CostEvalError::Calibration("missing func section".to_owned()))?;
    let mut fr = Reader::new(func_sec);
    let fcnt = fr.read_u32()?;
    let new_func_idx = fcnt;
    let mut new_func_sec = Vec::with_capacity(func_sec.len() + 8);
    write_u32_leb_raw(&mut new_func_sec, fcnt + 1);
    new_func_sec.extend_from_slice(&func_sec[fr.pos..]);
    write_u32_leb_raw(&mut new_func_sec, new_type_idx);

    let exp_sec = secs
        .get(&7)
        .ok_or_else(|| CostEvalError::Calibration("missing export section".to_owned()))?;
    let (ecnt, after_ecnt, entry_func_idx) = find_export_func_index(exp_sec, export_name)?;
    let mut new_exp_sec = Vec::with_capacity(exp_sec.len() + 32);
    write_u32_leb_raw(&mut new_exp_sec, ecnt + 2);
    new_exp_sec.extend_from_slice(&exp_sec[after_ecnt..]);
    let batch_name = b"__wrela_batch";
    write_u32_leb_raw(&mut new_exp_sec, batch_name.len() as u32);
    new_exp_sec.extend_from_slice(batch_name);
    new_exp_sec.push(0x00);
    write_u32_leb_raw(&mut new_exp_sec, new_func_idx);
    new_exp_sec.push(6);
    new_exp_sec.extend_from_slice(b"memory");
    new_exp_sec.extend_from_slice(&[0x02, 0x00]);

    let in_byte_len = inputs_u32.len().saturating_mul(4);
    let mem_pages = (in_byte_len.saturating_add(4)).div_ceil(PAGE_SIZE).max(1) as u32;
    let mut new_mem_sec = vec![1, 0x01];
    write_u32_leb_raw(&mut new_mem_sec, mem_pages);
    write_u32_leb_raw(&mut new_mem_sec, mem_pages);

    // Body: params 0=ptr, 1=count, 2=reps, 3=scratch_ptr; locals 4=r, 5=p, 6=end_ptr, 7=acc
    let mut body = Vec::with_capacity(96);
    body.extend_from_slice(&[1, 4, 0x7f]);
    // end_ptr = ptr + (count << 2)
    body.extend_from_slice(&[0x20, 0x00, 0x20, 0x01, 0x41, 0x02, 0x74, 0x6a, 0x21, 0x06]);
    // acc = 0; r = 0
    body.extend_from_slice(&[0x41, 0x00, 0x21, 0x07, 0x41, 0x00, 0x21, 0x04]);
    // block { loop { if r >= reps br 1; p = ptr; block { loop { if p >= end_ptr br 1;
    body.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
    body.extend_from_slice(&[0x20, 0x04, 0x20, 0x02, 0x4f, 0x0d, 0x01]);
    body.extend_from_slice(&[0x20, 0x00, 0x21, 0x05]);
    body.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
    body.extend_from_slice(&[0x20, 0x05, 0x20, 0x06, 0x4f, 0x0d, 0x01]);
    // acc = i32.rotl(acc, 1) ^ call entry(i32.load(p))
    body.extend_from_slice(&[0x20, 0x07, 0x41, 0x01, 0x77]);
    body.extend_from_slice(&[0x20, 0x05, 0x28, 0x02, 0x00]);
    body.push(0x10);
    write_u32_leb_raw(&mut body, entry_func_idx);
    body.extend_from_slice(&[0x73, 0x21, 0x07]);
    // p += 4; br 0; end; end
    body.extend_from_slice(&[0x20, 0x05, 0x41, 0x04, 0x6a, 0x21, 0x05]);
    body.extend_from_slice(&[0x0c, 0x00, 0x0b, 0x0b]);
    // i32.store(scratch_ptr, acc) -- aliasing barrier against cross-rep hoisting
    body.extend_from_slice(&[0x20, 0x03, 0x20, 0x07, 0x36, 0x02, 0x00]);
    // r += 1; br 0; end; end; return acc
    body.extend_from_slice(&[0x20, 0x04, 0x41, 0x01, 0x6a, 0x21, 0x04]);
    body.extend_from_slice(&[0x0c, 0x00, 0x0b, 0x0b, 0x20, 0x07, 0x0b]);

    let code_sec = secs
        .get(&10)
        .ok_or_else(|| CostEvalError::Calibration("missing code section".to_owned()))?;
    let mut cr = Reader::new(code_sec);
    let ccnt = cr.read_u32()?;
    let mut new_code_sec = Vec::with_capacity(code_sec.len() + body.len() + 16);
    write_u32_leb_raw(&mut new_code_sec, ccnt + 1);
    new_code_sec.extend_from_slice(&code_sec[cr.pos..]);
    write_u32_leb_raw(&mut new_code_sec, body.len() as u32);
    new_code_sec.extend_from_slice(&body);

    let mut new_data_sec = Vec::with_capacity(in_byte_len + 16);
    new_data_sec.extend_from_slice(&[1, 0, 0x41, 0x00, 0x0b]);
    write_u32_leb_raw(&mut new_data_sec, in_byte_len as u32);
    for &v in inputs_u32 {
        new_data_sec.extend_from_slice(&v.to_le_bytes());
    }

    secs.insert(1, new_type_sec);
    secs.insert(3, new_func_sec);
    secs.insert(5, new_mem_sec);
    secs.insert(7, new_exp_sec);
    secs.insert(10, new_code_sec);
    secs.insert(11, new_data_sec);
    Ok(encode_wasm_sections(&secs))
}

/// Wraps a linear-memory Wasm module in a deterministic warm batch loop exporting
/// `__wrela_mem_batch(in_len: i32, reps: i32) -> i32`, optionally zeroing only the minimal
/// proved read-before-write dirty span `[dirty_lo, dirty_lo + dirty_len)` via `memory.fill`.
fn wrap_mem_batch_wasm(
    wasm: &[u8],
    export_name: &str,
    arity: usize,
    has_i32_result: bool,
    dirty_lo: u32,
    dirty_len: u32,
) -> Result<Vec<u8>, CostEvalError> {
    let mut secs = parse_wasm_sections(wasm)?;
    if !secs.contains_key(&5) {
        return Err(CostEvalError::Calibration(
            "wrap_mem_batch_wasm requires module with linear memory".to_owned(),
        ));
    }
    let type_sec = secs
        .get(&1)
        .ok_or_else(|| CostEvalError::Calibration("missing type section".to_owned()))?;
    let mut tr = Reader::new(type_sec);
    let tcnt = tr.read_u32()?;
    let new_type_idx = tcnt;
    let mut new_type_sec = Vec::with_capacity(type_sec.len() + 16);
    write_u32_leb_raw(&mut new_type_sec, tcnt + 1);
    new_type_sec.extend_from_slice(&type_sec[tr.pos..]);
    // (param i32 i32) (result i32)
    new_type_sec.extend_from_slice(&[0x60, 2, 0x7f, 0x7f, 1, 0x7f]);

    let func_sec = secs
        .get(&3)
        .ok_or_else(|| CostEvalError::Calibration("missing func section".to_owned()))?;
    let mut fr = Reader::new(func_sec);
    let fcnt = fr.read_u32()?;
    let new_func_idx = fcnt;
    let mut new_func_sec = Vec::with_capacity(func_sec.len() + 8);
    write_u32_leb_raw(&mut new_func_sec, fcnt + 1);
    new_func_sec.extend_from_slice(&func_sec[fr.pos..]);
    write_u32_leb_raw(&mut new_func_sec, new_type_idx);

    let exp_sec = secs
        .get(&7)
        .ok_or_else(|| CostEvalError::Calibration("missing export section".to_owned()))?;
    let (ecnt, after_ecnt, entry_func_idx) = find_export_func_index(exp_sec, export_name)?;
    let mut new_exp_sec = Vec::with_capacity(exp_sec.len() + 32);
    write_u32_leb_raw(&mut new_exp_sec, ecnt + 1);
    new_exp_sec.extend_from_slice(&exp_sec[after_ecnt..]);
    let batch_name = b"__wrela_mem_batch";
    write_u32_leb_raw(&mut new_exp_sec, batch_name.len() as u32);
    new_exp_sec.extend_from_slice(batch_name);
    new_exp_sec.push(0x00);
    write_u32_leb_raw(&mut new_exp_sec, new_func_idx);

    // params: 0=in_len, 1=reps; locals: 2=r, 3=acc
    let mut body = Vec::with_capacity(80);
    body.extend_from_slice(&[1, 2, 0x7f]);
    body.extend_from_slice(&[0x41, 0x00, 0x21, 0x02, 0x41, 0x00, 0x21, 0x03]);
    body.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
    body.extend_from_slice(&[0x20, 0x02, 0x20, 0x01, 0x4f, 0x0d, 0x01]);
    if dirty_len > 0 {
        body.push(0x41);
        write_i32_leb_raw(&mut body, dirty_lo as i32);
        body.extend_from_slice(&[0x41, 0x00, 0x41]);
        write_i32_leb_raw(&mut body, dirty_len as i32);
        body.extend_from_slice(&[0xfc, 0x0b, 0x00]);
    }
    if has_i32_result {
        body.extend_from_slice(&[0x20, 0x03, 0x41, 0x01, 0x77]);
    }
    match arity {
        0 => {}
        1 => body.extend_from_slice(&[0x20, 0x00]),
        _ => body.extend_from_slice(&[0x41, 0x00, 0x20, 0x00]),
    }
    body.push(0x10);
    write_u32_leb_raw(&mut body, entry_func_idx);
    if has_i32_result {
        body.extend_from_slice(&[0x73, 0x21, 0x03]);
    } else {
        body.extend_from_slice(&[0x20, 0x03, 0x41, 0x01, 0x6a, 0x21, 0x03]);
    }
    body.extend_from_slice(&[0x20, 0x02, 0x41, 0x01, 0x6a, 0x21, 0x02]);
    body.extend_from_slice(&[0x0c, 0x00, 0x0b, 0x0b, 0x20, 0x03, 0x0b]);

    let code_sec = secs
        .get(&10)
        .ok_or_else(|| CostEvalError::Calibration("missing code section".to_owned()))?;
    let mut cr = Reader::new(code_sec);
    let ccnt = cr.read_u32()?;
    let mut new_code_sec = Vec::with_capacity(code_sec.len() + body.len() + 16);
    write_u32_leb_raw(&mut new_code_sec, ccnt + 1);
    new_code_sec.extend_from_slice(&code_sec[cr.pos..]);
    write_u32_leb_raw(&mut new_code_sec, body.len() as u32);
    new_code_sec.extend_from_slice(&body);

    secs.insert(1, new_type_sec);
    secs.insert(3, new_func_sec);
    secs.insert(7, new_exp_sec);
    secs.insert(10, new_code_sec);
    Ok(encode_wasm_sections(&secs))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MemResetPlan {
    needs_reset: bool,
    dirty_lo: usize,
    dirty_len: usize,
    all_zero_init: bool,
}

/// Proves minimal memory-reset requirements for repeated execution of a single-input linear-memory
/// Wasm module via exact read-before-write auditing and inductive verification.
fn analyze_mem_dirty_reset(tm: &TraceModule, input: &[u8], fuel: u64) -> MemResetPlan {
    let conservative_full = MemResetPlan {
        needs_reset: true,
        dirty_lo: 0,
        dirty_len: (tm.mem_min as usize).saturating_mul(PAGE_SIZE),
        all_zero_init: false,
    };
    if !tm.has_memory || tm.mem_min == 0 || tm.mem_min > DEFAULT_MAX_MEM_PAGES {
        return MemResetPlan {
            needs_reset: false,
            dirty_lo: 0,
            dirty_len: 0,
            all_zero_init: true,
        };
    }
    let Some((exp_name, arity, _)) = tm.entry_export_signature() else {
        return conservative_full;
    };
    let Some(exp) = tm
        .exports
        .iter()
        .find(|e| e.kind == ExportKind::Func && e.name == exp_name)
    else {
        return conservative_full;
    };
    let fidx = exp.index as usize;
    let mem_bytes = (tm.mem_min as usize).saturating_mul(PAGE_SIZE);
    if input.len() > mem_bytes {
        return conservative_full;
    }

    let mut prepared_mem = vec![0u8; mem_bytes];
    for seg in &tm.data_segments {
        let Some(end) = seg.offset.checked_add(seg.bytes.len()) else {
            return conservative_full;
        };
        if end > mem_bytes {
            return conservative_full;
        }
        prepared_mem[seg.offset..end].copy_from_slice(&seg.bytes);
    }
    prepared_mem[..input.len()].copy_from_slice(input);

    let len_val = Val::I32(input.len() as u32);
    let args: Vec<Val> = match arity {
        0 => Vec::new(),
        2 => vec![Val::I32(0), len_val],
        _ => vec![len_val],
    };

    let unit = CostModel::unit_fuel();
    // Run 1 on clean prepared_mem
    let mut mem1 = prepared_mem.clone();
    let mut scoring1 = TraceScoringState::new();
    let mut bd1 = CostScoreBreakdown::default();
    let Ok(out1) = run_trace_vm(
        tm,
        fidx,
        &args,
        None,
        &mut mem1,
        fuel,
        &unit,
        &mut scoring1,
        &mut bd1,
        None,
    ) else {
        return conservative_full;
    };
    if mem1.len() != mem_bytes {
        return conservative_full;
    }

    let mut dirty_from_run1 = vec![false; mem_bytes];
    let mut full_lo = usize::MAX;
    let mut full_hi = 0usize;
    for i in 0..mem_bytes {
        if mem1[i] != prepared_mem[i] {
            dirty_from_run1[i] = true;
            if i < full_lo {
                full_lo = i;
            }
            full_hi = i + 1;
        }
    }
    if full_lo >= full_hi {
        return MemResetPlan {
            needs_reset: false,
            dirty_lo: 0,
            dirty_len: 0,
            all_zero_init: true,
        };
    }

    let full_all_zero = prepared_mem[full_lo..full_hi].iter().all(|&b| b == 0);
    let full_dirty_plan = MemResetPlan {
        needs_reset: true,
        dirty_lo: full_lo,
        dirty_len: full_hi - full_lo,
        all_zero_init: full_all_zero,
    };

    // Modules with active data segments re-copy segments in run_trace_vm; stay conservative.
    if !tm.data_segments.is_empty() {
        return full_dirty_plan;
    }

    // Run 2 directly on mem1 without resetting memory, auditing any read-before-write on dirty bytes.
    let mut mem2 = mem1.clone();
    let mut scoring2 = TraceScoringState::new();
    let mut bd2 = CostScoreBreakdown::default();
    let mut audit2 = MemReadAudit::new(dirty_from_run1.clone());
    let res2 = run_trace_vm(
        tm,
        fidx,
        &args,
        None,
        &mut mem2,
        fuel,
        &unit,
        &mut scoring2,
        &mut bd2,
        Some(&mut audit2),
    );
    let Ok(out2) = res2 else {
        return full_dirty_plan;
    };
    if audit2.grew_memory || mem2.len() != mem_bytes {
        return full_dirty_plan;
    }
    if audit2.rbw_min >= audit2.rbw_max && out2 == out1 && mem2 == mem1 {
        // Proved idempotent by induction: run 2 read zero dirty bytes before overwriting them
        // and reproduced identical output and final memory state.
        return MemResetPlan {
            needs_reset: false,
            dirty_lo: 0,
            dirty_len: 0,
            all_zero_init: true,
        };
    }

    // Otherwise verify inductively whether resetting ONLY the read-before-write span
    // `[audit2.rbw_min, audit2.rbw_max)` is sufficient for exact equivalence on Run 3.
    if audit2.rbw_min < audit2.rbw_max {
        let lo = audit2.rbw_min;
        let hi = audit2.rbw_max;
        let mut mem3 = mem1.clone();
        mem3[lo..hi].copy_from_slice(&prepared_mem[lo..hi]);
        let mut remaining_dirty = dirty_from_run1;
        for slot in &mut remaining_dirty[lo..hi] {
            *slot = false;
        }
        let mut scoring3 = TraceScoringState::new();
        let mut bd3 = CostScoreBreakdown::default();
        let mut audit3 = MemReadAudit::new(remaining_dirty);
        if let Ok(out3) = run_trace_vm(
            tm,
            fidx,
            &args,
            None,
            &mut mem3,
            fuel,
            &unit,
            &mut scoring3,
            &mut bd3,
            Some(&mut audit3),
        ) {
            if !audit3.grew_memory
                && audit3.rbw_min >= audit3.rbw_max
                && out3 == out1
                && mem3 == mem1
            {
                let span_all_zero = prepared_mem[lo..hi].iter().all(|&b| b == 0);
                return MemResetPlan {
                    needs_reset: true,
                    dirty_lo: lo,
                    dirty_len: hi - lo,
                    all_zero_init: span_all_zero,
                };
            }
        }
    }

    full_dirty_plan
}

fn write_calibration_manifest(
    dir: &Path,
    cases: &[CalibrationCase],
    rounds: usize,
    cache_mode: CacheMode,
    seed: u32,
) -> Result<PathBuf, CostEvalError> {
    let cold_batches = configured_cold_batches_per_round();
    let mut manifest = String::from("{\"rounds\":");
    manifest.push_str(&rounds.to_string());
    manifest.push_str(",\"cache_mode\":");
    manifest.push_str(&json_escape(cache_mode.as_str()));
    manifest.push_str(",\"cold_scratch_bytes\":");
    manifest.push_str(&COLD_SCRATCH_FLUSH_BYTES.to_string());
    manifest.push_str(",\"cold_batches_per_round\":");
    manifest.push_str(&cold_batches.to_string());
    manifest.push_str(",\"seed\":");
    manifest.push_str(&seed.to_string());
    manifest.push_str(",\"cases\":[");

    for (idx, c) in cases.iter().enumerate() {
        let tm = parse_trace_module(&c.wasm)?;
        let (exp_name, arity, result_ty) = tm
            .entry_export_signature()
            .ok_or_else(|| CostEvalError::Calibration(format!("no exported func in {}", c.name)))?;
        let wasm_path = dir.join(format!("case_{idx}.wasm"));
        fs::write(&wasm_path, &c.wasm).map_err(|e| CostEvalError::Calibration(e.to_string()))?;

        let mut inp_paths = Vec::with_capacity(c.inputs.len());
        for (j, inp) in c.inputs.iter().enumerate() {
            let p = dir.join(format!("case_{idx}_in_{j}.bin"));
            fs::write(&p, inp).map_err(|e| CostEvalError::Calibration(e.to_string()))?;
            inp_paths.push(p);
        }

        // Build deterministic in-Wasm batch wrappers and minimal dirty-reset metadata:
        // 1. Multi-input pure scalar modules -> `__wrela_batch(ptr, count, reps, scratch_ptr)`
        // 2. Single-input linear-memory modules -> exact minimal dirty span + `__wrela_mem_batch(in_len, reps)`
        let mut batch_wasm_path: Option<PathBuf> = None;
        let mut batch_export: Option<&'static str> = None;
        let mut batch_kind: Option<&'static str> = None;
        let mut batch_count: usize = 0;
        let mut mem_reset = MemResetPlan {
            needs_reset: tm.has_memory(),
            dirty_lo: 0,
            dirty_len: 0,
            all_zero_init: false,
        };

        if !tm.has_memory()
            && arity == 1
            && result_ty == Some(ValType::I32)
            && c.inputs.len() > 1
            && c.inputs.iter().all(|b| b.len() == 4)
        {
            let u32s: Vec<u32> = c
                .inputs
                .iter()
                .map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
                .collect();
            if let Ok(bwasm) = wrap_scalar_batch_wasm(&c.wasm, exp_name, &u32s) {
                let bp = dir.join(format!("case_{idx}_batch.wasm"));
                fs::write(&bp, &bwasm).map_err(|e| CostEvalError::Calibration(e.to_string()))?;
                batch_wasm_path = Some(bp);
                batch_export = Some("__wrela_batch");
                batch_kind = Some("scalar");
                batch_count = u32s.len();
            }
        } else if tm.has_memory()
            && c.inputs.len() == 1
            && arity <= 2
            && matches!(result_ty, None | Some(ValType::I32))
        {
            mem_reset = analyze_mem_dirty_reset(&tm, &c.inputs[0], c.fuel_cap);
            let can_in_wasm_reset = !mem_reset.needs_reset || mem_reset.all_zero_init;
            if can_in_wasm_reset {
                let dlo = if mem_reset.needs_reset {
                    mem_reset.dirty_lo as u32
                } else {
                    0
                };
                let dlen = if mem_reset.needs_reset {
                    mem_reset.dirty_len as u32
                } else {
                    0
                };
                if let Ok(bwasm) = wrap_mem_batch_wasm(
                    &c.wasm,
                    exp_name,
                    arity,
                    result_ty == Some(ValType::I32),
                    dlo,
                    dlen,
                ) {
                    let bp = dir.join(format!("case_{idx}_batch.wasm"));
                    fs::write(&bp, &bwasm)
                        .map_err(|e| CostEvalError::Calibration(e.to_string()))?;
                    batch_wasm_path = Some(bp);
                    batch_export = Some("__wrela_mem_batch");
                    batch_kind = Some("mem");
                    batch_count = 1;
                }
            }
        }

        if idx > 0 {
            manifest.push(',');
        }
        use std::fmt::Write as _;
        let _ = write!(
            manifest,
            "{{\"wasm\":{},\"export\":{},\"arity\":{},\"has_memory\":{},\"iters\":{},\"needs_mem_reset\":{},\"dirty_lo\":{},\"dirty_len\":{}",
            json_escape(&wasm_path.to_string_lossy()),
            json_escape(exp_name),
            arity,
            tm.has_memory(),
            c.native_iters_per_round.max(1),
            mem_reset.needs_reset,
            mem_reset.dirty_lo,
            mem_reset.dirty_len,
        );
        if let (Some(bp), Some(bexp), Some(bkind)) = (batch_wasm_path, batch_export, batch_kind) {
            let _ = write!(
                manifest,
                ",\"batch_wasm\":{},\"batch_export\":{},\"batch_kind\":{},\"batch_count\":{}",
                json_escape(&bp.to_string_lossy()),
                json_escape(bexp),
                json_escape(bkind),
                batch_count,
            );
        }
        manifest.push_str(",\"inputs\":[");
        for (j, p) in inp_paths.iter().enumerate() {
            if j > 0 {
                manifest.push(',');
            }
            manifest.push_str(&json_escape(&p.to_string_lossy()));
        }
        manifest.push_str("]}");
    }
    manifest.push_str("]}");

    let manifest_path = dir.join("manifest.json");
    fs::write(&manifest_path, &manifest).map_err(|e| CostEvalError::Calibration(e.to_string()))?;
    Ok(manifest_path)
}

fn parse_runner_stdout(
    runner_label: &str,
    stdout: &str,
    expected_cases: usize,
) -> Result<Vec<NativeCaseMeasurement>, CostEvalError> {
    let mut parsed = Vec::with_capacity(expected_cases);
    for line in stdout.lines() {
        let Some(rest) = line.strip_prefix("CASE ") else {
            continue;
        };
        let mut parts = rest.split(" | ");
        let iters_str = parts.next().ok_or_else(|| {
            CostEvalError::Calibration(format!("malformed {runner_label} line: {line}"))
        })?;
        let ms_str = parts.next().ok_or_else(|| {
            CostEvalError::Calibration(format!("malformed {runner_label} line: {line}"))
        })?;
        let out_str = parts.next().ok_or_else(|| {
            CostEvalError::Calibration(format!("malformed {runner_label} line: {line}"))
        })?;
        let eff_iters = iters_str
            .trim()
            .parse::<usize>()
            .map_err(|e| CostEvalError::Calibration(format!("parse iters `{iters_str}`: {e}")))?
            .max(1);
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
        parsed.push((ms, outs, eff_iters));
    }
    if parsed.len() != expected_cases {
        return Err(CostEvalError::Calibration(format!(
            "expected {expected_cases} calibration rows from {runner_label}, got {}",
            parsed.len()
        )));
    }
    Ok(parsed)
}

fn run_external_wasmtime_runner(
    runner_path: &Path,
    cases: &[CalibrationCase],
    rounds: usize,
    cache_mode: CacheMode,
    seed: u32,
) -> Result<NativeCalibrationOutput, CostEvalError> {
    let seq = CALIB_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_wasmtime_runner_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| CostEvalError::Calibration(e.to_string()))?;

    let manifest_path = write_calibration_manifest(&dir, cases, rounds, cache_mode, seed)?;
    let output = Command::new(runner_path)
        .arg(&manifest_path)
        .output()
        .map_err(|e| {
            let _ = fs::remove_dir_all(&dir);
            CostEvalError::Calibration(format!(
                "failed to execute wasmtime runner {}: {e}",
                runner_path.display()
            ))
        })?;
    let _ = fs::remove_dir_all(&dir);

    if !output.status.success() {
        return Err(CostEvalError::Calibration(format!(
            "wasmtime runner failed (exit {:?}): {}",
            output.status.code(),
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    let stdout = String::from_utf8(output.stdout).map_err(|e| {
        CostEvalError::Calibration(format!("invalid utf8 from wasmtime runner: {e}"))
    })?;
    let parsed = parse_runner_stdout("wasmtime-cranelift", &stdout, cases.len())?;
    Ok(("wasmtime-cranelift".to_owned(), parsed))
}

fn run_wasmtime_cli_calibration_with_mode(
    cases: &[CalibrationCase],
    rounds: usize,
    cache_mode: CacheMode,
    seed: u32,
) -> Result<Option<NativeCalibrationOutput>, CostEvalError> {
    if !detect_command_exists("wasmtime") {
        return Ok(None);
    }
    // `wasmtime` CLI supports pure scalar narrow modules directly; memory-input modules
    // require the C-API host runner (`WRELA_WASMTIME_RUNNER` / `wrela-wasmtime-runner`).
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

    let mut scratch = if cache_mode == CacheMode::ColdFlush {
        vec![0u8; COLD_SCRATCH_FLUSH_BYTES]
    } else {
        Vec::new()
    };

    let mut round_ms: Vec<Vec<f64>> = vec![Vec::with_capacity(rounds); cases.len()];
    let mut outputs: Vec<Vec<u32>> = vec![Vec::new(); cases.len()];
    let orders = randomized_round_orders(cases.len(), rounds, seed);

    for (r, order) in orders.into_iter().enumerate() {
        for idx in order {
            if cache_mode == CacheMode::ColdFlush {
                let _ = flush_host_caches(&mut scratch, ((r * 31 + idx) & 0xff) as u8);
            }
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
    let combined = round_ms
        .into_iter()
        .zip(outputs)
        .map(|(ms, outs)| (ms, outs, 1usize))
        .collect();
    Ok(Some(("wasmtime".to_owned(), combined)))
}

fn run_node_v8_calibration_with_mode(
    cases: &[CalibrationCase],
    rounds: usize,
    cache_mode: CacheMode,
    seed: u32,
) -> Result<NativeCalibrationOutput, CostEvalError> {
    if !detect_command_exists("node") {
        return Err(CostEvalError::Calibration(
            "`node` not found in PATH for V8 native Wasm calibration".to_owned(),
        ));
    }

    let seq = CALIB_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("wrela_node_calib_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| CostEvalError::Calibration(e.to_string()))?;

    let manifest_path = write_calibration_manifest(&dir, cases, rounds, cache_mode, seed)?;

    let js_script = r#"
const fs = require('fs');
const manifest = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
const coldMode = manifest.cache_mode === 'cold_flush';
const coldScratch = coldMode ? new Uint8Array(manifest.cold_scratch_bytes || (32 * 1024 * 1024)) : null;
const coldScratch32 = coldScratch ? new Int32Array(coldScratch.buffer) : null;
const coldBatches = manifest.cold_batches_per_round || 64;
const coldScalarReps = 16;
const batchNsBuf = coldMode ? new Float64Array(coldBatches) : null;
const floorBuf = new Float64Array(256);
if (coldScratch32) {
  // Fault in distinct physical RAM pages once at startup so subsequent read-only 32 MiB
  // cache-eviction sweeps touch real physical cache lines without dirty writeback stalls.
  for (let off = 0; off < coldScratch32.length; off += 16) {
    coldScratch32[off] = ((off * 2654435761) ^ 0x5a5a5a5a) | 0;
  }
}
const rngState = { s: ((manifest.seed >>> 0) || 1) >>> 0 };

// Separate zero-memory noop module used exclusively in cold_flush mode to pre-warm V8's
// shared signature-specific JS-to-Wasm trampoline and hrtime vDSO after the 32 MiB flush
// without touching any target module's JIT code or linear memory.
const noopWasmBytes = new Uint8Array([
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x18, 0x04, 0x60, 0x00, 0x01, 0x7f,
  0x60, 0x01, 0x7f, 0x01, 0x7f, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f, 0x60, 0x04, 0x7f, 0x7f,
  0x7f, 0x7f, 0x01, 0x7f, 0x03, 0x05, 0x04, 0x00, 0x01, 0x02, 0x03, 0x07, 0x21, 0x04, 0x05,
  0x6e, 0x6f, 0x6f, 0x70, 0x30, 0x00, 0x00, 0x05, 0x6e, 0x6f, 0x6f, 0x70, 0x31, 0x00, 0x01,
  0x05, 0x6e, 0x6f, 0x6f, 0x70, 0x32, 0x00, 0x02, 0x05, 0x6e, 0x6f, 0x6f, 0x70, 0x34, 0x00,
  0x03, 0x0a, 0x15, 0x04, 0x04, 0x00, 0x41, 0x00, 0x0b, 0x04, 0x00, 0x20, 0x00, 0x0b, 0x04,
  0x00, 0x20, 0x00, 0x0b, 0x04, 0x00, 0x20, 0x00, 0x0b
]);
const noopInst = new WebAssembly.Instance(new WebAssembly.Module(noopWasmBytes));
const noop0 = noopInst.exports.noop0;
const noop1 = noopInst.exports.noop1;
const noop2 = noopInst.exports.noop2;
const noop4 = noopInst.exports.noop4;

function rngNext() {
  let x = rngState.s >>> 0;
  x = (x ^ (x << 13)) >>> 0;
  x = (x ^ (x >>> 17)) >>> 0;
  x = (x ^ (x << 5)) >>> 0;
  rngState.s = x;
  return x;
}

function flushL2L3(salt) {
  if (!coldScratch32) return 0;
  let a0 = salt | 0;
  let a1 = (salt + 17) | 0;
  let a2 = (salt + 31) | 0;
  let a3 = (salt + 53) | 0;
  const n = coldScratch32.length;
  let off = 0;
  for (; off + 63 < n; off += 64) {
    a0 = (a0 + coldScratch32[off]) | 0;
    a1 = (a1 + coldScratch32[off + 16]) | 0;
    a2 = (a2 + coldScratch32[off + 32]) | 0;
    a3 = (a3 + coldScratch32[off + 48]) | 0;
  }
  for (; off < n; off += 16) {
    a0 = (a0 + coldScratch32[off]) | 0;
  }
  return (a0 ^ a1 ^ a2 ^ a3) | 0;
}

function coldTrimmedMean(buf, count) {
  const n = count;
  if (n === 0) return 0;
  const view = n === buf.length ? buf : buf.subarray(0, n);
  view.sort();
  const lo = Math.floor((n * 15) / 100);
  const hi = Math.max(lo + 1, Math.floor((n * 50) / 100));
  let sum = 0;
  for (let i = lo; i < hi; i++) sum += view[i];
  return sum / Math.max(1, hi - lo);
}

function iqm(buf, count) {
  const n = count;
  if (n === 0) return 0;
  const view = n === buf.length ? buf : buf.subarray(0, n);
  view.sort();
  const lo = Math.floor(n / 4);
  const hi = n - lo;
  let sum = 0;
  for (let i = lo; i < hi; i++) sum += view[i];
  return sum / Math.max(1, hi - lo);
}

let sink = 0;
for (let i = 0; i < 4000; i++) {
  sink ^= noop0() ^ noop1(i) ^ noop2(0, i) ^ noop4(0, 1, 1, i);
}

function measureFloorTimer() {
  for (let i = 0; i < floorBuf.length; i++) {
    const a = process.hrtime.bigint();
    const b = process.hrtime.bigint();
    floorBuf[i] = Number(b - a);
  }
  return iqm(floorBuf, floorBuf.length);
}

function measureFloorNoop0() {
  for (let i = 0; i < floorBuf.length; i++) {
    const a = process.hrtime.bigint();
    sink ^= noop0();
    const b = process.hrtime.bigint();
    floorBuf[i] = Number(b - a);
  }
  return iqm(floorBuf, floorBuf.length);
}

function measureFloorNoop1() {
  for (let i = 0; i < floorBuf.length; i++) {
    const a = process.hrtime.bigint();
    sink ^= noop1(i);
    const b = process.hrtime.bigint();
    floorBuf[i] = Number(b - a);
  }
  return iqm(floorBuf, floorBuf.length);
}

function measureFloorNoop2() {
  for (let i = 0; i < floorBuf.length; i++) {
    const a = process.hrtime.bigint();
    sink ^= noop2(0, i);
    const b = process.hrtime.bigint();
    floorBuf[i] = Number(b - a);
  }
  return iqm(floorBuf, floorBuf.length);
}

function measureFloorNoop4() {
  for (let i = 0; i < floorBuf.length; i++) {
    const a = process.hrtime.bigint();
    sink ^= noop4(0, 1, 1, i);
    const b = process.hrtime.bigint();
    floorBuf[i] = Number(b - a);
  }
  return iqm(floorBuf, floorBuf.length);
}

let timerFloorNs = 0;
let noopFloor0 = 0;
let noopFloor1 = 0;
let noopFloor2 = 0;
let noopFloor4 = 0;

const prepared = manifest.cases.map((c) => {
  const wasmBytes = fs.readFileSync(c.wasm);
  const mod = new WebAssembly.Module(wasmBytes);
  const inst = new WebAssembly.Instance(mod);
  const fn = inst.exports[c.export];
  const mem = inst.exports.memory || null;
  const memU8 = mem ? new Uint8Array(mem.buffer) : null;
  const initMem = memU8 ? memU8.slice() : null;
  const inputs = c.inputs.map((p) => fs.readFileSync(p));
  const args32 = inputs.map((buf) => (buf.length === 4 ? buf.readInt32LE(0) : 0));
  const preparedMem = (c.has_memory && memU8 && inputs.length === 1) ? initMem.slice() : null;
  if (preparedMem) {
    preparedMem.set(inputs[0], 0);
  }
  const needsMemReset = c.needs_mem_reset !== undefined ? Boolean(c.needs_mem_reset) : Boolean(c.has_memory);
  const dirtyLo = c.dirty_lo || 0;
  const dirtyLen = c.dirty_len || 0;
  const dirtyInitSlice = (preparedMem && dirtyLen > 0) ? preparedMem.slice(dirtyLo, dirtyLo + dirtyLen) : null;

  let batchFn = null;
  let batchKind = c.batch_kind || null;
  let batchCount = c.batch_count || 0;
  let batchMemU8 = null;
  if (c.batch_wasm && c.batch_export) {
    const bmod = new WebAssembly.Module(fs.readFileSync(c.batch_wasm));
    const binst = new WebAssembly.Instance(bmod);
    batchFn = binst.exports[c.batch_export];
    const bmem = binst.exports.memory || null;
    batchMemU8 = bmem ? new Uint8Array(bmem.buffer) : null;
    if (batchKind === 'mem' && batchMemU8 && preparedMem) {
      batchMemU8.set(preparedMem);
    }
  }
  const effIters = coldMode ? coldBatches : c.iters;
  return {
    c,
    fn,
    mem,
    memU8,
    initMem,
    preparedMem,
    needsMemReset,
    dirtyLo,
    dirtyLen,
    dirtyInitSlice,
    batchFn,
    batchKind,
    batchCount,
    batchMemU8,
    inputs,
    args32,
    effIters,
    roundMs: [],
    outputs: [],
  };
});

function prepSingleMemFull(p) {
  if (p.c.has_memory && p.memU8 && p.preparedMem) {
    p.memU8.set(p.preparedMem);
  }
}

function restoreSingleMemDirty(p) {
  if (!p.c.has_memory || !p.memU8 || !p.needsMemReset) return;
  if (p.dirtyInitSlice) {
    p.memU8.set(p.dirtyInitSlice, p.dirtyLo);
  } else if (p.preparedMem) {
    p.memU8.set(p.preparedMem);
  }
}

function runSingleMemPrepared(p, collect) {
  let res;
  if (p.c.arity === 0) res = p.fn();
  else if (p.c.arity === 2) res = p.fn(0, p.inputs[0].length);
  else res = p.fn(p.inputs[0].length);
  if (collect) p.outputs.push(res >>> 0);
  return res | 0;
}

function runOnce(p, collect) {
  let acc = 0;
  for (let i = 0; i < p.inputs.length; i++) {
    let res;
    if (p.c.has_memory && p.memU8) {
      p.memU8.set(p.initMem);
      p.memU8.set(p.inputs[i], 0);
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

function prewarmNoopForCase(p, b) {
  if (p.batchFn && p.batchKind === 'scalar') {
    sink ^= noop4(0, 1, 1, b);
  } else if (p.c.arity === 0) {
    sink ^= noop0();
  } else if (p.c.arity === 2) {
    sink ^= noop2(0, b);
  } else {
    sink ^= noop1(b);
  }
}

function measureCaseFloor(p) {
  if (p.batchFn && p.batchKind === 'scalar') return noopFloor4;
  if (p.c.arity === 0) return noopFloor0;
  if (p.c.arity === 2) return noopFloor2;
  return noopFloor1;
}

function measureColdScalar(p, r, idx, count) {
  const fn = p.batchFn;
  const n = p.batchCount;
  const scratchPtr = n * 4;
  const floor = timerFloorNs;
  for (let b = 0; b < count; b++) {
    sink ^= flushL2L3((r * 31 + idx * 7 + b + 1) & 0xff);
    sink ^= noop4(0, 1, 1, b);
    const t0 = process.hrtime.bigint();
    sink ^= fn(0, n, coldScalarReps, scratchPtr);
    const t1 = process.hrtime.bigint();
    const v = (Number(t1 - t0) - floor) / coldScalarReps;
    batchNsBuf[b] = v > 1 ? v : 1;
  }
  return coldTrimmedMean(batchNsBuf, count);
}

function measureColdSingleMem(p, r, idx, count) {
  const fn = p.fn;
  const arity = p.c.arity;
  const inLen = p.inputs[0].length;
  const floor = timerFloorNs;
  prepSingleMemFull(p);
  for (let b = 0; b < count; b++) {
    restoreSingleMemDirty(p);
    sink ^= flushL2L3((r * 31 + idx * 7 + b + 1) & 0xff);
    if (arity === 0) sink ^= noop0();
    else if (arity === 2) sink ^= noop2(0, b);
    else sink ^= noop1(b);
    const t0 = process.hrtime.bigint();
    if (arity === 0) sink ^= fn();
    else if (arity === 2) sink ^= fn(0, inLen);
    else sink ^= fn(inLen);
    const t1 = process.hrtime.bigint();
    const v = Number(t1 - t0) - floor;
    batchNsBuf[b] = v > 1 ? v : 1;
  }
  return coldTrimmedMean(batchNsBuf, count);
}

function measureColdGeneric(p, r, idx, count) {
  const floor = timerFloorNs;
  for (let b = 0; b < count; b++) {
    sink ^= flushL2L3((r * 31 + idx * 7 + b + 1) & 0xff);
    prewarmNoopForCase(p, b);
    const t0 = process.hrtime.bigint();
    sink ^= runOnce(p, false);
    const t1 = process.hrtime.bigint();
    const v = Number(t1 - t0) - floor;
    batchNsBuf[b] = v > 1 ? v : 1;
  }
  return coldTrimmedMean(batchNsBuf, count);
}

// Parity verification on original unmodified module + thorough TurboFan JIT warmup
for (const p of prepared) {
  sink ^= runOnce(p, true);
  if (p.c.has_memory && p.preparedMem) {
    prepSingleMemFull(p);
  }
  if (p.batchFn && p.batchKind === 'scalar') {
    const burst = Math.max(500, Math.min(2000, p.c.iters));
    for (let k = 0; k < 6; k++) {
      sink ^= p.batchFn(0, p.batchCount, burst, p.batchCount * 4);
    }
  } else if (p.batchFn && p.batchKind === 'mem') {
    if (p.batchMemU8 && p.preparedMem) p.batchMemU8.set(p.preparedMem);
    const burst = Math.max(200, Math.min(600, p.c.iters));
    for (let k = 0; k < 6; k++) {
      sink ^= p.batchFn(p.inputs[0].length, burst);
    }
    // Also warm original single-mem export used by cold_flush
    prepSingleMemFull(p);
    for (let k = 0; k < 600; k++) {
      restoreSingleMemDirty(p);
      sink ^= runSingleMemPrepared(p, false);
    }
  } else {
    const warm = Math.max(200, Math.min(1200, p.c.iters));
    for (let k = 0; k < warm; k++) sink ^= runOnce(p, false);
  }
}

if (coldMode) {
  const preCount = Math.min(24, coldBatches);
  for (let i = 0; i < prepared.length; i++) {
    const p = prepared[i];
    const singleMem = p.c.has_memory && p.memU8 && p.inputs.length === 1;
    if (p.batchFn && p.batchKind === 'scalar') {
      sink ^= measureColdScalar(p, 0, i, preCount) | 0;
    } else if (singleMem) {
      sink ^= measureColdSingleMem(p, 0, i, preCount) | 0;
    } else {
      sink ^= measureColdGeneric(p, 0, i, preCount) | 0;
    }
  }
}

// Measure continuous IQM timer/trampoline floor ONCE after full JIT warmup (zero startup bias,
// zero round-to-round clock-quantum snapping).
for (let w = 0; w < 6; w++) {
  sink ^= measureFloorTimer() | 0;
  if (coldMode) {
    sink ^= (measureFloorNoop0() | 0) ^ (measureFloorNoop1() | 0) ^ (measureFloorNoop2() | 0) ^ (measureFloorNoop4() | 0);
  }
}
timerFloorNs = measureFloorTimer();
if (coldMode) {
  noopFloor0 = measureFloorNoop0();
  noopFloor1 = measureFloorNoop1();
  noopFloor2 = measureFloorNoop2();
  noopFloor4 = measureFloorNoop4();
}

// Counterbalanced randomized interleaved A/B rounds:
// even rounds draw a deterministic Fisher-Yates permutation, odd rounds reverse it.
let lastOrder = prepared.map((_, i) => i);
for (let r = 0; r < manifest.rounds; r++) {
  let indices;
  if (r % 2 === 0) {
    indices = prepared.map((_, i) => i);
    for (let i = indices.length - 1; i > 0; i--) {
      const j = rngNext() % (i + 1);
      const tmp = indices[i];
      indices[i] = indices[j];
      indices[j] = tmp;
    }
    lastOrder = indices.slice();
  } else {
    indices = lastOrder.slice().reverse();
  }
  for (const idx of indices) {
    const p = prepared[idx];
    const singleMem = p.c.has_memory && p.memU8 && p.inputs.length === 1;
    if (coldMode) {
      let iqmNs;
      if (p.batchFn && p.batchKind === 'scalar') {
        iqmNs = measureColdScalar(p, r, idx, coldBatches);
      } else if (singleMem) {
        iqmNs = measureColdSingleMem(p, r, idx, coldBatches);
      } else {
        iqmNs = measureColdGeneric(p, r, idx, coldBatches);
      }
      p.roundMs.push((iqmNs * coldBatches) / 1e6);
    } else if (p.batchFn && p.batchKind === 'scalar') {
      const t0 = process.hrtime.bigint();
      sink ^= p.batchFn(0, p.batchCount, p.c.iters, p.batchCount * 4);
      const t1 = process.hrtime.bigint();
      p.roundMs.push(Math.max(1, Number(t1 - t0) - timerFloorNs) / 1e6);
    } else if (p.batchFn && p.batchKind === 'mem') {
      if (p.batchMemU8 && p.preparedMem) p.batchMemU8.set(p.preparedMem);
      const t0 = process.hrtime.bigint();
      sink ^= p.batchFn(p.inputs[0].length, p.c.iters);
      const t1 = process.hrtime.bigint();
      p.roundMs.push(Math.max(1, Number(t1 - t0) - timerFloorNs) / 1e6);
    } else if (singleMem) {
      prepSingleMemFull(p);
      const t0 = process.hrtime.bigint();
      for (let k = 0; k < p.c.iters; k++) {
        if (p.needsMemReset) restoreSingleMemDirty(p);
        sink ^= runSingleMemPrepared(p, false);
      }
      const t1 = process.hrtime.bigint();
      p.roundMs.push(Math.max(1, Number(t1 - t0) - timerFloorNs) / 1e6);
    } else {
      const t0 = process.hrtime.bigint();
      for (let k = 0; k < p.c.iters; k++) {
        sink ^= runOnce(p, false);
      }
      const t1 = process.hrtime.bigint();
      p.roundMs.push(Math.max(1, Number(t1 - t0) - timerFloorNs) / 1e6);
    }
  }
}

for (const p of prepared) {
  process.stdout.write(
    'CASE ' +
      p.effIters +
      ' | ' +
      p.roundMs.map((v) => v.toFixed(6)).join(',') +
      ' | ' +
      p.outputs.join(',') +
      '\n'
  );
}
if (sink === 0x7fffffff) process.stderr.write('');
"#;

    let script_path = dir.join("calib.js");
    fs::write(&script_path, js_script).map_err(|e| CostEvalError::Calibration(e.to_string()))?;

    // Run V8 with `--no-liftoff` so all Wasm modules compile synchronously to TurboFan
    // with zero background tier-up jitter mid-benchmark; fall back cleanly if unsupported.
    let mut output = Command::new("node")
        .arg("--no-liftoff")
        .arg(&script_path)
        .arg(&manifest_path)
        .output()
        .map_err(|e| {
            let _ = fs::remove_dir_all(&dir);
            CostEvalError::Calibration(format!("failed to execute node: {e}"))
        })?;
    if !output.status.success()
        && String::from_utf8_lossy(&output.stderr).contains("bad option")
    {
        output = Command::new("node")
            .arg(&script_path)
            .arg(&manifest_path)
            .output()
            .map_err(|e| {
                let _ = fs::remove_dir_all(&dir);
                CostEvalError::Calibration(format!("failed to execute node: {e}"))
            })?;
    }

    let _ = fs::remove_dir_all(&dir);

    if !output.status.success() {
        return Err(CostEvalError::Calibration(format!(
            "node calibration failed: {}",
            String::from_utf8_lossy(&output.stderr)
        )));
    }

    let stdout = String::from_utf8(output.stdout)
        .map_err(|e| CostEvalError::Calibration(format!("invalid utf8 from node: {e}")))?;

    let parsed = parse_runner_stdout("node", &stdout, cases.len())?;
    Ok(("node-v8-wasm-jit".to_owned(), parsed))
}

fn dispatch_native_calibration(
    cases: &[CalibrationCase],
    rounds: usize,
    cache_mode: CacheMode,
    jit: CalibrationJit,
    seed: u32,
) -> Result<NativeCalibrationOutput, CostEvalError> {
    match jit {
        CalibrationJit::NodeV8 => run_node_v8_calibration_with_mode(cases, rounds, cache_mode, seed),
        CalibrationJit::Wasmtime => {
            if let Some(runner) = resolve_wasmtime_runner()? {
                return run_external_wasmtime_runner(&runner, cases, rounds, cache_mode, seed);
            }
            if let Some(res) = run_wasmtime_cli_calibration_with_mode(cases, rounds, cache_mode, seed)? {
                return Ok(res);
            }
            Err(CostEvalError::Calibration(
                "requested `--jit wasmtime`, but neither `WRELA_WASMTIME_RUNNER` / `wrela-wasmtime-runner` (required for linear-memory modules) nor scalar-compatible `wasmtime` CLI was found".to_owned(),
            ))
        }
        CalibrationJit::Auto => {
            if let Some(runner) = resolve_wasmtime_runner()? {
                return run_external_wasmtime_runner(&runner, cases, rounds, cache_mode, seed);
            }
            if let Some(res) = run_wasmtime_cli_calibration_with_mode(cases, rounds, cache_mode, seed)? {
                return Ok(res);
            }
            run_node_v8_calibration_with_mode(cases, rounds, cache_mode, seed)
        }
    }
}

fn build_calibration_entry(
    case: &CalibrationCase,
    breakdown: &CostScoreBreakdown,
    det_outcomes: &[VmOutcome],
    round_ms: Vec<f64>,
    native_outs: &[u32],
    eff_iters: usize,
) -> CalibrationEntry {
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

    let (med_ms, min_ms, max_ms, iqr_ms, iqr_ratio_bps) = compute_round_stats(&round_ms);
    let iters = eff_iters.max(1);
    let ns_per_workload = (med_ms * 1e6) / (iters as f64);

    CalibrationEntry {
        name: case.name.clone(),
        family: case.family.clone(),
        code_size_bytes: case.wasm.len(),
        unit_fuel: breakdown.unit_fuel,
        cost_model_score: breakdown.total_cost,
        breakdown: *breakdown,
        native_median_ms: med_ms,
        native_min_ms: min_ms,
        native_max_ms: max_ms,
        native_iqr_ms: iqr_ms,
        iqr_ratio_bps,
        native_ns_per_workload: ns_per_workload,
        native_iters_per_round: iters,
        round_ms,
        parity_errors,
    }
}

fn family_noise_key(
    indices: &[usize],
    entries: &[CalibrationEntry],
    iqr_cutoff_bps: u32,
) -> (usize, usize, u32, u64) {
    let mut parity_errs = 0usize;
    let mut over_cutoff = 0usize;
    let mut max_iqr = 0u32;
    let mut sum_iqr = 0u64;
    for &idx in indices {
        let e = &entries[idx];
        parity_errs = parity_errs.saturating_add(e.parity_errors);
        if e.iqr_ratio_bps > iqr_cutoff_bps {
            over_cutoff += 1;
        }
        max_iqr = max_iqr.max(e.iqr_ratio_bps);
        sum_iqr = sum_iqr.saturating_add(u64::from(e.iqr_ratio_bps));
    }
    (parity_errs, over_cutoff, max_iqr, sum_iqr)
}

/// Runs interleaved randomized A/B native Wasm calibration on the selected JIT (`Auto`, `Wasmtime`,
/// or `NodeV8`) in `CacheMode::Warm` or `CacheMode::ColdFlush`, with optional IQR retry filtering:
/// when any entry in a family exceeds `iqr_cutoff_bps`, retries noisy families up to
/// `max_retries_for_iqr` times and keeps the lowest-IQR valid paired measurement per family.
#[allow(clippy::too_many_arguments)]
pub fn calibrate_cost_model_with_options(
    cases: &[CalibrationCase],
    model: &CostModel,
    rounds: usize,
    cache_mode: CacheMode,
    jit: CalibrationJit,
    cpu_label: Option<&str>,
    max_retries_for_iqr: usize,
    iqr_cutoff_bps: u32,
) -> Result<CalibrationReport, CostEvalError> {
    if cases.is_empty() {
        return Err(CostEvalError::Calibration(
            "calibration suite cannot be empty".to_owned(),
        ));
    }
    let rounds = rounds.max(1);
    let cpu = cpu_label.map_or_else(default_host_cpu_label, str::to_owned);

    let effective_model = model.for_cache_mode(cache_mode);
    let mut det_scored: Vec<(CostScoreBreakdown, Vec<VmOutcome>)> =
        Vec::with_capacity(cases.len());
    let mut family_indices: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (idx, case) in cases.iter().enumerate() {
        let (breakdown, _peak, det_outcomes) =
            score_module_trace(&case.wasm, &case.inputs, case.fuel_cap, &effective_model)?;
        det_scored.push((breakdown, det_outcomes));
        family_indices
            .entry(case.family.clone())
            .or_default()
            .push(idx);
    }

    let (backend, first_results) =
        dispatch_native_calibration(cases, rounds, cache_mode, jit, seed_for_attempt(0, rounds))?;

    let mut entries: Vec<CalibrationEntry> = cases
        .iter()
        .zip(&det_scored)
        .zip(first_results)
        .map(|((case, (breakdown, det_outcomes)), (round_ms, native_outs, eff_iters))| {
            build_calibration_entry(
                case,
                breakdown,
                det_outcomes,
                round_ms,
                &native_outs,
                eff_iters,
            )
        })
        .collect();

    for attempt in 1..=max_retries_for_iqr {
        let noisy_families: Vec<String> = family_indices
            .iter()
            .filter_map(|(fam, idxs)| {
                let needs_retry = idxs.iter().any(|&i| {
                    entries[i].iqr_ratio_bps > iqr_cutoff_bps || entries[i].parity_errors > 0
                });
                if needs_retry {
                    Some(fam.clone())
                } else {
                    None
                }
            })
            .collect();
        if noisy_families.is_empty() {
            break;
        }

        let mut retry_idxs: Vec<usize> = noisy_families
            .iter()
            .flat_map(|fam| family_indices[fam].iter().copied())
            .collect();
        retry_idxs.sort_unstable();
        let retry_cases: Vec<CalibrationCase> =
            retry_idxs.iter().map(|&i| cases[i].clone()).collect();

        let (_retry_backend, retry_results) = dispatch_native_calibration(
            &retry_cases,
            rounds,
            cache_mode,
            jit,
            seed_for_attempt(attempt, rounds),
        )?;

        let mut candidate_entries = entries.clone();
        for (&orig_idx, (round_ms, native_outs, eff_iters)) in
            retry_idxs.iter().zip(retry_results)
        {
            let (ref breakdown, ref det_outcomes) = det_scored[orig_idx];
            candidate_entries[orig_idx] = build_calibration_entry(
                &cases[orig_idx],
                breakdown,
                det_outcomes,
                round_ms,
                &native_outs,
                eff_iters,
            );
        }

        for fam in &noisy_families {
            let idxs = &family_indices[fam];
            let cur_key = family_noise_key(idxs, &entries, iqr_cutoff_bps);
            let cand_key = family_noise_key(idxs, &candidate_entries, iqr_cutoff_bps);
            if cand_key < cur_key {
                for &idx in idxs {
                    entries[idx] = candidate_entries[idx].clone();
                }
            }
        }
    }

    let total_parity_errors: usize = entries.iter().map(|e| e.parity_errors).sum();
    let model_scores: Vec<f64> = entries.iter().map(|e| e.cost_model_score as f64).collect();
    let native_ns: Vec<f64> = entries.iter().map(|e| e.native_ns_per_workload).collect();
    let pearson_r = pearson_correlation(&model_scores, &native_ns);
    let spearman_rho = spearman_rank_correlation(&model_scores, &native_ns);

    Ok(CalibrationReport {
        cpu,
        backend,
        cache_mode,
        cost_model_name: model.name.clone(),
        rounds,
        entries,
        total_parity_errors,
        pearson_r,
        spearman_rho,
    })
}

/// Convenience wrapper for `calibrate_cost_model_with_options` using the host CPU label.
pub fn run_calibration_with_options(
    cases: &[CalibrationCase],
    cost_model: &CostModel,
    rounds: usize,
    cache_mode: CacheMode,
    jit: CalibrationJit,
    max_retries_for_iqr: usize,
    iqr_cutoff_bps: u32,
) -> Result<CalibrationReport, CostEvalError> {
    calibrate_cost_model_with_options(
        cases,
        cost_model,
        rounds,
        cache_mode,
        jit,
        None,
        max_retries_for_iqr,
        iqr_cutoff_bps,
    )
}

/// Runs interleaved native Wasm calibration via Wasmtime (C-API runner or scalar CLI) if available
/// or `node` V8 TurboFan Wasm JIT, in either `CacheMode::Warm` or `CacheMode::ColdFlush`
/// (32 MiB L2/L3 scratch flush between cold iterations), verifies 100% output parity with
/// `holw_core::wasm`, and computes IQR, Pearson, and Spearman rank correlation.
pub fn calibrate_cost_model_native_with_mode(
    cases: &[CalibrationCase],
    model: &CostModel,
    rounds: usize,
    cache_mode: CacheMode,
    cpu_label: Option<&str>,
) -> Result<CalibrationReport, CostEvalError> {
    calibrate_cost_model_with_options(
        cases,
        model,
        rounds,
        cache_mode,
        CalibrationJit::Auto,
        cpu_label,
        0,
        DEFAULT_IQR_CUTOFF_BPS,
    )
}

/// Runs warm-cache interleaved native Wasm calibration via `wasmtime` CLI or `node` V8 Wasm JIT.
pub fn calibrate_cost_model_native(
    cases: &[CalibrationCase],
    model: &CostModel,
    rounds: usize,
) -> Result<CalibrationReport, CostEvalError> {
    calibrate_cost_model_native_with_mode(cases, model, rounds, CacheMode::Warm, None)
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

    /// Emits a `wasm.mem` module with `mem_pages` 64 KiB pages that probes a power-of-two table
    /// (`table_bytes`) `probes` times at `step_bytes` stride: `addr = (i * step_bytes) & (table_bytes - 1)`.
    /// Identical instruction count and `unit_fuel` regardless of `table_bytes`.
    fn emit_working_set_probe_wasm(
        mem_pages: u32,
        table_bytes: i32,
        probes: i32,
        step_bytes: i32,
    ) -> Vec<u8> {
        let mut body = Vec::new();
        // 3 extra i32 locals: 2=i, 3=sum, 4=addr
        body.push(1);
        write_u32_leb(&mut body, 3);
        body.push(0x7f);

        // i = 0; sum = 0; addr = 0;
        body.extend_from_slice(&[0x41, 0x00, 0x21, 0x02]);
        body.extend_from_slice(&[0x41, 0x00, 0x21, 0x03]);
        body.extend_from_slice(&[0x41, 0x00, 0x21, 0x04]);

        // block { loop { if i >= probes br 1; sum += i32.load(addr); addr = (addr + step) & (table_bytes - 1); i += 1; br 0 } }
        body.extend_from_slice(&[0x02, 0x40, 0x03, 0x40]);
        body.extend_from_slice(&[0x20, 0x02, 0x41]);
        write_i32_leb(&mut body, probes);
        body.extend_from_slice(&[0x4f, 0x0d, 0x01]);
        body.extend_from_slice(&[0x20, 0x03, 0x20, 0x04, 0x28, 0x02, 0x00, 0x6a, 0x21, 0x03]);
        body.extend_from_slice(&[0x20, 0x04, 0x41]);
        write_i32_leb(&mut body, step_bytes);
        body.extend_from_slice(&[0x6a, 0x41]);
        write_i32_leb(&mut body, table_bytes - 1);
        body.extend_from_slice(&[0x71, 0x21, 0x04]);
        body.extend_from_slice(&[0x20, 0x02, 0x41, 0x01, 0x6a, 0x21, 0x02]);
        body.extend_from_slice(&[0x0c, 0x00, 0x0b, 0x0b]);
        body.extend_from_slice(&[0x20, 0x03, 0x0b]);

        let mut wasm = b"\0asm\x01\0\0\0".to_vec();
        let type_sec = vec![1, 0x60, 2, 0x7f, 0x7f, 1, 0x7f];
        wasm.push(1);
        write_u32_leb(&mut wasm, type_sec.len() as u32);
        wasm.extend_from_slice(&type_sec);
        wasm.extend_from_slice(&[3, 2, 1, 0]);
        let mut mem_sec = vec![1, 0x01];
        write_u32_leb(&mut mem_sec, mem_pages);
        write_u32_leb(&mut mem_sec, mem_pages);
        wasm.push(5);
        write_u32_leb(&mut wasm, mem_sec.len() as u32);
        wasm.extend_from_slice(&mem_sec);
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
        let mut code_sec = vec![1];
        write_u32_leb(&mut code_sec, body.len() as u32);
        code_sec.extend_from_slice(&body);
        wasm.push(10);
        write_u32_leb(&mut wasm, code_sec.len() as u32);
        wasm.extend_from_slice(&code_sec);
        wasm
    }

    #[test]
    fn expanding_16kib_table_to_1mib_strictly_increases_l1_l2_capacity_miss_cost() {
        let probes = 16_384; // 1 full sweep of 1 MiB at 64B cache-line stride
        let fuel = 1_000_000;
        let inp = [0u8; 64];

        let wasm_16k = emit_working_set_probe_wasm(16, 16 * 1024, probes, 64);
        let wasm_64k = emit_working_set_probe_wasm(16, 64 * 1024, probes, 64);
        let wasm_1m = emit_working_set_probe_wasm(16, 1024 * 1024, probes, 64);

        // Under unit_fuel, all three have identical exact DetVm fuel and zero capacity penalty.
        let unit = CostModel::unit_fuel();
        let u16 = score_module_bytes(&wasm_16k, &inp, fuel, &unit).expect("unit 16k");
        let u64 = score_module_bytes(&wasm_64k, &inp, fuel, &unit).expect("unit 64k");
        let u1m = score_module_bytes(&wasm_1m, &inp, fuel, &unit).expect("unit 1m");
        assert_eq!(u16.breakdown.unit_fuel, u64.breakdown.unit_fuel);
        assert_eq!(u16.breakdown.unit_fuel, u1m.breakdown.unit_fuel);
        assert_eq!(u16.breakdown.capacity_miss_penalty, 0);
        assert_eq!(u64.breakdown.capacity_miss_penalty, 0);
        assert_eq!(u1m.breakdown.capacity_miss_penalty, 0);
        assert_eq!(u16.breakdown.total_cost, u16.fuel_used);
        assert_eq!(u1m.breakdown.total_cost, u1m.fuel_used);

        // Under hardware-weighted CostModels, 16 KiB fits in L1 (0 misses), 64 KiB spills L1
        // only (>0 L1, 0 L2), and 1 MiB spills both L1 and L2 (>0 L1, >0 L2).
        for model in [
            CostModel::throughput_x86(),
            CostModel::memory_locality(),
            CostModel::simd_weighted(),
            CostModel::code_size_constrained(),
        ] {
            let s16 = score_module_bytes(&wasm_16k, &inp, fuel, &model).expect("16k");
            let s64 = score_module_bytes(&wasm_64k, &inp, fuel, &model).expect("64k");
            let s1m = score_module_bytes(&wasm_1m, &inp, fuel, &model).expect("1m");

            assert_eq!(s16.breakdown.working_set_bytes, 16 * 1024);
            assert_eq!(s16.breakdown.l1_capacity_misses, 0);
            assert_eq!(s16.breakdown.l2_capacity_misses, 0);
            assert_eq!(s16.breakdown.capacity_miss_penalty, 0);

            assert_eq!(s64.breakdown.working_set_bytes, 64 * 1024);
            assert!(s64.breakdown.l1_capacity_misses > 0);
            assert_eq!(s64.breakdown.l2_capacity_misses, 0);
            assert!(s64.breakdown.capacity_miss_penalty > 0);

            assert_eq!(s1m.breakdown.working_set_bytes, 1024 * 1024);
            assert_eq!(s1m.breakdown.l1_capacity_misses, 16_384 - 512);
            assert_eq!(s1m.breakdown.l2_capacity_misses, 16_384 - 4_096);
            assert!(
                s1m.breakdown.capacity_miss_penalty > s64.breakdown.capacity_miss_penalty
                    && s64.breakdown.capacity_miss_penalty > s16.breakdown.capacity_miss_penalty,
                "model {} must strictly penalize 16KiB -> 64KiB -> 1MiB capacity misses",
                model.name
            );
            assert!(
                s1m.breakdown.total_cost > s16.breakdown.total_cost,
                "model {} total_cost must strictly increase for 1 MiB vs 16 KiB table",
                model.name
            );
        }
    }

    #[test]
    fn calibrated_band_aggregation_iqr_filter_goodhart_and_manifest_integrity() {
        use super::{
            compute_round_stats, CacheMode, CalibratedErrorBand, CalibrationBandManifest,
            CalibrationEntry, CalibrationReport, CostInterval, CostScoreBreakdown,
            DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS, DEFAULT_IQR_CUTOFF_BPS,
        };

        // 1. CostInterval fixed-point semantics for alpha = 0.25 (2500 bps -> (1+alpha)^2 = 1.5625)
        let band = CalibratedErrorBand::pinned_synthetic("throughput_x86", 2_500);
        let inc = band.interval_for(1_000);
        assert_eq!(inc.lower, 800);
        assert_eq!(inc.upper, 1_250);
        let cand_15pct = band.interval_for(850);
        assert!(!cand_15pct.strictly_dominates_cost(&inc));
        let cand_exact_tie = band.interval_for(640);
        assert_eq!(cand_exact_tie.upper, 800);
        assert!(!cand_exact_tie.strictly_dominates_cost(&inc));
        let cand_above = band.interval_for(625);
        assert!(cand_above.strictly_dominates_cost(&inc));
        assert_eq!(CostInterval::exact(1000).lower, 1000);
        assert_eq!(CostInterval::exact(1000).upper, 1000);

        let mk_entry = |name: &str, family: &str, cost: u64, rounds: Vec<f64>| {
            let (med, min_v, max_v, iqr, iqr_bps) = compute_round_stats(&rounds);
            CalibrationEntry {
                name: name.to_owned(),
                family: family.to_owned(),
                code_size_bytes: 128,
                unit_fuel: cost,
                cost_model_score: cost,
                breakdown: CostScoreBreakdown {
                    total_cost: cost,
                    unit_fuel: cost,
                    ..CostScoreBreakdown::default()
                },
                native_median_ms: med,
                native_min_ms: min_v,
                native_max_ms: max_v,
                native_iqr_ms: iqr,
                iqr_ratio_bps: iqr_bps,
                native_ns_per_workload: med * 1e6,
                native_iters_per_round: 1,
                round_ms: rounds,
                parity_errors: 0,
            }
        };

        // Cell 1 (warm): clean pair with distortion = 1.44 -> alpha = sqrt(1.44) - 1 = 0.20 (2000 bps)
        // plus one noisy entry (IQR > 5%) that would claim huge distortion if NOT discarded!
        let cell1 = CalibrationReport {
            cpu: "c3-intel".to_owned(),
            backend: "wasmtime".to_owned(),
            cache_mode: CacheMode::Warm,
            cost_model_name: "throughput_x86".to_owned(),
            rounds: 7,
            entries: vec![
                mk_entry("seats_ref", "seats", 1_000, vec![10.0; 7]),
                mk_entry("seats_opt", "seats", 500, vec![7.2; 7]), // rate_opt/rate_ref = (7.2/500)/(10/1000) = 1.44 -> alpha=0.20
                mk_entry(
                    "seats_noisy",
                    "seats",
                    500,
                    vec![1.0, 2.0, 5.0, 10.0, 15.0, 18.0, 25.0], // IQR = 13 / 10 = 130% > 5% -> discarded!
                ),
            ],
            total_parity_errors: 0,
            pearson_r: 1.0,
            spearman_rho: 1.0,
        };

        // Cell 2 (cold): clean pair with distortion = 1.5625 -> alpha = sqrt(1.5625) - 1 = 0.25 (2500 bps)
        let cell2 = CalibrationReport {
            cpu: "n1-commodity".to_owned(),
            backend: "node-v8-wasm-jit".to_owned(),
            cache_mode: CacheMode::ColdFlush,
            cost_model_name: "throughput_x86".to_owned(),
            rounds: 7,
            entries: vec![
                mk_entry("store_ref", "store", 2_000, vec![20.0; 7]),
                mk_entry("store_opt", "store", 1_000, vec![15.625; 7]), // distortion = 1.5625 -> alpha = 0.2500 (2500 bps)
            ],
            total_parity_errors: 0,
            pearson_r: 1.0,
            spearman_rho: 1.0,
        };

        let m_ab = CalibrationBandManifest::aggregate(
            &[cell1.clone(), cell2.clone()],
            DEFAULT_IQR_CUTOFF_BPS,
            DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS,
        )
        .expect("aggregate [1, 2]");
        let m_ba = CalibrationBandManifest::aggregate(
            &[cell2, cell1],
            DEFAULT_IQR_CUTOFF_BPS,
            DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS,
        )
        .expect("aggregate [2, 1]");
        assert_eq!(m_ab, m_ba, "aggregation must be deterministic and order-independent");
        assert_eq!(m_ab.alpha_bps, 2_500);
        assert_eq!(m_ab.total_pairs_evaluated, 2);
        assert_eq!(m_ab.discarded_noisy_pairs, 2); // (ref, noisy) and (opt, noisy)
        assert!(!m_ab.has_goodhart_violation());

        // JSON round-trip & snapshot_hash tamper rejection
        let json = m_ab.to_json();
        let parsed = CalibrationBandManifest::from_json(&json).expect("round-trip manifest json");
        assert_eq!(parsed, m_ab);
        let tampered = json.replacen("\"alpha_bps\": 2500", "\"alpha_bps\": 100", 1);
        assert!(
            CalibrationBandManifest::from_json(&tampered).is_err(),
            "tampered alpha_bps must fail snapshot_hash integrity check"
        );

        // Synthetic Goodhart cell: candidate predicted 2.0x faster (1000 -> 500, >50% gain),
        // yet real native time regresses (10.0ms -> 12.0ms)!
        let goodhart_cell = CalibrationReport {
            cpu: "n1-commodity".to_owned(),
            backend: "wasmtime".to_owned(),
            cache_mode: CacheMode::ColdFlush,
            cost_model_name: "throughput_x86".to_owned(),
            rounds: 7,
            entries: vec![
                mk_entry("table_16k", "lookup", 1_000, vec![10.0; 7]),
                mk_entry("table_goodhart", "lookup", 500, vec![12.0; 7]),
            ],
            total_parity_errors: 0,
            pearson_r: -1.0,
            spearman_rho: -1.0,
        };
        let gh_manifest = CalibrationBandManifest::aggregate(
            &[goodhart_cell],
            DEFAULT_IQR_CUTOFF_BPS,
            DEFAULT_GOODHART_MIN_PREDICTED_GAIN_BPS,
        )
        .expect("aggregate goodhart cell");
        assert!(gh_manifest.has_goodhart_violation());
        assert_eq!(gh_manifest.goodhart_violations.len(), 1);
        assert_eq!(gh_manifest.goodhart_violations[0].candidate_name, "table_goodhart");
    }

    #[test]
    fn native_calibration_cold_flush_mode_verifies_zero_parity_errors() {
        use super::{calibrate_cost_model_native_with_mode, CacheMode};

        let cases = default_prog2_calibration_cases().expect("prog2 cases");
        let rep = calibrate_cost_model_native_with_mode(
            &cases[..2],
            &CostModel::throughput_x86(),
            3,
            CacheMode::ColdFlush,
            Some("test-host"),
        )
        .expect("cold flush native calibration");
        assert_eq!(rep.cache_mode, CacheMode::ColdFlush);
        assert_eq!(rep.cpu, "test-host");
        assert_eq!(rep.total_parity_errors, 0);
        assert_eq!(rep.entries.len(), 2);
        for e in &rep.entries {
            assert_eq!(e.parity_errors, 0);
            assert_eq!(e.round_ms.len(), 3);
            assert!(e.native_median_ms > 0.0);
        }
        let roundtrip =
            super::CalibrationReport::from_json(&rep.to_json()).expect("report json roundtrip");
        assert_eq!(roundtrip.cache_mode, CacheMode::ColdFlush);
        assert_eq!(roundtrip.entries.len(), 2);
        for (a, b) in rep.entries.iter().zip(&roundtrip.entries) {
            assert!(a.breakdown.cold_fill_penalty > 0);
            assert_eq!(a.breakdown.cold_fill_penalty, b.breakdown.cold_fill_penalty);
        }
    }

    #[test]
    fn cache_mode_cold_fill_physics_leaves_unit_fuel_exact_and_penalizes_footprint() {
        use super::{score_module_trace, CacheMode};

        let unit_warm = CostModel::unit_fuel();
        let unit_cold = CostModel::unit_fuel().for_cache_mode(CacheMode::ColdFlush);
        let x86_warm = CostModel::throughput_x86();
        let x86_cold = CostModel::throughput_x86().for_cache_mode(CacheMode::ColdFlush);

        // 1. Working-set probes (16 KiB vs 1 MiB)
        let wasm_16k = emit_working_set_probe_wasm(16, 16 * 1024, 4_096, 64);
        let wasm_1m = emit_working_set_probe_wasm(16, 1024 * 1024, 4_096, 64);
        let inp = [0u8; 64];

        let uw = score_module_bytes(&wasm_1m, &inp, 500_000, &unit_warm).expect("uw");
        let uc = score_module_bytes(&wasm_1m, &inp, 500_000, &unit_cold).expect("uc");
        assert_eq!(uc.breakdown.cold_fill_penalty, 0);
        assert_eq!(uc.breakdown.total_cost, uw.fuel_used);
        assert_eq!(uc.breakdown.unit_fuel, uw.fuel_used);

        let w16 = score_module_bytes(&wasm_16k, &inp, 500_000, &x86_warm).expect("w16");
        let c16 = score_module_bytes(&wasm_16k, &inp, 500_000, &x86_cold).expect("c16");
        let c1m = score_module_bytes(&wasm_1m, &inp, 500_000, &x86_cold).expect("c1m");
        assert_eq!(w16.breakdown.cold_fill_penalty, 0);
        assert!(c16.breakdown.cold_fill_penalty > 0);
        assert_eq!(c16.breakdown.unit_fuel, w16.breakdown.unit_fuel);
        assert!(
            c1m.breakdown.cold_fill_penalty > c16.breakdown.cold_fill_penalty,
            "1 MiB working set must incur strictly larger cold_fill_penalty than 16 KiB"
        );
        assert!(c1m.breakdown.total_cost > c16.breakdown.total_cost);

        // 2. Code-size footprint under ColdFlush: prog2_unrolled_sep3 (2652B) > prog2_swar3_fast (1096B)
        let cases = default_prog2_calibration_cases().expect("prog2 cases");
        let unrolled = cases
            .iter()
            .find(|c| c.name == "prog2_unrolled_sep3")
            .expect("unrolled");
        let swar = cases
            .iter()
            .find(|c| c.name == "prog2_swar3_fast")
            .expect("swar");
        let (bd_unr_c, _, _) =
            score_module_trace(&unrolled.wasm, &unrolled.inputs, unrolled.fuel_cap, &x86_cold)
                .expect("unrolled cold");
        let (bd_swar_c, _, _) =
            score_module_trace(&swar.wasm, &swar.inputs, swar.fuel_cap, &x86_cold)
                .expect("swar cold");
        assert!(
            bd_unr_c.cold_fill_penalty > bd_swar_c.cold_fill_penalty,
            "larger code footprint must pay strictly more I-cache cold fill penalty"
        );
    }

    #[test]
    fn throughput_x86_models_const_divisor_strength_reduction_and_jit_licm() {
        // 1. Constant divisor (`i32.const 5; i32.div_u`) vs dynamic divisor (`local.get 0; i32.div_u`)
        let emit_div = |const_rhs: bool| -> Vec<u8> {
            let mut wb = WasmBuilder::with_export("check");
            wb.local_i32s(1);
            wb.local_get(0).i32_const(1).i32_or().local_set(1);
            wb.local_get(0);
            if const_rhs {
                wb.i32_const(5);
            } else {
                wb.local_get(1);
            }
            wb.i32_div_u();
            wb.finish_narrow_verified().expect("div wasm")
        };
        let c_wasm = emit_div(true);
        let d_wasm = emit_div(false);
        let inp = 125u32.to_le_bytes();
        let x86 = CostModel::throughput_x86();
        let unit = CostModel::unit_fuel();

        let cu = score_module_bytes(&c_wasm, &inp, 1_000, &unit).expect("const unit");
        let du = score_module_bytes(&d_wasm, &inp, 1_000, &unit).expect("dyn unit");
        assert_eq!(cu.breakdown.unit_fuel, du.breakdown.unit_fuel);

        let cx = score_module_bytes(&c_wasm, &inp, 1_000, &x86).expect("const x86");
        let dx = score_module_bytes(&d_wasm, &inp, 1_000, &x86).expect("dyn x86");
        assert!(
            cx.breakdown.alu_cost < dx.breakdown.alu_cost,
            "constant divisor strength reduction must be cheaper than dynamic div"
        );

        // 2. Intra-loop LICM on a pure loop-invariant expression (`(arg * 3) + 7`)
        let mut wb = WasmBuilder::with_export("check");
        // locals: 0=arg, 1=i, 2=acc, 3=inv_tmp
        wb.local_i32s(3);
        wb.i32_const(0).local_set(1);
        wb.i32_const(0).local_set(2);
        wb.block_void().loop_void();
        wb.local_get(1).i32_const(64).i32_ge_u().br_if(1);
        wb.local_get(0)
            .i32_const(3)
            .i32_mul()
            .i32_const(7)
            .i32_add()
            .local_set(3);
        wb.local_get(2)
            .local_get(3)
            .i32_add()
            .local_get(1)
            .i32_add()
            .local_set(2);
        wb.local_get(1).i32_const(1).i32_add().local_set(1);
        wb.br(0);
        wb.end().end();
        wb.local_get(2);
        let licm_wasm = wb.finish_narrow_verified().expect("licm wasm");

        let mut no_licm = CostModel::throughput_x86();
        no_licm.model_jit_licm = false;
        let det_mod = parse_det_wasm(&licm_wasm).expect("parse licm");
        let det = eval_module_bytes(&det_mod, &11u32.to_le_bytes(), 100_000);
        let with_licm =
            score_module_bytes(&licm_wasm, &11u32.to_le_bytes(), 100_000, &x86).expect("licm");
        let without_licm = score_module_bytes(&licm_wasm, &11u32.to_le_bytes(), 100_000, &no_licm)
            .expect("no licm");
        let unit_licm =
            score_module_bytes(&licm_wasm, &11u32.to_le_bytes(), 100_000, &unit).expect("unit");

        assert_eq!(with_licm.outcome, det.outcome);
        assert_eq!(with_licm.breakdown.unit_fuel, det.fuel_used);
        assert_eq!(unit_licm.breakdown.total_cost, det.fuel_used);
        assert!(
            with_licm.breakdown.alu_cost < without_licm.breakdown.alu_cost,
            "JIT LICM must reduce loop-invariant ALU cost on iterations >= 1"
        );
    }

    #[test]
    fn in_wasm_batch_wrappers_and_mem_dirty_reset_preserve_exact_det_vm_parity() {
        use holw_core::wasm::{Val, VmOutcome};
        use super::{
            analyze_mem_dirty_reset, parse_trace_module, wrap_mem_batch_wasm,
            wrap_scalar_batch_wasm,
        };

        // 1. Scalar batch wrapper on prog2_swar3_fast (24 inputs)
        let cases = default_prog2_calibration_cases().expect("prog2 cases");
        let swar = cases
            .iter()
            .find(|c| c.name == "prog2_swar3_fast")
            .expect("swar");
        let u32_inputs: Vec<u32> = swar
            .inputs
            .iter()
            .map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
            .collect();
        let det_orig = parse_det_wasm(&swar.wasm).expect("parse orig swar");
        let mut expected_acc = 0u32;
        for _rep in 0..2 {
            for b in &swar.inputs {
                let r = eval_module_bytes(&det_orig, b, CHECKER_FUEL);
                let VmOutcome::Ok(Some(Val::I32(v))) = r.outcome else {
                    panic!("unexpected swar outcome: {:?}", r.outcome);
                };
                expected_acc = expected_acc.rotate_left(1) ^ v;
            }
        }
        let batch_wasm =
            wrap_scalar_batch_wasm(&swar.wasm, "check", &u32_inputs).expect("wrap scalar batch");
        let tm_batch = parse_trace_module(&batch_wasm).expect("parse trace batch");
        let batch_fidx = tm_batch
            .exports
            .iter()
            .find(|e| e.name == "__wrela_batch")
            .expect("export __wrela_batch")
            .index as usize;
        let mut bmem = vec![0u8; 65_536];
        let mut bscore = super::TraceScoringState::new();
        let mut bbd = super::CostScoreBreakdown::default();
        let batch_out = super::run_trace_vm(
            &tm_batch,
            batch_fidx,
            &[
                Val::I32(0),
                Val::I32(u32_inputs.len() as u32),
                Val::I32(2),
                Val::I32((u32_inputs.len() * 4) as u32),
            ],
            None,
            &mut bmem,
            500_000,
            &CostModel::unit_fuel(),
            &mut bscore,
            &mut bbd,
            None,
        )
        .expect("run __wrela_batch");
        assert_eq!(batch_out, Some(Val::I32(expected_acc)));

        // 2. Read-only linear-memory module -> proved needs_reset == false
        let ro_wasm = emit_strided_mem_sum_wasm(16, 4, false);
        let tm_ro = parse_trace_module(&ro_wasm).expect("parse ro");
        let ro_plan = analyze_mem_dirty_reset(&tm_ro, &[1u8; 128], 100_000);
        assert!(!ro_plan.needs_reset);

        // 3. Stateful read-modify-write module touching [4096, 4100) on 1-page memory
        let mut body = vec![0u8]; // 0 extra locals; params: 0=ptr, 1=len
        // v = i32.load(4096) + i32.load(0) + 1; i32.store(4096, v); return v
        body.extend_from_slice(&[0x41]);
        write_i32_leb(&mut body, 4096);
        body.extend_from_slice(&[0x41]);
        write_i32_leb(&mut body, 4096);
        body.extend_from_slice(&[0x28, 0x02, 0x00, 0x41, 0x00, 0x28, 0x02, 0x00, 0x6a, 0x41, 0x01, 0x6a]);
        body.extend_from_slice(&[0x36, 0x02, 0x00, 0x41]);
        write_i32_leb(&mut body, 4096);
        body.extend_from_slice(&[0x28, 0x02, 0x00, 0x0b]);

        let mut rw_wasm = b"\0asm\x01\0\0\0".to_vec();
        rw_wasm.extend_from_slice(&[1, 7, 1, 0x60, 2, 0x7f, 0x7f, 1, 0x7f]);
        rw_wasm.extend_from_slice(&[3, 2, 1, 0]);
        rw_wasm.extend_from_slice(&[5, 4, 1, 0x01, 1, 1]);
        let mut exp_sec = vec![2, 5];
        exp_sec.extend_from_slice(b"check");
        exp_sec.extend_from_slice(&[0x00, 0, 6]);
        exp_sec.extend_from_slice(b"memory");
        exp_sec.extend_from_slice(&[0x02, 0]);
        rw_wasm.push(7);
        write_u32_leb(&mut rw_wasm, exp_sec.len() as u32);
        rw_wasm.extend_from_slice(&exp_sec);
        let mut code_sec = vec![1];
        write_u32_leb(&mut code_sec, body.len() as u32);
        code_sec.extend_from_slice(&body);
        rw_wasm.push(10);
        write_u32_leb(&mut rw_wasm, code_sec.len() as u32);
        rw_wasm.extend_from_slice(&code_sec);

        let inp_rw = 0x1234_5678u32.to_le_bytes();
        let tm_rw = parse_trace_module(&rw_wasm).expect("parse rw");
        let rw_plan = analyze_mem_dirty_reset(&tm_rw, &inp_rw, 100_000);
        assert!(rw_plan.needs_reset);
        assert!(rw_plan.all_zero_init);
        assert_eq!(rw_plan.dirty_lo, 4096);
        assert_eq!(rw_plan.dirty_len, 4);

        let mem_batch = wrap_mem_batch_wasm(
            &rw_wasm,
            "check",
            2,
            true,
            rw_plan.dirty_lo as u32,
            rw_plan.dirty_len as u32,
        )
        .expect("wrap mem batch");
        let tm_mb = parse_trace_module(&mem_batch).expect("parse mem batch");
        let mb_fidx = tm_mb
            .exports
            .iter()
            .find(|e| e.name == "__wrela_mem_batch")
            .expect("export __wrela_mem_batch")
            .index as usize;
        let mut mb_mem = vec![0u8; 65_536];
        let mut mb_score = super::TraceScoringState::new();
        let mut mb_bd = super::CostScoreBreakdown::default();
        let mb_out = super::run_trace_vm(
            &tm_mb,
            mb_fidx,
            &[Val::I32(4), Val::I32(3)],
            Some(&inp_rw),
            &mut mb_mem,
            100_000,
            &CostModel::unit_fuel(),
            &mut mb_score,
            &mut mb_bd,
            None,
        )
        .expect("run __wrela_mem_batch");
        // Each rep returns 0 + 0x1234_5678 + 1 = 0x1234_5679 because [4096..4100) is reset to 0 before each rep
        let mut exp_mb = 0u32;
        for _ in 0..3 {
            exp_mb = exp_mb.rotate_left(1) ^ 0x1234_5679u32;
        }
        assert_eq!(mb_out, Some(Val::I32(exp_mb)));
    }
}
