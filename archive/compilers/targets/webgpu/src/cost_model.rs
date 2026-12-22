//! Calibrated PCIe pipeline-stall `CostModel` (Lock 3 §4.3.3, exact integer
//! arithmetic, zero floats) and GPU-resident vs naive execution planner.
//!
//! Exact formulas from `specs/targets/webgpu/dispatch.hol` (`0x303A_1020..1028`):
//! - `cost(AllocGpuBuf(n))        = 10_000  + (n >> 10)`
//! - `cost(UploadBuf(n))          = 250_000 + 8 * n`
//! - `cost(SubmitComputeBatch(P)) = 2_000   + Σ_{p ∈ P} (200 + pass_work(p))`
//! - `cost(PresentTexture(r))     = 1_500`
//! - `cost(ReadbackBuf(n))        = 500_000 + 16 * n`

use crate::ir::GpuEffectOp;
use crate::spec::SpecCostConstants;

/// Exact Lock 3 §4.3.3 integer cost constants.
pub const ALLOC_GPU_BUF_BASE_COST: u64 = 10_000;
pub const PCIE_UPLOAD_STALL_COST: u64 = 250_000;
pub const PCIE_UPLOAD_PER_BYTE_COST: u64 = 8;
pub const SUBMIT_COMPUTE_BATCH_BASE_COST: u64 = 2_000;
pub const SUBMIT_COMPUTE_PASS_BASE_COST: u64 = 200;
pub const PRESENT_TEXTURE_COST: u64 = 1_500;
pub const PCIE_READBACK_STALL_COST: u64 = 500_000;
pub const PCIE_READBACK_PER_BYTE_COST: u64 = 16;

/// Calibrated exact-integer PCIe stall `CostModel` (zero floats).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WebGpuCostModel {
    pub alloc_base: u64,
    pub upload_stall: u64,
    pub upload_per_byte: u64,
    pub submit_batch_base: u64,
    pub submit_pass_base: u64,
    pub present_texture: u64,
    pub readback_stall: u64,
    pub readback_per_byte: u64,
}

impl Default for WebGpuCostModel {
    fn default() -> Self {
        Self::locked_default()
    }
}

impl WebGpuCostModel {
    pub const fn locked_default() -> Self {
        Self {
            alloc_base: ALLOC_GPU_BUF_BASE_COST,
            upload_stall: PCIE_UPLOAD_STALL_COST,
            upload_per_byte: PCIE_UPLOAD_PER_BYTE_COST,
            submit_batch_base: SUBMIT_COMPUTE_BATCH_BASE_COST,
            submit_pass_base: SUBMIT_COMPUTE_PASS_BASE_COST,
            present_texture: PRESENT_TEXTURE_COST,
            readback_stall: PCIE_READBACK_STALL_COST,
            readback_per_byte: PCIE_READBACK_PER_BYTE_COST,
        }
    }

    pub const fn from_spec(c: SpecCostConstants) -> Self {
        Self {
            alloc_base: c.alloc_gpu_buf_base,
            upload_stall: c.pcie_upload_stall,
            upload_per_byte: c.pcie_upload_per_byte,
            submit_batch_base: c.submit_batch_base,
            submit_pass_base: c.submit_pass_base,
            present_texture: c.present_texture,
            readback_stall: c.pcie_readback_stall,
            readback_per_byte: c.pcie_readback_per_byte,
        }
    }

    /// `cost(AllocGpuBuf(n)) = 10_000 + (n >> 10)`
    pub const fn cost_alloc_gpu_buf(&self, len_bytes: u64) -> u64 {
        self.alloc_base.saturating_add(len_bytes >> 10)
    }

    /// `cost(UploadBuf(n)) = 250_000 + 8 * n`
    pub const fn cost_upload_buf(&self, len_bytes: u64) -> u64 {
        self.upload_stall
            .saturating_add(self.upload_per_byte.saturating_mul(len_bytes))
    }

    /// `cost(SubmitComputeBatch(P)) = 2_000 + Σ_{p ∈ P} (200 + pass_work(p))`
    pub fn cost_submit_compute_batch(&self, pass_works: &[u64]) -> u64 {
        let mut total = self.submit_batch_base;
        for &w in pass_works {
            total = total.saturating_add(self.submit_pass_base.saturating_add(w));
        }
        total
    }

    /// `cost(PresentTexture(r)) = 1_500`
    pub const fn cost_present_texture(&self) -> u64 {
        self.present_texture
    }

    /// `cost(ReadbackBuf(n)) = 500_000 + 16 * n`
    pub const fn cost_readback_buf(&self, len_bytes: u64) -> u64 {
        self.readback_stall
            .saturating_add(self.readback_per_byte.saturating_mul(len_bytes))
    }

    /// Exact cost of a single [`GpuEffectOp`].
    pub fn cost_op(&self, op: &GpuEffectOp) -> u64 {
        match op {
            GpuEffectOp::AllocGpuBuf { len_bytes, .. } => {
                self.cost_alloc_gpu_buf(u64::from(*len_bytes))
            }
            GpuEffectOp::UploadBuf { data_u32, .. } => {
                self.cost_upload_buf((data_u32.len() as u64).saturating_mul(4))
            }
            GpuEffectOp::SubmitComputeBatch { passes } => {
                let mut total = self.submit_batch_base;
                for p in passes {
                    total = total.saturating_add(self.submit_pass_base.saturating_add(p.pass_work));
                }
                total
            }
            GpuEffectOp::PresentTexture { .. } => self.cost_present_texture(),
            GpuEffectOp::ReadbackBuf { len_words, .. } => {
                self.cost_readback_buf(u64::from(*len_words).saturating_mul(4))
            }
        }
    }

    /// Exact total integer cost of an entire execution plan.
    pub fn cost_plan(&self, ops: &[GpuEffectOp]) -> u64 {
        ops.iter()
            .fold(0u64, |acc, op| acc.saturating_add(self.cost_op(op)))
    }
}

/// Comparison summary between GPU-resident (`Rep = GpuBuf` + `par_map_fuse` +
/// `SubmitComputeBatch` + `PresentTexture`) vs naive per-tick PCIe ping-pong
/// (`UploadBuf -> Dispatch -> ReadbackBuf`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PlanCostComparison {
    pub gpu_resident_total_cost: u64,
    pub gpu_resident_tick_cost: u64,
    pub naive_pingpong_total_cost: u64,
    pub naive_pingpong_tick_cost: u64,
    /// Floor integer ratio `naive_pingpong_tick_cost / gpu_resident_tick_cost`.
    pub tick_speedup_ratio: u64,
    pub gpu_resident_readbacks: usize,
    pub naive_pingpong_readbacks: usize,
}

impl WebGpuCostModel {
    /// Compares a GPU-resident batched+fused plan against a naive per-tick
    /// `UploadBuf -> Dispatch -> ReadbackBuf` plan over `ticks` ticks.
    pub fn compare_resident_vs_naive(
        &self,
        gpu_resident_ops: &[GpuEffectOp],
        naive_ops: &[GpuEffectOp],
        ticks: u64,
        state_bytes: u64,
        fused_pass_work: u64,
    ) -> PlanCostComparison {
        let gpu_resident_total_cost = self.cost_plan(gpu_resident_ops);
        let naive_pingpong_total_cost = self.cost_plan(naive_ops);
        // Per-tick steady-state costs:
        let gpu_resident_tick_cost = self.cost_submit_compute_batch(&[fused_pass_work])
            .saturating_add(self.cost_present_texture());
        let naive_pingpong_tick_cost = self
            .cost_upload_buf(state_bytes)
            .saturating_add(self.cost_submit_compute_batch(&[fused_pass_work]))
            .saturating_add(self.cost_readback_buf(state_bytes))
            .saturating_add(self.cost_present_texture());
        let tick_speedup_ratio = if gpu_resident_tick_cost == 0 {
            0
        } else {
            naive_pingpong_tick_cost / gpu_resident_tick_cost
        };
        let gpu_resident_readbacks = gpu_resident_ops
            .iter()
            .filter(|op| matches!(op, GpuEffectOp::ReadbackBuf { .. }))
            .count();
        let naive_pingpong_readbacks = naive_ops
            .iter()
            .filter(|op| matches!(op, GpuEffectOp::ReadbackBuf { .. }))
            .count();
        let _ = ticks;
        PlanCostComparison {
            gpu_resident_total_cost,
            gpu_resident_tick_cost,
            naive_pingpong_total_cost,
            naive_pingpong_tick_cost,
            tick_speedup_ratio,
            gpu_resident_readbacks,
            naive_pingpong_readbacks,
        }
    }
}
