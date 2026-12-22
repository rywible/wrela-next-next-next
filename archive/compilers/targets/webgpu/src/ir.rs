//! Deterministic integer/fixed-point WebGPU Compute IR, fail-closed
//! `device.limits` checks (`EvFailClosed`), GPU-resident effect operations
//! (`0x30..=0x34`), and canonical Lock 3 §1.3 dual-family digests.

use holw_sdk::v2::{hv2_tagged, Digest128};

/// Canonical Lock 3 §1.2 WebGPU identifiers.
pub const WEBGPU_TARGET_ID: u16 = 0x0007;
pub const WEBGPU_FORMAT_ID: u8 = 5;

/// Canonical Lock 3 §1.3 NUL-terminated domain tags.
pub const TAG_V2_WGSL_MOD: &[u8] = b"WRELA-V2-WGSL-MOD\0";
pub const TAG_V2_CONFORM: &[u8] = b"WRELA-V2-CONFORM\0";
pub const TAG_V2_FAIL_TRACE: &[u8] = b"WRELA-V2-FAIL-TRACE\0";

/// Locked Lock 3 §2.1 WebGPU GPU-resident `EffectReq` tags (`0x30..=0x34`).
pub const EFF_ALLOC_GPU_BUF: u8 = 0x30;
pub const EFF_UPLOAD_BUF: u8 = 0x31;
pub const EFF_SUBMIT_COMPUTE_BATCH: u8 = 0x32;
pub const EFF_PRESENT_TEXTURE: u8 = 0x33;
pub const EFF_READBACK_BUF: u8 = 0x34;

/// Allowed Pareto workgroup sizes (`Lock 3 §4.3.2`).
pub const PARETO_WG_SIZES: [u32; 3] = [64, 128, 256];

/// WebGPU storage buffer usage mask (`STORAGE | COPY_DST | COPY_SRC`).
pub const GPU_USAGE_STORAGE_RW: u32 = 0x8C;
/// WebGPU staging readback usage mask (`COPY_DST | MAP_READ`).
pub const GPU_USAGE_STAGING_READ: u32 = 0x09;

/// Fail-closed error codes matching `specs/targets/webgpu/dispatch.hol` (`0x303A_1030..1035`).
pub const ERR_LIMIT_MAX_WG_SIZE_X: u32 = 0xE1;
pub const ERR_LIMIT_MAX_INVOCATIONS: u32 = 0xE2;
pub const ERR_LIMIT_MAX_WGS_PER_DIM: u32 = 0xE3;
pub const ERR_LIMIT_MAX_STORAGE_BINDING: u32 = 0xE4;
pub const ERR_LIMIT_MAX_BUFFER_SIZE: u32 = 0xE5;
pub const ERR_LIMIT_MAX_WG_STORAGE: u32 = 0xE6;
pub const ERR_LIMIT_UNALIGNED_BUF: u32 = 0xE7;
pub const ERR_LIMIT_INVALID_WG: u32 = 0xE8;

/// `WRELA-V2-WGSL-MOD\0` canonical dual-family digest (`Lock 3 §1.3`).
pub fn wgsl_module_digest(wg_size: u32, bindings_mask: u32, wgsl_source: &str) -> Digest128 {
    let bytes = wgsl_source.as_bytes();
    let mut payload = Vec::with_capacity(12 + bytes.len());
    payload.extend_from_slice(&wg_size.to_le_bytes());
    payload.extend_from_slice(&bindings_mask.to_le_bytes());
    payload.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
    payload.extend_from_slice(bytes);
    hv2_tagged(TAG_V2_WGSL_MOD, &payload)
}

/// `WRELA-V2-CONFORM\0` canonical dual-family conformance transcript digest (`Lock 3 §1.3`).
pub fn webgpu_conformance_digest(n_cases: u32, seed: u64, case_stream: &[u8]) -> Digest128 {
    let mut payload = Vec::with_capacity(14 + case_stream.len());
    payload.extend_from_slice(&WEBGPU_TARGET_ID.to_le_bytes());
    payload.extend_from_slice(&n_cases.to_le_bytes());
    payload.extend_from_slice(&seed.to_le_bytes());
    payload.extend_from_slice(case_stream);
    hv2_tagged(TAG_V2_CONFORM, &payload)
}

/// `WRELA-V2-FAIL-TRACE\0` fail-closed event digest (`Lock 3 §1.3`).
pub fn fail_closed_event_digest(seq: u64, req_tag: u8, err_code: u32, raw_reply: &[u8]) -> Digest128 {
    let mut payload = Vec::with_capacity(20 + raw_reply.len());
    payload.extend_from_slice(&WEBGPU_TARGET_ID.to_le_bytes());
    payload.extend_from_slice(&seq.to_le_bytes());
    payload.push(req_tag);
    payload.push(0u8);
    payload.extend_from_slice(&err_code.to_le_bytes());
    payload.extend_from_slice(&(raw_reply.len() as u32).to_le_bytes());
    payload.extend_from_slice(raw_reply);
    hv2_tagged(TAG_V2_FAIL_TRACE, &payload)
}

/// Structured fail-closed abort (`EvFailClosed`) when a `device.limits` check
/// or boundary invariant fails.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FailClosedEvent {
    pub seq: u64,
    pub req_tag: u8,
    pub err_code: u32,
    pub reason: String,
    pub digest: Digest128,
}

impl FailClosedEvent {
    pub fn new(seq: u64, req_tag: u8, err_code: u32, reason: impl Into<String>) -> Self {
        let reason_str = reason.into();
        let digest = fail_closed_event_digest(seq, req_tag, err_code, reason_str.as_bytes());
        Self {
            seq,
            req_tag,
            err_code,
            reason: reason_str,
            digest,
        }
    }
}

/// WebGPU `device.limits` snapshot checked fail-closed at startup and before every
/// allocation / batch dispatch (`Lock 3 §4.3.2`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DeviceLimits {
    pub max_compute_workgroup_size_x: u32,
    pub max_compute_invocations_per_workgroup: u32,
    pub max_compute_workgroups_per_dimension: u32,
    pub max_storage_buffer_binding_size: u64,
    pub max_buffer_size: u64,
    pub max_compute_workgroup_storage_size: u32,
}

impl DeviceLimits {
    /// Standard WebGPU spec minimum baseline limits (`specs/targets/webgpu/dispatch.hol`).
    pub const fn webgpu_baseline() -> Self {
        Self {
            max_compute_workgroup_size_x: 256,
            max_compute_invocations_per_workgroup: 256,
            max_compute_workgroups_per_dimension: 65_535,
            max_storage_buffer_binding_size: 134_217_728, // 128 MiB
            max_buffer_size: 268_435_456,                 // 256 MiB
            max_compute_workgroup_storage_size: 16_384,   // 16 KiB (>= 1024)
        }
    }
}

/// Computes `num_groups = min(ceil_div(n, wg), limits.max_compute_workgroups_per_dimension)`
/// (returns `0` when `n == 0` so empty dispatches do zero work).
pub fn compute_num_groups(n: u32, wg: u32, limits: &DeviceLimits) -> u32 {
    if n == 0 || wg == 0 {
        return 0;
    }
    let ceil = n.saturating_sub(1) / wg + 1;
    ceil.min(limits.max_compute_workgroups_per_dimension)
}

/// Fail-closed validation of ALL five Lock 3 §4.3.2 `device.limits` bounds
/// (including both `maxStorageBufferBindingSize` and `maxBufferSize`, plus
/// Pareto `WG ∈ {64, 128, 256}` and 4-byte buffer alignment).
pub fn validate_dispatch_limits(
    limits: &DeviceLimits,
    wg: u32,
    num_groups: u32,
    max_binding_bytes: u64,
    max_buf_bytes: u64,
    needs_wg_shared_u32: bool,
) -> Result<(), FailClosedEvent> {
    if !PARETO_WG_SIZES.contains(&wg) {
        return Err(FailClosedEvent::new(
            0,
            EFF_SUBMIT_COMPUTE_BATCH,
            ERR_LIMIT_INVALID_WG,
            format!("workgroup size {wg} not in Pareto set {{64, 128, 256}}"),
        ));
    }
    if max_binding_bytes % 4 != 0 || max_buf_bytes % 4 != 0 {
        return Err(FailClosedEvent::new(
            0,
            EFF_ALLOC_GPU_BUF,
            ERR_LIMIT_UNALIGNED_BUF,
            format!("unaligned buffer size binding={max_binding_bytes} buf={max_buf_bytes}"),
        ));
    }
    if limits.max_compute_workgroup_size_x < wg {
        return Err(FailClosedEvent::new(
            0,
            EFF_SUBMIT_COMPUTE_BATCH,
            ERR_LIMIT_MAX_WG_SIZE_X,
            format!(
                "maxComputeWorkgroupSizeX {} < WG {}",
                limits.max_compute_workgroup_size_x, wg
            ),
        ));
    }
    if limits.max_compute_invocations_per_workgroup < wg {
        return Err(FailClosedEvent::new(
            0,
            EFF_SUBMIT_COMPUTE_BATCH,
            ERR_LIMIT_MAX_INVOCATIONS,
            format!(
                "maxComputeInvocationsPerWorkgroup {} < WG {}",
                limits.max_compute_invocations_per_workgroup, wg
            ),
        ));
    }
    if limits.max_compute_workgroups_per_dimension < num_groups {
        return Err(FailClosedEvent::new(
            0,
            EFF_SUBMIT_COMPUTE_BATCH,
            ERR_LIMIT_MAX_WGS_PER_DIM,
            format!(
                "maxComputeWorkgroupsPerDimension {} < num_groups {}",
                limits.max_compute_workgroups_per_dimension, num_groups
            ),
        ));
    }
    if limits.max_storage_buffer_binding_size < max_binding_bytes {
        return Err(FailClosedEvent::new(
            0,
            EFF_ALLOC_GPU_BUF,
            ERR_LIMIT_MAX_STORAGE_BINDING,
            format!(
                "maxStorageBufferBindingSize {} < required {}",
                limits.max_storage_buffer_binding_size, max_binding_bytes
            ),
        ));
    }
    if limits.max_buffer_size < max_buf_bytes {
        return Err(FailClosedEvent::new(
            0,
            EFF_ALLOC_GPU_BUF,
            ERR_LIMIT_MAX_BUFFER_SIZE,
            format!(
                "maxBufferSize {} < required {}",
                limits.max_buffer_size, max_buf_bytes
            ),
        ));
    }
    if needs_wg_shared_u32 {
        let req_shared = wg.saturating_mul(4);
        if limits.max_compute_workgroup_storage_size < req_shared {
            return Err(FailClosedEvent::new(
                0,
                EFF_SUBMIT_COMPUTE_BATCH,
                ERR_LIMIT_MAX_WG_STORAGE,
                format!(
                    "maxComputeWorkgroupStorageSize {} < WG*4 ({})",
                    limits.max_compute_workgroup_storage_size, req_shared
                ),
            ));
        }
    }
    Ok(())
}

/// Deterministic associative integer monoids over `u32` (zero floats).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MonoidOp {
    AddU32,
    XorU32,
    BitOrU32,
    BitAndU32,
    MinU32,
    MaxU32,
    MulU32,
}

impl MonoidOp {
    pub const fn identity(self) -> u32 {
        match self {
            Self::AddU32 | Self::XorU32 | Self::BitOrU32 | Self::MaxU32 => 0,
            Self::BitAndU32 | Self::MinU32 => u32::MAX,
            Self::MulU32 => 1,
        }
    }

    pub const fn apply(self, a: u32, b: u32) -> u32 {
        match self {
            Self::AddU32 => a.wrapping_add(b),
            Self::XorU32 => a ^ b,
            Self::BitOrU32 => a | b,
            Self::BitAndU32 => a & b,
            Self::MinU32 => {
                if a < b {
                    a
                } else {
                    b
                }
            }
            Self::MaxU32 => {
                if a > b {
                    a
                } else {
                    b
                }
            }
            Self::MulU32 => a.wrapping_mul(b),
        }
    }

    pub fn wgsl_combine(self, a: &str, b: &str) -> String {
        match self {
            Self::AddU32 => format!("(({a}) + ({b}))"),
            Self::XorU32 => format!("(({a}) ^ ({b}))"),
            Self::BitOrU32 => format!("(({a}) | ({b}))"),
            Self::BitAndU32 => format!("(({a}) & ({b}))"),
            Self::MinU32 => format!("select({b}, {a}, ({a}) < ({b}))"),
            Self::MaxU32 => format!("select({b}, {a}, ({a}) > ({b}))"),
            Self::MulU32 => format!("(({a}) * ({b}))"),
        }
    }
}

/// Pure deterministic integer/fixed-point expression AST over `u32` / `i32`
/// (strictly zero `f32`/`f64`/`f16`, zero atomics, zero unbounded loops).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GpuExpr {
    /// Current element value `x` (`u32`).
    Val,
    /// Current logical element index `i` (`u32`).
    Idx,
    /// Constant `u32` immediate.
    ConstU32(u32),
    /// Wrapping `u32` addition.
    Add(Box<GpuExpr>, Box<GpuExpr>),
    /// Wrapping `u32` subtraction.
    Sub(Box<GpuExpr>, Box<GpuExpr>),
    /// Wrapping `u32` multiplication.
    Mul(Box<GpuExpr>, Box<GpuExpr>),
    BitAnd(Box<GpuExpr>, Box<GpuExpr>),
    BitOr(Box<GpuExpr>, Box<GpuExpr>),
    BitXor(Box<GpuExpr>, Box<GpuExpr>),
    /// Shift left with mandatory `& 31u` masking.
    Shl(Box<GpuExpr>, Box<GpuExpr>),
    /// Logical right shift with mandatory `& 31u` masking.
    ShrU(Box<GpuExpr>, Box<GpuExpr>),
    /// Arithmetic signed right shift (`bitcast<u32>(bitcast<i32>(a) >> (b & 31u))`).
    ShrS(Box<GpuExpr>, Box<GpuExpr>),
    /// Unsigned division with mandatory `select(1u, d, d != 0u)` + `trap_flag` guard.
    DivU(Box<GpuExpr>, Box<GpuExpr>),
    /// Unsigned remainder with mandatory `select(1u, d, d != 0u)` + `trap_flag` guard.
    ModU(Box<GpuExpr>, Box<GpuExpr>),
    /// Signed `i32` division with mandatory `d == 0 || (a == i32::MIN && d == -1)` guard.
    DivS(Box<GpuExpr>, Box<GpuExpr>),
    /// Signed `i32` remainder with mandatory `d == 0 || (a == i32::MIN && d == -1)` guard.
    ModS(Box<GpuExpr>, Box<GpuExpr>),
    /// Conditional select (`cond != 0u ? then_e : else_e`).
    Select {
        cond: Box<GpuExpr>,
        then_e: Box<GpuExpr>,
        else_e: Box<GpuExpr>,
    },
    /// Unsigned `<` returning `1u` or `0u`.
    LtU(Box<GpuExpr>, Box<GpuExpr>),
    /// Equality `==` returning `1u` or `0u`.
    Eq(Box<GpuExpr>, Box<GpuExpr>),
}

impl GpuExpr {
    pub fn add(a: Self, b: Self) -> Self {
        Self::Add(Box::new(a), Box::new(b))
    }
    pub fn sub(a: Self, b: Self) -> Self {
        Self::Sub(Box::new(a), Box::new(b))
    }
    pub fn mul(a: Self, b: Self) -> Self {
        Self::Mul(Box::new(a), Box::new(b))
    }
    pub fn bit_and(a: Self, b: Self) -> Self {
        Self::BitAnd(Box::new(a), Box::new(b))
    }
    pub fn bit_or(a: Self, b: Self) -> Self {
        Self::BitOr(Box::new(a), Box::new(b))
    }
    pub fn bit_xor(a: Self, b: Self) -> Self {
        Self::BitXor(Box::new(a), Box::new(b))
    }
    pub fn shl(a: Self, b: Self) -> Self {
        Self::Shl(Box::new(a), Box::new(b))
    }
    pub fn shru(a: Self, b: Self) -> Self {
        Self::ShrU(Box::new(a), Box::new(b))
    }
    pub fn shrs(a: Self, b: Self) -> Self {
        Self::ShrS(Box::new(a), Box::new(b))
    }
    pub fn divu(a: Self, b: Self) -> Self {
        Self::DivU(Box::new(a), Box::new(b))
    }
    pub fn modu(a: Self, b: Self) -> Self {
        Self::ModU(Box::new(a), Box::new(b))
    }
    pub fn divs(a: Self, b: Self) -> Self {
        Self::DivS(Box::new(a), Box::new(b))
    }
    pub fn mods(a: Self, b: Self) -> Self {
        Self::ModS(Box::new(a), Box::new(b))
    }
    pub fn ltu(a: Self, b: Self) -> Self {
        Self::LtU(Box::new(a), Box::new(b))
    }
    pub fn eq_u32(a: Self, b: Self) -> Self {
        Self::Eq(Box::new(a), Box::new(b))
    }
    pub fn select(cond: Self, then_e: Self, else_e: Self) -> Self {
        Self::Select {
            cond: Box::new(cond),
            then_e: Box::new(then_e),
            else_e: Box::new(else_e),
        }
    }

    /// Approximate deterministic integer work units for `CostModel`.
    pub fn work_units(&self) -> u64 {
        match self {
            Self::Val | Self::Idx | Self::ConstU32(_) => 1,
            Self::Add(a, b)
            | Self::Sub(a, b)
            | Self::Mul(a, b)
            | Self::BitAnd(a, b)
            | Self::BitOr(a, b)
            | Self::BitXor(a, b)
            | Self::Shl(a, b)
            | Self::ShrU(a, b)
            | Self::ShrS(a, b)
            | Self::LtU(a, b)
            | Self::Eq(a, b) => 1 + a.work_units() + b.work_units(),
            Self::DivU(a, b) | Self::ModU(a, b) | Self::DivS(a, b) | Self::ModS(a, b) => {
                4 + a.work_units() + b.work_units()
            }
            Self::Select {
                cond,
                then_e,
                else_e,
            } => 2 + cond.work_units() + then_e.work_units() + else_e.work_units(),
        }
    }

    /// Evaluates `self` deterministically on `(val, idx)`, setting `*trap_flag = 1`
    /// on unsigned `/0` or signed `d == 0 || (a == i32::MIN && d == -1)`.
    pub fn eval(&self, val: u32, idx: u32, trap_flag: &mut u32) -> u32 {
        match self {
            Self::Val => val,
            Self::Idx => idx,
            Self::ConstU32(c) => *c,
            Self::Add(a, b) => a.eval(val, idx, trap_flag).wrapping_add(b.eval(val, idx, trap_flag)),
            Self::Sub(a, b) => a.eval(val, idx, trap_flag).wrapping_sub(b.eval(val, idx, trap_flag)),
            Self::Mul(a, b) => a.eval(val, idx, trap_flag).wrapping_mul(b.eval(val, idx, trap_flag)),
            Self::BitAnd(a, b) => a.eval(val, idx, trap_flag) & b.eval(val, idx, trap_flag),
            Self::BitOr(a, b) => a.eval(val, idx, trap_flag) | b.eval(val, idx, trap_flag),
            Self::BitXor(a, b) => a.eval(val, idx, trap_flag) ^ b.eval(val, idx, trap_flag),
            Self::Shl(a, b) => a.eval(val, idx, trap_flag).wrapping_shl(b.eval(val, idx, trap_flag) & 31),
            Self::ShrU(a, b) => a.eval(val, idx, trap_flag).wrapping_shr(b.eval(val, idx, trap_flag) & 31),
            Self::ShrS(a, b) => {
                let sa = a.eval(val, idx, trap_flag) as i32;
                let sh = b.eval(val, idx, trap_flag) & 31;
                (sa.wrapping_shr(sh)) as u32
            }
            Self::DivU(a, b) => {
                let lhs = a.eval(val, idx, trap_flag);
                let rhs = b.eval(val, idx, trap_flag);
                if rhs == 0 {
                    *trap_flag = 1;
                    lhs
                } else {
                    lhs / rhs
                }
            }
            Self::ModU(a, b) => {
                let lhs = a.eval(val, idx, trap_flag);
                let rhs = b.eval(val, idx, trap_flag);
                if rhs == 0 {
                    *trap_flag = 1;
                    0
                } else {
                    lhs % rhs
                }
            }
            Self::DivS(a, b) => {
                let lhs = a.eval(val, idx, trap_flag) as i32;
                let rhs = b.eval(val, idx, trap_flag) as i32;
                if rhs == 0 || (lhs == i32::MIN && rhs == -1) {
                    *trap_flag = 1;
                    lhs as u32
                } else {
                    lhs.wrapping_div(rhs) as u32
                }
            }
            Self::ModS(a, b) => {
                let lhs = a.eval(val, idx, trap_flag) as i32;
                let rhs = b.eval(val, idx, trap_flag) as i32;
                if rhs == 0 || (lhs == i32::MIN && rhs == -1) {
                    *trap_flag = 1;
                    0
                } else {
                    lhs.wrapping_rem(rhs) as u32
                }
            }
            Self::Select {
                cond,
                then_e,
                else_e,
            } => {
                let c = cond.eval(val, idx, trap_flag);
                let t = then_e.eval(val, idx, trap_flag);
                let e = else_e.eval(val, idx, trap_flag);
                if c != 0 {
                    t
                } else {
                    e
                }
            }
            Self::LtU(a, b) => u32::from(a.eval(val, idx, trap_flag) < b.eval(val, idx, trap_flag)),
            Self::Eq(a, b) => u32::from(a.eval(val, idx, trap_flag) == b.eval(val, idx, trap_flag)),
        }
    }
}

/// High-level `DetParVm` compute stage (pre- or post-`par_map_fuse`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DetParStage {
    ParMap {
        name: String,
        src_buf: u32,
        dst_buf: u32,
        len: u32,
        expr: GpuExpr,
    },
    ParMapFused {
        name: String,
        src_buf: u32,
        dst_buf: u32,
        len: u32,
        /// Ordered pipeline stages `[g_0, g_1, ..., g_{k-1}]` executed in ONE kernel pass:
        /// `x := g_{k-1}(...(g_1(g_0(src[i], i), i)...) , i)`.
        stages: Vec<GpuExpr>,
    },
    ParReduce {
        name: String,
        src_buf: u32,
        scratch_buf: u32,
        dst_buf: u32,
        len: u32,
        op: MonoidOp,
    },
    ParScan {
        name: String,
        src_buf: u32,
        block_sums_buf: u32,
        block_prefix_buf: u32,
        dst_buf: u32,
        len: u32,
        op: MonoidOp,
    },
    ParScatterReduce {
        name: String,
        idx_buf: u32,
        val_buf: u32,
        dst_buf: u32,
        n_inputs: u32,
        m_buckets: u32,
        op: MonoidOp,
    },
}

/// Dirty rectangle for `PresentTexture` (`0x33`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DirtyRect {
    pub x: u32,
    pub y: u32,
    pub w: u32,
    pub h: u32,
}

/// Single WGSL compute pass inside a `SubmitComputeBatch` (`0x32`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GpuComputePass {
    pub label: String,
    pub wg_size: u32,
    pub num_groups: u32,
    pub bindings_mask: u32,
    pub wgsl_source: String,
    pub wgsl_digest: Digest128,
    pub pass_work: u64,
    pub stage: DetParStage,
}

/// One of the 5 flat dumb GPU-resident host operations (`Lock 3 §2.1 & §4.3.2`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GpuEffectOp {
    /// `0x30`: Allocate persistent `GPUBuffer` (`STORAGE | COPY_DST | COPY_SRC`).
    AllocGpuBuf {
        buf_id: u32,
        len_bytes: u32,
        usage_mask: u32,
    },
    /// `0x31`: Explicit host->GPU write (`queue.writeBuffer`).
    UploadBuf {
        buf_id: u32,
        dst_off: u32,
        data_u32: Vec<u32>,
    },
    /// `0x32`: Batched multi-pass `CommandEncoder` + GPU barriers + single `queue.submit()`.
    SubmitComputeBatch {
        passes: Vec<GpuComputePass>,
    },
    /// `0x33`: Direct GPU-side `<canvas>` scanout (zero `ReadbackBuf`).
    PresentTexture {
        src_buf_id: u32,
        width: u32,
        height: u32,
        dirty: DirtyRect,
    },
    /// `0x34`: Explicit GPU->CPU staging readback (summaries / checkpoints / diff tests only).
    ReadbackBuf {
        buf_id: u32,
        src_off_words: u32,
        len_words: u32,
    },
}

impl GpuEffectOp {
    pub const fn tag(&self) -> u8 {
        match self {
            Self::AllocGpuBuf { .. } => EFF_ALLOC_GPU_BUF,
            Self::UploadBuf { .. } => EFF_UPLOAD_BUF,
            Self::SubmitComputeBatch { .. } => EFF_SUBMIT_COMPUTE_BATCH,
            Self::PresentTexture { .. } => EFF_PRESENT_TEXTURE,
            Self::ReadbackBuf { .. } => EFF_READBACK_BUF,
        }
    }
}
