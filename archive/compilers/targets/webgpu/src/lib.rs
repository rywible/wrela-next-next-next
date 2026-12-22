#![forbid(unsafe_code)]

//! Stage 6 `PR-66` Step 2 (`wrela-target-webgpu`, `zone = archive-proofs`):
//!
//! Deterministic GPU-resident WebGPU compute backend (`target_id = 0x0007`,
//! `format_id = 5`, `0x303D_5xxx` external IDs):
//! - `spec`: parses and pin-verifies Category-2 `specs/targets/webgpu/dispatch.hol`
//!   (`0x303A_xxxx`).
//! - `ir`: deterministic integer/fixed-point GPU compute IR, fail-closed
//!   `device.limits` checks (`EvFailClosed`), 5 flat GPU-resident host primitives
//!   (`0x30..=0x34`), and canonical `WRELA-V2-WGSL-MOD\0` / `WRELA-V2-CONFORM\0`
//!   dual-family digests.
//! - `cost_model`: calibrated exact-integer PCIe pipeline-stall `CostModel`
//!   (zero floats) strictly preferring `Rep = GpuBuf` + `par_map_fuse` +
//!   `SubmitComputeBatch` + `PresentTexture` over per-tick PCIe ping-pong by `> 250x`.
//! - `emit`: N-stage `par_map_fuse` vertical fusion pass, deterministic zero-float /
//!   zero-atomic WGSL emitter for all 4 `DetParVm` combinators (`par_map`,
//!   `par_reduce`, `par_scan`, `par_scatter_reduce`) + `Universe` + `Renderer`,
//!   static WGSL safety validator, and `naga` CLI validator.
//! - `sim`: CPU `DetParVm` reference + bit-exact WGSL subset workgroup executor
//!   (lockstep `workgroupBarrier()` + grid-stride + `trap_flag`) + `GpuRuntime`.
//! - `theorems`: pure `0x07` `par_map_fuse`, N-stage fusion, `gpu_grid_stride_map_fuse`,
//!   `Rep = GpuBuf` (`abs_gpu_buf`) data-refinement laws, and non-vacuity disproof
//!   admitted live in `Core` and `core/seed/build/holw-seed`.
//! - `k_webgpu_lower`: proved `ChkISA` `WK6C` checker `K_webgpu_lower`
//!   (`target_id = 0x0007`, Lock 1 Rule 5.4 `ctx[0..2]`) registered live in
//!   `core/seed/build/holw-seed`.

pub mod cost_model;
pub mod emit;
pub mod ir;
pub mod k_webgpu_lower;
pub mod sim;
pub mod spec;
pub mod theorems;

pub use cost_model::{
    PlanCostComparison, WebGpuCostModel, ALLOC_GPU_BUF_BASE_COST, PCIE_READBACK_PER_BYTE_COST,
    PCIE_READBACK_STALL_COST, PCIE_UPLOAD_PER_BYTE_COST, PCIE_UPLOAD_STALL_COST,
    PRESENT_TEXTURE_COST, SUBMIT_COMPUTE_BATCH_BASE_COST, SUBMIT_COMPUTE_PASS_BASE_COST,
};
pub use emit::{
    build_universe_renderer_gpu_resident_plan, emit_par_map_wgsl, emit_par_reduce_pass1_wgsl,
    emit_par_reduce_pass2_wgsl, emit_par_scan_pass1_wgsl, emit_par_scan_pass2_wgsl,
    emit_par_scan_pass3_wgsl, emit_par_scatter_reduce_wgsl, fuse_par_maps, lower_stage_to_passes,
    validate_wgsl_subset_static, validate_wgsl_with_naga, EmittedKernelSet, WgslSafetyError,
};
pub use ir::{
    compute_num_groups, fail_closed_event_digest, validate_dispatch_limits,
    webgpu_conformance_digest, wgsl_module_digest, DetParStage, DeviceLimits, DirtyRect,
    FailClosedEvent, GpuComputePass, GpuEffectOp, GpuExpr, MonoidOp, EFF_ALLOC_GPU_BUF,
    EFF_PRESENT_TEXTURE, EFF_READBACK_BUF, EFF_SUBMIT_COMPUTE_BATCH, EFF_UPLOAD_BUF,
    GPU_USAGE_STAGING_READ, GPU_USAGE_STORAGE_RW, PARETO_WG_SIZES, TAG_V2_CONFORM,
    TAG_V2_FAIL_TRACE, TAG_V2_WGSL_MOD, WEBGPU_FORMAT_ID, WEBGPU_TARGET_ID,
};
pub use k_webgpu_lower::{
    encode_wk6c_webgpu_cert, forge_k_webgpu_lower, ForgedKWebGpuLower, WK6C_HEADER_BYTES,
    WK6C_KIND_LOWER_SIM, WK6C_MAGIC_U32, WK6C_MAP_BYTES,
};
pub use sim::{
    cpu_detpar_map, cpu_detpar_map_fused, cpu_detpar_reduce, cpu_detpar_scan,
    cpu_detpar_scatter_reduce, exec_detpar_stage_via_wgsl, exec_wgsl_compute_shader, GpuExecTrace,
    GpuRuntime,
};
pub use spec::{
    load_webgpu_spec, parse_webgpu_dispatch_hol, GpuDispatchOpRow, GpuLimitRow, SpecCostConstants,
    WebGpuSpec, WgslOpRow, WgslTypeRow,
};
pub use theorems::{
    admit_webgpu_theorems, admit_webgpu_theorems_with_bv, admit_webgpu_theorems_with_detpar,
    register_webgpu_theorem_sigs, WebGpuTheoremHashes, C_ABS_GPU_BUF, C_GPU_ALLOC_BUF,
    C_GPU_OPT_MAP, C_GPU_PAR_MAP_VAL, C_GPU_PRESENT_TEX, C_GPU_READBACK_SLICE, C_GPU_SUBMIT_MAP,
    C_GPU_TICK_N, C_GPU_TICK_STEP, C_GPU_UPLOAD_BUF, C_GPU_WORLD_BUFS, C_GPU_WORLD_FRAME,
    C_GPU_WORLD_LENS, C_GPU_WORLD_MK, C_GPU_WORLD_READBACKS,
};
