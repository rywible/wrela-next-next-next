# Category-2 Target Specification: WebGPU Compute (`specs/targets/webgpu/`)

This directory defines Wrela's human-audited **Category-2 WebGPU Compute target boundary** (Stage 6 `PR-66` Step 1): a flat, strictly conservative `.hol` v2 `DefConst` specification ([`dispatch.hol`](dispatch.hol)) binding deterministic integer WGSL compute rules, GPU-resident host dispatch primitives, fail-closed `device.limits` checks, PCIe stall cost constants, and `0x07` `DetParVm` (`0x3015_xxxx`) grid-stride lowering.

## Epistemic Boundary

- **Zero axioms (`DefConst` only):** Every form in [`dispatch.hol`](dispatch.hol) is a closed, binder-consistent, well-typed HOL-W `(def <ext_hex> <arity> <term>)` sealed with a `v2:sha512+sha3_512` canonical `(pin <256hex>)` under `WRELA-V2-HOLFILE\0`.
- **Canonical `.hol` v2 byte-exact format:** Zero inline comments and zero blank lines so `holw_sdk::v2::print_hol_v2_file(&parse_hol_v2(&raw, true)?) == raw` holds byte-for-byte.
- **Disjoint ID block (`0x303A_xxxx`):** Strictly owns `0x303A_0000..=0x303A_1FFF` per Lock 3 (`stage6_locked_abi_spec.md` §1.1, §4.3), directly binding canonical reconciled `0x07` primitives from `archive/theories/` (`Bv32` `0x3013`, `LinMem` `0x3014`, and `DetParVm` `0x3015`) with zero Cargo dependencies from `specs/` to `archive/`.
- **Balanced AST layout:** All tables use pairwise-balanced binary trees (`0x303A_0004..0005`) and chunked byte strings (`0x303A_0006`), keeping maximum AST depth at `18` (`<= 64 << 1024`).
- **Untrusted lowering stays in `archive/`:** WGSL code generation, `0x07` `par_map_fuse` kernel fusion, `Rep = GpuBuf` state refinement, Pareto workgroup tuning, and `CostModel` search live in untrusted `archive/compilers/targets/webgpu/` (`PR-66` Step 2) and prove refinement against this table checked by `core/`.

## [`dispatch.hol`](dispatch.hol) ID Map (`0x303A_xxxx`, `target_id = 0x0007`)

### Part 1: Deterministic Integer WGSL Subset (`0x303A_0000..0x303A_0071`)

| ID range | Name / Group | Contents |
| --- | --- | --- |
| `0x303A_0000..0x303A_000E` | Target metadata & determinism guards | `WEBGPU_TARGET_ID = 0x0007`, `WEBGPU_FORMAT_ID = 5 (WGSL)`, helpers (`GPU_NAT_OF_U16`, `GPU_NAT_OF_U32`, `GPU_TBL_LEAF`, `GPU_TBL_NODE`, `GPU_BYTES_CAT`), domain tag `"WRELA-V2-WGSL-MOD\0"`, `WGSL_SHIFT_MASK_U32 = 31` (`& 31u`), `WGSL_I32_MIN_BITS = 0x80000000`, `WGSL_I32_NEG1_BITS = 0xFFFFFFFF`, `WGSL_DIV_SAFE_FALLBACK = 1` (`select(1u, d, d != 0u)`), and hard ban flags (`zero floats`, `zero racy atomics`, `zero subgroup*/recursion/unbounded loops`). |
| `0x303A_0010..0x303A_0012` | Row constructors | `WGSL_TYPE_ROW`, `WGSL_OP_ROW`, `WGSL_GUARD_ROW`. |
| `0x303A_0020..0x303A_002A`, `0x303A_002F` | WGSL type table (11) | Allowed (`true`): `u32`, `i32`, `bool`, `vec4<u32>`, `array<u32>`, `workgroup<u32>`. Hard-banned (`false`): `f32`, `f64`, `f16`, `atomic<u32>`, `atomic<i32>`. |
| `0x303A_0040..0x303A_0059`, `0x303A_005F` | WGSL op table (26) | 20 deterministic integer/storage/barrier ops (`add`, `sub`, `mul`, `bit_and`, `bit_or`, `bit_xor`, `eq`, `ltu`, `select`; `& 31u`-masked `shl`/`shru`/`shrs`; `select`-guarded `divu`/`modu` and `i32::MIN/-1`-guarded `divs`/`mods` with deterministic `trap_flag`; `LinMem` `buf_load_u32`/`buf_store_u32`; `workgroupBarrier`; `for_bounded`) + 6 hard-banned ops (`atomicAdd`, `atomicMax`, `atomicExchange`, `subgroupAdd`, `float_arith`, `unbounded_loop`). |
| `0x303A_0060..0x303A_0063`, `0x303A_006F` | WGSL guard rules (4) | Explicit guard contracts: `shift_and_31u` (`31`), `select_1u_div0_trap` (`1`, sets `trap_flag`), `select_1i_i32min_neg1_trap` (`1`, sets `trap_flag`), `ban_float_atomic_subgroup`. |
| `0x303A_0070..0x303A_0071` | Direct `0x07` semantic bindings | Typed HOL-W bindings directly pinning canonical `0x3013` `Bv32` operations (`C_BV32_ADD..LTU`) and `0x3014` `LinMem` operations (`C_MEM_LOAD_U32_LE`, `C_MEM_STORE_U32_LE`). |

### Part 2: Flat GPU-Resident Dispatch, `device.limits`, `CostModel`, & `DetParVm` (`0x303A_1000..0x303A_1FFF`)

| ID range | Name / Group | Contents |
| --- | --- | --- |
| `0x303A_1000..0x303A_1002` | Row constructors | `GPU_DISPATCH_OP_ROW`, `GPU_LIMIT_ROW`, `GPU_DETPAR_ROW`. |
| `0x303A_1010..0x303A_1016`, `0x303A_101F` | 5 flat dumb GPU-resident primitives (`0x30..0x34`) | `0x30 AllocGpuBuf` (persistent GPU-resident buffer, `usage = 0x8C = STORAGE \| COPY_DST \| COPY_SRC`), `0x31 UploadBuf` (`queue.writeBuffer`), `0x32 SubmitComputeBatch` (single `CommandEncoder` packing batched compute passes with GPU-side barriers + one `queue.submit()`), `0x33 PresentTexture` (zero-readback GPU->`<canvas>` scanout), `0x34 ReadbackBuf` (explicit staging `usage = 0x09 = COPY_DST \| MAP_READ` + `mapAsync`, summaries/checkpoints/diff-tests only). |
| `0x303A_1020..0x303A_1028` | PCIe stall cost reference constants | Integer `CostModel` calibration: `ALLOC_GPU_BUF_BASE_COST = 10_000`, `PCIE_UPLOAD_STALL_COST = 250_000`, `PCIE_UPLOAD_PER_BYTE_COST = 8`, `SUBMIT_COMPUTE_BATCH_BASE_COST = 2_000`, `SUBMIT_COMPUTE_PASS_BASE_COST = 200`, `PRESENT_TEXTURE_COST = 1_500`, **`PCIE_READBACK_STALL_COST = 500_000`**, `PCIE_READBACK_PER_BYTE_COST = 16`, and `RENDER_60TICK_MAX_READBACKS = 0`. |
| `0x303A_1030..0x303A_1036`, `0x303A_103F` | Fail-closed `device.limits` bounds (6) | Startup checks aborting via `FailClosedExternal` on any violation: `maxComputeWorkgroupSizeX >= 256` (`0xE1`), `maxComputeInvocationsPerWorkgroup >= 256` (`0xE2`), `maxComputeWorkgroupsPerDimension >= 65_535` (`0xE3`), `maxStorageBufferBindingSize >= 134_217_728` (`0xE4`), **`maxBufferSize >= 268_435_456`** (`0xE5`), `maxComputeWorkgroupStorageSize >= 1_024` (`0xE6`), plus 4-byte buffer alignment `GPU_BUF_ALIGN_BYTES = 4`. |
| `0x303A_1040..0x303A_1047`, `0x303A_104F` | Pareto `WG` & `DetParVm` (`0x3015`) lowering | `GPU_PARETO_WG_SIZES = [64, 128, 256]`; zero-atomic lowering rows for `par_map` (1 pass), `par_reduce` (2-pass tree), `par_scan` (3-pass Blelloch), `par_scatter_reduce` (2-pass deterministic bucket gather/reduce); plus direct typed HOL-W bindings to `C_GRID_TO_IDX`/`C_IDX_TO_TID`/`C_IDX_TO_ITER` (`0x3015_0030..0032`), `C_GPU_GRID_STRIDE_MAP`/`C_GPU_GRID_STRIDE_REDUCE` (`0x3015_0033`, `0x3015_0035`), and `C_PAR_MAP..C_PAR_SCATTER_REDUCE` (`0x3015_0004..0007`). |
| `0x303A_1FFF` | `WEBGPU_DISPATCH_SPEC_ROOT` | Balanced root combining all WGSL subset, dispatch, `CostModel`, `device.limits`, Pareto `WG`, and `DetParVm` tables. |
