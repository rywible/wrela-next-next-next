# Layer-4 Target: WebAssembly (`specs/targets/wasm/`)

This directory documents the **Layer-4 external WebAssembly production execution boundary**.

## Separation from Layer 1 (`core/`)

- **Layer 1 (`core/src/wasm.rs`, `core/src/isa.rs`, `core/src/wasm_axioms.rs`):** Internal proof-kernel `DetVm` used exclusively to verify `WasmEval`, `WasmBridge`, `WasmBytes`, `WasmStepRefl`, and `WCHK` derivations during `Core::admit` and `Core::replay`. Zero external dependencies, `#![forbid(unsafe_code)]`, locked in `docs/tcb.lock`.
- **Layer 4 (`specs/targets/wasm/`):** Optional external execution of already-certified `.wasm` modules on ahead-of-time or just-in-time production runtimes (Wasmtime/Cranelift, Node/V8, or browser engines) plus thin host effect runners (`tools/wrela_cli/src/effects_host.rs` for `DurableStore` and `Renderer`).

## Trust obligations when opting into external Wasm execution

1. **Runtime fidelity.** External Wasmtime/V8/browser engines must match the deterministic integer, bulk-memory, and `v128` SIMD semantics of `DetWasm` (validated via out-of-loop differential checks and Stage 4 W3C `.wast` conformance suites).
2. **Host effect runner fidelity.** Thin host effect launchers executing emitted `effect` / `emit` logs (for example, `fsync` ordering in `DurableStore` or framebuffer presentation in `Renderer`) execute outside `core/` and belong to Layer 4 rather than Layer 1.
3. **Out-of-loop calibration.** Multi-silicon Wasmtime and V8 performance calibration (`scripts/calibrate-gcp-batch.sh`, `scripts/wasmtime_calib_runner.c`) is strictly outside Layer 1 and Layer 4 soundness; it only informs Layer-2 cost intervals (`archive/policy/calibration/`).
