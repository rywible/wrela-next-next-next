# Layer-4 Per-Target Specifications (`specs/targets/`)

`specs/targets/` defines Wrela's explicit **Layer-4 pay-per-target Trusted Computing Base** boundary (hoisted from `tcb-targets/` in Stage 4 PR-42). It separates opt-in audited target ISA specifications and thin production launchers from both Layer 1 (`core/`) and the 100% untrusted `archive/`.

## Boundary principles

1. **Layer 1 (`core/`) stays self-contained.** `core/` owns the immutable HOL-W proof kernel and its internal deterministic `DetVm` (zero external crates, `#![forbid(unsafe_code)]`, locked in `docs/tcb.lock`), because `WasmEval`, `WasmBridge`, `WasmBytes`, `WasmStepRefl`, and `WCHK` are part of proof admission and replay.
2. **Untrusted `archive/` stays 100% untrusted forever.** Compilers, optimizers, provers, discovery policies, target-agnostic `0x07` derived math, and candidate code generators live in `archive/` and can never bypass `core/`.
3. **Pay-per-target Layer-4 opt-in.** Deployments that execute certified artifacts strictly inside `core/`'s internal `DetVm` incur zero Layer-4 TCB. Deployments that run certified artifacts on an external runtime or native hardware opt into only the specific target directory under `specs/targets/<target>/` (its audited flat ISA/ABI binding tables and thin launcher).
4. **Governance.** `/specs/` is protected by `.github/CODEOWNERS` and isolated in CI by `scripts/check-scope-isolation.sh`.

## Targets

| Target directory | Status | Scope |
| --- | --- | --- |
| [`wasm/`](wasm/README.md) | Active Layer-4 boundary | Production external Wasm runtimes (Wasmtime, V8/browser), host effect runners, and Stage 4 flat W3C binding tables, distinct from `core/`'s internal `DetVm`. |
| [`arm64/`](arm64/README.md) | Placeholder (deferred post-Stage-4) | Opt-in ARM64 ISA binding tables and thin native launcher. |
| [`x86_64/`](x86_64/README.md) | Placeholder (deferred post-Stage-4) | Opt-in x86_64 ISA binding tables and thin native launcher. |
| [`webgpu/`](webgpu/README.md) | Placeholder (deferred post-Stage-4) | Opt-in WebGPU/WGSL compute binding tables and launcher. |
