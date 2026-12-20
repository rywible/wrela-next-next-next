# Layer-4 Target: WebGPU (`specs/targets/webgpu/`)

**Status:** Placeholder only. No WebGPU/WGSL specification, shader compiler, or GPU launcher is implemented yet.

## Planned boundary

When an opt-in WebGPU compute target is added after Stage 4:

- This directory will hold only the human-audited flat WGSL/WebGPU compute binding tables (built over the `0x07` `DetParVm` combinators and parametric grid-stride dispatch lemmas in `archive/theories/`) and a thin launcher performing startup `device.limits` checks.
- Untrusted kernel lowering and workgroup Pareto selection will live in `archive/` and prove refinement against the audited binding tables checked by `core/`.
- Adding this target will require zero changes to `core/`.
