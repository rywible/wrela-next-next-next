# Wrela Audited Specifications (`specs/`)

`specs/` is Category 2 of Wrela's three epistemic zones (`core/`, `specs/`, `archive/`). Every file under `specs/` is human-audited and protected by `.github/CODEOWNERS` and `scripts/check-scope-isolation.sh`.

## Epistemic boundaries

1. **`core/` (Category 1 — immutable logic and replay kernel).** Holds the zero-dependency HOL-W kernel and `DetVm` locked in `docs/tcb.lock`. Failure mode is logical inconsistency (`FALSE`), guarded by machine-checked soundness proofs under `verification/`.
2. **`specs/` (Category 2 — human-audited specifications).** Holds external target ISA/runtime boundaries, kernel-pinned reflection bridge specifications, Layer-2 deployment/activation/risk-budget policy gates, and declarative `.wrela` machine contracts. Definitions admitted from `specs/` must be strictly conservative (`ProofOp::DefConst` and witnessed `ProofOp::DefType`, never new axioms). Failure mode is specification fidelity mismatch with external hardware, runtimes, or human intent.
3. **`archive/` (Category 3 — 100% untrusted producers and derived facts).** Holds provers, optimizers, compilers, discovery engines, checkers, derived `0x07` theories, and the archive catalog. Failure mode is wasted fuel or rejected proofs, never unsoundness.

## Layout

| Directory | Responsibility |
| --- | --- |
| [`targets/`](targets/README.md) | Pay-per-target external ISA and runtime binding tables plus thin host launchers (`wasm/`, and post-Stage-4 placeholders `arm64/`, `x86_64/`, `webgpu/`). Target-agnostic mathematical derivations (`Bv32`, `Bv64`, `Bv128`, linear memory, `DetParVm`) live in `archive/theories/`; each target in `specs/targets/<isa>/` binds only the audited wire/ABI/opcode mapping onto that `0x07` library. |
| [`bridges/`](bridges/src/lib.rs) | Kernel-pinned reflection specifications (`specs-bridges` crate, depending solely on `holw-core`): `Prov_HOLW` / `WCHK` input packing constants and term builders (`prov_holw.rs`) and canonical `TY_SW_NAT` / `C_SWITCH_ROLLOUT_CLAIM` / `C_SWITCH_GATE_CLAIM` definitions (`rollout.rs`) whose content-addressed hashes are pinned in `core/src/pins.rs`. Derived proofs remain in `archive/theories/`. |
| [`policy/`](policy/src/lib.rs) | Audited Layer-2 deployment, activation, obligation, calibrated error-band, discovery-policy governance gate, and exact dyadic risk-budget rules (`specs-policy` crate). Untrusted search, mining, e-graphs, cost calibration, and Pareto frontiers remain in `archive/policy/`. |
| [`contracts/`](contracts/) | Human-audited declarative `.wrela` machine contracts (`seats.wrela`, `store.wrela`, `universe.wrela`, `history.wrela`, `observatory.wrela`, `durable_store.wrela`, `renderer.wrela`, `wrapping_i32.wrela`) and `eq_checker.rs`. Every declarative contract must pair conservative specifications with both a non-vacuity witness (`∃ x. Spec(x)`) and a non-triviality counterexample test (`∃ y. ¬Spec(y)`). |

## Specification sanity requirements

- **Conservativity.** Specifications in `specs/` never add foundational logic axioms; all concepts enter the CAS through `ProofOp::DefConst` and witnessed `ProofOp::DefType`.
- **Non-vacuity and non-triviality.** Every declarative contract in `specs/contracts/` has automated witness and counterexample coverage proving the contract is neither vacuously unsatisfiable nor trivially tautological.
- **Disjoint write zones.** Once PR-43 enables `scripts/check-scope-isolation.sh`, edits to `specs/` cannot be mixed with edits to `core/`, `archive/`, or `archive/catalog/curated/` in the same PR.
