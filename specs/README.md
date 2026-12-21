# Wrela Audited Specifications (`specs/`)

`specs/` is Category 2 of Wrela's three epistemic zones (`core/`, `specs/`, `archive/`). Every file under `specs/` is human-audited and protected by `.github/CODEOWNERS` and `scripts/check-scope-isolation.sh`.

## Epistemic boundaries

1. **`core/` (Category 1 — immutable logic and replay kernel).** Holds the zero-dependency HOL-W kernel and `DetVm` locked in `docs/tcb.lock`. Failure mode is logical inconsistency (`FALSE`), guarded by machine-checked soundness proofs under `verification/`.
2. **`specs/` (Category 2 — human-audited specifications).** Holds external target ISA/runtime boundaries, kernel-pinned reflection bridge specifications, Layer-2 deployment/activation/risk-budget policy gates, and declarative `.wrela` machine contracts. Definitions admitted from `specs/` must be strictly conservative (`ProofOp::DefConst` and witnessed `ProofOp::DefType`, never new axioms). Failure mode is specification fidelity mismatch with external hardware, runtimes, or human intent.
3. **`archive/` (Category 3 — 100% untrusted producers and derived facts).** Holds provers, optimizers, compilers, discovery engines, checkers, derived `0x07` theories, and the archive catalog. Failure mode is wasted fuel or rejected proofs, never unsoundness.

## Layout

| Directory | Responsibility |
| --- | --- |
| [`targets/`](targets/README.md) | Pay-per-target external ISA and runtime binding tables plus thin host launchers (`wasm/{decode.hol,validate.hol,exec_wasm_op.hol,effect_launcher.c}`, and post-Stage-4 placeholders `arm64/`, `x86_64/`, `webgpu/`). Target-agnostic mathematical derivations (`Bv32`, `Bv64`, `Bv128`, linear memory, `DetParVm`) live in `archive/theories/`; each target in `specs/targets/<isa>/` binds only the audited wire/ABI/opcode mapping onto that `0x07` library plus a dumb bounded syscall loop (`effect_launcher.c`, `<= 80` LOC CompCert C99). |
| [`bridges/`](bridges/src/lib.rs) | Temporary legacy kernel-pinned reflection specifications (`specs-bridges` crate, retired in PR-50). |
| [`policy/`](policy/policy_laws.hol) | Audited Layer-2 activation policy in declarative `0x07` HOL-W ([`policy_laws.hol`](policy/policy_laws.hol), block `0x301A_xxxx`, `ActivateAuthorized = 0x301A0100`) paired with a dumb CompCert-C99 atomic pointer swapper ([`launcher.c`](policy/launcher.c), `<= 150` LOC) and standalone verification suite ([`test_launcher.py`](policy/test_launcher.py)). Legacy Rust `specs-policy` (`Cargo.toml`, `src/`) remains additively until PR-50b Step 3 deletion after archive migration. |
| [`contracts/`](contracts/) | Human-audited declarative `.wrela` machine contracts (`seats`, `store`, `universe`, `history`, `observatory`, `durable_store`, `renderer`, `wrapping_i32`) and legacy `eq_checker.rs`, each paired with a canonical pinned `0x07` `.hol` v2 formula (`specs/contracts/*.hol`, block `0x301B_xxxx`, `v2:sha512+sha3_512` pins). Every declarative contract must pair conservative specifications with both a non-vacuity witness (`∃ x. Spec(x)`) and a non-triviality counterexample test (`∃ y. ¬Spec(y)`). |

## Specification sanity requirements

- **Conservativity.** Specifications in `specs/` never add foundational logic axioms; all concepts enter the CAS through `ProofOp::DefConst` and witnessed `ProofOp::DefType`.
- **Non-vacuity and non-triviality.** Every declarative contract in `specs/contracts/` has automated witness and counterexample coverage proving the contract is neither vacuously unsatisfiable nor trivially tautological.
- **Disjoint write zones.** Once PR-43 enables `scripts/check-scope-isolation.sh`, edits to `specs/` cannot be mixed with edits to `core/`, `archive/`, or `archive/catalog/curated/` in the same PR.
