# Wrela Audited Specifications (`specs/`)

`specs/` is Category 2 of Wrela's three epistemic zones (`core/`, `specs/`, `archive/`). Every file under `specs/` is human-audited and protected by `.github/CODEOWNERS` and `scripts/check-scope-isolation.sh`.

## Epistemic boundaries

1. **`core/` (Category 1 — immutable logic and replay kernel).** Holds the zero-dependency HOL-W kernel and `DetVm` locked in `docs/tcb.lock`. Failure mode is logical inconsistency (`FALSE`), guarded by machine-checked soundness proofs under `verification/`.
2. **`specs/` (Category 2 — human-audited specifications).** Holds external target ISA/runtime boundaries, kernel-pinned reflection bridge specifications, Layer-2 deployment/activation/risk-budget policy gates, and declarative `.wrela` machine contracts. Definitions admitted from `specs/` must be strictly conservative (`ProofOp::DefConst` and witnessed `ProofOp::DefType`, never new axioms). Failure mode is specification fidelity mismatch with external hardware, runtimes, or human intent.
3. **`archive/` (Category 3 — 100% untrusted producers and derived facts).** Holds provers, optimizers, compilers, discovery engines, checkers, derived `0x07` theories, and the archive catalog. Failure mode is wasted fuel or rejected proofs, never unsoundness.

## Layout

| Directory | Responsibility |
| --- | --- |
| [`targets/`](targets/README.md) | Pay-per-target external ISA and runtime binding tables plus thin host launchers (`wasm/{decode.hol,validate.hol,exec_wasm_op.hol,effect_launcher.c}`, and post-Stage-4 placeholders `arm64/`, `x86_64/`, `webgpu/`). Target-agnostic mathematical derivations (`Bv32`, `Bv64`, `Bv128`, linear memory, `DetParVm`) live in `archive/theories/`; each target in `specs/targets/<isa>/` binds only the audited wire/ABI/opcode mapping onto that `0x07` library plus a dumb bounded syscall loop (`effect_launcher.c`, `<= 80` LOC CompCert C99, appending Lock 2 §4.6 `FailClosedExternal` JSONL records to `$WRELA_FAIL_TRACE_LOG` or `<cas>/fail_closed.jsonl` on faults). |
| [`bridges/`](bridges/src/lib.rs) | Temporary legacy kernel-pinned reflection specifications (`specs-bridges` crate, retired in PR-50). |
| [`policy/`](policy/policy_laws.hol) | Audited Layer-2 activation policy in declarative `0x07` HOL-W ([`policy_laws.hol`](policy/policy_laws.hol), block `0x301A_xxxx`, `ActivateAuthorized = 0x301A0100`) paired with a dumb CompCert-C99 atomic pointer swapper ([`launcher.c`](policy/launcher.c), `<= 150` LOC) and standalone verification suite ([`test_launcher.py`](policy/test_launcher.py)). Legacy Rust `specs-policy` (`Cargo.toml`, `src/`) remains additively until PR-50b Step 3 deletion after archive migration. |
| [`contracts/`](contracts/) | Human-audited declarative `.wrela` machine contracts and pinned `0x07` `.hol` v2 formulas (`v2:sha512+sha3_512` pins): **Stage 4** contracts (`seats`, `store`, `universe`, `history`, `observatory`, `durable_store`, `renderer`, `wrapping_i32`, and legacy `eq_checker.rs` under block `0x301B_xxxx`); and **Stage 5** self-hosted compiler contracts ([`machine_ir.hol`](contracts/machine_ir.hol) `0x3020_xxxx` for `MIR2` structural types, `C_ENCODE_MIR`, `C_CANON_MIR`, 23-tag `C_ELAB_EXPR_TYPE`, and `C_MIR_WF`; [`defaults.hol`](contracts/defaults.hol) `0x3021_xxxx` for all 14 `SafeDefaultsV1` laws, 7/7 relaxable `OverrideSpec` table, monotonic `ProjectDefaults`, and `C_EFFECTIVE_CONTRACT`; [`cnl_grammar.hol`](contracts/cnl_grammar.hol) `0x3022_xxxx` `<= 120` LOC for the LL(1) backticked `T01..T30` Controlled English grammar, 8-level infix precedence, `C_CNL_RENDER`, and `C_CNL_SPEC`; and [`wrela_compiler.wrela`](contracts/wrela_compiler.wrela) / [`wrela_compiler.hol`](contracts/wrela_compiler.hol) `0x3023_xxxx` for the 4-part `WrelaCompiler` spec, 10 `EffectTag`s, part masks, Lock 2 §4.3 write-path policy, `C_MINE_NON_AUTHORITY`, and `C_COMPOSE_LABELS_HONEST`), verified by [`test_stage5_specs.py`](contracts/test_stage5_specs.py). Every declarative contract pairs conservative specifications with non-vacuity witnesses (`∃ x. Spec(x)`) and violating counterexamples (`∃ y. ¬Spec(y)`). |

## Specification sanity requirements

- **Conservativity.** Specifications in `specs/` never add foundational logic axioms; all concepts enter the CAS through `ProofOp::DefConst` and witnessed `ProofOp::DefType`.
- **Non-vacuity and non-triviality.** Every declarative contract in `specs/contracts/` has automated witness and counterexample coverage proving the contract is neither vacuously unsatisfiable nor trivially tautological.
- **Disjoint write zones.** Once PR-43 enables `scripts/check-scope-isolation.sh`, edits to `specs/` cannot be mixed with edits to `core/`, `archive/`, or `archive/catalog/curated/` in the same PR.
