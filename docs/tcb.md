# Wrela trusted computing base

This reference defines the trusted computing base (TCB) of Wrela at revision `88d05ce` on branch `feat/archive-self-improvement`. A defect in any TCB component can cause Wrela to accept an invalid proof, miscompute a deterministic WebAssembly execution, or activate an uncertified artifact. Components outside the TCB cannot break soundness because `holw-core` verifies their outputs before admission.

Until PR-24 retires Lean, `docs/trust-gap.md` still records the gap between the Lean 4.36 metatheory and `core/`. PR-23 audits every module listed below and records the completed audit results in this document. PR-24 deletes `docs/trust-gap.md` and `metatheory/`, leaving this document as the single TCB reference.

## TCB layers

Wrela splits trust into four layers.

1. **Proof and replay TCB (`core/`).** Determines which theorems, definitions, and WebAssembly evaluations enter the content-addressed store (CAS) ledger.
2. **Host deployment and activation boundary (`archive/policy/src/activate.rs` and `tools/wrela_cli/`).** Reconstructs deployment obligations, checks evidence against replayed entries, and writes the active system pointer. `Core::replay` does not verify `scores.jsonl` activation records by itself.
3. **Platform and toolchain TCB.** Compiles and runs `holw-core` and the host deployment binary.
4. **Optional native execution TCB.** Applies only when an operator runs an admitted `.wasm` module on an external ahead-of-time or just-in-time runtime instead of `DetVm`.

## Layer 1: proof and replay TCB (`core/`)

`holw-core` has zero external crate dependencies and sets `#![forbid(unsafe_code)]` in `core/src/lib.rs` and `core/src/main.rs`. `./scripts/check-core-gate.sh` enforces both rules.

At revision `88d05ce`, `core/src/` contains 3,763 lines across 11 Rust files. Regenerate this inventory with:

```sh
wc -l core/src/*.rs
./scripts/check-core-gate.sh
```

| File | Lines | Responsibility in the TCB |
| --- | ---: | --- |
| `core/src/wasm.rs` | 1,396 | Parses WebAssembly modules (`parse_det_wasm`) and executes deterministic integer and `v128` SIMD bytecode (`eval_export`, `eval_module_bytes`). Enforces `MAX_MEM_PAGES = 64`, `PAGE_SIZE = 65_536`, `MAX_CALL_DEPTH = 256`, `MAX_TABLE_ELEMS = 16_384`, and `MAX_LOCALS = 4096`. |
| `core/src/hol.rs` | 955 | Implements the 10-rule HOL-W kernel (`Kernel::verify_ops`), hash-consed `TypeArena` and `TermArena`, `DefConst`, witnessed `DefType`, `RefThm`, `WasmEval` reflection, and error rollback (`Kernel::rollback`). |
| `core/src/holb.rs` | 432 | Encodes and decodes `.holb` proof objects (`HOLB_MAGIC = b"HOLW"`, `HOLB_VERSION = 1`), computes canonical term serialization (`encode_term_canonical`), and hashes theorem conclusions (`hash_thm_concl`). |
| `core/src/core.rs` | 214 | Owns `Core::admit`, `Core::replay`, `Core::put_wasm`, `ALLOWED_FOUNDATIONAL_AXIOMS` filtering, `Relationship` structural binding checks (`check_rel_binding`), and kernel rebuild on admission error. |
| `core/src/isa.rs` | 165 | Defines deterministic WebAssembly opcode tables (`OpcodeSpec`) and arithmetic logic unit (ALU) decode and evaluation macros. |
| `core/src/relation.rs` | 153 | Defines `ALLOWED_FOUNDATIONAL_AXIOMS`, `Relationship`, `AdmitEntry`, `ScoreRecord`, and JSON line serialization for ledger and score entries. |
| `core/src/wasm_axioms.rs` | 136 | Instantiates the five `WasmAxiomKind` schemas (`DecodeDeterminism`, `FuelMonotonicity`, `OutOfFuelZero`, `AluIdentity`, and `AluStepEval`) over the 14 `SymbolicAluOp` instructions. |
| `core/src/sha256.rs` | 108 | Implements pure-Rust SHA-256 (`sha256`, `to_hex`, `from_hex`) used to authenticate `.wasm` blobs, `.holb` blobs, and theorem conclusion hashes. |
| `core/src/cas.rs` | 98 | Reads and writes content-addressed `.wasm` and `.holb` blobs with hash checks, appends `ledger.jsonl` and `scores.jsonl`, and lists registered modules. |
| `core/src/main.rs` | 77 | Implements the `holw-core` command-line wrapper (`put-wasm`, `admit`, `replay`, `record-score`, `inspect`). |
| `core/src/lib.rs` | 29 | Declares `#![forbid(unsafe_code)]`, exports `core/` modules, and pins `KERNEL_ABI_VERSION = 1`. |

### Trusted logical foundation

`Core::admit` and `Core::replay` accept proofs whose `used_axioms` bitmask is a subset of `ALLOWED_FOUNDATIONAL_AXIOMS` in `core/src/relation.rs`.

- `HOL_ETA` (extensionality of lambda abstractions)
- `HOL_CHOICE` (Hilbert choice operator `CONST_CHOICE`)
- `HOL_INFINITY` (injective non-surjective function on `CONST_IND_TYPE_ID`)
- `WASM_EVAL_REFL` (concrete `ProofOp::WasmEval` reflection of `parse_det_wasm` and `eval_module_bytes`)
- `WASM_SMALL_STEP` (the five `WasmAxiomKind` schemas in `core/src/wasm_axioms.rs`)

The trusted proof language consists of the 15 `ProofOp` variants in `core/src/hol.rs`: `Refl`, `Trans`, `MkComb`, `Abs`, `Beta`, `Assume`, `EqMp`, `DeductAntisym`, `InstType`, `InstTerm`, `DefConst`, `DefType`, `FoundationalAxiom`, `RefThm`, and `WasmEval`.

### Core invariants required for soundness

Every invariant below is a direct requirement on `core/src/`.

1. **No unverified theorem insertion.** Only `Core::admit` and `Core::replay` admit theorems into the ledger, and every admitted theorem has empty hypotheses (`hyps.is_empty()`).
2. **Rollback completeness.** A failing `verify_ops`, `verify_holb`, or `Core::admit` leaves `consts`, `type_arities`, `type_rep_abs`, `thms`, `cached_ty`, `def_rhs`, and disk CAS state free of partial definitions or theorems.
3. **Canonical hash injectivity.** Two distinct closed HOL-W conclusions must not serialize to identical bytes in `encode_term_canonical`, or `RefThm` can conflate distinct theorems.
4. **Definition conservativity.** `DefConst` rejects duplicate IDs, free term variables, and out-of-range type variables. `DefType` rejects duplicate type or constant IDs, open witness hypotheses, non-Boolean predicates, free term variables in the predicate, and out-of-range type variables.
5. **Deterministic WebAssembly semantics.** `parse_det_wasm` and `eval_module_bytes` are total and deterministic on any input byte slice, with exact fuel accounting and zero host panics.
6. **Structural relationship binding.** `check_rel_binding` rejects trivial reflexivity, fuel-zero vacuous equivalence, and mismatched module or spec hashes. `Relationship` tags still do not prove full-domain coverage by themselves, so deployment consumers must inspect the exact theorem conclusion.

## Layer 2: host deployment and activation boundary

`core/` verifies mathematical derivations and `ledger.jsonl`. It does not choose which module runs in production, parse `.wrela` source files, or verify `scores.jsonl` activation logs. Production deployments therefore trust four host components outside `core/`.

| Component | Location | Trust responsibility |
| --- | --- | --- |
| Obligation matcher | `archive/policy/` (expanded in PR-16) | Reconstructs the exact expected theorem conclusion, spec dependencies, module hashes, ABI, and proof scope from the deployment contract. |
| Single activation writer | `archive/policy/src/activate.rs` | Verifies snapshot binding (`snapshot_id`, `archive_root`, `search_cursor`, `remaining_horizon`), migration status, and continuation switch evidence before updating the active system. |
| Activation audit verifier | `archive/policy/src/activate.rs` (`verify_activation_audit_log`) | Replays `ACTIVATION_AUDIT_SPLIT` records from `scores.jsonl` against a replayed `Core` instance. |
| Host orchestrator and `.wrela` elaborator | `tools/wrela_cli/` and `tools/wrela_ir/` | Parses `.wrela` contracts into canonical machine IR and invokes `Core` and `Activator`. Authors audit the elaborated contract through `wrela explain` until elaboration is formally verified. |

A defect in Layer 2 cannot forge a `.holb` proof inside `core/`, but it can cause a deployment to accept a weaker proof scope than intended or activate a stale snapshot.

## Layer 3: platform and toolchain TCB

Sound execution of `holw-core` and the host binary relies on the components below.

- Rust compiler (`rustc`), LLVM code generation, and the Rust standard library (`std`).
- Operating system kernel, process isolation, memory management, and filesystem durability for `CasStore` (`blobs/`, `ledger.jsonl`, and `scores.jsonl`).
- CPU hardware execution of integer and SIMD instructions.
- Build and CI scripts that verify the core gate (`scripts/check-core-gate.sh` and `.github/workflows/ci.yml`).

## Layer 4: optional native execution TCB

`holw-core` executes WebAssembly only through `core/src/wasm.rs` (`DetVm`).

- **Calibration runs are outside the TCB.** Running admitted modules on Wasmtime, Cranelift, or Node.js V8 to calibrate `CostModel` weights produces ranking data only. Calibration runs cannot admit theorems, alter `DetVm` outcomes, or bypass `Core::admit` or `Core::replay`.
- **Optional native deployment expands Layer 4.** If an operator executes an already-admitted `.wasm` module on Wasmtime, Cranelift, or V8 in production for native speed, the deployment execution TCB expands to include that runtime's compiler, SIMD lowering, bounds checks, epoch or fuel enforcement, and host signal handling. High-assurance deployments execute on `DetVm` directly.

## Explicitly outside the TCB

Defects in the components below can cause missed optimizations, failed proof searches, or slow compilation, but cannot forge an invalid theorem in `core/`.

- Optimizers and equality saturation (`tools/wrela_opt/`, moving to `archive/optimizers/` in PR-17).
- Lowerers and compilers (`tools/wrela_lower/`, `archive/compilers/mini_rust_to_wasm/`).
- Proof producers, tactics, and discovery engines (`archive/provers/`, `archive/discovery/`, `archive/sdk/holw_sdk/`, `archive/experiment/`, `archive/submit/`).
- Archive search, Pareto retention, MAP-Elites niches, Levin scheduling, and cost-model scoring (`archive/policy/src/{frontier,miner,search,cost_model,utility,horizon}.rs`).
- Unproved WebAssembly checkers and empirical counterexample filters. A WebAssembly module returning `1` grants zero logical authority without a checked soundness theorem and fragment membership proofs.

## Current TCB audit status and known audit targets

At revision `88d05ce`, Wrela is **unaudited as a standalone Lean-free TCB**. Formal audit execution and remediation are scheduled in PR-23 of [wrela-archive-evolution-plan.md](wrela-archive-evolution-plan.md) before PR-24 retires Lean and deletes `docs/trust-gap.md`.

Specific items already flagged from source inspection of `core/` and `archive/policy/src/activate.rs` for PR-23 to audit and resolve:

1. **Public mutable escape hatches.** `Core::kernel_mut` (`core/src/core.rs:204`) and `Kernel::arena_mut` (`core/src/hol.rs:726`) allow in-process callers to mutate kernel state outside `Core::admit` and `Core::replay`.
2. **`DefType` and `DefConst` edge cases.** Audit `ProofOp::DefType` (`core/src/hol.rs:891-930`) and `ProofOp::DefConst` (`core/src/hol.rs:878-890`) for dangling bound variables, extra unused type variables, witness type variables absent from the predicate, and rollback safety.
3. **`record_def` precision.** `record_def` (`core/src/core.rs:28`) records `c = rhs` from any admitted equality whose left side is a zero-arity constant, even when the theorem did not introduce `c` via `DefConst` or when a `DefConst` occurred mid-proof.
4. **Canonical term encoding and decoder DoS.** Audit `encode_term_canonical` and `decode_holb` (`core/src/holb.rs`) for hash-collision ambiguity across distinct ASTs, stack overflow on deeply nested terms or types, and allocation panics on forged length prefixes.
5. **WebAssembly decoder and VM panic freedom.** Audit `parse_det_wasm` and `eval_module_bytes` (`core/src/wasm.rs`, 1,396 lines) for integer overflow in memory address calculations, bulk `memory.copy` and `memory.fill` fuel charging order versus bounds traps, overlap semantics, signed division `MIN / -1` traps, shift masking, `v128` lane endianness, and panic freedom on arbitrary bytes. Keep the WebAssembly ISA frozen at its integer, bulk-memory, and `v128` subset without adding floats, threads, or garbage collection, and verify one small `no_std` integer-only `wasm32-unknown-unknown` build plus the 4 MiB (`MAX_MEM_PAGES = 64`) memory ceiling before locking `core/src/`.
6. **Pure-Rust SHA-256 verification.** Verify `core/src/sha256.rs` against NIST FIPS 180-4 test vectors and differential fuzzing against an independent SHA-256 implementation.
7. **CAS durability and replay integrity.** `CasStore::append_line` (`core/src/cas.rs:70`) appends to `ledger.jsonl` and `scores.jsonl` without `sync_all` or file locking. Audit partial-line crash recovery and concurrent writer behavior.
8. **Activation log integrity.** Verify that `verify_activation_audit_log` detects tampered, reordered, truncated, or forged `scores.jsonl` activation records.
9. **Core gate hardening and Layer 1 lock.** Extend `scripts/check-core-gate.sh` to enforce zero external dependencies, `#![forbid(unsafe_code)]`, exact `ALLOWED_FOUNDATIONAL_AXIOMS` and 15-variant `ProofOp` checks, and a committed SHA-256 manifest (`docs/tcb.lock`) of `core/src/*.rs` so unapproved edits to Layer 1 fail CI immediately. Add `.github/CODEOWNERS` on `core/`, `scripts/check-core-gate.sh`, `docs/tcb.lock`, and `archive/policy/src/activate.rs`. Keep Layer 2 (`archive/policy/src/activate.rs`) outside the file-hash lock while PR-16, PR-21, and PR-31 evolve it.
