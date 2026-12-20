# Trust gap audit between the Lean 4 metatheory and `holw-core`

This document records every unverified gap between the Lean 4.36.0 metatheory in `metatheory/` and the compiled Rust `holw-core` executable in `core/`. The metatheory proves soundness and consistency of the formalized `HOL-W` core and the narrow `DetWasm` reflection fragment inside Lean. The production verifier is hand-written Rust. Every boundary listed below remains part of the trusted computing base until mechanized or eliminated.

## 1. Lean model vs. Rust source

No proof-carrying extraction, translation validation, or compiler equivalence proof connects `metatheory/Metatheory/*.lean` to `core/src/*.rs`.

- `metatheory/Metatheory/DetWasmRefl.lean` is an independent Lean model of a subset of `core/src/wasm.rs`, `core/src/isa.rs`, and `core/src/wasm_axioms.rs`.
- `metatheory/Metatheory/HolCore.lean` is an independent Lean model of a subset of `core/src/hol.rs` and `core/src/wasm_axioms.rs`.
- The `define_det_wasm_isa!` macro in `core/src/isa.rs` keeps opcode bytes, `AluOp` variants, `ALU_TABLE`, `decode_alu`, and `eval_alu` synchronized inside Rust. That macro is a code-generation convenience inside the Rust crate. It is not a formal proof that `core/src/isa.rs` agrees with `metatheory/Metatheory/DetWasmRefl.lean`.
- A bug in `core/src/wasm.rs`, `core/src/hol.rs`, or `core/src/holb.rs` can break soundness in the compiled Rust binary even when `lake env leanchecker Metatheory` passes.

### Semantic divergence outside the 34-opcode narrow fragment

Lean and Rust agree on the 34-opcode narrow fragment, and they diverge semantically outside it.

- In `metatheory/Metatheory/HolCore.lean` (lines 897 to 904), `semEvalWasm` decodes modules with `decodeNarrowWasm` and evaluates any module outside the 34-opcode narrow fragment to `Trap(BadFunc)`. Likewise, `semDecodeOk` (lines 888 to 895) returns `false` for non-narrow modules, and `Derivable.wasmEval` (line 305) is restricted to modules accepted by `decodeNarrowWasm`.
- In `core/src/hol.rs` (lines 937 to 951), `ProofOp::WasmEval` parses with `parse_det_wasm` and executes `eval_module_bytes`, reflecting any valid integer-only Wasm 1.0 module (`i64`, linear memory, globals, `call`, `call_indirect`, `br_table`, and bulk memory operations).
- For any valid non-narrow module, `HolCore.lean` assigns `Trap(BadFunc)` while Rust `holw-core` derives the module's concrete `VmOutcome`. The Lean soundness theorem therefore does not model `WasmEval` reflection for modules outside the narrow fragment.

### What the 1,000-case differential conformance suite covers and misses

The test suite in `core/tests/metatheory_conformance_tests.rs` runs 1,000 distinct Wasm 1.0 binaries through both `holw_core::wasm::parse_det_wasm` with `eval_module_bytes` and the compiled Lean binary `metatheory/.lake/build/bin/conformance_cli` (`metatheory/Metatheory/ConformanceCli.lean`). Every case checks exact agreement on both `VmOutcome` and `fuel_used`.

Covered by the 1,000-case differential suite:

- All 14 `SymbolicAluOp` instructions across boundary values (`0`, `1`, `2`, `31`, `32`, `33`, `0x7fff_ffff`, `0x8000_0000`, `0xffff_fffe`, `0xffff_ffff`) and deterministic PRNG inputs.
- All 4 trapping 32-bit division and remainder instructions (`i32.div_s`, `i32.div_u`, `i32.rem_s`, `i32.rem_u`), including `DivByZero`, `IntOverflow` at `i32::MIN / -1`, `i32::MIN % -1 == 0`, and signed truncation toward zero.
- Multi-instruction expression DAGs, `local.get`, `local.set`, `local.tee`, zero-initialized locals, `drop`, `select`, `nop`, void return types, custom section skipping, export fallback priority (`check`, `run`, `search`, first function), and entry or stack traps (`BadFunc`, `TypeMismatch`, `StackUnderflow`).
- Structured control flow (`block`, `loop`, `if`, `else`, `if` without `else`, `end`, `br`, `br_if`, `return`, `unreachable`) including value-carrying branches, stack unwinding, nested loops, iterative sums, Euclidean GCD, and Collatz step loops.
- Exact fuel boundaries (`fuel = 0`, `fuel = exact - 1`, `fuel = exact`, `fuel = exact + 100`) across 50 programs, totaling 46,901 executed instructions across 1,000 cases.
- Negative differential checks (`negative_differential_catches_opcode_mutation_and_response_flip`) confirming that mutating one opcode byte (`0x6a` to `0x6b`), shifting `fuel_used` by 1, or shifting an `i32` output by 1 fails the comparator immediately.

Not covered by the 1,000-case differential suite:

- Universal quantification over all possible Wasm binaries, inputs, or fuel budgets. Testing finds counterexamples. It does not prove equivalence for untested inputs.
- Malformed or out-of-subset Wasm decoder error-code equivalence across arbitrary fuzz inputs.
- Any Wasm instruction or section outside the narrow verified fragment in Section 2.
- Differential execution of `core/src/hol.rs` proof steps against `metatheory/Metatheory/HolCore.lean`.

Regenerate the conformance check with:

	cargo test -p holw-core --test metatheory_conformance_tests --release -- --nocapture

## 2. Narrow verified fragment vs. full integer Wasm 1.0 MVP

`metatheory/Metatheory/DetWasmRefl.lean` models 34 instructions (14 total symbolic `i32` ALU ops, 4 trapping `i32` div/rem ops, and 16 control, local, stack, and constant ops) across 5 Wasm sections (custom section skip plus sections 1, 3, 7, and 10). `core/src/wasm.rs` and `core/src/isa.rs` implement the full integer-only Wasm 1.0 MVP plus bulk `memory.copy` and `memory.fill` (66 ALU ops in `core/src/isa.rs` plus control, calls, globals, tables, and linear memory).

| Feature area | Lean `DetWasmRefl.lean` | Rust `core/src/wasm.rs` and `core/src/isa.rs` | Gap status |
| --- | --- | --- | --- |
| Value types | `i32` only | `i32`, `i64` | `i64` unmodeled in Lean |
| Binary sections | 0 (skip), 1 (Type), 3 (Function), 7 (Export), 10 (Code) | 0, 1, 3, 4 (Table), 5 (Memory), 6 (Global), 7, 9 (Element), 10, 11 (Data) | Sections 4, 5, 6, 9, 11 unmodeled in Lean |
| Symbolic `i32` ALU ops | All 14 ops (`i32.eqz`, `eq`, `ne`, `lt_u`, `le_s`, `ge_u`, `add`, `sub`, `mul`, `and`, `or`, `xor`, `shl`, `shr_u`) | All 14 ops in `isa.rs` | Modeled and differentially tested |
| Trapping `i32` div and rem | All 4 ops (`i32.div_s`, `div_u`, `rem_s`, `rem_u`) | All 4 ops in `isa.rs` | Modeled and differentially tested |
| Remaining `i32` ALU ops | None | 14 ops (`lt_s`, `gt_s`, `gt_u`, `le_u`, `ge_s`, `clz`, `ctz`, `popcnt`, `shr_s`, `rotl`, `rotr`, `wrap_i64`, `extend8_s`, `extend16_s`) | Unmodeled in Lean |
| All `i64` ALU ops and `i64.const` | None | 34 `i64` ops in `isa.rs` plus `i64.const` | Unmodeled in Lean |
| Local and stack ops | `local.get`, `local.set`, `local.tee`, `drop`, `select`, `i32.const` | Same plus `i64` support | `i32` modeled and tested |
| Structured control flow | `unreachable`, `nop`, `block`, `loop`, `if`, `else`, `end`, `br`, `br_if`, `return` | Same plus `br_table` | `br_table` unmodeled in Lean |
| Function calls | None (single entry function) | `call`, `call_indirect`, call frame stack (`MAX_CALL_DEPTH = 256`), funcref table | Unmodeled in Lean |
| Globals | None | Immutable and mutable `global.get`, `global.set`, constant init expressions | Unmodeled in Lean |
| Linear memory | None (`has_memory = false`) | 12 load ops, 7 store ops, `memory.size`, `memory.grow` (`MAX_MEM_PAGES = 64`), `memory.copy`, `memory.fill` with bulk fuel charging, data segments | Unmodeled in Lean |
| `eval_module_bytes` entry ABI | 0-arg or 4-byte LE `i32` arg | Same when `!has_memory`, plus memory input copy and `(ptr, len)` ABI when `has_memory` | Memory ABI unmodeled in Lean |

`fuel_monotonicity` in `DetWasmRefl.lean` covers the 1-fuel-per-instruction single-step VM. Rust's `memory.copy` and `memory.fill` charge bulk fuel (`charge_bulk_fuel`) proportional to byte count `n` inside one instruction step. Bulk fuel monotonicity is not yet covered by `DetWasmRefl.lean`.

## 3. HOL extensions and runtime components not yet mechanized in `HolCore.lean`

`metatheory/Metatheory/HolCore.lean` mechanizes the 10 HOL Light inference rules (`Refl`, `Trans`, `MkComb`, `Abs`, `Beta`, `Assume`, `EqMp`, `DeductAntisym`, `InstType`, `InstTerm`), the foundational axioms `HolEta`, `HolChoice`, and all 5 `WasmAxiomKind` families (`DecodeDeterminism`, `FuelMonotonicity`, `OutOfFuelZero`, all 14 `AluIdentity` schemas, and `AluStepEval`), plus the `WasmEval` reflection rule coupled to `DetWasmRefl.decodeNarrowWasm` and `DetWasmRefl.evalNarrowBytes`. It proves `hol_core_sound` and `no_false_derivable`.

In the other direction, `Derivable.wasmPolyEq` is an **experimental Lean-only rule**. It uses `PolyWasm.check_sound` to derive equality at a free byte input for two registry-bound narrow modules with separately checked fuel budgets. The extended `hol_core_sound` and `no_false_derivable` cover this rule. There is no Rust `ProofOp`, `.holb` tag or ledger permission for it. See [Exact probes](exact-probes.md) for the fragment, counterexamples and certificate replay.

The following parts of `core/src/` are not mechanized in `HolCore.lean`:

- **`ProofOp::DefConst` (`core/src/hol.rs`).** Constant definition introduces a new constant symbol equal to a closed RHS term. Conservativity of acyclic definitional extensions and mutable `consts` table rollback on error are not yet proved in `HolCore.lean`. Every admitted archive theorem in `PR-5` (`archive-experiment`) and `PR-8` (`archive-policy` and `archive-submit`) uses `DefConst` through prelude constants (`C_TRUE`, `C_AND`, `C_IMP`) and compiled spec definitions (`eq_checker_spec`). As a result, `HolCore.hol_core_sound` proves soundness of the core 10-rule HOL calculus, the formalized foundational axioms, and narrow `WasmEval` reflection, and it does not yet cover the `DefConst`-dependent archive ledger theorems until `DefConst` conservativity is mechanized.
- **`ProofOp::DefType` (`core/src/hol.rs`).** Type definition introduces a new type constructor and `abs`/`rep` bijection pair from a nonemptiness witness theorem `P w` and caches `type_rep_abs`. Nonempty subset bijection soundness and rollback are not yet proved in `HolCore.lean`.
- **`FoundationalAxiomKind::HolInfinity` (`core/src/hol.rs`).** The axiom of infinity asserts an injective, non-surjective function on `ind` (`CONST_IND_TYPE_ID`). `HolType` in `HolCore.lean` does not yet include `ind` or prove satisfaction via `Nat`.
- **`ProofOp::RefThm` and hash-consed arenas (`core/src/hol.rs`).** Stored theorem lookup by conclusion hash, `TypeArena` and `TermArena` interning caches, `bvar_depth` and `has_fvar` metadata caches, and `ProofScratch` span merging are implementation optimizations in Rust that are not modeled in Lean.
- **`.holb` binary codec and canonical hashing (`core/src/holb.rs`).** `decode_holb`, `encode_holb`, and `hash_thm_concl` parse proof objects and hash conclusions. A collision or ambiguity in `hash_thm_concl` could conflate two distinct theorems under `RefThm`.
- **SHA-256 (`core/src/sha256.rs`).** The pure-Rust SHA-256 implementation authenticates module bytes (`WasmEval`) and theorem hashes (`RefThm`, CAS objects). Lean models `ModuleEnv` as an abstract map `WasmHash -> Option ByteArray` and does not verify SHA-256 or collision resistance.
- **CAS, ledger replay, and admission policy (`core/src/cas.rs`, `core/src/core.rs`, `core/src/relation.rs`, `core/src/main.rs`).** Disk persistence, ledger sequencing (`entry_id`), `ALLOWED_FOUNDATIONAL_AXIOMS` bitmask enforcement, and CLI argument handling live outside the Lean metatheory. `Core::admit` and `Core::replay` in `core/src/core.rs` enforce structural `Relationship` checks (`check_rel_targets`, `check_rel_binding`, `spec_matches_module`, `match_template`, `dest_conj`, `dest_eval_eq`, and verified `def_rhs` connective definitions) in Rust rather than inside `HolCore.lean`.

### Relationship label semantics and finite-domain vs. universal proof scope in v1

`Core::admit` verifies that every admitted theorem is sound in `HOL-W` and structurally matches its declared `Relationship` tag, yet the coverage guaranteed by a ledger tag alone depends on the spec's arity and the concrete conclusion `thm.concl`:

- **Single-witness vs. full-domain ledger tags.** For a multi-argument `DefConst` spec (`Hash -> T1 -> ... -> Bool`, such as `eq_checker_spec`), `Core::admit` checks that every conjunct is an applied spec instance headed by `HashLit(module_hash)` (or an explicit `Ok(I32(0))` rejection for `SoundChecker`), so the core tag alone proves at least one concrete witness instance exists rather than full-domain coverage. Similarly, `ResourceBound { module_hash, max_fuel }` checks that every proved conjunct evaluates `module_hash` within `max_fuel` without `OutOfFuel` and includes at least one `Ok(_)` witness at `max_fuel`, and `Equivalent { lhs_hash, rhs_hash }` checks non-reflexive equality at nonzero fuel (`fuel > 0`) on the proved conjuncts. Consumers must inspect the spec arity (e.g., unary `Hash -> Bool` specs or closed-domain templates) and `thm.concl` to determine exact input coverage.
- **`PR-5` (`archive-experiment`).** `Implements` and `SoundChecker` theorems instantiate closed-domain templates over `Fin 16` (all 16 4-bit inputs `0..15`, and policy surjectivity across all 16 opcodes with concrete `BytesLit` preimages).
- **`PR-8` (`archive-policy` and `archive-submit`).** The archive's `SoundChecker` proof proves bounded finite-domain agreement on the 24 training pairs (12 equivalent pairs across 16 inputs plus 12 inequivalent witness inputs, totaling 204 concrete packed words), enforced by `archive-policy` via exact conclusion-hash matching against `expected_checker_domain_thm_hash`; `Core` itself enforces structural binding to the per-instance `eq_checker_spec`. The typed universal contract over all `2^16` `Prog2` pairs / `2^20` `(p, q, x)` packed words (`Metatheory.EqCheckerSpec.EqCheckerCorrectAll` / `EqCheckerSoundAll` in `metatheory/Metatheory/EqCheckerSpec.lean`, replacing the removed unbound `eq_checker_sound_all` from `archive/specs/eq_checker.rs`) remains unproved in v1. All modules emitted by `mini_rust_to_wasm` now target Lean's 34-opcode narrow verified fragment (`WasmBuilder::finish_narrow_verified`), lowering `<=` and `>` via `i32.ge_u` and `i32.lt_u`. Held-out correctness is checked empirically in `DetVm` against reference semantics, and `Refines` proves that both incumbent and challenger satisfy the spec rather than behavioral equivalence on unproved inputs.

## 4. Toolchain and hardware TCB

Even for properties proved inside `metatheory/`, verification depends on the following toolchain and platform components:

- **Rust compiler and codegen.** `rustc`, LLVM, and the Rust standard library compile `holw-core`. (`core/src/lib.rs` enforces `#![forbid(unsafe_code)]` and zero crate dependencies, checked by `./scripts/check-core-gate.sh`.)
- **Lean 4.36.0 kernel and standalone checker.** Proof checking relies on the Lean 4.36.0 kernel (`metatheory/lean-toolchain` pins `leanprover/lean4:v4.36.0`) and `lake env leanchecker Metatheory`.
- **Lean foundational axioms.** Every exported theorem in `Metatheory` (`hol_core_sound`, `no_false_derivable`, `wasm_eval_reflection_sound`, `fuel_monotonicity`, `out_of_fuel_zero`, `alu_identity_sound`, `alu_step_eval_sound`, `decode_deterministic`) depends only on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `Lean.trustCompiler`.
- **Operating system and hardware.** Linux kernel, filesystem durability for `CasStore`, memory safety of hardware execution, and CPU integer semantics.

Regenerate the Lean kernel check and core gate with:

	cd metatheory && PATH="$HOME/.elan/bin:$PATH" lake build && PATH="$HOME/.elan/bin:$PATH" lake env leanchecker Metatheory
	./scripts/check-core-gate.sh

## 5. Roadmap for shrinking the trust gap

Each step below targets one concrete gap above:

1. **Extend `HolCore.lean` with `HolInfinity`, `DefConst`, and `DefType`.** Add `HolType.ind` (interpreted as `Nat`) and prove `HolInfinity` soundness directly. Extend `Derivable` and `Model` with a stateful theory signature extension relation and prove conservativity for `DefConst` and `DefType` (following Kumar et al.'s CakeML HOL metatheory).
2. **Add HOL proof-step differential conformance.** Extend `ConformanceCli.lean` to accept serialized HOL proof scripts and compare theorem conclusions and error rejection against `core/src/hol.rs::Kernel::verify_ops`.
3. **Expand `DetWasmRefl.lean` toward full integer Wasm 1.0 MVP.** Add the remaining 14 `i32` ALU ops, `br_table`, `i64` values and 34 `i64` ALU ops, function calls (`call`, `call_indirect`, bounded call stack), globals, and bounded linear memory (including bulk fuel monotonicity for `memory.copy` and `memory.fill`), growing the differential conformance suite in lockstep.
4. **Formalize `.holb` roundtrip and canonical hashing.** Specify `encode_term_canon` and `decode_holb` in Lean, prove injectivity of canonical term serialization, and fuzz-test the Rust codec against the Lean decoder.
5. **Close the Lean-to-Rust implementation gap.** Either extract the verified `DetWasm` and `HOL-W` checker directly from Lean to C or Rust, or apply Rust MIR translation validation (such as Aeneas or Charon) to `core/src/hol.rs` and `core/src/wasm.rs` so the compiled verifier carries a mechanized correspondence proof.
