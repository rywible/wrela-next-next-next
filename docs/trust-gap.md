# Trust gap audit between the Lean 4 metatheory and `holw-core`

This document records every unverified gap between the Lean 4.36.0 metatheory in `metatheory/` and the compiled Rust `holw-core` executable in `core/`. The metatheory proves soundness and consistency of the formalized `HOL-W` core (including `HolType.ind`, `HolInfinity`, and stateful `DefConst`/`DefType` conservativity) and the staged `DetWasm` reflection subsets (`wasm.narrow` -> `wasm.mem` -> `wasm.simd`) inside Lean. The production verifier is hand-written Rust. Every boundary listed below remains part of the trusted computing base until mechanized or eliminated.

## 1. Lean model vs. Rust source

No proof-carrying extraction, translation validation, or compiler equivalence proof connects `metatheory/Metatheory/*.lean` to `core/src/*.rs`.

- `metatheory/Metatheory/DetWasmRefl.lean` is an independent Lean model of three staged subsets of `core/src/wasm.rs`, `core/src/isa.rs`, and `core/src/wasm_axioms.rs`: `wasm.narrow`, `wasm.mem` (PR-12), and `wasm.simd` (PR-15).
- `metatheory/Metatheory/HolCore.lean` is an independent Lean model of `core/src/hol.rs` and `core/src/wasm_axioms.rs`.
- The `define_det_wasm_isa!` macro in `core/src/isa.rs` keeps opcode bytes, `AluOp` variants, `ALU_TABLE`, `decode_alu`, and `eval_alu` synchronized inside Rust. That macro is a code-generation convenience inside the Rust crate. It is not a formal proof that `core/src/isa.rs` agrees with `metatheory/Metatheory/DetWasmRefl.lean`.
- A bug in `core/src/wasm.rs`, `core/src/hol.rs`, or `core/src/holb.rs` can break soundness in the compiled Rust binary even when `lake env leanchecker Metatheory` passes.

### Semantic divergence between `HolCore.Derivable.wasmEval` and Rust `ProofOp::WasmEval`

Even though `DetWasmRefl.lean` now mechanizes `wasm.narrow`, `wasm.mem`, and `wasm.simd` with standalone determinism, fuel monotonicity, and zero-fuel proofs, `HolCore.lean`'s internal `Derivable.wasmEval` reflection rule currently binds `decodeNarrowWasm` / `evalNarrowBytes`.

- In `metatheory/Metatheory/HolCore.lean`, `semEvalWasm` decodes modules with `decodeNarrowWasm` and evaluates modules outside the 34-opcode narrow fragment to `Trap(BadFunc)`. Likewise, `semDecodeOk` returns `false` for non-narrow modules and `Derivable.wasmEval` is restricted to modules accepted by `decodeNarrowWasm`.
- In `core/src/hol.rs`, `ProofOp::WasmEval` parses with `parse_det_wasm` and executes `eval_module_bytes`, reflecting any valid integer-only Wasm 1.0 + `v128` integer SIMD module (`i64`, linear memory, bulk memory ops, `v128` integer SIMD, globals, `call`, `call_indirect`, and `br_table`).
- For modules using `wasm.mem` or `wasm.simd` features outside `wasm.narrow`, `DetWasmRefl.lean` independently mechanizes their semantics (`decodeMemWasm`/`evalMemBytes` and `decodeSimdWasm`/`evalSimdBytes`), while coupling `HolCore.Derivable.wasmEval` to `decodeSimdWasm`/`evalSimdBytes` remains an explicit future trust-gap step.

### What the DetWasm differential conformance suites cover and miss

The test suite in `core/tests/metatheory_conformance_tests.rs` runs **1,405** distinct Wasm execution cases (plus **18** SIMD decode-rejection parity cases and negative mutation checks) through both `holw_core::wasm::parse_det_wasm` with `eval_module_bytes` and the compiled Lean binary `metatheory/.lake/build/bin/conformance_cli` (`metatheory/Metatheory/ConformanceCli.lean`). Every execution case checks exact bit-for-bit agreement on both `VmOutcome` and `fuel_used`.

1. **`wasm.narrow` suite — 1,000 cases (`OK_I32=835`, `OK_NONE=10`, `TRAP=155`, `total_fuel=46,901`):**
   - All 14 `SymbolicAluOp` instructions across boundary values (`0`, `1`, `2`, `31`, `32`, `33`, `0x7fff_ffff`, `0x8000_0000`, `0xffff_fffe`, `0xffff_ffff`) and deterministic PRNG inputs.
   - All 4 trapping 32-bit division and remainder instructions (`i32.div_s`, `i32.div_u`, `i32.rem_s`, `i32.rem_u`), including `DivByZero`, `IntOverflow` at `i32::MIN / -1`, `i32::MIN % -1 == 0`, and signed truncation toward zero.
   - Multi-instruction expression DAGs, `local.get`/`set`/`tee`, zero-initialized locals, `drop`, `select`, `nop`, void return types, custom section skipping, export fallback priority (`check`, `run`, `search`, first function), and entry or stack traps (`BadFunc`, `TypeMismatch`, `StackUnderflow`).
   - Structured control flow (`block`, `loop`, `if`, `else`, `if` without `else`, `end`, `br`, `br_if`, `return`, `unreachable`) including value-carrying branches, stack unwinding, nested loops, iterative sums, Euclidean GCD, and Collatz step loops.
   - Exact fuel boundaries (`fuel = 0`, `exact - 1`, `exact`, `exact + 100`) across 50 programs, plus negative mutation checks (`negative_differential_catches_opcode_mutation_and_response_flip`) confirming 1-byte opcode mutations, fuel shifts, and value shifts fail immediately.

2. **`wasm.mem` suite (PR-12) — 155 cases (`OK_I32=118`, `TRAP=37`, `total_fuel=4,157`), verified in both auto-dispatch and explicit `MEM` protocol modes:**
   - All 5 `i32` load ops (`i32.load`, `load8_s`, `load8_u`, `load16_s`, `load16_u`) and 3 `i32` store ops (`i32.store`, `store8`, `store16`) with memarg alignment/offset checks and exact `OutOfBounds` boundaries (including `u32` address wraparound `0xffff_ffff + 1`).
   - Section 5 memory limits (`MAX_MEM_PAGES = 64`), Section 11 active data segments (multiple/overlapping segments and input overwrite at offset 0), `memory.size`, `memory.grow` (normal growth, 0-page growth, max-page failure returning `-1`, and `u32` overflow).
   - Bulk `memory.copy` (disjoint, forward/backward overlapping `memmove`, `n = 0` at end, OOB) and `memory.fill` with exact `1 + n` bulk-fuel accounting, including `OutOfFuel` preempting `OutOfBounds`.
   - All 6 additional `i32` ALU ops (`i32.lt_s`, `gt_s`, `gt_u`, `le_u`, `ge_s`, `shr_s`) and exact `Q16` fixed-point multiplication `(a * b) >> 16`.

3. **`wasm.simd` suite (PR-15) — 250 execution cases (`OK_V128=198`, `OK_I32=16`, `OK_NONE=2`, `TRAP=34`, `total_fuel=4,381`) + 18 decode-rejection cases, verified in both auto-dispatch and explicit `SIMD` protocol modes:**
   - All **21** deterministic integer-only `0xfd` SIMD instructions: `v128.load`, `v128.store`, `v128.const`, `i32x4.splat`, `i32x4.extract_lane`, `i32x4.replace_lane`, `i32x4.eq`, `i32x4.ne`, `i32x4.lt_s`, `i32x4.lt_u`, `v128.not`, `v128.and`, `v128.or`, `v128.xor`, `v128.bitselect`, `i32x4.shl`, `i32x4.shr_s`, `i32x4.shr_u`, `i32x4.add`, `i32x4.sub`, and `i32x4.mul`.
   - `v128` locals (zero-initialized), `local.get`/`set`/`tee`, `drop`, `select`, value-carrying `block`/`if`/`else`/`br` with `v128` result types, direct 16-byte `v128` entry ABI and `OK_V128` return values, `memory.copy`/`memory.fill`/`memory.grow` combined with `v128.load`/`v128.store`, and `v128`/`i32` runtime `TypeMismatch`, `StackUnderflow`, and `OutOfBounds` traps.
   - End-to-end 4-lane vectorized `Q16` fixed-point fused multiply-add `(a * b) >> 16 + c` (verified against exact 64-bit reference math on all 4 lanes with exact fuel boundary sweeps `0`, `exact - 1`, `exact`, `exact + 40`) and a 4-lane branchless `i32x4.lt_s` + `v128.bitselect` clamp kernel.
   - Differential decode-rejection parity confirming float SIMD opcodes (`f32x4.*`, `f64x2.*`, float-to-int saturating conversions) return `ForbiddenFloat` and unsupported integer SIMD opcodes return `ForbiddenExtension(253)` identically in Rust and Lean, plus negative mutation checks (`i32x4.add` -> `i32x4.sub`, 1-byte `v128` output flip, 1-unit fuel shift).

4. **HOL proof-step differential conformance suite (PR-15) — 1,000+ cases (`core/tests/hol_conformance_tests.rs` vs `metatheory/Metatheory/HolConformanceCli.lean`):**
   - Compares `core/src/hol.rs::Kernel::verify_ops` against Lean's `HolCore.lean` proof-step checker across 1,000+ positive and negative HOL proof scripts covering all 10 HOL Light inference rules, foundational axioms (`HolEta`, `HolChoice`, `HolInfinity`, `WasmAxiomKind`), `DefConst`, `DefType`, and ill-typed/ill-scoped error rejections.

Not covered by differential conformance suites:

- Universal quantification over all possible Wasm binaries, inputs, fuel budgets, or HOL proof scripts. Testing finds counterexamples; it does not prove equivalence for untested inputs.
- Exhaustive decoder error-code equivalence across arbitrary malformed fuzz inputs outside tested rejection cases.
- Any Wasm instruction or section outside the `wasm.simd` verified subset in Section 2.

Regenerate the DetWasm conformance check with:

	cargo test -p holw-core --test metatheory_conformance_tests --release -- --nocapture

## 2. Verified DetWasm subsets (`wasm.narrow` -> `wasm.mem` -> `wasm.simd`) vs. Rust `core/src/wasm.rs`

`metatheory/Metatheory/DetWasmRefl.lean` now mechanizes three nested verified tiers: `wasm.narrow` (34 instructions, 5 sections), `wasm.mem` (+6 `i32` ALU ops, 12 memory/bulk ops, Sections 5 & 11), and `wasm.simd` (+`v128` value type `0x7b`, 21 deterministic integer-only `0xfd` SIMD instructions). `core/src/wasm.rs` and `core/src/isa.rs` implement the full integer-only Wasm 1.0 MVP plus bulk `memory.copy`/`memory.fill` and the same 21-instruction `v128` integer SIMD subset (66 scalar ALU ops in `core/src/isa.rs` + 21 `v128` SIMD ops + control, calls, globals, tables, and linear memory).

| Feature area | Lean `DetWasmRefl.lean` (`narrow` / `mem` / `simd`) | Rust `core/src/wasm.rs` and `core/src/isa.rs` | Gap status |
| --- | --- | --- | --- |
| Value types | `i32` (`narrow`, `mem`), `i32` + `v128` (`simd`) | `i32`, `i64`, `v128` (`f32`/`f64` forbidden) | `i64` unmodeled in Lean |
| Binary sections | 0, 1, 3, 7, 10 (`narrow`); +5 (Memory), 11 (Data) (`mem`, `simd`) | 0, 1, 3, 4 (Table), 5, 6 (Global), 7, 9 (Element), 10, 11 | Sections 4, 6, 9 unmodeled in Lean |
| Symbolic `i32` ALU ops (14) | All 14 ops (`narrow`, `mem`, `simd`) | All 14 ops in `isa.rs` | Modeled and differentially tested |
| Trapping `i32` div and rem (4) | All 4 ops (`narrow`, `mem`, `simd`) | All 4 ops in `isa.rs` | Modeled and differentially tested |
| Extra `i32` comparisons & `shr_s` (6) | `lt_s`, `gt_s`, `gt_u`, `le_u`, `ge_s`, `shr_s` (`mem`, `simd`) | Same 6 ops in `isa.rs` | Modeled and differentially tested (`wasm.mem` / `wasm.simd`) |
| Remaining `i32` ALU ops (8) | None | `clz`, `ctz`, `popcnt`, `rotl`, `rotr`, `wrap_i64`, `extend8_s`, `extend16_s` | Unmodeled in Lean |
| All `i64` ALU ops and `i64.const` | None | 34 `i64` ops in `isa.rs` plus `i64.const` | Unmodeled in Lean |
| Local and stack ops | `local.get`/`set`/`tee`, `drop`, `select`, `i32.const` (`i32` + `v128` in `simd`) | Same plus `i64` support | `i32` and `v128` modeled and tested |
| Structured control flow | `unreachable`, `nop`, `block`, `loop`, `if`, `else`, `end`, `br`, `br_if`, `return` (`i32` + `v128` block results in `simd`) | Same plus `br_table` | `br_table` unmodeled in Lean |
| Function calls | None (single entry function) | `call`, `call_indirect`, call frame stack (`MAX_CALL_DEPTH = 256`), funcref table | Unmodeled in Lean |
| Globals | None | Immutable and mutable `global.get`, `global.set`, constant init expressions (`i32`, `i64`, `v128`) | Unmodeled in Lean |
| Linear memory & bulk ops | 5 `i32` loads, 3 `i32` stores, `memory.size`/`grow` (`MAX_MEM_PAGES = 64`), `memory.copy`/`fill` with bulk fuel (`mem`, `simd`); +`v128.load`/`store` (`simd`) | Same plus `i64` loads/stores (7 loads, 4 stores) | `i32`/`v128`/bulk modeled & proven (`mem_fuel_monotonicity`, `simd_fuel_monotonicity`); `i64` loads/stores unmodeled |
| Integer `v128` SIMD (`0xfd`) | All 21 deterministic `v128`/`i32x4` integer ops (`simd`); float SIMD -> `ForbiddenFloat`, other `0xfd` -> `ForbiddenExtension(0xfd)` | Identical 21-op integer subset; float SIMD -> `ForbiddenFloat`, other `0xfd` -> `ForbiddenExtension(0xfd)` | Modeled, proven, and differentially tested (250 + 18 cases); `i8x16`/`i16x8`/`i64x2` rejected by both |
| `eval_module_bytes` entry ABI | `()` / 4-byte `i32` (`narrow`); +memory input copy & `()` / `(len)` / `(ptr, len)` (`mem`, `simd`); +16-byte `v128` direct param (`simd`) | Identical | Modeled and differentially tested across all 3 tiers |

Bulk fuel monotonicity for `memory.copy` and `memory.fill` (`1 + n` fuel per bulk operation) is now formally proved in `DetWasmRefl.lean` for both `wasm.mem` (`mem_fuel_monotonicity`, `evalMemBytes_fuel_preserve`, `mem_out_of_fuel_zero`, `evalMemBytes_fuel_bound`, `evalMemBytes_outOfFuel_exact`) and `wasm.simd` (`decodeSimdWasm_deterministic`, `simd_fuel_monotonicity`, `evalSimdBytes_fuel_preserve`, `simd_out_of_fuel_zero`, `evalSimdBytes_fuel_bound`, `evalSimdBytes_outOfFuel_exact`).

## 3. `HolCore.lean` coverage and remaining unmechanized runtime components

`metatheory/Metatheory/HolCore.lean` mechanizes the 10 HOL Light inference rules (`Refl`, `Trans`, `MkComb`, `Abs`, `Beta`, `Assume`, `EqMp`, `DeductAntisym`, `InstType`, `InstTerm`), the foundational axioms `HolEta`, `HolChoice`, `HolInfinity` (over `HolType.ind` interpreted via `Nat`), all 5 `WasmAxiomKind` families (`DecodeDeterminism`, `FuelMonotonicity`, `OutOfFuelZero`, all 14 `AluIdentity` schemas, and `AluStepEval`), the `WasmEval` reflection rule coupled to `DetWasmRefl.decodeNarrowWasm` and `DetWasmRefl.evalNarrowBytes`, and stateful theory extension conservativity proofs for `ProofOp::DefConst` (acyclic closed constant definitions) and `ProofOp::DefType` (nonempty subset bijection `abs`/`rep` introductions from a witness theorem `P w`). It proves soundness and consistency (`hol_core_sound`, `no_false_derivable`, and conservativity of definitional extensions), corroborated by 1,000+ HOL proof-step differential conformance tests (`HolConformanceCli.lean` vs `core/src/hol.rs::Kernel::verify_ops` in `core/tests/hol_conformance_tests.rs`).

The following parts of `core/src/` remain outside `HolCore.lean` and part of the Rust implementation TCB:

- **Rust kernel arenas, `RefThm`, and transactional rollback (`core/src/hol.rs`).** While the mathematical conservativity of `DefConst` and `DefType` is mechanized in `HolCore.lean`, Rust's mutable `consts` / `type_rep_abs` rollback on error, stored theorem lookup by conclusion hash (`ProofOp::RefThm`), `TypeArena`/`TermArena` hash-consing caches, `bvar_depth`/`has_fvar` metadata caches, and `ProofScratch` span merging are hand-written Rust optimizations not formally verified against Lean.
- **`.holb` binary codec and canonical hashing (`core/src/holb.rs`).** `decode_holb`, `encode_holb`, and `hash_thm_concl` parse proof objects and hash conclusions (including `VmOutcome::Ok(Some(Val::V128(_)))` with tag `4`). A collision or encoding ambiguity in `hash_thm_concl` could conflate two distinct theorems under `RefThm`.
- **SHA-256 (`core/src/sha256.rs`).** The pure-Rust SHA-256 implementation authenticates module bytes (`WasmEval`) and theorem hashes (`RefThm`, CAS objects). Lean models `ModuleEnv` as an abstract map `WasmHash -> Option ByteArray` and does not verify SHA-256 or collision resistance.
- **CAS, ledger replay, and admission policy (`core/src/cas.rs`, `core/src/core.rs`, `core/src/relation.rs`, `core/src/main.rs`).** Disk persistence, ledger sequencing (`entry_id`), `ALLOWED_FOUNDATIONAL_AXIOMS` bitmask enforcement, and CLI argument handling live outside the Lean metatheory. `Core::admit` and `Core::replay` in `core/src/core.rs` enforce structural `Relationship` checks (`check_rel_targets`, `check_rel_binding`, `spec_matches_module`, `match_template`, `dest_conj`, `dest_eval_eq`, and verified `def_rhs` connective definitions) in Rust rather than inside `HolCore.lean`.

### Relationship label semantics and finite-domain vs. universal proof scope

`Core::admit` verifies that every admitted theorem is sound in `HOL-W` and structurally matches its declared `Relationship` tag, yet the coverage guaranteed by a ledger tag alone depends on the spec's arity and the concrete conclusion `thm.concl`:

- **Single-witness vs. full-domain ledger tags.** For a multi-argument `DefConst` spec (`Hash -> T1 -> ... -> Bool`, such as `eq_checker_spec`), `Core::admit` checks that every conjunct is an applied spec instance headed by `HashLit(module_hash)` (or an explicit `Ok(I32(0))` rejection for `SoundChecker`), so the core tag alone proves at least one concrete witness instance exists rather than full-domain coverage. Similarly, `ResourceBound { module_hash, max_fuel }` checks that every proved conjunct evaluates `module_hash` within `max_fuel` without `OutOfFuel` and includes at least one `Ok(_)` witness at `max_fuel`, and `Equivalent { lhs_hash, rhs_hash }` checks non-reflexive equality at nonzero fuel (`fuel > 0`) on the proved conjuncts. Consumers must inspect the spec arity (e.g., unary `Hash -> Bool` specs or closed-domain templates) and `thm.concl` to determine exact input coverage.
- **Standalone Lean domain proofs.** `MachineRefinement.lean` (PR-11) proves forward-simulation trace refinement and live state-migration preservation for `.wrela` machines (`Seats` reference vs. bitset), `GodelSwitch.lean` (PR-13) proves soundness of the continuation-comparing switch gate (`checkSwitch_sound`), and `EqCheckerSpec.lean` (PR-10) proves universal `Prog2` checker properties over all `2^16` program pairs — all checked by `lake env leanchecker Metatheory`, while the Rust elaborators (`tools/wrela_ir`, `tools/wrela_lower`, `archive/policy`) remain untrusted producers whose emitted Wasm bytes and proof objects are validated per run.

## 4. Optional native AOT/JIT execution hops (performance calibration vs. deployment TCB)

`holw-core` itself has **zero external crate dependencies** (`#![forbid(unsafe_code)]`, enforced by `./scripts/check-core-gate.sh`) and **never** embeds, links, or executes any native JIT or AOT WebAssembly engine. All proof checking (`ProofOp::WasmEval`), CAS admission (`Core::admit`), and clean-slate replay (`Core::replay`) execute exclusively on `core/src/wasm.rs`'s deterministic pure-Rust `DetVm`.

External native WebAssembly runtimes — specifically **Wasmtime/Cranelift** (native AOT/JIT) or **V8/Node.js WebAssembly JIT** — may optionally be invoked *outside* `core/` (e.g., in `archive/policy` cost-model calibration harnesses or optional deployment runners). Their trust boundary is strictly segregated as follows:

1. **Performance calibration only (never in the soundness TCB):**
   - Decoupled `CostModel` calibration runs a verified `.wasm` candidate on Wasmtime/Cranelift or V8/Node.js solely to measure wall-clock hardware timings and fit/validate deterministic `CostModel` weights (ALU, memory stride/locality, `v128` SIMD throughput, branch/lane divergence).
   - Calibration timings are advisory search/ranking inputs only. They **cannot** forge, alter, or bypass `HOL-W` proofs, `DetVm` semantic outcomes, or `Core::admit`/`Core::replay` admission gates, and changing `CostModel` weights never invalidates cached correctness proofs.
2. **Optional native AOT/JIT execution hop in production deployment (explicit deployment TCB expansion):**
   - Because `DetVm` executes verified `.wasm` bytecode interpretively, an operator may optionally choose to execute an already-admitted `.wasm` module on a native AOT/JIT runtime (Wasmtime/Cranelift or V8) for hardware throughput.
   - Taking that optional native execution hop **explicitly expands the deployment execution TCB** (though NOT the `HOL-W` proof/archive soundness TCB) to include:
     - The external Wasm compiler and runtime (Wasmtime + Cranelift ISLE/regalloc/codegen, or V8 Liftoff/TurboFan), including its `v128` SIMD instruction lowering and memory guard-page / bounds-check synthesis.
     - Semantic differences at non-functional boundaries: native AOT/JIT engines do not implement `DetVm`'s exact per-instruction / bulk `fuel_used` accounting (`OutOfFuel` boundaries must be enforced via epoch/fuel instrumentation or bounded by proved `DetVm` fuel upper bounds), and trap diagnostics may differ in priority on malformed modules.
     - Host OS signal handling (e.g., `SIGSEGV` guard-page trap handlers) and CPU microarchitectural behavior for SIMD lanes.
   - Any security-critical decision requiring zero native-JIT trust must run on `holw-core`'s `DetVm` directly (or validate native outputs against `DetVm` / translation-validated certificates).

## 5. Toolchain and hardware TCB

Even for properties proved inside `metatheory/`, verification depends on the following toolchain and platform components:

- **Rust compiler and codegen.** `rustc`, LLVM, and the Rust standard library compile `holw-core`. (`core/src/lib.rs` enforces `#![forbid(unsafe_code)]` and zero crate dependencies, checked by `./scripts/check-core-gate.sh`.)
- **Lean 4.36.0 kernel and standalone checker.** Proof checking relies on the Lean 4.36.0 kernel (`metatheory/lean-toolchain` pins `leanprover/lean4:v4.36.0`) and `lake env leanchecker Metatheory`.
- **Lean foundational axioms.** Every exported theorem in `Metatheory` — across `DetWasmRefl` (`wasm.narrow`, `wasm.mem`, and `wasm.simd` determinism, fuel monotonicity, preservation, and zero-fuel theorems), `HolCore` (`hol_core_sound`, `no_false_derivable`, `HolInfinity` and `DefConst`/`DefType` conservativity), `EqCheckerSpec`, `MachineRefinement`, and `GodelSwitch` — depends only on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `Lean.trustCompiler`.
- **Operating system and hardware.** Linux kernel, filesystem durability for `CasStore`, memory safety of hardware execution, and CPU integer/SIMD semantics.

Regenerate the Lean kernel check and core gate with:

	cd metatheory && PATH="$HOME/.elan/bin:$PATH" lake build && PATH="$HOME/.elan/bin:$PATH" lake env leanchecker Metatheory
	./scripts/check-core-gate.sh

## 6. Roadmap for shrinking the remaining trust gap

Each step below targets one concrete remaining gap above:

1. **Couple `HolCore.Derivable.wasmEval` to `decodeSimdWasm` / `evalSimdBytes`.** Lift `HolCore.lean`'s internal `WasmEval` reflection rule from `decodeNarrowWasm` to the full verified `wasm.simd` (superset of `wasm.mem` and `wasm.narrow`) semantics so `HolCore.hol_core_sound` covers reflected `wasm.mem` and `wasm.simd` ledger proofs end to end.
2. **Expand `DetWasmRefl.lean` to the remaining integer Wasm 1.0 MVP features.** Add the remaining 8 `i32` ALU ops (`clz`, `ctz`, `popcnt`, `rotl`, `rotr`, `wrap_i64`, `extend8_s`, `extend16_s`), `br_table`, `i64` values and 34 `i64` ALU ops + `i64` memory loads/stores, function calls (`call`, `call_indirect`, bounded call stack), and globals, growing the differential conformance suite in lockstep.
3. **Formalize `.holb` roundtrip and canonical hashing.** Specify `encode_term_canon` and `decode_holb` in Lean, prove injectivity of canonical term serialization (including `Val::V128`), and fuzz-test the Rust codec against the Lean decoder.
4. **Close the Lean-to-Rust implementation gap.** Either extract the verified `DetWasm` and `HOL-W` checker directly from Lean to C or Rust, or apply Rust MIR translation validation (such as Aeneas or Charon) to `core/src/hol.rs` and `core/src/wasm.rs` so the compiled verifier carries a mechanized correspondence proof.
5. **Verified native backend (if eliminating the optional native AOT/JIT execution TCB).** Replace any untrusted Wasmtime/Cranelift or V8 deployment hop with a formally verified Wasm-to-native compiler (or per-module translation validation of lowered machine code) when native speed without JIT trust is required.
