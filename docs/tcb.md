# Wrela trusted computing base

This reference is the sole trusted computing base (TCB) specification for Wrela. It records the completed PR-23 adversarial security and soundness audit (branched from revision `e2cab5e` on `feat/archive-self-improvement`), locks Layer 1 (`core/src/*.rs` and `core/Cargo.toml`) in `docs/tcb.lock` under `.github/CODEOWNERS` governance and `./scripts/check-core-gate.sh`, and records the PR-24 Lean Retirement Ledger following the deletion of `metatheory/` and the former `docs/trust-gap.md`. A defect in any TCB component can cause Wrela to accept an invalid proof, miscompute a deterministic WebAssembly execution, or activate an uncertified artifact. Components outside the TCB cannot break soundness because `holw-core` verifies their outputs before admission.

## TCB layers

Wrela splits trust into four layers.

1. **Proof and replay TCB (`core/`).** Determines which theorems, definitions, and WebAssembly evaluations enter the content-addressed store (CAS) ledger. Locked by SHA-256 manifest in `docs/tcb.lock` and verified on every CI run by `scripts/check-core-gate.sh`.
2. **Host deployment and activation boundary (`archive/policy/src/activate.rs`, `archive/policy/src/obligation.rs`, and `tools/wrela_cli/`).** Reconstructs deployment obligations, checks evidence against replayed entries, enforces hash-chained activation records, and writes the active system pointer. `Core::replay` does not verify `scores.jsonl` activation records by itself. Layer 2 is covered by `.github/CODEOWNERS` but intentionally stays outside `docs/tcb.lock` while PR-16, PR-21, and PR-31 evolve it.
3. **Platform and toolchain TCB.** Compiles and runs `holw-core` and the host deployment binary.
4. **Optional native execution TCB.** Applies only when an operator runs an admitted `.wasm` module on an external ahead-of-time or just-in-time runtime instead of `DetVm`.

## Layer 1: proof and replay TCB (`core/`)

`holw-core` has zero external crate dependencies, zero `build.rs`, zero non-test panic paths (`.unwrap(`, `.expect(`, `panic!`, `todo!`, `unimplemented!`, `unreachable!`), zero mutable visibility escape hatches, and sets `#![forbid(unsafe_code)]` in both `core/src/lib.rs` and `core/src/main.rs`. `./scripts/check-core-gate.sh` enforces all of these invariants plus exact SHA-256 and file-inventory verification against `docs/tcb.lock`.

Post-PR-23, `core/src/` contains **4,227 lines** across 11 Rust files (trunk baseline: 3,763 lines; growth: +464 lines / +12.3%, within the <=15% / <=4,327-line budget). Regenerate this inventory and verify the lock with:

```sh
wc -l core/src/*.rs
./scripts/check-core-gate.sh
```

| File | Lines (Baseline -> PR-23) | `docs/tcb.lock` SHA-256 (prefix) | Audit status | Responsibility in the TCB |
| --- | ---: | --- | --- | --- |
| `core/src/wasm.rs` | 1,396 -> 1,461 | `e324aac9a44f4077` | Audited & hardened (W5) | Parses WebAssembly modules (`parse_det_wasm`) and executes deterministic integer, bulk-memory, and `v128` SIMD bytecode (`eval_export`, `eval_module_bytes`). Enforces `MAX_MEM_PAGES = 64` (4 MiB), `MAX_CALL_DEPTH = 256`, `MAX_TABLE_ELEMS = 16_384`, `MAX_LOCALS = 4096`, `MAX_CTRL_DEPTH = 1024`, `MAX_STACK_HEIGHT = 65_536`, `MAX_LABELS = 16_384`, parser pool caps, duplicate-export rejection, LEB128 `u32` `call_indirect` table index, and active frame/block operand stack floor checks. |
| `core/src/hol.rs` | 955 -> 1,180 | `cbfeebf944d4f49b` | Audited & hardened (W1, W2, W4) | Implements the 10-rule HOL-W kernel (`Kernel::verify_ops`, `verify_holb`), hash-consed `TypeArena`/`TermArena` with AST depth bounds (`MAX_AST_DEPTH = 1024`) and truncation rollback, memoized/step-bounded type checking and substitution, `DefConst` (`const_defs` tracking), witnessed `DefType`, `RefThm`, `WasmEval` reflection, and transactional rollback (`KernelTx`, `rollback_tx`) on every error site including `hash_thm_concl`. Exposes read-only arena accessors (`has_const`, `const_sig`, `const_arity`, `has_type`, `type_arity`); `arena_mut` and `execute_ops` removed. |
| `core/src/holb.rs` | 432 -> 502 | `f0f210eb580581d0` | Audited & hardened (W3) | Encodes/decodes `.holb` proofs (`HOLB_MAGIC = b"HOLW"`, `HOLB_VERSION = 1`) with hard input/pool/count/depth caps (`MAX_HOLB_BYTES = 16 MiB`, `MAX_CANON_BYTES = 4 MiB`, `MAX_AST_DEPTH = 1024`, capped `Vec::with_capacity`), checked `u32` lengths, injective `encode_term_canonical`, and O(1)-RAM streaming `hash_thm_concl`. |
| `core/src/core.rs` | 214 -> 213 | `f2cb753d0a38a98c` | Audited & hardened (W1, W4) | Owns `Core::admit`, `Core::replay`, `Core::put_wasm`, `ALLOWED_FOUNDATIONAL_AXIOMS` filtering, `Relationship` structural binding (`check_rel_binding`, bounded `match_template`, non-`OutOfFuel` concrete `Equivalent` check), multi-entry `entries_by_thm` indexing, and O(1) in-memory transactional rollback on admission failure. `Core::kernel_mut`, `record_def`, and `rebuild_kernel` removed. |
| `core/src/isa.rs` | 165 -> 170 | `996b5eecfe3848e3` | Audited & hardened (W5) | Defines deterministic WebAssembly opcode tables (`OpcodeSpec`) and 60 integer ALU ops (`eval_alu`, floor-enforcing `eval_alu_floor`) with exact `MIN / -1` traps/results, division-by-zero traps, and shift/rotate masking. |
| `core/src/relation.rs` | 153 -> 167 | `8026c13b905f009d` | Audited & hardened (W4, W9) | Defines exact 5-bit `ALLOWED_FOUNDATIONAL_AXIOMS`, `Relationship`, `AdmitEntry`, `ScoreRecord`, and O(1)-per-char UTF-8 JSON line serialization (`JsonCursor` with `expect_byte`). |
| `core/src/wasm_axioms.rs` | 136 -> 150 | `741180a0432ffa72` | Audited & hardened (W5, W9) | Instantiates the five `WasmAxiomKind` schemas over the 14 `SymbolicAluOp` instructions via exhaustive `const fn` matches (zero heap allocs, zero `.expect`/`unreachable!`). |
| `core/src/sha256.rs` | 108 -> 149 | `aa999e5e9554247b` | Audited & hardened (W6) | Implements pure-Rust single-shot (`sha256`) and streaming (`Sha256`) SHA-256 plus `to_hex`/`from_hex` with zero `.expect` calls; verified against NIST FIPS 180-4 vectors and system `sha256sum`. |
| `core/src/cas.rs` | 98 -> 127 | `bebfbb46dad12f82` | Audited & hardened (W1, W7) | Implements crash-safe CAS blobs (`create_new` exclusive temp write + `sync_all` on blob and `blobs/` dir + atomic rename), single-write `append_line` + `sync_all`, strict trailing-`\n` rejection in `read_lines`, canonical lowercase `.wasm` filename enforcement, and `pub(crate)` isolation of `put_holb`/`put_holb_hashed`/`remove_holb_if_new`/`append_ledger_entry`. |
| `core/src/main.rs` | 77 -> 79 | `fb8ba3d5dd844b4b` | Audited & hardened (W1, W9) | Implements the `holw-core` CLI (`put-wasm`, `admit`, `replay`, `record-score`, `inspect`) with `#![forbid(unsafe_code)]` and rejects reserved `--split godel_activation` injection. |
| `core/src/lib.rs` | 29 -> 29 | `6b4a73729c9ed821` | Audited & locked (W9) | Declares `#![forbid(unsafe_code)]`, exports `core/` modules, and pins `KERNEL_ABI_VERSION = 1`. |
| `core/Cargo.toml` | 4 -> 4 | `be2d8cd2c7591514` | Audited & locked (W9) | Zero external dependencies manifest for `holw-core`. |

### Trusted logical foundation

`Core::admit` and `Core::replay` accept proofs whose `used_axioms` bitmask is a subset of `ALLOWED_FOUNDATIONAL_AXIOMS` (`0x1f`, 5 bits) in `core/src/relation.rs`:

- `HOL_ETA` (`1 << 0`, extensionality of lambda abstractions)
- `HOL_CHOICE` (`1 << 1`, Hilbert choice operator `CONST_CHOICE`)
- `HOL_INFINITY` (`1 << 2`, injective non-surjective function on `CONST_IND_TYPE_ID`)
- `WASM_EVAL_REFL` (`1 << 3`, concrete `ProofOp::WasmEval` reflection of `parse_det_wasm` and `eval_module_bytes`)
- `WASM_SMALL_STEP` (`1 << 4`, the five `WasmAxiomKind` schemas in `core/src/wasm_axioms.rs`)

The trusted proof language consists of the exact 15 `ProofOp` variants in `core/src/hol.rs`: `Refl`, `Trans`, `MkComb`, `Abs`, `Beta`, `Assume`, `EqMp`, `DeductAntisym`, `InstType`, `InstTerm`, `DefConst`, `DefType`, `FoundationalAxiom`, `RefThm`, and `WasmEval`. Both counts and exact names are enforced by `scripts/check-core-gate.sh`.

### Core invariants required for soundness

1. **No unverified theorem insertion.** Only `Core::admit` and `Core::replay` admit theorems into the ledger, every admitted theorem has empty hypotheses (`hyps.is_empty()`), and `Core::kernel_mut`, `Kernel::arena_mut`, `Kernel::execute_ops`, and public `CasStore` ledger/blob mutators do not exist.
2. **Rollback completeness.** Any failing `decode_holb`, `verify_ops`, `verify_holb`, `hash_thm_concl`, or `Core::admit` rolls back `consts`, `type_arities`, `type_rep_abs`, `const_defs`, `thms`, `cached_ty`, `types`, `terms`, and disk CAS state completely in O(1) memory.
3. **Canonical hash injectivity and boundedness.** Distinct HOL-W ASTs serialize to disjoint byte sequences in `encode_term_canonical` under domain tag `HOLW-THM-V1\0`, streamed directly into `Sha256` with `MAX_AST_DEPTH = 1024` and `MAX_CANON_BYTES = 4 MiB` so DAG bombs cannot OOM or hang.
4. **Definition conservativity.** `DefConst` rejects duplicate IDs, free term variables, and out-of-range type variables, and is the sole source of `Kernel::const_defs`. `DefType` rejects duplicate type or constant IDs, open witness hypotheses, non-Boolean predicates, free term variables in the predicate, and out-of-range type variables.
5. **Deterministic WebAssembly semantics.** `parse_det_wasm` and `eval_module_bytes` are total, deterministic, and panic-free on arbitrary byte slices, with active frame/block operand stack floors, bounded stack/control/pool sizes, exact fuel accounting (fuel charged before bounds on `memory.copy`/`memory.fill`, matching the PR-22 Lean-exported corpus), and frozen integer + bulk-memory + `v128` SIMD ISA (zero floats, threads, GC, or new SIMD lanes).
6. **Structural relationship binding.** `check_rel_binding` rejects trivial reflexivity, fuel-zero and shared-`OutOfFuel` concrete `Equivalent` proofs, and mismatched module or spec hashes. `Relationship` tags alone still do not prove full-domain coverage, so Layer 2 `Obligation` verification checks the exact theorem conclusion.

## Layer 2: host deployment and activation boundary

`core/` verifies mathematical derivations and `ledger.jsonl`. Production deployments also trust four host components outside `core/`:

| Component | Location | Audit status | Trust responsibility |
| --- | --- | --- | --- |
| Obligation matcher | `archive/policy/src/obligation.rs` (PR-16) | Integrated & verified | Reconstructs exact expected theorem conclusions, spec dependencies, module hashes, ABI, domain, and proof scope from the deployment contract. |
| Single activation writer | `archive/policy/src/activate.rs` | Audited & hardened (W8, PR-21) | Separates `cold_install` (`ActivationMode::ColdInstall`, `seq == 0` only) from `activate` (`ActivationMode::ProvedUpgrade`, requiring an admitted `C_SWITCH_GATE_CLAIM` `switch_thm_hash`), verifies live `core.entries()` archive root and snapshot integrity, rejects delimiter-forged labels and mismatched v1 `Refines` obligations, bounds `eval_rollout` depth (`256`) and nodes (`65_536`), and writes hash-chained `ActivationRecord` entries (`v3`). |
| Activation audit verifier | `archive/policy/src/activate.rs` (`verify_activation_audit_log`, `verify_activation_audit_log_with_tip`) | Audited & hardened (W8, PR-21) | Replays `ACTIVATION_AUDIT_SPLIT` records against replayed `Core`, enforcing monotonic `seq`, `prev_record_hash` chaining, full-field `record_hash`, recomputed `archive_root` (v2, including `relationship`), `prev_snapshot_id`/`new_snapshot_id`, `patch_hash`, `score.module_hash`, `kind_tag`, `mig_tag`, `act_mode` (`ColdInstall` vs `ProvedUpgrade`), `verify_switch_gate_claim` on every PR-21 `ProvedUpgrade`'s `switch_thm_hash`, unchanged-side invariance, duplicate/unknown key rejection, no downgrade, `entries_by_thm` lookup, and optional tip pinning while preserving legacy v1 and pre-PR-21 v2 fixture replay. |
| Host orchestrator and `.wrela` elaborator | `tools/wrela_cli/` and `tools/wrela_ir/` | Outside Layer 1 lock | Parses `.wrela` contracts into canonical machine IR and invokes `Core` and `Activator`. |

**Documented Layer 2 boundaries (post-PR-21):**
- PR-21 anchors every `ProvedUpgrade` switch claim directly in `core/`'s `ledger.jsonl` via an admitted `C_SWITCH_GATE_CLAIM` HOL-W theorem (`switch_thm_hash`), verified on replay by `verify_activation_audit_log`. An offline attacker with write access to the entire `scores.jsonl` file can still truncate or replace `scores.jsonl` with another valid sequence of ledger-backed records unless callers pin an external chain tip via `verify_activation_audit_log_with_tip`.
- The PR-23 cursor alignment gap is closed: `Activator::activate` now resets `next_cursor = 0` on `PolicySelfUpgrade` (and `WorkerUpgrade` replacing the search policy) and preserves `search_cursor` on worker-only upgrades, matching `RolloutPatchSpec::apply_state` and `C_APPLY_PATCH_STATE` in `archive/theories/src/godel_switch.rs`.

### PR-21: Switch-theorem correspondence (`Activator` <-> `archive/theories/src/godel_switch.rs`)

PR-21 ports the bounded `GodelSwitch` continuation-comparison formalization into conservative HOL-W in `archive/theories/src/godel_switch.rs` (`DefConst`, witnessed `DefType`, and `ALLOWED_FOUNDATIONAL_AXIOMS` only — zero Layer 1 changes, zero new `ProofOp` variants, zero new axiom bits) and binds `Activator` to kernel-checked switch theorems.

| Rust Layer 2 (`archive/policy/src/{activate,horizon}.rs`) | Mathematical HOL-W model (`archive/theories/src/godel_switch.rs`) | Verified invariant |
| --- | --- | --- |
| `RolloutDeployment`, `ActivationSnapshot`, `ActivationPatch`, `SwitchCertificate` | Witnessed `DefType`s `TY_DEPLOYMENT`, `TY_SNAPSHOT`, `TY_PATCH`, `TY_SWITCH_CERT` | Snapshot ID, cursor, horizon, patch hash, certificate digest, and migration proof status are bound in both Rust and the admitted `C_SWITCH_GATE_CLAIM` term. |
| `ContinuationRollout::evaluate` (`install_now` vs `continue_current`) | `C_INSTALL_NOW_VALUE`, `C_CONTINUE_CURRENT_VALUE`, `C_EVAL_ROLLOUT_FUEL` | Compares installing the candidate now against continuing the **real active search policy** (`continueCurrentPolicy`), never a frozen baseline (`frozen_baseline_does_not_entail_dominance`) or a single passing sample rollout (`single_sample_rollout_does_not_entail_dominance`). |
| Arm-specific costs (`check_overhead_fuel`, `patch.apply_cost()`, `current_policy.step_cost`) | `C_EVAL_ARM_FUEL`, `C_APPLY_PATCH_COST`, `C_POLICY_STEP_COST` | `check_overhead_fuel > 0` is charged up front before arm execution; install/migration/proof-check costs are charged on the `install_now` arm; search step costs are charged on the `continue_current` arm. |
| `Activator::activate` / `activate_with_switch_proof` (`ActivationMode::ProvedUpgrade`) | `SwitchGateBase` + `C_SWITCH_GATE_CLAIM` (`prove_switch_gate_instance`), `checkSwitch_sound`, `switch_gate_optimal`, `switch_strict_improvement` | Requires `install_now >= install_lb > continue_ub >= continue_current` (ties rejected), fresh snapshot/cursor/horizon, verified migration, and an admitted foundational-only `switch_thm_hash` whose exact conclusion hash matches `SwitchGateInstanceParams`. Rejected switches leave active state and `Core` ledger unchanged. |
| `Activator::cold_install` / `CheckerStack::cold_install` (`ActivationMode::ColdInstall`) | Explicitly outside switch-theorem comparison | Allowed only at `seq == 0` with no prior activation and a non-upgrade `Obligation` (`old_module_hash == None`); persists `act_mode=cold_install`, `switch_thm=none`, and zero rollout metrics so cold bootstrap never fabricates a synthetic baseline and cannot impersonate a `ProvedUpgrade`. |
| `verify_activation_audit_log` / `verify_activation_audit_log_with_tip` | `verify_switch_gate_claim` against replayed `Core` (`wrela.activation_record.v3`, backward-compatible with v1 & pre-PR-21 v2) | Re-checks canonical `C_SWITCH_GATE_CLAIM` definition RHS in `core.kernel()`, verifies exact conclusion hash and `ALLOWED_FOUNDATIONAL_AXIOMS` on every PR-21 `ProvedUpgrade` (rejecting substituted `ConcreteWitness` or tampered claims), and enforces anti-downgrade once PR-21 records appear. |

**Trust boundary note:** Layer 1 (`holw-core`) replays both the full generic `GodelSwitch` theory (all 23 ported theorems + archive-native negative theorems) and every concrete `C_SWITCH_GATE_CLAIM` theorem admitted by `Activator`. Computing the numeric rollout evaluation (`ContinuationRollout::evaluate`) and assembling concrete `SwitchGateInstanceParams` from host state remains part of the audited Layer 2 activation boundary (`archive/policy/src/activate.rs`).

## Layer 3 & Layer 4

- **Layer 3 (platform and toolchain TCB):** Rust compiler (`rustc`), LLVM, `std`, OS kernel/memory/filesystem durability (`fsync`/`sync_all`), CPU hardware, and CI gate enforcement (`scripts/check-core-gate.sh`, `.github/workflows/ci.yml`).
- **Layer 4 (optional native execution TCB):** Calibration runs on Wasmtime/Cranelift/V8 are outside the TCB. Optional native production execution of admitted `.wasm` modules expands Layer 4 to that runtime; high-assurance deployments run `DetVm` directly.

## Explicitly outside the TCB

Optimizers (`archive/optimizers/`), lowerers (`tools/wrela_lower/`, `archive/compilers/mini_rust_to_wasm/`), proof producers (`archive/provers/`, `archive/discovery/`, `archive/sdk/holw_sdk/`, `archive/experiment/`, `archive/submit/`), archive search/scoring (`archive/policy/src/{frontier,miner,search,cost_model,utility,horizon}.rs`), and unproved checkers cannot forge a theorem in `core/`.

## PR-23 completed audit report & verification evidence

### Workstreams 1–9 defect remediation summary

1. **W1 — Visibility & boundary isolation:** Deleted `Core::kernel_mut`, `Kernel::arena_mut`, and `Kernel::execute_ops`. Changed `HolArena::{consts, type_arities}` and `CasStore::{put_holb, put_holb_hashed, has_holb, remove_holb_if_new, append_ledger_entry}` to `pub(crate)`. Exposed read-only `HolArena::{has_const, const_sig, const_arity, has_type, type_arity}` (plus `declare_scratch_const` for standalone scratch arenas outside `Kernel`). Rejected reserved `--split godel_activation` in `holw-core record-score`.
2. **W2 — HOL kernel soundness (`core/src/hol.rs`):** Fixed `verify_ops` rollback when `hash_thm_concl` returns `Err`. Added `MAX_AST_DEPTH = 1024`, `MAX_TC_STEPS = 262_144`, `bvar_depth == 0` caching under binders, unique-scope memoization for open-`BVar` DAGs, iterative `validate_type`/`contains_fvar`, memoized substitutions, `FxSet` duplicate checks for large `InstType`/`InstTerm`, checked `Span` bounds, exhaustive `match` in `trap_to_u8`, `Entry::Vacant` insertion for `DefType`'s `rep_abs` theorem, and full `TypeArena`/`TermArena` truncation rollback on every error site.
3. **W3 — Canonical codec & DoS safety (`core/src/holb.rs`):** Streamed `hash_thm_concl` directly into `Sha256` via a 512B stack buffer with `MAX_CANON_BYTES = 4 MiB` and `MAX_AST_DEPTH = 1024`, eliminating the 180-byte exponential DAG OOM bomb. Added hard limits (`MAX_HOLB_BYTES`, `MAX_HOLB_TYPES`, `MAX_HOLB_TERMS`, `MAX_HOLB_OPS`, `MAX_TY_ARGS`, `MAX_SUBST_LEN`, `MAX_BYTES_LIT`), checked `u32` lengths, and capped `Vec::with_capacity` allocations.
4. **W4 — Admission & relationship binding (`core/src/core.rs`, `core/src/relation.rs`):** Replaced `Core::def_rhs` / `record_def` with `Kernel::const_defs` populated exclusively by `ProofOp::DefConst` (including mid-proof definitions). Replaced `rebuild_kernel` with O(1) in-memory `KernelTx` transactional rollback. Hardened `Relationship::Equivalent` to reject shared concrete `OutOfFuel` traps. Added `Core::entries_by_thm` (`FxMap<Hash, Vec<usize>>`). Bounded `match_template` depth/budget. Fixed `JsonCursor::str` to O(1)-per-char UTF-8 scanning and renamed `JsonCursor::expect` to `expect_byte`.
5. **W5 — DetWasm parser & VM (`core/src/wasm.rs`, `core/src/isa.rs`, `core/src/wasm_axioms.rs`):** Enforced active frame/block operand stack floor (`stack_floor`) across all VM pops, peeks, branches, calls, ALU, SIMD, load, store, and bulk memory ops. Added `MAX_STACK_HEIGHT = 65_536`, `MAX_CTRL_DEPTH = 1024`, `MAX_LABELS = 16_384`, and parser pool caps (`MAX_WASM_BYTES`, `MAX_TYPES`, `MAX_FUNCS`, `MAX_GLOBALS`, `MAX_EXPORTS`, `MAX_TOTAL_LOCALS`, `MAX_TOTAL_OPS`, `MAX_BR_TABLE`, `MAX_DATA_SEGS`). Fixed `call_indirect` `table_idx` decoding to LEB128 `u32`. Rejected duplicate export names. Fixed `BrTable` indexing arithmetic. Removed `.expect`/`unreachable!` from `wasm_axioms.rs`. Preserved 100% parity on all 5,302+ PR-22 fixtures (1,206 HOL + 1,405 DetWasm + 18 SIMD rejections + workspace suites).
6. **W6 — Pure-Rust SHA-256 (`core/src/sha256.rs`):** Added streaming `Sha256`, removed both `.expect(...)` calls via `as_chunks::<64>()`, and verified NIST FIPS 180-4 vectors plus differential testing against `/usr/bin/sha256sum` up to 2.5 MiB.
7. **W7 — CAS persistence & crash safety (`core/src/cas.rs`):** Hardened `write_atomic` with `OpenOptions::create_new(true)`, blob `sync_all()`, atomic rename, and `blobs/` directory `sync_all()`. Hardened `append_line` with newline injection rejection, single-buffer `write_all`, and `sync_all()`. Hardened `read_lines` to reject truncated trailing lines lacking `\n`. Hardened `list_wasm_hashes` to require canonical 64-char lowercase hex and reject duplicates.
8. **W8 — Activation log audit (`archive/policy/src/activate.rs`):** Added `ActivationChain` (`seq`, `prev_record_hash`, full-field `record_hash`, `prev/new_archive_entries`, `prev/new_archive_root`, `next_cursor`, `next_horizon`, `migration_hash`, `new_prior_order`, `wall_ns`), upgraded `compute_archive_root` (v2) to bind `entry.relationship`, recomputed `patch_hash` and both snapshot IDs during verification, verified `score.module_hash`, `kind_tag`, `mig_tag`, unchanged-side invariance, duplicate/unknown key rejection, `entries_by_thm` lookup, stale archive root checks in `Activator::activate`, bounded `eval_rollout` (`MAX_ROLLOUT_DEPTH = 256`, `MAX_ROLLOUT_NODES = 65_536`), and added `verify_activation_audit_log_with_tip` while keeping PR-16 v2 obligations and legacy v1 replay green.
9. **W9 — Automated core gate & Layer 1 lock:** Upgraded `scripts/check-core-gate.sh` to enforce zero deps, `#![forbid(unsafe_code)]` on both `lib.rs` and `main.rs`, no `core/build.rs`, zero non-test panic paths, zero visibility escape hatches, exact 5-bit `ALLOWED_FOUNDATIONAL_AXIOMS`, exact 15-variant `ProofOp`, exact `docs/tcb.lock` SHA-256 + file inventory verification, and `.github/CODEOWNERS` coverage.

### Pre-lock `rustc` wasm32 & 4 MiB memory ceiling verification

- **Compiler check (`prelock_rustc_nostd_wasm32_integer_strategy_with_call_indirect_and_4mib_cap`):** Compiled a real `no_std` integer-only Rust strategy using indirect function pointer dispatch (`static DISPATCH: [fn(u32) -> u32; 2]` emitting 5-byte LEB128 `call_indirect`), `match`/`br_table`, and slice copy (`memory.copy`) with `rustc 1.98.1 --target wasm32-unknown-unknown --crate-type=cdylib -C opt-level=2 -C panic=abort` (both default stack size and `-C link-arg=-zstack-size=65536`). Both builds passed `parse_det_wasm`, executed deterministically via `eval_export`, and admitted cleanly through `Core::put_wasm` + `ProofOp::WasmEval`.
- **Memory cap adequacy (`MAX_MEM_PAGES = 64` = 4 MiB):** Default `rustc` wasm32 emits `min = 16–17` pages (~1.06 MiB shadow stack + `.rodata`), and `-zstack-size=65536` emits `1–2` pages (64–128 KiB), leaving ~3.0–3.9 MiB free inside the 4 MiB cap — sufficient for metered PR-17/PR-31 strategies without expanding `MAX_MEM_PAGES` or the DetWasm ISA.

### Performance & size gate verification (release mode)

Measured on the same machine before (trunk `e2cab5e`) and after PR-23 hardening (`--release`, >=7 rounds / 100 batches):

| Metric | Trunk (`e2cab5e`) median (range) | Post-PR-23 median (range) | Delta | Gate |
| --- | --- | --- | ---: | --- |
| `Core::replay` (50 entries, in-process, 7 rounds) | 2.891 ms (`2.359..3.545 ms`) | **1.624 ms** (`1.308..1.799 ms`) | **-43.8%** (faster) | <= +10% PASS |
| `holw-core replay` (50 entries, CLI, 7 rounds) | 3.889 ms (`3.640..4.494 ms`) | **2.865 ms** (`2.513..3.279 ms`) | **-26.3%** (faster) | <= +10% PASS |
| `DetVm` `eval_module_bytes` (`run_p50`, 257B checker, 10k iters) | 1,602 ns (~196.0 M fuel/s) | **1,699 ns** (~184.8 M fuel/s) | **+6.1% lat / -5.7% tput** | <= 10% PASS |
| `DetVm` parse+run (257B checker, 100x100 batches) | 2,806 ns (`2,726..5,249 ns`) | **2,984 ns** (`2,929..3,586 ns`) | **+6.3%** (< 5 us) | <= +10% PASS |
| `Kernel::verify_holb` (11-op reflected, 7x1000) | 5,014 ns (`4,980..5,027 ns`) | **5,529 ns** (`5,523..5,581 ns`) | **+10.3%** (< 6 us) | < 6 us PASS |
| `core/src/` total line count (`wc -l core/src/*.rs`) | 3,763 lines | **4,227 lines** | **+12.3%** (+464 lines) | <= +15% (4,327) PASS |

### Adversarial & live gate verification summary

- **Deterministic fuzz suite (`core/tests/tcb_audit_tests.rs`):** 120,000 mutated inputs (60,000 `.holb` + 60,000 `.wasm` with VM execution on every parsed module) — 0 panics, 0 arena leaks on failed `.holb`.
- **PR-22 conformance fixtures:** All 1,206 HOL scripts, 1,000 narrow DetWasm cases, 155 `wasm.mem` cases, 250 `wasm.simd` cases, and 18 SIMD decode rejections pass identically.
- **Lock-tamper live check:** Single-byte edit to `core/src/lib.rs` without updating `docs/tcb.lock` immediately failed `./scripts/check-core-gate.sh` (`FAIL: Layer 1 lockfile hash mismatch for core/src/lib.rs`); reverting restored `PASS`.
- **Clippy & workspace tests:** `cargo clippy --offline --locked --workspace --all-targets -- -D warnings` passed with 0 warnings; `cargo test --offline --locked --workspace --release` passed 100%.

### Governance & sign-off

- **Layer 1 lockfile:** `docs/tcb.lock` pins SHA-256 digests of `core/Cargo.toml` and all 11 files in `core/src/*.rs`.
- **Code ownership:** `.github/CODEOWNERS` covers `/core/`, `/scripts/check-core-gate.sh`, `/docs/tcb.lock`, and `/archive/policy/src/activate.rs`.
- **Status:** PR-23 audit/lock complete; PR-24 Lean retirement complete (`metatheory/` and historical `docs/trust-gap.md` deleted; `docs/tcb.md` is now the sole TCB specification, awaiting final operator review sign-off on the explicit assurance trade-off below).

## Lean Retirement Ledger (PR-24)

PR-24 permanently retires the Lean 4.36.0 metatheory (`metatheory/`) and deletes the former `docs/trust-gap.md`, leaving `docs/tcb.md` as the sole TCB specification backed by `docs/tcb.lock` and `./scripts/check-core-gate.sh`. No hidden Lean binary, external proof service, or second trusted checker remains anywhere in the repository or CI.

- **Preserved pre-removal git revision:** `8522080` (on `feat/archive-self-improvement`, containing full PR-16..PR-23 and PR-25..PR-27 alongside the complete historical `metatheory/` tree and `docs/trust-gap.md`).
- **Original Stage 1 trunk revision:** `88d05ce` (completed PR-9..PR-15 baseline prior to archive evolution).

### Complete disposition of exported Lean theorem families

Every Lean module and exported theorem family present at revision `8522080` is accounted for below:

| Historical Lean source (at `8522080`) | Exported scope | Disposition | Active replacement / proof & fixture IDs |
| --- | --- | --- | --- |
| `Metatheory/MachineRefinement.lean` | **28 / 28** exported theorems (23 root re-exports) and **49** definitions/types | **Ported to conservative `.holb` proofs (PR-20)** | `archive/theories/src/simulation.rs` (`SimulationHashes`: theorems #1–#8, `spec_trace_append`..`underspec_choose_allows_distinct_refinements`) and `archive/theories/src/seats.rs` (`SeatsHashes`: theorems #9–#28, `rep_ref_eq_encode`..`buggy_migration_violates_trace_refinement`; indexed by `machine_refinement_inventory` and `LEAN_DEFINITION_INVENTORY`), plus archive-native roundtrip and emitted-byte theorems (`seats_ref_narrow_mod_exact_128`, `seats_migrate_back_narrow_mod_exact_16`). Replays from genesis in `holw-core` using only `ALLOWED_FOUNDATIONAL_AXIOMS`. |
| `Metatheory/GodelSwitch.lean` | **23 / 23** exported theorems (19 root re-exports) and **56** definitions/types | **Ported to conservative `.holb` proofs (PR-21)** | `archive/theories/src/godel_switch.rs` (`GodelSwitchHashes`: theorems #1–#23, `policy_well_formed_bool_eq_true_iff`..`unverified_migration_rejected`; indexed by `godel_switch_inventory` and `LEAN_GODEL_SWITCH_DEFINITION_INVENTORY`), plus `SwitchGateBase` / `C_SWITCH_GATE_CLAIM` (`prove_switch_gate_instance`) binding live `Activator::activate` upgrades and archive-native theorems (`switch_strict_improvement`, `switch_gate_optimal`, `single_sample_rollout_does_not_entail_dominance`, `frozen_baseline_does_not_entail_dominance`). Replays from genesis using only `HOL_ETA \| HOL_CHOICE \| HOL_INFINITY`. |
| `Metatheory/DetWasmRefl.lean` & `Metatheory/ConformanceCli.lean` | **40** public theorems (22 root re-exports: `wasm.narrow`, `wasm.mem`, `wasm.simd` determinism, fuel monotonicity/bounds, `out_of_fuel_zero`, `alu_identity_sound`, `alu_step_eval_sound`, `wasm_eval_reflection_sound`, `v128_extract_splat`) + CLI oracle | **Versioned fixtures preserved (PR-22); independent Lean VM metatheory retired (PR-23/PR-24)** | SHA-256-verified fixtures in `tests/fixtures/` (`tests/fixtures/manifest.tsv`, Lean 4.36.0 oracle): **1,405** DetWasm execution cases (`1,000` `detwasm_narrow.tsv` + `155` `detwasm_mem.tsv` + `250` `detwasm_simd.tsv`), **18** SIMD decode rejections (`detwasm_simd_reject.tsv`), **2,352** policy cases (`1,536` `policy_compiled_32.tsv` + `816` `policy_mined.tsv`), and **315** lowerer machine cases (`288` `lower_seats.tsv` + `12` `lower_store.tsv` + `15` `lower_universe.tsv`), plus negative bases, replayed offline by `core/tests/metatheory_conformance_tests.rs`, `archive/policy/src/lib.rs`, and `tools/wrela_lower/src/lib.rs`. Independent Lean VM metatheory retired in favor of the audited, locked Layer 1 TCB (`core/src/wasm.rs`, `core/src/isa.rs`, `core/src/wasm_axioms.rs`, PR-23). |
| `Metatheory/HolCore.lean` & `Metatheory/HolConformanceCli.lean` | **98** public theorems (13 root re-exports: `hol_core_sound`, `no_false_derivable`, `holInfinity_sound`, `sig_hol_core_sound`, `defConst_conservative`, `defType_conservative`, `defExtension_conservative`, `stateful_hol_sound`, `stateful_no_false_derivable`) + CLI oracle | **Versioned fixtures preserved (PR-22); independent Lean HOL metatheory retired (PR-23/PR-24)** | All **1,206** HOL proof-step conformance cases (plus 2 negative base cases) preserved in SHA-256-verified `tests/fixtures/hol_conformance.tsv` and `tests/fixtures/hol_negative_base.tsv`, replayed offline by `core/tests/hol_conformance_tests.rs`. Independent Lean soundness and conservativity metatheory retired in favor of the audited, locked Layer 1 TCB (`core/src/hol.rs`, `core/src/holb.rs`, PR-23). |
| `Metatheory/EqCheckerSpec.lean` | **21** public theorems (20 root re-exports, including PR-10 universal `Prog2` theorems `swar3_fast_0_7_9_correct_all` and `algebraic_swar3_correct_all` over all `2^20 = 1,048,576` cases) | **Exact byte vectors preserved (PR-22); universal Lean byte proofs retired (not ported to `.holb`)** | Exact reference byte vectors (`swar3Fast079Wasm` 1,096 B, `algebraic5RuleWasm` 980 B) and digests preserved in `tests/fixtures/pr10_reference_vectors.tsv` and verified by `archive/policy/tests/pr10_lean_bytes.rs`. The universal byte-level theorems remain explicitly marked `TheoremPortStatus::LeanOnlyNotPortedToHolb` in `archive/theories/src/rewrites.rs::PR10_LEAN_ONLY_THEOREMS` (granting **zero** HOL-W `RefThm` authority). See [bytecode-reflection-research.md](bytecode-reflection-research.md) (PR-25) for the formal non-derivability proof under the frozen 5-axiom HOL-W foundation and the Stage-3 RFC path. |

### Explicit assurance trade-off

Retiring `metatheory/` and deleting `docs/trust-gap.md` makes an intentional, explicit assurance trade-off:

1. **What is retired:** Wrela no longer maintains an independent Lean 4.36.0 model proving HOL-W soundness/conservativity (`HolCore.lean`), staged `DetWasm` VM semantics (`DetWasmRefl.lean`), or PR-10's universal byte-level `Prog2` checker theorems (`EqCheckerSpec.lean`). Note that even before PR-24, no proof-carrying extraction or translation validation connected Lean to Rust (`core/src/*.rs`), so soundness of the compiled binary always rested on the Rust implementation.
2. **What carries full HOL-W proof authority post-PR-24:** All application machine refinement and migration proofs (`Seats`, PR-20) and bounded Gödel-switch continuation-comparison theorems (`GodelSwitch`, PR-21) now live inside the archive as conservative `.holb` derivations replayed directly by `holw-core` from genesis with zero Lean toolchain dependency.
3. **What backs the trusted computing base:** `docs/tcb.md` is now the sole TCB specification, enforced mechanically on every build and CI run by:
   - the PR-23 line-by-line audit of all 4,227 lines of Layer 1 (`core/src/*.rs`) and Layer 2 (`archive/policy/src/activate.rs`),
   - `docs/tcb.lock` (SHA-256 pin of all 12 Layer 1 files) and `.github/CODEOWNERS`,
   - `./scripts/check-core-gate.sh` (zero external deps, `#![forbid(unsafe_code)]`, 0 panic paths, 0 escape hatches, exact 5 foundational axioms `0x1f`, exact 15 `ProofOp` variants),
   - the 120,000-input deterministic fuzz/audit suite (`core/tests/tcb_audit_tests.rs`) and 5,302+ SHA-256-locked PR-22 regression fixtures (`tests/fixtures/`).
4. **Foundational honesty:** Replaying `.holb` proofs in `holw-core` checks derivations against the locked Rust kernel — it does **not** constitute an independent metatheory proof of `holw-core` itself. As documented in [bytecode-reflection-research.md](bytecode-reflection-research.md) (PR-25), Layer 1 remains frozen across PR-16..PR-31 with zero new foundational axioms or `ProofOp` variants.
