# Manual production-source audit (27 extracted roots, 30 audited theorems)

This directory is not a Cargo package. No runtime, Cargo command, test, gate, or CI job uses it. It is not a second admission path. The proofs verify Aeneas translations of 27 production Rust entry points in `core/src/` plus an independent Lean 4 semantic soundness model of the 10-rule HOL-W kernel; they do **not** verify all of `holw-core`, OS/IO wrappers, or the machine code produced by `rustc`.

## Reproduce offline

Use the local, prebuilt Aeneas checkout (`AENEAS_ROOT`, default `$HOME/.local/src/aeneas`) at `6aaefc2be07fd1dc53a4074c383c29b33ff369fb`, its Charon checkout at `bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9`, the Rust toolchain required by Charon, Lean 4.36.0, and the populated `backends/lean/.lake/packages` cache at the revisions in `lake-manifest.json`. Git, Bash, Python 3, and Lake are needed. From this directory:

```sh
./check.sh              # re-extract, diff, build, and audit all 30 theorems
./check.sh regenerate   # update the committed generated file after a source change
```

`check.sh` checks the revisions, links local dependencies, disables network Git and Cargo access and Lake build-cache downloads, and invokes Charon directly on `../../core/src/lib.rs` with 27 `--start-from` production roots across `decisions`, `hol`, `holb`, `isa`, `wasm_axioms`, `wasm`, `core`, and `sha256`. There is no separately maintained Rust mirror or `#[cfg(verification)]` feature. Aeneas emits `Holw.lean` (4,493 LOC) from LLBC without patching, and the checked-in file must compare byte-for-byte. Temporary LLBC, regenerated Lean, build products, and audit output live under `.work/` and `.lake/`.

`Proofs.lean` imports four modular Lean proof suites (`Decisions.lean`, `HolKernelProofs.lean`, `DetVmBridgeProofs.lean`, and `RegistrationCryptoProofs.lean`, totaling 3,738 LOC of proofs) using Aeneas's total-correctness predicate (`spec`), which excludes both failure (panics/OOB/overflow) and divergence in the translated computation. A Rust `Err` is an ordinary value, not a translation failure. `check.sh` rejects any forbidden token (`sorry`, `admit`, `axiom`, `sorryAx`, `unsafe`, `opaque`) across all `.lean` files and runs `Audit.lean` to verify all 30 `CoreAudit` theorems depend only on `{propext, Classical.choice, Quot.sound}`.

## Bug discovered and fixed during extraction

Audit of `core/src/hol.rs` found that inserting a type or term referencing a missing or forward arena ID assigned depth `1`, permitting cyclic arena graphs to bypass `MAX_AST_DEPTH` checks on scratch arenas. `core/src/hol.rs` now saturates missing/forward child depths to `u16::MAX`, backed by two regression tests in `core/tests/arena_depth_tests.rs`.

## Exact coverage (30 audited `CoreAudit` theorems)

| Module | Audited theorems | Proven properties over production `core/src/` |
| --- | --- | --- |
| `Decisions.lean` (234 LOC) | `inferenceDecisions`, `vmDecisions`, `chargeBulk`, `dirtyTotal`, `registrationDecisions`, `appendEnvelope`, `envelopeInjective` | Exact hypothesis discharge, transitivity side conditions, axiom union and forbidden mask; totality and agreement of 17 block and 14 symbolic ALU ops, widened load/store bounds, page clearing, overflow-safe fuel charging, bulk fuel charging, and dirty-page bitmap setting; exact registration evidence/bridge checks, strict widened rollout dominance, WCHK envelope framing, and envelope injectivity without assuming hash injectivity. |
| `HolKernelProofs.lean` (979 LOC) | `holKernelAudit`, `witnessedSubtype`, `encodeFromNodesTotal`, `readCountSpec`, `holKernelSoundness`, `holKernelConsistent` | Exact `DefConst`/`DefType` closedness and type-variable bounds (`check_definition`), conservative witnessed subtype abstraction/representation (`witnessedSubtype`), exact de Bruijn `BVar` lookup (`check_bvar`), arena `type_kind`/`dest_fun`/`term_kind`/`dest_eq` totality, `.holb` LEB128 reader totality and bounds (`read_u8`, `read_u64`, `read_u32`, `read_count`), `trap_to_u8` injectivity, depth-bounded canonical term serialization totality (`encode_from_nodes`), plus a 2-element Boolean semantic soundness and consistency (`¬ ⊢ FALSE`) proof for the 10-rule HOL-W logic. |
| `DetVmBridgeProofs.lean` (1,094 LOC) | `detVmBridgeAudit`, `signedBoundary`, `blockAluCorrespondence`, `symbolicAluCorrespondence`, `writeBytesPreservesDirty`, `prepareMemoryZeroIsolation` | Exact `charge_step`, `charge_pages`, and `initial_memory` fuel/bounds; totality of all 60 `isa::eval_alu` ops, signed `INT_MIN / -1` and div-by-zero boundary behavior, exact correspondence of all 17 `BlockAluOp` and 14 `SymbolicAluOp` evaluators with `isa::eval_alu`; operand stack floor checks (`pop`, `pop_i32`, `pop_i64`, `pop_v128`, `eval_alu_floor`, `check_block_end`, `write_slot`); totality of all 13 `exec_load` and 8 `exec_store` kinds; exact `mark_range_dirty` bitmap invariant (`writeBytesPreservesDirty`); and full dirty-page bitmap reset proving `VmScratch::prepare_memory` zeroes every previously dirtied byte (`prepareMemoryZeroIsolation`). |
| `RegistrationCryptoProofs.lean` (1,431 LOC) | `wchkExactAcceptance`, `rolloutArithmetic`, `packChecked`, `sha256Total`, `sha256CompressFips180_4`, `fromHexBytesSpec`, `exactPackWchkInputSpec`, `decodeNatNumeralSpec`, `canonNatUniqueVal`, `verifySwitchArgsSpec`, `checkerChainSoundness` | Exact `WCHK` `Ok(Some(I32(1)))` acceptance (`check_wchk_outcome`); exact overflow-safe rollout utility arithmetic (`eval_rollout`); unconditional 16 MiB WCHK envelope packing (`pack_wchk_input_into`); totality of `sha256` and exact equivalence of `sha256::compress` to the mathematical FIPS 180-4 compression function (`sha256CompressFips180_4`); exact 64-byte ASCII hex decoding (`from_hex_bytes`); exact `CONST_PACK_WCHK_INPUT` argument-order recognizer (`is_exact_pack_wchk_input`); canonical binary `Nat` numeral decoding and value uniqueness (`decode_nat_numeral`, `canonNatUniqueVal`); end-to-end 21-argument switch-gate verification (`verify_switch_args`); and combined checker-chain dispatch invariants (`checkerChainSoundness`). |

Aeneas, Charon, their Rust/Lean library semantics, and the Lean 4.36.0 kernel are part of the assurance argument for these results. `#print axioms` checks proof dependencies, not the correctness of Charon/Aeneas translation. Allocator exhaustion, OS filesystem durability, and `rustc`/LLVM code generation are outside these theorems.

## Unresolved coverage (deferred to Stage 4)

`./check.sh whole` remains a diagnostic, not a passing audit. The pinned Aeneas version still rejects constructs inside larger unextracted wrappers (such as early returns inside outer loops in `core.rs`, `hol.rs::build_detvm_block_concl`, and the main `wasm.rs::run_vm` interpreter dispatch loop).

There is **not yet** a single whole-crate Aeneas proof covering the top-level `run_vm` dispatch loop, full `Kernel::verify_ops` / `Core::admit` / `Core::replay` transaction/IO orchestration, `holb` full decoding, `relation.rs` JSON parsing, or `cas.rs` filesystem persistence. Extracting those remaining pure-Rust components and proving the pinned `C_PROV_HOLW` encoding sound in Lean 4 are scheduled in Stage 4 (PR-47 and PR-48).
