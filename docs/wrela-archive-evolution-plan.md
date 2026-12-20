# Wrela archive evolution and Lean retirement plan (PR-16 to PR-31)

This plan specifies all undelivered work after PR-9 through PR-15 landed on `main` at revision `88d05ce`. It covers four outcomes: moving optimization and proving into the archive, executing a rigorous audit of Wrela's trusted computing base (TCB), retiring Lean and eliminating `docs/trust-gap.md` in favor of [tcb.md](tcb.md), and building autonomous mathematical discovery and recursive policy self-improvement.

Companion documents:

- Target system model and Gödel-machine boundary: [wrela-self-improving-architecture.md](wrela-self-improving-architecture.md)
- Trusted computing base reference: [tcb.md](tcb.md)
- Completed PR-9 through PR-15 history: [wrela-roadmap.md](wrela-roadmap.md)

## PRs in landing order

| Phase | PR | Title | Review-gated |
| --- | --- | --- | --- |
| A. Archive optimization | PR-16 | Require the exact claim at deployment and replay | Yes |
| A. Archive optimization | PR-17 | Make the e-graph one replaceable archive optimizer | No |
| A. Archive optimization | PR-18 | Prove an extracted rewrite and validate emitted bytes | No |
| A. Archive optimization | PR-19 | Let the archive propose theories, not inference rules | No |
| B. Theorem recovery and test fixtures | PR-20 | Recover machine theorems in the archive | No |
| B. Theorem recovery and test fixtures | PR-21 | Separate a switch theorem from a successful rollout | No |
| B. Theorem recovery and test fixtures | PR-22 | Replace all Lean and Lake test dependencies with versioned fixtures | No |
| C. TCB audit and Lean retirement | PR-23 | Audit and harden the trusted computing base | Yes |
| C. TCB audit and Lean retirement | PR-24 | Retire Lean and delete `docs/trust-gap.md` | Yes |
| D. Bytecode reflection research | PR-25 | Decide whether universal bytecode proofs need a new foundation | Yes |
| E. Autonomous discovery | PR-26 | Autonomous typed conjecture generation | No |
| E. Autonomous discovery | PR-27 | Proof search and independently mined lemma admission | No |
| E. Autonomous discovery | PR-28 | Definition invention and representation discovery | No |
| E. Autonomous discovery | PR-29 | Automated discovery of certified decision procedures | No |
| E. Autonomous discovery | PR-30 | Joint program and proof search with proof-cost optimization | No |
| E. Autonomous discovery | PR-31 | Recursively improving mathematical discovery policies | Yes |

## Dependency graph and trunk branching

Three tracks branch directly from trunk (`88d05ce`) and can run in parallel: PR-16, PR-22, and early read-only audit preparation for PR-23.

```text
trunk (88d05ce)
  ├── PR-16 (Exact claim obligations)
  │     ├── PR-17 (Archive optimizers) ── PR-18 (Checked extraction) ── PR-19 (Archive theories)
  │     │                                      │                             ├── PR-25 (Universal bytecode research)
  │     │                                      │                             └── PR-26 (Conjecture generation) ── PR-27 (Lemma admission)
  │     │                                      │                                                                       │
  │     └── PR-20 (Machine proofs) ────────────┼───────────────────────────────────────────────────────────────────────┼── PR-28 (Definition invention)
  │           │                                │                                                                       │        │
  │           └── PR-21 (Switch proofs) ───────┼─────────────────────────────────────────────────────────┐             └────────┴── PR-29 (Decision procedures)
  │                                            │                                                         │                               │
  │                                            └─────────────────────────────────────────────────────────┼───────────────────────────────┴── PR-30 (Joint search)
  │                                                                                                      │                                      │
  │                                                                                                      └──────────────────────────────────────┴── PR-31 (Recursive discovery policies)
  └── PR-22 (Versioned test fixtures) ── PR-23 (Rigorous TCB audit & hardening) ── PR-24 (Retire Lean & delete docs/trust-gap.md)
                                           ▲
         PR-24 also waits on PR-19, PR-20, PR-21, and PR-23 sign-off.
         PR-25 is off the PR-24 critical path and is optional for PR-29.
```

### File ownership summary

| PR | Primary directories and files touched |
| --- | --- |
| PR-16 | `archive/policy/src/{domain.rs,activate.rs,utility.rs}`, `tools/wrela_cli/src/` |
| PR-17 | `Cargo.toml`, `tools/wrela_opt/` (deleted after move), `archive/optimizers/`, `archive/provers/`, `tools/wrela_lower/src/cas_proofs.rs`, `tools/wrela_cli/src/cas_admit.rs` |
| PR-18 | `archive/optimizers/`, `archive/provers/`, `tools/wrela_lower/src/`, `tools/wrela_cli/src/` |
| PR-19 | `archive/theories/`, `archive/provers/`, `archive/optimizers/`, `archive/policy/src/` |
| PR-20 | `archive/theories/`, `archive/machines/`, `archive/policy/src/` |
| PR-21 | `archive/theories/`, `archive/policy/src/activate.rs`, `archive/policy/src/horizon.rs` |
| PR-22 | `core/tests/{hol_conformance_tests.rs,metatheory_conformance_tests.rs}`, `archive/policy/src/lib.rs`, `archive/policy/tests/pr10_lean_bytes.rs`, `tools/wrela_lower/src/lib.rs`, `tests/fixtures/` |
| PR-23 | `core/src/*.rs`, `core/tests/*.rs`, `archive/policy/src/activate.rs`, `scripts/check-core-gate.sh`, `docs/tcb.md`, `docs/tcb.lock`, `.github/CODEOWNERS` |
| PR-24 | `metatheory/` (deleted), `docs/trust-gap.md` (deleted), `docs/tcb.md`, `docs/wrela-architecture.md`, `docs/wrela-self-improving-architecture.md`, `docs/wrela-roadmap.md`, `archive/submit/src/lib.rs`, `.github/workflows/ci.yml` |
| PR-25 | `archive/theories/`, `docs/wrela-archive-evolution-plan.md`, `docs/tcb.md` (research report only unless a new foundation proposal is approved) |
| PR-26 | `Cargo.toml`, `archive/discovery/`, `archive/theories/` |
| PR-27 | `archive/provers/`, `archive/discovery/`, `archive/policy/src/frontier.rs` |
| PR-28 | `archive/discovery/`, `archive/theories/`, `archive/provers/` |
| PR-29 | `archive/discovery/`, `archive/provers/`, `archive/checkers/`, `archive/theories/` |
| PR-30 | `archive/optimizers/`, `archive/provers/`, `archive/policy/src/`, `tools/wrela_cli/src/` |
| PR-31 | `archive/discovery/`, `archive/policy/src/activate.rs`, `archive/policy/src/miner.rs`, `tools/wrela_cli/src/` |

## Trunk baselines at `88d05ce`

Measured on branch `feat/archive-self-improvement` at `88d05ce`:

- `core/src/` size: 3,763 lines across 11 Rust files (`wc -l core/src/*.rs`).
- `holw-core` gate: passes with zero dependencies and `#![forbid(unsafe_code)]` (`./scripts/check-core-gate.sh`).
- Workspace tests: 108 total (`cargo test --offline --locked --workspace -- --list | rg ': test$' | wc -l`).
- Lean-dependent test files: 5 (`core/tests/hol_conformance_tests.rs`, `core/tests/metatheory_conformance_tests.rs`, `archive/policy/src/lib.rs`, `archive/policy/tests/pr10_lean_bytes.rs`, and `tools/wrela_lower/src/lib.rs`), totaling 14 tests that invoke Lake or read `metatheory/`.
- Untested runtime perf baselines: each PR below records its exact trunk baseline measurement before edits land.

---

## PR-16: Require the exact claim at deployment and replay

- [ ] **Depends on:** trunk (`88d05ce`).
- [ ] **Files:** `archive/policy/src/domain.rs`, `archive/policy/src/activate.rs`, `archive/policy/src/utility.rs`, `tools/wrela_cli/src/lib.rs`, `tools/wrela_cli/src/cas_admit.rs`.
- [ ] **Change:** Replace `sound_thm_hash.is_some()` and `Relationship`-label checks with an explicit `Obligation` matcher in `archive/policy/` built on the existing `expected_checker_domain_thm_hash` pattern. Reconstruct the exact expected typed conclusion, spec dependencies, module hashes, ABI, domain, observation relation, and fuel policy from the deployment contract. Keep `ConcreteWitness`, `FiniteDomain`, `UniversalFunction`, `ReachableStateInvariant`, and `UniversalTraceRefinement` scopes distinct. Run the same matcher during selection, `Activator::activate`, and `verify_activation_audit_log`. Persist policy version and required contract inputs with each activation record while keeping legacy ledger replay intact.
- [ ] **Result you see:** `wrela explain` reports the exact verified scope for every deployed machine (128 step cases plus migrations for `Seats`, and encoded trace plus digest for `Store` and `Universe`). A trace-only deployment must declare that scope explicitly.
- [ ] **Unit:** Add negative tests rejecting a singleton witness offered as a full domain, a mutated trace, a wrong module or spec hash, a missing migration proof, and a stale snapshot. Reject insufficient evidence on the CLI bootstrap path and verify that failed activation leaves the incumbent active. Keep a valid historical replay fixture green.
- [ ] **Live:** Run `wrela deploy` and `wrela replay` on `Seats`, `Store`, and `Universe` in fresh temporary CAS directories, then run `wrela explain` and verify the reported scope matches the replayed `thm_hash`.
- [ ] **Perf:** Measure `verify_activation_audit_log` and obligation matching wall time over 100 ledger entries on trunk first; fail if obligation matching adds more than 5 ms per activation check in release mode.
- [ ] **Review gate:** Operator reviews the `Obligation` schema and proof-scope enum before merge.

## PR-17: Make the e-graph one replaceable archive optimizer

- [ ] **Depends on:** PR-16.
- [ ] **Files:** `Cargo.toml`, `tools/wrela_opt/` (moved to `archive/optimizers/`), `archive/optimizers/`, `archive/provers/`, `tools/wrela_lower/src/cas_proofs.rs`, `tools/wrela_cli/src/cas_admit.rs`, `tools/wrela_cli/src/lib.rs`.
- [ ] **Change:** Move `tools/wrela_opt` into `archive/optimizers/` and update workspace members and CLI callers in one change. Keep one implementation of saturation, extraction, cost-guided search, and retention reusing `archive/policy/` scoring. Move proof construction out of `tools/wrela_cli/src/cas_admit.rs` and `tools/wrela_lower/src/cas_proofs.rs` into archive producers built on `archive/sdk/holw_sdk`, keeping ledger mutation in the host admission path. Keep the reference lowerer as a competing producer. Register a metered Wasm strategy in CAS that selects a recipe ID from a fixed catalog and falls back to the baseline on malformed IDs or traps. Store candidate bytes, reproducible recipe versions, and admitted proof references in CAS, not the live e-graph.
- [ ] **Result you see:** `holw-core` and `Core::replay` have zero dependency on any optimizer crate. Swapping the e-graph producer for a no-op producer still compiles via the baseline and replays previously admitted artifacts.
- [ ] **Unit:** Verify identical input plans and scores on `Seats`, `Store`, and `Universe` under a fixed `CostModel` before and after the move. Add tests confirming malformed recipe IDs and trapping strategy modules fall back to the baseline without panicking.
- [ ] **Live:** Deploy `Seats`, `Store`, and `Universe`, remove or disable the e-graph producer in a test binary, and run `holw-core replay --cas <dir>` from genesis with pass status.
- [ ] **Perf:** Measure `wrela search` wall time and peak memory on the three machines on trunk first; fail if moving crates regresses release search wall time by more than 5%.

## PR-18: Prove an extracted rewrite and validate emitted bytes

- [ ] **Depends on:** PR-17.
- [ ] **Files:** `archive/optimizers/`, `archive/provers/`, `tools/wrela_lower/src/`, `tools/wrela_cli/src/`.
- [ ] **Change:** Pass a typed extracted expression from e-graph extraction into lowering for one pure wrapping-`i32` case, starting with `(x + 0) * 1 = x`. Reconstruct the selected rewrite path in `archive/provers/` using `AluIdentity`, `InstTerm`, `MkComb`, `Trans`, and prior `RefThm` lemmas. Admit the symbolic `WASM_STEP` equality as a theorem. Run translation checks and `WasmEval` obligations separately on the final emitted `.wasm` bytes. Never infer an all-input binary theorem from an expression proof alone. Preserve Q16 rounding and epsilon-approximation contracts outside exact wrapping arithmetic.
- [ ] **Result you see:** Extraction alters the emitted WebAssembly instruction sequence, not only `wrela explain` text, and produces an independently replayable `.holb` proof.
- [ ] **Unit:** Add negative controls that inject a false rewrite rule, swap emitted binary bytes, alter a variable binder, or omit a required lemma and confirm each fails verification. Confirm timeout or `Unknown` from the prover falls back to the checked baseline.
- [ ] **Live:** Compile and deploy the wrapping-`i32` test machine, inspect disassembled bytes to verify instruction reduction, and run `holw-core replay --cas <dir>` in a clean process with no e-graph state present.
- [ ] **Perf:** Measure proof generation fuel and `.holb` replay time for the extracted rewrite; fail if emitting and verifying the rewrite proof exceeds 50 ms in release mode or increases runtime fuel over the unoptimized baseline.

## PR-19: Let the archive propose theories, not inference rules

- [ ] **Depends on:** PR-18.
- [ ] **Files:** `archive/theories/`, `archive/provers/`, `archive/optimizers/`, `archive/policy/src/`.
- [ ] **Change:** Package reusable rewrite rules as ordered `DefConst` and witnessed `DefType` definitions plus ordinary `.holb` theorems in `archive/theories/`. Reuse an admitted theorem by `RefThm` in a second, non-e-graph producer. Allow budgeted proposal of candidate rules and finite separating-set probes while rejecting cycles, open hypotheses, and unproved side conditions. Account for proof generation and replay cost separately from execution fuel. Require both a separation theorem for the exact domain and membership proofs for both functions before relying on probe agreement. Keep PR-10's Lean-proved universal `Prog2` theorems (`swar3_fast_0_7_9_correct_all`, `algebraic_swar3_correct_all`) clearly marked as Lean-only until ported to `.holb`.
- [ ] **Result you see:** Two distinct producers reuse one admitted theory theorem via `RefThm` with zero new `ProofOp` variants or axiom bits.
- [ ] **Unit:** Test two producers proving the same goal in separate clean stores and reusing the existing ledger entry instead of appending a competing proof. Reject a circular theory definition and an unproved checker verdict. Include `x == 34` versus `0` and the 33-factor falling product as negative probe controls.
- [ ] **Live:** Run `./scripts/check-core-gate.sh`, admit a theory package in a clean CAS directory, reuse it from a second CLI invocation, and pass `holw-core replay --cas <dir>`.
- [ ] **Perf:** Measure `.holb` byte size and replay `ProofOp` count when reusing a theory via `RefThm` versus inlining; fail if `RefThm` reuse does not reduce replay `ProofOp` count on the benchmark proof.

## PR-20: Recover machine theorems in the archive

- [ ] **Depends on:** PR-16.
- [ ] **Files:** `archive/theories/`, `archive/machines/seats.wrela`, `archive/policy/src/`.
- [ ] **Change:** Inventory every exported theorem in `metatheory/Metatheory/MachineRefinement.lean` before porting. Define state, observation, and trace abstractions in `archive/theories/` using `archive/prelude` and `archive/sdk/holw_sdk` with zero dependency on any optimizer. Derive generic forward-simulation and live-migration preservation lemmas once, delivering any missing induction library as derived theorems rather than axioms. Instantiate the theory for `Seats` covering initialization, all 128 transitions, views, and bidirectional migration. Record which premises cover the mathematical machine and which cover emitted bytes.
- [ ] **Result you see:** `Seats` trace refinement and bidirectional migration replay from genesis as `.holb` theorems in `holw-core` without Lean.
- [ ] **Unit:** Reject double booking, state-dropping migration, and an attempt to satisfy an arbitrary-trace obligation with 128 finite step checks alone.
- [ ] **Live:** Admit the `Seats` theory and proofs into a fresh CAS directory and run `holw-core replay --cas <dir>` to verify every theorem and dependency hash from genesis.
- [ ] **Perf:** Measure clean-slate `Core::replay` wall time for the full `Seats` theory plus refinement proofs; fail if replay exceeds 2 seconds in release mode.

## PR-21: Separate a switch theorem from a successful rollout

- [ ] **Depends on:** PR-20.
- [ ] **Files:** `archive/theories/`, `archive/policy/src/activate.rs`, `archive/policy/src/horizon.rs`.
- [ ] **Change:** Port the bounded `GodelSwitch` continuation-comparison theorem from `metatheory/Metatheory/GodelSwitch.lean` into `archive/theories/` for the declared rollout model. Charge search, proof checking, installation, and migration on the exact arm that incurs them. Compare against continuing the real active policy rather than a frozen or synthetic slower baseline. Separate cold installation from a proved upgrade. Keep the correspondence between Rust `Activator::activate` and the mathematical rollout model documented in `docs/tcb.md`.
- [ ] **Result you see:** The switch gate theorem replays in `holw-core`, and `Activator::activate` binds live policy upgrades to checked switch evidence.
- [ ] **Unit:** Reject a utility tie, stale horizon, stale snapshot cursor, unverified migration, and a faster-looking candidate when continuing pending search yields strictly higher utility. Confirm a single passing sample rollout does not satisfy the general switch theorem.
- [ ] **Live:** Execute a positive policy self-upgrade and a rejected switch in a fresh CAS store, then run `holw-core replay --cas <dir>` and `verify_activation_audit_log`.
- [ ] **Perf:** Measure switch theorem proof check and `Activator::activate` latency on trunk first; fail if checked activation exceeds 50 ms in release mode.

## PR-22: Replace all Lean and Lake test dependencies with versioned fixtures

- [ ] **Depends on:** trunk (`88d05ce`). Can run in parallel with PR-16.
- [ ] **Files:** `core/tests/hol_conformance_tests.rs`, `core/tests/metatheory_conformance_tests.rs`, `archive/policy/src/lib.rs`, `archive/policy/tests/pr10_lean_bytes.rs`, `tools/wrela_lower/src/lib.rs`, `tests/fixtures/` (new versioned corpus and manifest), `.github/workflows/ci.yml`.
- [ ] **Change:** While Lean and Lake still run, export versioned, independently generated fixture corpora with toolchain version, source revision, generator seed, and exact case counts. Capture all 5 Lean-dependent test suites (14 tests total at `88d05ce`): the 1,206 HOL conformance scripts, 1,405 DetWasm execution cases, 18 SIMD decode rejections, `archive/policy` mined and compiled checkers, PR-10 universal `Prog2` reference byte vectors (`swar3Fast079Wasm` and `algebraic5RuleWasm`), and `tools/wrela_lower` machine workloads. Preserve verdicts, conclusions, assumptions, axiom masks, outcomes, traps, and exact fuel counts. Verify both the Lean oracle and Rust produce identical results against the exported corpus before cutover. Replace Lake invocations and direct `metatheory/` file reads across all 5 test files with one shared fixture reader. Never update expected fixture outputs from the checker under test. Provision WABT and any optional calibration runtime in CI independently of Lean.
- [ ] **Result you see:** The entire workspace test suite runs offline with zero Lean, Lake, Elan, or `.lake` dependencies, and zero tests are skipped.
- [ ] **Unit:** Add negative fixture-reader tests confirming a removed case, mutated verdict, shifted conclusion, changed axiom mask, altered opcode, SIMD lane flip, or fuel delta of 1 fails immediately.
- [ ] **Live:** Export a clean source tree excluding `metatheory/` and run `cargo test --offline --locked --workspace` with `PATH` stripped of `lean`, `lake`, and `elan`. All 108+ tests must pass.
- [ ] **Perf:** Measure total `cargo test --offline --locked --workspace` wall time on trunk with Lake versus with fixtures; fail if fixture replay is slower than the Lake-backed suite or takes more than 30 seconds in release mode.

## PR-23: Audit and harden the trusted computing base

- [ ] **Depends on:** PR-22.
- [ ] **Files:** `core/src/*.rs`, `core/tests/*.rs`, `archive/policy/src/activate.rs`, `scripts/check-core-gate.sh`, `docs/tcb.md`, `docs/tcb.lock`, `.github/CODEOWNERS`.
- [ ] **Change:** Execute a line-by-line, adversarial audit of every file in Layer 1 (`core/src/`, 3,763 lines) and Layer 2 (`archive/policy/src/activate.rs` and host admission boundary), fix every soundness, panic, durability, or visibility defect found, encode permanent checks and a lightweight Layer 1 lock into `scripts/check-core-gate.sh` and `.github/CODEOWNERS`, and record verified audit findings and sign-off evidence in `docs/tcb.md`. Do not expand WebAssembly into floats, threads, garbage collection, or broad new SIMD lanes before locking `core/`. Cover all nine required audit workstreams:
  1. **Visibility and boundary isolation:** Audit `Core::kernel_mut` (`core/src/core.rs:204`), `Kernel::arena_mut` (`core/src/hol.rs:726`), and every `pub` method in `core/src/` so external callers cannot mutate theorem, definition, or module tables outside `Core::admit` and `Core::replay`.
  2. **HOL kernel soundness (`core/src/hol.rs`):** Audit all 10 inference rules, `DefConst`, `DefType` (dangling bound variables, extra type variables, witness type variables absent from predicate, `type_rep_abs` caching), `InstType`, `InstTerm`, `RefThm`, `WasmEval`, and `Kernel::rollback` on error at every step.
  3. **Canonical codec and DoS safety (`core/src/holb.rs`):** Prove or exhaustively test injectivity of `encode_term_canonical` and `hash_thm_concl`, add depth and allocation bounds to `decode_holb` so hostile bytes cannot stack-overflow or OOM-panic `core/`.
  4. **Admission and relationship binding (`core/src/core.rs`, `core/src/relation.rs`):** Audit `record_def` (ensure it tracks genuine `DefConst` definitions rather than arbitrary equalities), `check_rel_binding`, `spec_matches_module`, `match_template`, `ALLOWED_FOUNDATIONAL_AXIOMS`, and rollback when `finish_admit` or disk writes fail.
  5. **Deterministic WebAssembly parser and VM (`core/src/wasm.rs`, `core/src/isa.rs`, `core/src/wasm_axioms.rs`):** Audit all 1,396 lines of `wasm.rs` for zero panics on arbitrary bytes, checked address arithmetic (`addr + offset + width`), bulk `memory.copy` and `memory.fill` overlap semantics and bounds-versus-fuel ordering, `i32`/`i64` division and remainder `MIN / -1` traps, shift and rotate masking, `v128` SIMD lane endianness, `call_indirect`, `br_table`, and stack height limits. Cross-check any discovered edge cases against the Lean oracle before PR-24 removes it. Run two narrow pre-lock checks without broadening the ISA: compile one small `no_std` integer-only Rust strategy with `rustc --target wasm32-unknown-unknown` to confirm `parse_det_wasm` accepts it, and verify `MAX_MEM_PAGES = 64` (4 MiB) fits metered PR-17 and PR-31 strategies.
  6. **Pure-Rust SHA-256 (`core/src/sha256.rs`):** Verify NIST FIPS 180-4 vectors (empty, block-boundary 55, 56, 64, and 128 bytes, and multi-megabyte inputs) and differential test against system `sha256sum` or an independent test-only dev-dependency outside `holw-core`.
  7. **CAS persistence and crash safety (`core/src/cas.rs`):** Audit atomic blob writes, `fsync` or corruption handling for `ledger.jsonl` and `scores.jsonl`, truncated-line detection on replay, and duplicate and corrupt blob rejection.
  8. **Activation log audit (`archive/policy/src/activate.rs`):** Audit `ActivationSnapshot`, `compute_archive_root`, `Activator::activate`, and `verify_activation_audit_log` against tampered, reordered, truncated, or forged `scores.jsonl` entries.
  9. **Automated core gate and Layer 1 lock (`scripts/check-core-gate.sh`, `docs/tcb.lock`, `.github/CODEOWNERS`):** Enforce zero external dependencies, `#![forbid(unsafe_code)]`, zero forbidden `unwrap` or `expect` panic paths in parser and decoder modules (or audited invariants), exact `ALLOWED_FOUNDATIONAL_AXIOMS` and 15-variant `ProofOp` checks, and a SHA-256 manifest of `core/src/*.rs` in `docs/tcb.lock` verified on every CI run. Add `.github/CODEOWNERS` covering `core/`, `scripts/check-core-gate.sh`, `docs/tcb.lock`, and `archive/policy/src/activate.rs`. Do not byte-lock Layer 2 (`archive/policy/src/activate.rs`) because PR-16, PR-21, and PR-31 legitimately modify it.
- [ ] **Result you see:** Every TCB file has a signed audit entry in `docs/tcb.md`, every defect found is fixed with a regression test, `docs/tcb.lock` pins the audited `core/src/` hashes, and `scripts/check-core-gate.sh` plus the adversarial fuzz and property test suite pass cleanly.
- [ ] **Unit:** Add deterministic fuzz and property tests covering at least 100,000 mutated `.holb` and `.wasm` inputs (zero panics), canonical-hash non-collision tests, rollback-on-every-error-site tests, NIST SHA-256 vectors, truncated-ledger recovery tests, tampered-activation-log rejection tests, and a `no_std` integer `wasm32-unknown-unknown` decode check.
- [ ] **Live:** Run `./scripts/check-core-gate.sh`, verify an unapproved single-byte edit in `core/src/` without updating `docs/tcb.lock` fails `./scripts/check-core-gate.sh` immediately, run the full adversarial audit suite across `holw-core` and `archive-policy`, and verify `Core::replay` rejects corrupted blobs, truncated `ledger.jsonl` lines, and mutated `scores.jsonl` records on real disk CAS directories.
- [ ] **Perf:** Measure `Core::replay` and `eval_module_bytes` throughput on trunk before any hardening changes; fail if hardening regresses `Core::replay` wall time or `DetVm` execution throughput by more than 10%, or grows `core/src/` by more than 15% without explicit sign-off.
- [ ] **Review gate:** Operator performs explicit sign-off on the completed TCB audit report in `docs/tcb.md` and every code change inside `core/src/`.

## PR-24: Retire Lean and delete `docs/trust-gap.md`

- [ ] **Depends on:** PR-19, PR-20, PR-21, PR-22, and PR-23.
- [ ] **Files:** `metatheory/` (deleted), `docs/trust-gap.md` (deleted), `docs/tcb.md`, `docs/wrela-architecture.md`, `docs/wrela-self-improving-architecture.md`, `docs/wrela-roadmap.md`, `archive/submit/src/lib.rs`, `.github/workflows/ci.yml`.
- [ ] **Change:** Record a final, concise retirement ledger inside `docs/tcb.md` naming the preserved pre-removal git revision and accounting for every exported Lean theorem family: ported to replayable `.holb` (with proof IDs), covered by versioned regression fixtures (PR-22), or retired independent metatheory assurance (HOL soundness, conservativity, VM semantics, and PR-10 `EqCheckerSpec` unless ported). Delete `metatheory/` and delete `docs/trust-gap.md`. Update all remaining references in `docs/` (`wrela-architecture.md`, `wrela-self-improving-architecture.md`, `wrela-roadmap.md`), stale CLI text (`archive/submit/src/lib.rs:653`), and CI workflows to point to `docs/tcb.md`. Leave no hidden Lean binary, external proof service, or second trusted checker.
- [ ] **Result you see:** The repository builds, tests, deploys, and replays with zero `metatheory/` directory, zero `docs/trust-gap.md`, and `docs/tcb.md` as the sole TCB specification.
- [ ] **Unit:** Verify zero dangling references to `trust-gap.md`, `metatheory/`, `lake`, or `leanchecker` in active docs, scripts, tests, and Rust source (`rg` check passes). Verify `ALLOWED_FOUNDATIONAL_AXIOMS` and `ProofOp` count are unchanged from trunk.
- [ ] **Live:** From a clean checkout with no Lean, Lake, or Elan installed, run `./scripts/check-core-gate.sh`, `cargo build --locked --workspace`, `cargo test --locked --workspace`, then compile, deploy, and replay `Seats`, `Store`, and `Universe` in fresh stores plus replay the pre-cutover fixture corpus.
- [ ] **Perf:** Measure clean workspace build and full `cargo test --locked --workspace` wall time; fail if CI test wall time exceeds the PR-22 fixture baseline by more than 5%.
- [ ] **Review gate:** Operator approves the explicit assurance trade-off (retiring independent Lean metatheory in favor of the audited Rust TCB in `docs/tcb.md`) before merge. Stop here if any required application theorem lacks a checked `.holb` replacement or if the TCB audit in PR-23 left open critical defects.

## PR-25: Decide whether universal bytecode proofs need a new foundation

- [ ] **Depends on:** PR-19. Research spike off the PR-24 critical path.
- [ ] **Files:** `archive/theories/` (prototype proofs), `docs/wrela-archive-evolution-plan.md`, `docs/tcb.md` (only if documenting a separate trust-root proposal).
- [ ] **Change:** Attempt to derive a compositional link inside the existing HOL-W foundation from a decoded, registry-bound straight-line `.wasm` module to its symbolic `WASM_STEP` denotation. Today `WasmEval` reflects literal executions and `WASM_STEP` describes ALU operations, and definitions alone do not equate them. If derivable, replay a byte-bound all-input theorem with explicit success conditions and sufficient fuel budgets (rejecting shared `OutOfFuel` traps as productive equivalence). If blocked, document the exact missing premise and require a separate, operator-approved trust-root proposal rather than hiding a new schema under `WASM_SMALL_STEP`.
- [ ] **Result you see:** Either a replayed byte-bound universal theorem in a clean store, or a written impossibility analysis naming the exact missing bridge axiom.
- [ ] **Unit:** Verify negative controls rejecting shared `OutOfFuel` traps and wrong fuel budgets; verify zero changes to `core/src/`.
- [ ] **Live:** Replay any prototype `.holb` proof from genesis via `holw-core replay --cas <dir>` or publish the signed research memo.
- [ ] **Perf:** Measure proof generation and replay cost for the smallest straight-line 2-instruction program; record exact `ProofOp` count and replay milliseconds as the baseline for PR-29.
- [ ] **Review gate:** Operator approves the go or no-go decision on any future trust-root extension.

## PR-26: Autonomous typed conjecture generation

- [ ] **Depends on:** PR-19.
- [ ] **Files:** `Cargo.toml`, `archive/discovery/` (new crate), `archive/theories/`.
- [ ] **Change:** Build a curiosity-driven exploration runner in `archive/discovery/` with an explicit exploration fuel budget separate from demand-driven compilation. Enumerate well-typed expressions and candidate relational statements (algebraic identities, invariants, canonical forms, small-domain separating sets) over admitted `archive/theories/` and `WASM_STEP`. Filter candidates empirically with deterministic boundary words (`0`, `1`, `2`, `31`, `32`, `33`, `i32::MIN`, `u32::MAX`) plus seeded PRNG vectors to cluster equivalence classes and falsify false conjectures early. Deduplicate modulo alpha-equivalence, symmetry, and subsumption by admitted theorems. Store outputs as typed, canonically hashed unproved conjecture records strictly outside `core/`'s CAS ledger.
- [ ] **Result you see:** A seeded exploration run emits a deterministic ranked queue of non-trivial, counterexample-surviving typed conjectures without touching `ledger.jsonl`.
- [ ] **Unit:** Verify deterministic output under a fixed seed and budget. Confirm seeded near-miss impostors (`x == 34` versus `0`, the 33-factor falling product `F_33(x) = 0`, shift-mask wraparound, signed overflow) are falsified. Confirm zero writes to `core/`'s CAS ledger and confirm alpha-renamings and reflexive tautologies are deduplicated.
- [ ] **Live:** Run the discovery CLI against a fresh store seeded with `archive/prelude` and `archive/theories/`, inspect generated conjectures, and verify `holw-core replay --cas <dir>` sees zero new ledger entries.
- [ ] **Perf:** Measure conjecture throughput (candidates evaluated per second) and peak RSS at a 10,000-candidate budget; fail if evaluation drops below 5,000 candidates per second in release mode or exceeds 256 MiB RSS.

## PR-27: Proof search and independently mined lemma admission

- [ ] **Depends on:** PR-26.
- [ ] **Files:** `archive/provers/`, `archive/discovery/`, `archive/policy/src/frontier.rs`.
- [ ] **Change:** Connect an autonomous proof-search loop in `archive/provers/` that consumes both curiosity-driven conjectures (PR-26) and demand-driven compiler subgoals. Combine rewriting via admitted `RefThm` lemmas, algebraic normalization, finite case splitting, and Levin-style budgeted tactic dovetailing to emit closed `.holb` proofs using only existing `ProofOp` variants and `ALLOWED_FOUNDATIONAL_AXIOMS`. Admit proved theorems via `Core::admit` under `Relationship::Theorem`. Extend Pareto and MAP-Elites retention in `archive/policy/src/frontier.rs` to index lemmas across proof cost saved, downstream `RefThm` reuse, generality, description length, and novelty niches so stepping-stone lemmas survive without immediate compilation utility.
- [ ] **Result you see:** Wrela independently conjectures, proves, admits, and reuses a reusable lemma not hand-authored in the seed library.
- [ ] **Unit:** Reject open hypotheses, forbidden axiom bits, circular `RefThm` dependencies, and unproved empirical conjectures. Verify MAP-Elites retains a stepping-stone lemma in an unpopulated niche.
- [ ] **Live:** Run autonomous discovery plus proof search in a fresh CAS directory, verify at least one newly mined lemma lowers `ProofOp` count on a downstream benchmark proof via `RefThm`, then run `holw-core replay --cas <dir>` with `archive/discovery/` excluded.
- [ ] **Perf:** Measure downstream benchmark `ProofOp` count and `Core::replay` wall time before and after lemma mining; fail if the mined lemma does not strictly reduce `ProofOp` count or if Pareto and MAP-Elites index maintenance exceeds 5 ms at 1,000 lemmas.

## PR-28: Definition invention and representation discovery

- [ ] **Depends on:** PR-20 and PR-27.
- [ ] **Files:** `archive/discovery/`, `archive/theories/`, `archive/provers/`.
- [ ] **Change:** Extend autonomous discovery beyond fixed vocabulary to propose conservative `ProofOp::DefConst` abstractions (anti-unifying recurring subterms and proof motifs across admitted theorems) and witnessed `ProofOp::DefType` representations, sufficient statistics, and homomorphisms (`abs`, `rep`, `migrate`) over `.wrela` machine theories. Require every `DefType` candidate to carry a checked nonemptiness proof `⊢ P w`, and every representation to carry checked homomorphism and observation-preservation theorems (plus migration where stateful). Enforce acyclic definitions, closed right-hand sides, zero free type variables, and canonical deduplication.
- [ ] **Result you see:** Wrela proposes and admits a new `DefConst` abstraction that compresses downstream `.holb` proofs and a witnessed representation homomorphism replayed from genesis.
- [ ] **Unit:** Reject `DefType` without a valid nonemptiness witness, cyclic or open-variable `DefConst`, and lossy representations that break observation preservation. Verify zero new `ProofOp`s or axioms.
- [ ] **Live:** Run definition invention on the `Seats` and `WASM_STEP` corpus in a fresh CAS store and verify `holw-core replay --cas <dir>` replays all new definitions and compressed proofs from genesis.
- [ ] **Perf:** Measure total `.holb` proof bytes across the target proof corpus before and after `DefConst` abstraction; fail if total proof bytes do not strictly decrease.

## PR-29: Automated discovery of certified decision procedures

- [ ] **Depends on:** PR-27 and PR-28. Optional PR-25 for byte-level universal targets; symbolic and finite-domain targets do not wait on PR-25.
- [ ] **Files:** `archive/discovery/`, `archive/provers/`, `archive/checkers/`, `archive/theories/`.
- [ ] **Change:** Generalize separating-set and normal-form checkers (such as `Prog2`'s 3-input set and the 34-probe wrapping-`i32` polynomial property) into an archive discovery pipeline for specialized decision procedures, including XOR-affine bit-vector deciders, small-modulus polynomial deciders, canonical-form normalizers, and finite-domain partitioners. Keep two artifacts separated for every procedure `C` over fragment `F`: an untrusted executable decider or proof generator, and a `core/`-admitted soundness theorem proving that fragment membership for `p, q ∈ F` plus `C`'s checked condition entails the target equivalence in HOL-W. Require consumers to instantiate the soundness theorem and discharge fragment membership for concrete targets.
- [ ] **Result you see:** Wrela discovers, certifies, and applies at least two distinct fragment decision procedures to prove new equivalences strictly cheaper than brute-force enumeration or general tactic search.
- [ ] **Unit:** Reject an out-of-fragment impostor (`x == k` versus `0`), an undersized separating set (`n - 1` probes or missing basis vector), and an uncertified Wasm checker returning `1`.
- [ ] **Live:** Discover and certify two fragment procedures (for example, an XOR-affine `WASM_STEP` fragment and a small-modulus polynomial or canonical-table fragment) in a fresh store, prove new equivalences with them, and replay the entire store via `holw-core replay --cas <dir>` without the discovery engine.
- [ ] **Perf:** Measure proof generation wall time and `.holb` replay `ProofOp` count for the certified decision procedures versus general tactic search on the same target equivalences; fail if either generation time or replay `ProofOp` count does not improve by at least 2x.

## PR-30: Joint program and proof search with proof-cost optimization

- [ ] **Depends on:** PR-18, PR-27, and PR-29.
- [ ] **Files:** `archive/optimizers/`, `archive/provers/`, `archive/policy/src/`, `tools/wrela_cli/src/`.
- [ ] **Change:** Unify implementation search and proof search under one budgeted `compile(spec, deployment, archive, budget)` loop so program structure and proof structure co-evolve. Treat proof generation cost (`cert_prod_fuel`), `.holb` byte size, and `Core::replay` cost (`check_fuel` and `ProofOp` count in `ScoreRecord`) as first-class archive objectives alongside runtime fuel and code size. Allow search to favor implementations inside cheap certified decision-procedure fragments (PR-29) or trigger demand-driven lemma mining (PR-27) when a strong candidate stalls proof search. Add post-hoc proof compression to discover strictly shorter `.holb` derivations of existing `thm_hash` conclusions without mutating historical ledger hashes.
- [ ] **Result you see:** Joint program and proof search solves compilation under a fixed total budget where decoupled generate-then-prove stalls, and proof compression shrinks replay cost on existing archive theories.
- [ ] **Unit:** Reject any candidate where lower proof cost attempts to violate deployment contract limits. Reject any compressed proof that adds a hypothesis or widens `used_axioms`. Verify compressed derivations produce bit-identical `thm_hash` values.
- [ ] **Live:** Run `wrela compile` under a fixed total budget (`search + cert_prod + check + rollout`) comparing joint versus decoupled search on a `.wrela` machine or algebraic workload, and replay all admitted outputs cleanly.
- [ ] **Perf:** Measure total budget consumed (`search_fuel + cert_prod_fuel + check_fuel`) and replay `ProofOp` count before and after compression; fail if joint search does not beat decoupled search on total budget or if proof compression fails to reduce corpus `ProofOp` count.

## PR-31: Recursively improving mathematical discovery policies

- [ ] **Depends on:** PR-21 and PR-30.
- [ ] **Files:** `archive/discovery/`, `archive/policy/src/activate.rs`, `archive/policy/src/miner.rs`, `tools/wrela_cli/src/`.
- [ ] **Change:** Package mathematical discovery and proof-search policies (conjecture grammars, counterexample schedules, tactic-selection priors, MAP-Elites niche weights, and demand-versus-curiosity budget splits) as archive-hosted, metered WebAssembly strategy modules selected through `Activator::activate`. Authorize policy self-modification only when a checked continuation-comparing switch theorem (PR-21) proves `V_D(s, installNow(p)) > V_D(s, continueCurrentPolicy)` with all discovery, proof-generation, replay-check, migration, and installation costs charged on the arm that incurs them. Pin deployment contracts, required proof obligations, `core/` verification rules, and utility `U_D` as immutable to the policy.
- [ ] **Result you see:** An archive-hosted discovery and prover policy upgrades its own grammar or prior through `Activator::activate`, strictly improving total horizon utility on a held-out benchmark suite while every step replays from genesis.
- [ ] **Unit:** Reject a candidate policy that attempts to raise score by weakening proof obligations or skipping replay, reject a faster-looking candidate when continuing the incumbent's pending discovery wins, and reject stale snapshot, cursor, or horizon proofs.
- [ ] **Live:** Run a full end-to-end discovery, certification, and policy self-upgrade cycle in a fresh CAS directory, run `./scripts/check-core-gate.sh`, run `holw-core replay --cas <dir>`, and run `verify_activation_audit_log`.
- [ ] **Perf:** Measure held-out benchmark horizon utility (certified jobs completed plus obligations discharged per unit total fuel) before and after policy self-upgrade; fail if the upgraded policy does not strictly exceed continuing the incumbent policy across the full metered horizon.
- [ ] **Review gate:** Operator reviews the utility-pinning invariants and held-out benchmark results before merge.

## Beyond PR-31

Self-hosting the HOL-W checker inside a minimal deterministic virtual machine so the checker implementation and proof format can be replaced automatically via relative soundness (`Prov_{K'}(φ) -> Prov_K(φ)`) is Stage 3 in [wrela-self-improving-architecture.md](wrela-self-improving-architecture.md#5-three-stage-architectural-trajectory). It is out of scope for PR-16 through PR-31.
