# Wrela Staged Roadmap (Post-`v1/holw-mvp`)

Follow-up plan built on top of `v1/holw-mvp` (`a691105`) plus the narrow-lowering and checker-specification fixes. Each phase is scoped as one reviewable PR with explicit verification gates and zero new trusted axioms in `core/`.

**Next:** Stage 2 work (PR-16 through PR-31, including the PR-23 TCB audit, PR-24 Lean retirement, and autonomous mathematical discovery) lives in [wrela-archive-evolution-plan.md](wrela-archive-evolution-plan.md). Stage 3 work (PR-32 through PR-41, covering multi-silicon cost calibration, proved error bounds, scalable `DetVm` composite checkers, typed effects, and agent diagnostics) lives in [wrela-stage3-godel-machine-plan.md](wrela-stage3-godel-machine-plan.md). Stage 4 work (PR-42 through PR-52, covering epistemic `specs/` separation, disjoint write-zone isolation, the machine-readable archive catalog with blind curation, the unified ~800-line CompCert C99 Layer-0 `ChkISA` kernel with `v2:sha512+sha3_512` dual-family hashing, minimal verified `specs/policy/` (`PR-50b`), retirement of Rust Layer 1, `specs/bridges/`, and Aeneas, dual-prover Coq plus Lean 4 verification, and durable CAS + GitHub Releases) lives in [wrela-stage4-trust-architecture-plan.md](wrela-stage4-trust-architecture-plan.md). Stage 5 work (PR-53 through PR-59, turning the compiler and CLI itself into a self-hosted four-part composite `.wrela` machine with 14-law `SafeDefaultsV1`, verified bijective prose, agent proof accelerators, and `stage1 == stage2` fixed-point bootstrap) lives in [wrela-stage5-self-hosted-compiler-plan.md](wrela-stage5-self-hosted-compiler-plan.md). Stage 6 work (PR-60 through PR-66, adding `0x07` algebraic effects and `PosixDisk` crash models, ~45 to 60 emitted-instruction flat native ISA and OS/Web/WebGPU ABI tables, standalone zero-`libc` native `WrelaCompiler` binaries, and retiring `tools/wrela_shell/` and `effect_launcher.c` down to the ~900 LOC executable TCB floor) lives in [wrela-stage6-native-targets-plan.md](wrela-stage6-native-targets-plan.md). Stage 7 work (PR-67 through PR-75, implementing the 14-Pillar Challenge Ladder, the speculatively pre-verified agent proof assistant `wrela suggest`/`wrela hammer`, Stage 7 spec review and zero-noise authoring ergonomics, first-class `Durable<T>` state `part`s and declarative `deploy` cloud topology/budget over flat `specs/clouds/` tables, in-universe `TensorCore` neural search and offline neural synthesis/training, and the zero-trust federated CAS archive) lives in [wrela-stage7-challenge-ladder-plan.md](wrela-stage7-challenge-ladder-plan.md) and [wrela-challenge-ladder.md](wrela-challenge-ladder.md), paired with the unified target architecture reference in [wrela-target-architecture.md](wrela-target-architecture.md). See [tcb.md](tcb.md) for the sole trusted computing base reference and Lean Retirement Ledger, and [wrela-self-improving-architecture.md](wrela-self-improving-architecture.md) for the historical Stage 1-3 architecture. PR-9 through PR-15 below record the completed Stage 1 history at revision `88d05ce` (prior to PR-20..PR-24 porting machine/switch proofs to `.holb`, replacing Lean test oracles with versioned fixtures, and retiring the Lean tree).

## Architectural Principles (Locked In)

1. **Dedicated `.wrela` surface syntax (not `no_std` Rust):** Authors write abstract state-machine specifications (`machine`, `state`, `view`, `on`, `require`, `next`, `reply`, `invariant`, `part`, `contract`, `deploy`). `mini_rust_to_wasm` remains solely as an optional low-level escape hatch for hand-written/mined archive candidates.
2. **Observational refinement with flexible internal state:** Specs define *observable* inputs, replies, views, and ordered effects — never internal representation or intermediate state. Specs support intentional underspecification (`choose`, `contract` `ε`-error bounds) so refinement means *allowed behavioral subset* rather than bit-identical internal steps. Live hot-swaps require a verified `migrate : Rep_old → Rep_new` preserving the abstraction relation.
3. **Exocompilation + translation validation:** Keep `core/` tiny and target-agnostic; externalize optimization (equality saturation, DBSP-style Incremental View Maintenance, algorithm–schedule separation, bit-hacks, search) outside the kernel and validate emitted Wasm bytes per run.
4. **Holistic deterministic Wasm semantics + decoupled `CostModel`:** Grow **one** verified Wasm target family in stages (`wasm.narrow` → `wasm.mem` → `wasm.simd`) while keeping execution **semantics** separate from a pluggable deterministic **`CostModel`** (unit fuel → weighted ALU + memory stride/locality + SIMD `v128` + branch/lane divergence, calibrated against native Wasmtime/Cranelift wall time without invalidating correctness proofs).
5. **Four-layer separation of "good":** Contract (hard correctness & deployment limits) ≠ Untrusted Search (unconstrained proposers + OOPS-style archive-adaptive Levin dovetailing) ≠ Archive Retention (Pareto frontier + MAP-Elites stepping-stone diversity) ≠ Gödel Switch Gate (scalar expected utility `E[U_D(installNow)] > E[U_D(continueCurrentPolicy)]`).
6. **Inspectable elaborator boundary:** Expose a canonical core IR (`explain`) to audit `.wrela → Machine IR` lowering until the elaborator itself is verified.

## Dependency Graph

```text
PR-9  (Deranged Archive Mining Experiment + Pareto/QD Archive + Archive-Backed Levin Search)
  ├──► PR-10 (Universal Prog2 Checker Proof in Lean)
  ├──► PR-11 (Wrela `.wrela` Machine IR + Data Refinement + `Seats` Twice + Live Migration)
  │      └──► PR-12 (`part` Composition + IVM `Store` + Schedule/ε-Contract `Universe` + `wasm.mem`)
  │             └──► PR-14 (Holistic Wasm CostModel [stride/SIMD/divergence] + E-Graph/OOPS CLI)
  └──► PR-13 (Bounded Self-Referential Gödel Switch Gate in Lean + Rust)
         └──► PR-15 (Trust-Gap Closure: `HolCore` Conservativity + HOL Conformance + `wasm.simd`)
```

## Phase Breakdown

### PR-9: Deranged Archive Mining Experiment & Archive-Backed Search
- **Goal:** Stress-test `HOL-W` + Lean narrow-DetWasm **before** building the full `Wrela` language: (1) mine wild narrow-DetWasm implementations of `Prog2` equivalence checking into the CAS archive to measure real speedups and feel the boundary friction firsthand, and (2) run **Pareto / MAP-Elites retention** and **OOPS-style archive-adaptive Levin search** on top of the archive.
- **Concrete families to mine** (exploiting the 157 `Prog2` classes, 100 singletons, and 3-input universal separating sets `(0, 7, 9)`, `(1, 7, 12)`, `(1, 8, 15)`):
  - 3-input unrolled separating set.
  - Zero-loop 3-lane SWAR (8 bits/lane in one `i32`, mask `0x000f0f0f`) + precomputed 16-entry `op0(INIT)` constant table.
  - Singleton-bitmask short-circuit (8 `i32` bitmasks = depth-3 tree) + 6-bit non-singleton class LUT (57 classes -> 5 entries per `i32`).
  - 64-word bit-packed 8-bit canonical class LUT + syntactic fast-path.
  - Direct `WasmBuilder::finish_narrow_verified` vs `mini_rust_to_wasm` candidates to identify compiler friction.
- **Archive-backed search:**
  - Compute the Pareto frontier `(train_fuel, code_size, peak_pair_fuel)` plus behavioral/family niches (MAP-Elites) across all certified archive entries.
  - Run flat vs archive-adaptive Levin Universal Search (`slice = floor(2^k · P(p))` in DetVm fuel, where archived primitives become short `log2(|Archive|)` codewords) over compositional recipes `(fastpath, evaluator, basis)`.
- **Files:**
  - `archive/policy/src/frontier.rs` (Pareto + MAP-Elites archive + deployment constraint filter)
  - `archive/policy/src/miner.rs` (mined families, compositional archive building blocks, flat vs adaptive Levin search)
  - `archive/submit/src/lib.rs` & `archive/submit/src/main.rs` (`archive-submit mine --cas <dir>`)
- **Verification gates:**
  - Unit: every candidate passes `finish_narrow_verified()`, 65,536/65,536 canonical pairs (plus nonzero high witness bits), and `certify_and_admit_checker` with zero non-foundational axioms; deterministic Pareto & Levin phase-budget tests.
  - Live: Lean `conformance_cli` matches Rust `outcome` and exact `fuel_used` on every mined candidate across training + held-out; `holw-core replay` passes from genesis.
  - Perf: fuel, peak fuel over all 65,536 pairs, code size, and 7-round interleaved release wall-clock speedup vs `eq_checker_v0` (59,236 fuel) and the 5-rule winner (11,798 fuel); total search fuel for flat vs adaptive Levin search.
  - Review: log concrete friction notes feeding `PR-11`; confirm `core/` untouched (`./scripts/check-core-gate.sh`).

### PR-10: Universal `Prog2` Checker Proof in Lean *(Historical — retired in PR-24; see [tcb.md](tcb.md))*
- **Goal:** Prove `EqCheckerCorrectAll` (all `2^16` `Prog2` pairs / `2^20` `(p, q, x)` words) for the best algebraic and SWAR/separating-set checkers from `PR-9`.
- **Historical artifacts (preserved at `8522080`; byte vectors in `tests/fixtures/pr10_reference_vectors.tsv`):**
  - Historical `EqCheckerSpec.lean` (machine-checked proofs of the 3-input separating set property, SWAR lane independence, and the 5 algebraic rules; retired in PR-24 and marked `LeanOnlyNotPortedToHolb` in `archive/theories/src/rewrites.rs` — see [tcb.md](tcb.md) and [bytecode-reflection-research.md](bytecode-reflection-research.md))
- **Verification gates (at Stage 1):**
  - Unit + Live: historical Lean 4.36 kernel check passed with standard axioms `[propext, Classical.choice, Quot.sound]` only (zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

### PR-11: `.wrela` Machine IR, Data Refinement & `Seats` Compiled Twice
- **Goal:** Build the dedicated `.wrela` surface language and canonical `Machine<S, E, O>` IR (including intentional underspecification, `explain` dump, and exocompilation lowering primitives), prove general forward-simulation trace refinement, and compile `Seats` into two independently validated narrow-DetWasm plans (reference vs bitset) plus a verified live state-migration function `migrate`.
- **Files:**
  - `tools/wrela_ir/` (parser, typechecker, canonical `Machine` IR, `explain` printer)
  - `tools/wrela_lower/` (reference lowering + bitset data-refinement lowering + `migrate` emitter targeting `finish_narrow_verified`)
  - Historical `MachineRefinement.lean` (ported 28/28 to conservative HOL-W `.holb` proofs in `archive/theories/src/{simulation,seats}.rs` in PR-20; see [tcb.md](tcb.md))
  - `archive/machines/seats.wrela`
- **Verification gates:**
  - Unit: exhaustive 128-case `(state, event)` refinement proof for both `Seats` plans; migration proof (`abs_bitset(migrate(ref)) == abs_ref(ref)`); negative controls rejecting double-booking and state-dropping migration.
  - Live: both plans pass versioned fixture conformance (`tests/fixtures/lower_seats.tsv`), admit refinement + migration proofs in CAS, and replay cleanly.
  - Perf: bitset plan strictly lower fuel and code size than reference plan on box-office trace.
  - Review: domain rules stay outside `core/`; canonical IR printed by `explain` is auditable.

### PR-12: `part` Composition, DBSP-Style IVM (`Store`), Physics (`Universe`) & `wasm.mem`
- **Goal:** Add `part` composition (strict state ownership, atomic multi-machine events, acyclic views), expand the verified target from `wasm.narrow` to `wasm.mem` (bounded linear memory + bulk ops), and validate two non-trivial vertical slices:
  - `Store` (relational views + DBSP-style Incremental View Maintenance / maintained secondary index vs full scan).
  - `Universe` + `Observatory` (`Q16` physics with algorithm–schedule separation [AoS vs SoA, loop fusion], explicit `ε`-accuracy contract hook, and `History<T>` composition).
- **Files:**
  - `core/tests/metatheory_conformance_tests.rs` & `tests/fixtures/detwasm_mem.tsv` (historical `DetWasmRefl.lean` retired in PR-24; see [tcb.md](tcb.md))
  - `tools/wrela_ir/src/compose.rs` (flattening, ownership, acyclicity, atomic rollback)
  - `tools/wrela_lower/src/{ivm_plan.rs,physics_plan.rs}` (maintained index / IVM + AoS/SoA schedule lowering)
  - `archive/machines/{universe,store,history,observatory}.wrela`
- **Verification gates:**
  - Unit: atomicity rollback tests; index maintenance on insert/update/delete/owner-change; `Q16` exact-step and `ε`-error contract negative control (reject approximate plan without explicit `contract`).
  - Live: differential conformance on `wasm.mem` modules (preserved in PR-22 fixtures); randomized trace equivalence between reference and optimized plans.
  - Perf: IVM/indexed `Store` beats full scan on read-heavy trace; fused SoA `Universe` beats AoS baseline.

### PR-13: Bounded Self-Referential Gödel Switch Gate
- **Goal:** Formalize the continuation-comparing switch gate `checkSwitch(D, s, p, cert) = accept → Authorize(D, s, p)` comparing `V_D(s, installNow(p)) > V_D(s, continueCurrentPolicy)` over a metered finite-horizon rollout (including search, proof, check, migration, and install costs), where the search policy itself is an archive-hosted Levin/OOPS strategy whose prior/grammar is upgradable. Unify Rust promotion onto one snapshot-bound `activate` writer.
- **Files:**
  - Historical `GodelSwitch.lean` (ported 23/23 to conservative HOL-W `.holb` proofs in `archive/theories/src/godel_switch.rs` in PR-21; see [tcb.md](tcb.md))
  - `archive/policy/src/activate.rs` (single snapshot-bound `activate` writer rejecting stale snapshot/cursor/horizon or unverified migration)
  - `archive/experiment/src/search.rs` & `archive/submit/src/lib.rs` (unify both promotion paths onto `activate`)
- **Verification gates:**
  - Unit: positive self-modification test (policy upgrades its own enumeration order / Levin prior); negative test rejecting a faster candidate when continued search wins; negative tests for stale snapshot/cursor/horizon and forged cert.
  - Live: `checkSwitch_sound` replays from genesis in `holw-core` (`archive/theories/src/godel_switch.rs`, PR-21); clean-slate CAS replay verifies every activation from genesis.
  - Perf: switch check overhead charged inside rollout budget and stays under threshold.

### PR-14: Holistic Deterministic Wasm `CostModel` + E-Graph / OOPS Deployment Optimizer
- **Goal:** Decouple execution semantics from a pluggable, deterministic **`CostModel`** inside the holistic Wasm scoring engine (weighted ALU, deterministic memory stride/locality, SIMD `v128` lanes, and branch/lane divergence penalties, calibrated against native Wasmtime/Cranelift wall time). Generalize `PR-9`'s search across arbitrary `.wrela` machines with equality saturation (`egg`-style rewrites), MAP-Elites + Pareto archive retention, and scalar deployment selection `U_D`.
- **Files:**
  - `archive/policy/src/cost_model.rs` (deterministic weighted ALU, stride/locality, SIMD, and branch/divergence cost models + calibration harness against native Wasmtime runs)
  - `archive/policy/src/utility.rs` (scalar deployment utility `U_D`, hard-constraint filters, `explain` rationale)
  - `tools/wrela_opt/` (equality saturation over normalized Machine IR expressions + cost-guided extraction)
  - `tools/wrela_cli/` (`compile`, `mine`, `search`, `explain`, `deploy`, `replay`)
- **Verification gates:**
  - Unit: same archive selects different Pareto champions under different `CostModel` / deployment caps (e.g., `code_size <= 2 KiB` vs throughput vs SIMD-weighted); stepping-stone test showing a MAP-Elites niche unlocks a new frontier winner; cost-model changes never invalidate cached correctness proofs.
  - Live: end-to-end `wrela compile -> mine -> search -> explain -> replay` on `Seats`, `Store`, and `Universe`; calibration report comparing deterministic Wasm score vs native Wasmtime wall time.
  - Perf: Pareto/QD archive maintenance stays sub-millisecond at 1,000+ plans.

### PR-15: Trust-Gap Closure (`HolCore` Conservativity + HOL Conformance + `wasm.simd`) *(Historical — superseded by [tcb.md](tcb.md) in PR-23..PR-24)*
- **Goal:** Mechanize the remaining high-priority Stage 1 gaps and extend verified Wasm semantics to `wasm.simd`:
  - `HolType.ind`, `HolInfinity`, and stateful `DefConst` / `DefType` conservativity in historical `HolCore.lean`.
  - HOL proof-step differential conformance (1,206 cases preserved in `tests/fixtures/hol_conformance.tsv` in PR-22).
  - Verified deterministic `v128` integer SIMD subset paired with differential tests (250 + 18 cases preserved in `tests/fixtures/detwasm_simd*.tsv`), plus explicit documentation of optional native AOT execution hops (now maintained in [tcb.md](tcb.md)).
- **Files (active post-PR-24):**
  - `core/tests/hol_conformance_tests.rs` & `tests/fixtures/hol_conformance.tsv`
  - `core/tests/metatheory_conformance_tests.rs` & `tests/fixtures/detwasm_simd*.tsv`
  - [tcb.md](tcb.md) (superseding the retired historical trust-gap document and Lean files preserved at `8522080`)
- **Verification gates:**
  - Unit + Live: 1,206 HOL proof-step conformance cases and 250+18 SIMD conformance cases pass offline via versioned fixtures; `./scripts/check-core-gate.sh` passes.
