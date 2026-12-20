# Wrela Staged Roadmap (Post-`v1/holw-mvp`)

Follow-up plan built on top of `v1/holw-mvp` (`a691105`) plus the narrow-lowering and checker-specification fixes. Each phase is scoped as one reviewable PR with explicit verification gates and zero new trusted axioms in `core/`.

**Next:** [Archive-owned optimization and Lean retirement](#archive-owned-optimization-and-lean-retirement) starts at PR-16, followed by [Autonomous mathematical discovery and recursive self-improvement](#autonomous-mathematical-discovery-and-recursive-self-improvement) (PR-25..PR-30). See [wrela-self-improving-architecture.md](wrela-self-improving-architecture.md) for the target system architecture and Gödel-machine boundary. PR-9 through PR-15 below are the original plans, not a record that every verification gate shipped.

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

### PR-10: Universal `Prog2` Checker Proof in Lean
- **Goal:** Prove `Metatheory.EqCheckerSpec.EqCheckerCorrectAll` (all `2^16` `Prog2` pairs / `2^20` `(p, q, x)` words) for the best algebraic and SWAR/separating-set checkers from `PR-9`.
- **Files:**
  - `metatheory/Metatheory/EqCheckerSpec.lean` (machine-checked proofs of the 3-input separating set property, SWAR lane independence, and the 5 algebraic rules)
- **Verification gates:**
  - Unit + Live: `lake env leanchecker Metatheory` passes with standard axioms `[propext, Classical.choice, Quot.sound]` only (zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

### PR-11: `.wrela` Machine IR, Data Refinement & `Seats` Compiled Twice
- **Goal:** Build the dedicated `.wrela` surface language and canonical `Machine<S, E, O>` IR (including intentional underspecification, `explain` dump, and exocompilation lowering primitives), prove general forward-simulation trace refinement in Lean, and compile `Seats` into two independently validated narrow-DetWasm plans (reference vs bitset) plus a verified live state-migration function `migrate`.
- **Files:**
  - `tools/wrela_ir/` (parser, typechecker, canonical `Machine` IR, `explain` printer)
  - `tools/wrela_lower/` (reference lowering + bitset data-refinement lowering + `migrate` emitter targeting `finish_narrow_verified`)
  - `metatheory/Metatheory/MachineRefinement.lean` (general trace-refinement induction + live-migration preservation theorem)
  - `archive/machines/seats.wrela`
- **Verification gates:**
  - Unit: exhaustive 128-case `(state, event)` refinement proof for both `Seats` plans; migration proof (`abs_bitset(migrate(ref)) == abs_ref(ref)`); negative controls rejecting double-booking and state-dropping migration.
  - Live: both plans pass Lean `conformance_cli`, admit refinement + migration proofs in CAS, and replay cleanly.
  - Perf: bitset plan strictly lower fuel and code size than reference plan on box-office trace.
  - Review: domain rules stay outside `core/`; canonical IR printed by `explain` is auditable.

### PR-12: `part` Composition, DBSP-Style IVM (`Store`), Physics (`Universe`) & `wasm.mem`
- **Goal:** Add `part` composition (strict state ownership, atomic multi-machine events, acyclic views), expand the verified target from `wasm.narrow` to `wasm.mem` (bounded linear memory + bulk ops in `DetWasmRefl.lean`), and validate two non-trivial vertical slices:
  - `Store` (relational views + DBSP-style Incremental View Maintenance / maintained secondary index vs full scan).
  - `Universe` + `Observatory` (`Q16` physics with algorithm–schedule separation [AoS vs SoA, loop fusion], explicit `ε`-accuracy contract hook, and `History<T>` composition).
- **Files:**
  - `metatheory/Metatheory/DetWasmRefl.lean` & `core/tests/metatheory_conformance_tests.rs` (bounded linear memory semantics + bulk fuel monotonicity + differential conformance)
  - `tools/wrela_ir/src/compose.rs` (flattening, ownership, acyclicity, atomic rollback)
  - `tools/wrela_lower/src/{ivm_plan.rs,physics_plan.rs}` (maintained index / IVM + AoS/SoA schedule lowering)
  - `archive/machines/{universe,store,history,observatory}.wrela`
- **Verification gates:**
  - Unit: atomicity rollback tests; index maintenance on insert/update/delete/owner-change; `Q16` exact-step and `ε`-error contract negative control (reject approximate plan without explicit `contract`).
  - Live: differential Lean-vs-Rust conformance on `wasm.mem` modules; randomized trace equivalence between reference and optimized plans.
  - Perf: IVM/indexed `Store` beats full scan on read-heavy trace; fused SoA `Universe` beats AoS baseline.

### PR-13: Bounded Self-Referential Gödel Switch Gate (Lean + Rust)
- **Goal:** Formalize the continuation-comparing switch gate `checkSwitch(D, s, p, cert) = accept → Authorize(D, s, p)` in Lean comparing `V_D(s, installNow(p)) > V_D(s, continueCurrentPolicy)` over a metered finite-horizon rollout (including search, proof, check, migration, and install costs), where the search policy itself is an archive-hosted Levin/OOPS strategy whose prior/grammar is upgradable. Unify Rust promotion onto one snapshot-bound `activate` writer.
- **Files:**
  - `metatheory/Metatheory/GodelSwitch.lean` (snapshot `s`, deployment `D`, metered rollout semantics, executable `checkSwitch`, soundness theorem `checkSwitch_sound`, positive + negative examples)
  - `archive/policy/src/activate.rs` (single snapshot-bound `activate` writer rejecting stale snapshot/cursor/horizon or unverified migration)
  - `archive/experiment/src/search.rs` & `archive/submit/src/lib.rs` (unify both promotion paths onto `activate`)
- **Verification gates:**
  - Unit: positive self-modification test (policy upgrades its own enumeration order / Levin prior); negative test rejecting a faster candidate when continued search wins; negative tests for stale snapshot/cursor/horizon and forged cert.
  - Live: `lake env leanchecker Metatheory` verifies `checkSwitch_sound` with standard axioms only; clean-slate CAS replay verifies every activation from genesis.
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

### PR-15: Trust-Gap Closure (`HolCore` Conservativity + HOL Conformance + `wasm.simd`)
- **Goal:** Mechanize the remaining high-priority gaps in `docs/trust-gap.md` and extend verified Wasm semantics to `wasm.simd`:
  - `HolType.ind`, `HolInfinity`, and stateful `DefConst` / `DefType` conservativity in `HolCore.lean`.
  - HOL proof-step differential conformance (`HolConformanceCli.lean` vs `core/src/hol.rs`).
  - Verified deterministic `v128` integer SIMD subset in `DetWasmRefl.lean` paired with differential tests, plus explicit documentation of any optional Wasmtime/Cranelift native AOT execution hop in `docs/trust-gap.md`.
- **Files:**
  - `metatheory/Metatheory/HolCore.lean`
  - `metatheory/Metatheory/DetWasmRefl.lean` (`v128` integer SIMD ops)
  - `metatheory/Metatheory/HolConformanceCli.lean` & `core/tests/hol_conformance_tests.rs`
  - `docs/trust-gap.md`
- **Verification gates:**
  - Unit + Live: `lake env leanchecker Metatheory` passes with standard axioms only; 1,000+ HOL proof-step differential conformance cases and SIMD differential cases match Rust identically; `./scripts/check-core-gate.sh` passes.

## Archive-owned optimization and Lean retirement

**Draft against `feat/wrela-roadmap` at `1b88f8e` (PR-9 through PR-15 included; Lean-free build/test experiment measured on `2d1843e`).** The target is a repository that builds, tests, admits proofs and replays deployments without Lean. A future optimizer can replace the e-graph without changing the checker. Removing an optimizer must not prevent replay of anything it produced.

### What can go away, and what cannot

In an exported copy of `2d1843e` without `metatheory/`, Lean, Lake or a cached CLI, `cargo build --locked --offline --workspace` succeeded. `wrela deploy` and `wrela replay` succeeded with fresh stores for Seats, Store and Universe. With Node and WABT available, `cargo test --locked --offline --workspace --no-fail-fast` passed 94 tests and failed 12 trying to invoke Lake. **The runtime already stands alone.** The work is to replace the test oracle and decide which mathematical claims survive.

Lean independently models the calculus and parts of the VM. It does not verify the compiled Rust checker. Conversely, replaying `.holb` proofs in that checker cannot independently establish the checker's own soundness. A Lean-free repository can preserve application theorems as checked proofs and regressions as test vectors. It cannot claim equivalent independent metatheory on that basis. If continuously rechecking that metatheory is a release requirement, stop before deletion.

### Two designs

1. **Extend reflection.** Add `ProofOp::Check { checker, claim, cert }` or new `WasmAxiomKind` schemas for symbolic execution. Easy to consume, but treating a guest's `true` as a theorem would put that guest in the trust root. New semantics under an existing axiom bit are still new trust. Reject this path for this series.
2. **Compile proposals to existing proofs (chosen).** A producer may search however it likes. A consumer supplies the goal. The only proof format crossing into `core/` is `.holb`. Even a proved checker must instantiate its soundness theorem and prove its premises, not just return a Boolean.

```text
archive/policy       require(contract, candidate, snapshot) -> Obligation
archive/optimizers   propose(machine, budget) -> Candidate { wasm, optional_explanation }
archive/provers      prove(obligation, explanation?, prior_theorems) -> [Holb] | Unknown
core                 Core::admit(holb, relationship) -> AdmitEntry; Core::replay(cas)
archive/policy       match_evidence(obligation, replayed_entries) -> Eligible | Reject
                     Activator::activate(...) -> ActivationRecord
```

These are proposed boundaries, not new trusted APIs. `core/` alone owns the theorem environment, module bytes and admission ledger. `archive/theories/` supplies ordered definitions and lemmas, not a second theorem store. Producers receive read-only inputs, never a mutable kernel or ledger. `archive/policy/` owns deployment requirements and the single activation path. `tools/wrela_cli/` orchestrates and reports. Archive **source** is replaceable code; the **CAS** records durable artifacts and evidence. E-classes, work queues and failed searches are disposable. Moving Rust source is not sandboxing: externally supplied code runs only through bounded execution, never as a native plugin with write access.

```text
PR-15 baseline ─┬─ 16 Scope ── 17 Archive optimizers ── 18 Checked extraction ── 19 Reusable theories
               │       └─ 20 Machine proofs ── 21 Switch proofs
               └─ 22 Test oracle
23 Lean retirement requires 19, 20, 21 and 22 plus the assurance decision below.
24 Universal bytecode research can start after 19. It is not a prerequisite for 23.
```

### PR-16: Require the exact claim at deployment and replay

**Depends on:** PR-14 and PR-15 baseline.

- Extend the existing `expected_checker_domain_thm_hash` pattern in `archive/policy/`. Build an `Obligation` from the selected contract, actual module hashes, spec definitions, ABI, domain, observation and fuel policy. Reconstruct the expected typed conclusion and dependencies. Match verified entries, not `sound_thm_hash.is_some()`, a `Relationship` label or a producer-supplied scope. Keep IR equality, concrete executions, finite step coverage, all-input equality and trace refinement distinct. Cost rankings prove none of them.
- Use the same matcher in selection, `Activator::activate` and activation audit replay. Keep the required contract fixed by deployment, not by the replaceable search policy. Persist the policy version and required inputs with the activation record. Preserve old ledger replay without upgrading old claims. `wrela explain` must say what was checked: Seats has 128 step cases and separate migrations; Store and Universe currently bind an encoded trace and expected digest. A trace-only deployment must explicitly ask for that scope.

**Gate:** reject a singleton offered as a full domain, a changed trace, wrong module/spec, missing migration and stale snapshot. Reject insufficient evidence even on the CLI bootstrap path. Keep a valid historical replay fixture. Failure leaves the incumbent active.

### PR-17: Make the e-graph one replaceable archive optimizer

**Depends on:** PR-16.

- Move `tools/wrela_opt` into `archive/optimizers/` and update the workspace and CLI callers in the same change. Keep one implementation of saturation, extraction, cost-guided search and retention. Reuse `archive/policy` scoring. Move proof construction out of `tools/wrela_cli/src/cas_admit.rs` and `tools/wrela_lower/src/cas_proofs.rs` into archive producers built on `archive/sdk/holw_sdk`; keep mutation in the host admission path. Split moves by crate if necessary to keep the dependency graph acyclic.
- Preserve the reference lowerer as a competing producer. Store candidate bytes, reproducible recipe/version and admitted proof references, not the live graph. A proposal can be ranked before certification but cannot activate. Distinguish an archive source crate from an executable CAS entry: first register a metered Wasm strategy that chooses a recipe ID from a fixed catalog. Feed malformed IDs or traps to the baseline fallback. Do not claim the entire native e-graph is hot-swappable Wasm.

**Gate:** same three machines, same input plans and scores under a fixed cost model. Replace the e-graph with a no-op producer, then replay previously admitted results without either optimizer. No optimizer dependency in `holw-core`.

### PR-18: Prove an extracted rewrite and validate the bytes it actually emits

**Depends on:** PR-17.

- `run_egraph_over_machine` currently reports extracted strings while `search_machine_plans` lowers named plans separately. Pass a typed extracted expression into lowering for one pure wrapping-i32 case. Start with `(x + 0) * 1 = x`. In `archive/provers/`, reconstruct the selected path using existing `AluIdentity`, `InstTerm`, `MkComb`, `Trans` and prior `RefThm` lemmas. Only the final proof matters; speculative unions have no authority.
- Admit the symbolic `WASM_STEP` equality as a theorem. Separately run the existing translation checks and `WasmEval` obligations on the final registered binaries. Never infer a theorem about all binary inputs from an expression proof. Preserve Q16 rounding and approximation contracts outside exact arithmetic.

**Gate:** show that extraction changes the emitted instructions, not just `explain`. A false rewrite, swapped binary, changed binder or missing lemma must fail the corresponding check. On `Unknown` or timeout use the checked baseline. Replay from an empty process without the explanation graph.

### PR-19: Let the archive propose theories, not inference rules

**Depends on:** PR-18.

- Package one reusable rule as ordered `DefConst`/witnessed `DefType` definitions and ordinary theorems. Reuse the admitted conclusion by `RefThm` in a second, non-e-graph producer. Allow search to propose new rules and probe sets under a budget; reject cycles, hidden hypotheses and unproved side conditions. Account for proof generation and replay cost separately from execution fuel.
- For a probe-based proof require **both** a separation theorem for the exact domain and membership proofs for both functions, then agreement on every required probe. Start with a small finite domain. The experimental 34-probe polynomial rule is not in Rust. Until the word model, separation and binding proofs replay, its vector is a search hint only. PR-10's universal `Prog2` theorems (`swar3_fast_0_7_9_correct_all`, `algebraic_swar3_correct_all`) are proved in Lean (`Metatheory/EqCheckerSpec.lean`), not yet ported as replayable `.holb` proofs in `archive/theories/`.

**Gate:** two producers prove the same goal in separate clean stores; reuse the existing entry rather than appending a competing proof for the same theorem and relationship. Reject a circular theory and an unproved checker verdict. Keep `x == 34` versus zero and the 33-factor falling product as negative controls. No new axiom bits, schemas or `ProofOp`s.

### PR-20: Recover machine theorems in the archive

**Depends on:** PR-16.

- Inventory the statements in `MachineRefinement.lean` before porting. Build the required state, observation and trace definitions in `archive/theories/` using the existing prelude and SDK; no dependency on any optimizer. Derive the generic simulation and migration lemmas once. Instantiate for Seats with initialization, step coverage, views and migration in both directions. Record which premises describe a mathematical machine and which are actually discharged for bytes. If a necessary induction library is missing, deliver that prerequisite first; do not turn it into an axiom.

**Gate:** replay the declared `.holb` goals and dependencies from genesis. Reject double booking and a state-dropping migration. Checking 128 cases alone must not satisfy an arbitrary-trace goal.

### PR-21: Separate a switch theorem from a successful rollout

**Depends on:** PR-20.

- Port the bounded `GodelSwitch` decision theorem to an archive theory for the declared rollout model. Keep the Rust activation implementation and its correspondence to the model separate in the trust audit. Charge search, proof checking, installation and migration on the correct arm. Compare against continuing the actual policy, not a frozen or synthetic slower incumbent. Treat cold installation separately from a proved upgrade.

**Gate:** replay the model theorem and a real activation record. Reject a tie, stale horizon, unverified migration and an apparently faster patch when continued search wins. A successful sample rollout is not the general theorem.

### PR-22: Remove Lake from the test path before removing the proofs

**Depends on:** PR-15 baseline. Can land first.

- While the old oracles run, export versioned, independently generated request/response fixtures with toolchain, source revision, generator seed and case counts. Capture the full `hol_conformance_cli` and `conformance_cli` suites (baseline: 1,206 HOL scripts, 1,405 VM executions and 18 SIMD decode rejections), plus policy candidates and lowering workloads. Preserve verdicts, conclusions, assumptions, axiom use, outcomes, traps and fuel where exposed. Compare both runners against the same corpus before cutover. Never update expected answers from the checker under test.
- Use one test-only fixture reader in `core/tests/hol_conformance_tests.rs`, `core/tests/metatheory_conformance_tests.rs`, `archive/policy/src/lib.rs` and `tools/wrela_lower/src/lib.rs`. Keep generated property tests and mutation controls. Frozen vectors are regression tests, not ongoing independent differential verification; record that loss. Provision WABT and a native calibration runtime in CI independently of Lean.

**Gate:** all 12 Lake-dependent tests have replacements, not skips. Fail on a removed case, changed verdict, conclusion, axiom mask, opcode, SIMD lane or fuel unit. Run the whole workspace from a clean source export without Lean, Lake, Elan or `.lake` caches.

### PR-23: Retire Lean with an explicit assurance decision

**Depends on:** PR-19, PR-20, PR-21 and PR-22.

- In `docs/trust-gap.md` account for each exported theorem family: replayable `.holb` statement and proof IDs, regression coverage only, or retired independent assurance. Include HOL soundness/consistency and conservativity, VM semantics and fuel results, PR-10 universal `Prog2` checker proofs (`EqCheckerSpec.lean`), machine/switch results and any experimental files actually merged. Preserve a reproducible pre-removal revision. Never mark a theorem ported on the strength of a matching name or fixture.
- **Stop** if a required application theorem has no checked replacement or the loss of independent assurance is unacceptable. Otherwise remove `metatheory/`, toolchain/build hooks, remaining test launchers and any merged Lean-only demo. Update current claims, CLI text, CI and regeneration instructions. No hidden external proof service, prebuilt Lean executable or second trusted checker.

**Gate:** clean checkout with no Lean tools or artifacts: `./scripts/check-core-gate.sh`, `cargo build --locked --workspace`, `cargo test --locked --workspace`, then compile, deploy and replay all three machines in separate fresh stores and replay the pre-cutover corpus. Check that the allowed foundation and proof format did not grow. A passing suite is not a self-proof of the kernel.

### PR-24: Decide whether universal bytecode proofs need a new foundation

**Depends on:** PR-19. Research only, outside the Lean-removal critical path.

- Try to derive a compositional link from a decoded, registry-bound straight-line program to its symbolic denotation. Today `WasmEval` reflects literal executions and `WASM_STEP` describes ALU operations; definitions alone do not equate them. An archive-defined interpreter theorem is about that interpreter until the link is proved. If blocked, document the missing premise and require a separate trust-root proposal, not a new schema hidden under `WASM_SMALL_STEP`.

**Gate:** success means replaying a byte-bound all-input result with explicit success conditions and sufficient budgets. `Equivalent` currently requires matching positive fuel: use a common sufficient cap for equality and separate claims for each bound. Reject shared out-of-fuel traps as productive equivalence. Without this proof, report only the narrower scope and keep the optimization experimental.

## Autonomous mathematical discovery and recursive self-improvement

**Companion architecture:** [wrela-self-improving-architecture.md](wrela-self-improving-architecture.md). PR-16 through PR-23 move optimization, proving and theories into the archive and retire Lean behind a fixed, scrutinized Rust trust root (`core/`). PR-25 through PR-30 add the third pillar — **independent mathematical discovery** — and close the three mutually reinforcing loops (**mathematical discovery ↔ better checking ↔ better search**) without adding any new `ProofOp`s or foundational axioms.

```text
PR-19 Reusable theories ── 25 Conjecture mining ── 26 Lemma search & admission
                                                        │
PR-20 Machine proofs ───────────────────────────────────┴─► 27 Definition & representation invention
                                                        │        │
                                                        └────────┴─► 28 Certified decision procedures
                                                                          │
PR-18 Checked extraction ─────────────────────────────────────────────────┴─► 29 Joint program/proof search
                                                                                   │
PR-21 Switch proofs ───────────────────────────────────────────────────────────────┴─► 30 Recursive discovery policies

PR-24 (universal bytecode bridge) is optional for PR-28: symbolic/algebraic/finite-domain decision procedures do not wait on it.
```

### PR-25: Autonomous typed conjecture generation

**Depends on:** PR-19.

- Add a curiosity-driven exploration runner in `archive/discovery/` with an explicit exploration fuel budget, separate from demand-driven compilation. Enumerate well-typed expressions and candidate relational statements (algebraic identities, reachable-state invariants, canonical forms, small-domain separating sets) over admitted `archive/theories/` and `WASM_STEP` operations.
- Filter candidates empirically using deterministic boundary words (`0`, `1`, `2`, `31`, `32`, `33`, `i32::MIN`, `u32::MAX`) plus seeded PRNG vectors to cluster equivalence classes and falsify false conjectures early. Deduplicate modulo α-equivalence, symmetry/commutativity normalization and subsumption by already-admitted theorems. Record outputs as typed, canonically hashed **unproved conjecture records** strictly outside `core/`'s admission ledger. Empirical agreement never admits a theorem.

**Gate:** deterministic candidate output under a fixed seed and budget; falsifies seeded near-miss impostors (`x == 34` vs `0`, the 33-factor falling product `F_33(x) = 0`, shift-mask wraparound and signed overflow edge cases); zero writes to `core/`'s CAS ledger before proof; deduplication blocks trivial α-renamings and reflexive tautologies.

### PR-26: Proof search and independently mined lemma admission

**Depends on:** PR-25.

- Wire an autonomous proof-search loop in `archive/provers/` consuming both curiosity-driven conjectures (PR-25) and demand-driven compiler subgoals. Combine archive-backed rewriting via prior `RefThm` lemmas, algebraic normalization, finite case splitting and Levin-style budgeted tactic dovetailing to emit standalone `.holb` proofs using only existing `ProofOp`s and `ALLOWED_FOUNDATIONAL_AXIOMS`.
- Admit proved closed theorems (`hyps.is_empty()`) via `Core::admit` under `Relationship::Theorem`. Extend `archive/policy/`'s Pareto + MAP-Elites retention (`frontier.rs`) to score and index admitted lemmas across proof-cost saved, downstream `RefThm` reuse fan-in, generality, description length and novelty niches so stepping-stone lemmas survive without immediate compilation utility. Retention controls prover/optimizer indexing; `core/`'s append-only ledger stays immutable.

**Gate:** autonomously discovers, proves and admits at least one non-trivial reusable lemma absent from the hand-authored seed set and demonstrates measurable `ProofOp` or fuel reduction when a downstream prover reuses it via `RefThm`. Negative controls: reject open hypotheses, forbidden axiom bits, circular `RefThm` graphs and unproved conjectures. Clean-slate `Core::replay` reproduces every admitted lemma with `archive/discovery/` removed.

### PR-27: Definition invention and representation discovery

**Depends on:** PR-20 and PR-26.

- Extend autonomous discovery beyond fixed vocabulary to propose conservative `ProofOp::DefConst` abstractions (anti-unifying recurring subterms and proof motifs across admitted theorems) and witnessed `ProofOp::DefType` representations / sufficient statistics / homomorphisms `(abs, rep, migrate)` over `.wrela` machine theories (`Seats`, `Store`, `Universe` sub-components).
- Require every `DefType` candidate to carry a checked nonemptiness proof `⊢ P w`, and every invented representation to carry checked homomorphism / observation-preservation theorems (plus migration preservation where stateful). Enforce acyclic definitions, closed RHS terms, zero free type variables and deterministic deduplication so independently rediscovered equivalent definitions do not bloat the namespace.

**Gate:** autonomously proposes and admits at least one conservative `DefConst` abstraction that strictly reduces downstream `.holb` proof size across multiple theorems, plus one representation/homomorphism witness replayed from genesis. Negative controls: reject `DefType` without a valid nonemptiness witness, cyclic or open-variable `DefConst`, and lossy representations violating observation preservation. No new `ProofOp`s or axioms.

### PR-28: Automated discovery of certified decision procedures

**Depends on:** PR-26 and PR-27. (Optional PR-24 for byte-level universal targets; symbolic and finite-domain targets proceed without waiting on PR-24.)

- Generalize separating-set and normal-form checkers (such as `Prog2`'s 3-input set and the 34-probe wrapping-`i32` polynomial property) into an archive discovery pipeline for specialized decision procedures (e.g., XOR-affine bit-vector linear deciders, small-modulus polynomial deciders, canonical-form normalizers, finite-domain partitioners).
- Keep two artifacts strictly separated for each discovered procedure `C` over syntactic fragment `F`: (1) an untrusted executable decider / proof generator, and (2) a `core/`-admitted soundness theorem proving that fragment membership for `p, q ∈ F` plus `C`'s checked condition entails the target equivalence in HOL-W. Consumers must instantiate the soundness theorem and discharge fragment membership for the concrete targets; a Wasm module returning `1` never grants authority on its own.

**Gate:** autonomously discovers and certifies at least two distinct fragment decision procedures (for example, an XOR-affine `WASM_STEP` fragment and a small-domain polynomial or canonical-table fragment) and instantiates them to prove new equivalences strictly cheaper in generation and replay cost than general search/enumeration. Negative controls: reject an out-of-fragment impostor (`x == k` vs `0`), an undersized separating set (`n - 1` probes or missing basis vector), and an uncertified Wasm checker returning `1`. Replay succeeds without the discovery engine.

### PR-29: Joint program/proof search and proof-cost optimization

**Depends on:** PR-18, PR-26 and PR-28.

- Unify implementation search and proof search under one budgeted `compile(spec, deployment, archive, budget)` loop so program structure and proof structure can co-evolve. Make proof generation cost (`cert_prod_fuel`), `.holb` byte size and `Core::replay` cost (`check_fuel` / `ProofOp` count in `ScoreRecord`) first-class archive objectives alongside runtime fuel and module size.
- Allow search to prefer an implementation that stays inside a cheap certified decision-procedure fragment (PR-28) or trigger demand-driven lemma mining (PR-26) when a promising candidate stalls proof search. Add post-hoc proof compression: archive provers may search for strictly shorter `.holb` derivations of already-admitted `thm_hash` conclusions for benchmarked replay acceleration without altering historical ledger hashes.

**Gate:** end-to-end compilation of a `.wrela` machine or algebraic kernel where joint program/proof search outperforms decoupled generate-then-prove under a fixed total budget (`search + cert_prod + check + rollout`), and proof compression strictly reduces replay `ProofOp` count on an archive theory corpus with bit-identical `thm_hash` conclusions. Negative controls: cheaper proof cost cannot override deployment contract limits; a compressed proof introducing an extra hypothesis or axiom bit is rejected.

### PR-30: Recursively improving mathematical discovery policies

**Depends on:** PR-21 and PR-29.

- Package mathematical discovery and proof-search policies (conjecture grammars, counterexample schedules, tactic-selection priors, MAP-Elites niche weights and demand-vs-curiosity budget splits) as archive-hosted, metered Wasm policy strategies selected through the single snapshot-bound `Activator::activate` Gödel switch gate.
- Authorize self-modification of a discovery/prover policy only when a proved continuation-comparing switch theorem (PR-21) establishes strictly higher expected horizon utility `V_D(s, installNow(p)) > V_D(s, continueCurrentPolicy)` with all discovery, proof-generation, replay-check, migration and installation costs charged on the arm that incurs them. Pin deployment contracts, required proof obligations, `core/` verification rules and utility `U_D` as immutable to the policy so utility cannot be gamed by weakening proof requirements.

**Gate:** positive self-modification test where an archive-hosted discovery/prover policy upgrades its own grammar/prior/tactic schedule through `Activator::activate` and beats continuing the incumbent policy on a held-out benchmark suite; negative controls rejecting (a) a policy that gains score by weakening obligations or skipping replay, (b) a faster candidate when continuing the incumbent's pending discovery wins, and (c) stale snapshot, cursor or horizon proofs. Clean-slate `Core::replay` from genesis verifies every lemma, decision procedure, candidate and policy activation with `./scripts/check-core-gate.sh` passing and zero changes to `core/`.

### Beyond PR-30: Stage 3 (Self-hosted reflective kernel)

PR-16 through PR-30 keep `core/` fixed as an isolated Rust TCB while making every component above it archive-owned and recursively improvable. Moving closer to a full Schmidhuber Gödel machine — where the HOL-W checker implementation and proof format themselves can be replaced automatically via proved relative soundness (`Prov_{K'}(φ) → Prov_K(φ)`) on top of a minimal immutable execution substrate — is tracked as Stage 3 in [wrela-self-improving-architecture.md](wrela-self-improving-architecture.md#5-three-stage-architectural-trajectory) and is not a prerequisite for PR-16..PR-30.
