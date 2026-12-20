# Wrela: Archive-Owned Self-Improving Architecture

This document codifies the system architecture and mental model for Wrela beyond the initial contract-first language design ([wrela-architecture.md](wrela-architecture.md)) and across the staged execution plan ([wrela-archive-evolution-plan.md](wrela-archive-evolution-plan.md), PR-16 through PR-31). See [tcb.md](tcb.md) for the trusted computing base specification.

## Governing Principle

> **Nothing that can be expressed as an untrusted program with independently verifiable outputs should be privileged infrastructure.**

Compilers, lowerers, equality-saturation engines, superoptimizers, proof searchers, tactics, conjecture miners, decision procedures, and search policies should all live in an evolvable **archive**, competing under a fixed, strictly isolated **trust root**. E-graphs are one species in that ecosystem, not a law of physics in Wrela's universe.

The ultimate optimization target is not just the programs Wrela compiles. It is also the **mathematics, checking machinery, and search strategies** Wrela uses to understand and prove properties of those programs.

---

## 1. Layered Architecture: Fixed Trust Root vs. Evolvable Archive

```text
┌───────────────────────────────────────────────────────────────────┐
│                            ARCHIVE                                │
│                                                                   │
│  Mathematics           Checking                Search             │
│  ───────────           ────────                ──────             │
│  Definitions           Provers                 Enumerators        │
│  Lemmas                Solvers                 E-graphs           │
│  Theories              Tactics                 Superoptimizers    │
│  Representations       Proof compressors       Heuristics         │
│  Invariants            Certified decision      Levin / OOPS       │
│  Separating sets         procedures              policies         │
│  Homomorphisms         Proof generators        Conjecture miners  │
│                                                                   │
│                    Compilers & lowerers                           │
│                  Compositions & recipes                           │
├───────────────────────────────────────────────────────────────────┤
│                      FIXED TRUST ROOT (`core/`)                   │
│                                                                   │
│  HOL-W 10-rule kernel · DefConst / witnessed DefType              │
│  ALLOWED_FOUNDATIONAL_AXIOMS · Deterministic Wasm VM (`DetVm`)    │
│  `.holb` verification & replay · CAS ledger · Admission rules     │
│  Fixed deployment contracts & activation safeguards               │
└───────────────────────────────────────────────────────────────────┘
```

### Architectural boundaries

| Layer | Owns | Must NOT own |
|---|---|---|
| **Fixed trust root (`core/`)** | The 10-rule HOL-W kernel, `DefConst` / witnessed `DefType`, `ALLOWED_FOUNDATIONAL_AXIOMS` (`HOL_ETA`, `HOL_CHOICE`, `HOL_INFINITY`, `WASM_EVAL_REFL`, `WASM_SMALL_STEP`), `DetVm` execution, `.holb` checking, CAS object store, and append-only admission ledger. Zero external dependencies and `#![forbid(unsafe_code)]`. | Domain semantics, optimizer logic, proof search heuristics, deployment utility rankings, or native JIT runtimes. |
| **Deployment policy (`archive/policy/`)** | Contract-to-`Obligation` reconstruction, exact claim matching against replayed CAS entries, Pareto + MAP-Elites retention, `CostModel` / `U_D` evaluation, and the single snapshot-bound `Activator::activate` writer. | Bypassing `Core::admit` or letting a replaceable search policy weaken deployment obligations. |
| **Archive source (`archive/{theories,provers,optimizers,discovery,machines}/`)** | Replaceable producers: definitions, proof tactics, lowerers, optimizers, conjecture generators, and metered Wasm strategy modules. Producers receive read-only inputs. | Direct mutation of the theorem environment, CAS ledger, or active system pointer. |
| **CAS & ledger (durable state)** | Content-addressed Wasm modules, `.holb` proofs, admitted theorem records, score records, and activation audit entries. | Ephemeral e-classes, search work queues, failed attempts, or unproved conjectures. |

### Four core invariants

1. **Replay independence:** Removing any optimizer, prover, or discovery engine must never prevent clean-slate `Core::replay` of previously admitted theorems, deployments, or activations from genesis.
2. **Asymmetry between optimizers and checkers:**
   - An **optimizer** does not need to be sound. It may use speculative rewrites, heuristics, stochastic search, or deliberately unsound intermediate steps, because its output cannot activate until independently certified.
   - A **decision procedure / checker** whose verdict is relied upon *must* carry a proved soundness theorem under the existing foundation **plus** checked fragment-membership obligations for the target terms or binaries. Running an unproved Wasm module that returns `1` grants zero logical authority.
3. **Explicit proof scope:** Every archived implementation's evidence is matched against the exact reconstructed typed conclusion — never trusted from a `Relationship` tag or producer claim alone. Distinct guarantees remain explicitly separated:
   - `ConcreteWitness` (single concrete execution or encoded trace)
   - `FiniteDomain` (exhaustive coverage over a declared finite input domain)
   - `UniversalFunction` (all-input functional equivalence over a type/word domain)
   - `ReachableStateInvariant` (equivalence or safety relative to provably reachable states)
   - `UniversalTraceRefinement` (simulation and migration across arbitrary finite event traces)
4. **Isolated TCB (post-PR-24):** Following the PR-23 TCB audit and PR-24 Lean retirement, `core/` is an explicit, locked Trusted Computing Base documented solely in [tcb.md](tcb.md) (see the PR-24 Lean Retirement Ledger there). Replaying `.holb` proofs in `core/` checks derivations against the audited Rust kernel, not an independent metatheory proof of `core/` itself.

---

## 2. The Three Mutually Reinforcing Improvement Loops

Wrela's self-improvement rests on three coupled loops operating over the same archive and fixed foundation:

```text
               Mathematical discovery
                ↙                  ↘
               ↙                    ↘
      Better checking  ◄────►  Better search
```

1. **Better mathematics makes checking cheaper.** New lemmas (`RefThm`), conservative abstractions (`DefConst`/`DefType`), separating sets, canonical forms, and proved decision procedures collapse huge proofs into compact, fast-to-replay `.holb` certificates.
2. **Cheaper checking makes more search feasible.** When verifying a candidate costs orders of magnitude less fuel and time, the same search budget explores far larger regions of implementation space and proof space — and supports joint co-design of programs and their proofs.
3. **Better search discovers better mathematics.** Improved enumerators, e-graph schedules, superoptimizers, Levin priors, and discovery policies uncover deeper algebraic laws, tighter representations, and stronger decision procedures.

### What the compiler becomes

The compiler is no longer a fixed pipeline of hand-coded passes. It becomes a **compositional runner of search and checking over an evolving mathematical library**:

```text
compile(spec, deployment, archive, budget):
    derive exact Obligation(s) from (spec, deployment)
    jointly search for:
      - candidate implementations (representations, schedules, Wasm bytes)
      - proofs discharging Obligation(s) (reusing archive theories & decision procedures)
      - demand-driven bridge lemmas when proof search stalls
    verify `.holb` proofs in `core/`
    evaluate certified candidates under `CostModel` and deployment utility `U_D`
    retain Pareto / MAP-Elites discoveries in the archive
    authorize activation only via the snapshot-bound Gödel switch gate
```

Crucially, **implementation search, proof search, optimizer search, and checker search are all instances of the same underlying problem**:

- Search for a program satisfying a specification.
- Search for a `.holb` proof satisfying a proposition.
- Search for an optimizer/policy satisfying a continuation-utility improvement criterion.
- Search for a decision procedure satisfying a soundness + fragment-membership criterion.

Because they share the same archive, resource accounting (`ScoreRecord`), and search substrate, improvements to search speed up every layer simultaneously.

---

## 3. Independent Mathematical Discovery (The Third Pillar)

Hand-authored archive libraries scale only as fast as humans write lemmas. Wrela therefore pairs **demand-driven** discovery with a dedicated **curiosity-driven** mathematical exploration budget.

### Two modes of discovery

- **Demand-driven discovery:** During compilation or proof search, an expensive or stalled proof obligation emits subgoals to the discovery engine to find a reusable lemma, invariant, or representation that makes the obligation tractable.
- **Curiosity-driven discovery:** Outside any active compilation request, an exploration runner systematically generates and tests mathematical conjectures over admitted archive theories, accumulating reusable stepping stones before a downstream application needs them.

### Conjecture-to-admission pipeline

```text
Generate well-typed terms / relational statements over admitted theories
                            ↓
Evaluate on deterministic distinguishing inputs & boundary counterexamples
                            ↓
Cluster candidate equivalence classes / prune falsified conjectures
                            ↓
Deduplicate modulo α-equivalence, symmetry & subsumption
                            ↓
Record as UNPROVED conjecture (strictly outside `core/` ledger)
                            ↓
Run budgeted archive proof search (`archive/provers/`)
                            ↓
Verify closed `.holb` proof in `core/` (`Core::admit`)
                            ↓
Retain & index in archive via Pareto + MAP-Elites scoring
```

**Empirical agreement generates conjectures, never admissions.** An unproved conjecture can guide search or trigger proof attempts, but can never be cited by `RefThm` or satisfy any deployment obligation.

### Families of mathematical discovery

Autonomous discovery should not stop at flat algebraic equalities:

| Discovery family | What it captures | Example in Wrela |
|---|---|---|
| **Algebraic identities** | Unexpected rewrites and simplifications | Wrapping `i32` / bitmask / shift identities over `WASM_STEP` |
| **Invariants** | Properties preserved across transitions | Reachable state constraints in `Seats`, `Store`, `Universe` |
| **Canonical forms** | Unique normal forms for equivalence classes | Normalized polynomial or affine bit-vector expressions |
| **Separating sets** | Small finite input sets that determine entire function classes | 3-input `Prog2` sets `(0, 7, 9)`; 34-probe wrapping-`i32` polynomials (`34!` divisible by `2^32`); 33-probe XOR-affine maps |
| **Decompositions** | Independent subproblems hidden inside larger computations | Lane-independent `v128` SIMD loops; disjoint `part` state slices |
| **Homomorphisms** | Operations commuting with representation changes | Bitset vs. set operations in `Seats`; maintained index updates in `Store` |
| **Sufficient statistics** | Smaller state summaries preserving future observations | Compact auxiliary views and incremental deltas |
| **Decision procedures** | Certified algorithms deciding whole families of obligations | Fragment scanner + separating-set / normal-form soundness theorem |
| **Proof compression** | Shorter `.holb` derivations of existing `thm_hash` conclusions | Compressing high-fan-in archive lemmas to lower `Core::replay` cost |
| **Vocabulary invention** | New concepts and state encodings | Conservative `DefConst` abstractions and witnessed `DefType` representations |

### Preventing mathematical bloat

Without retention discipline, autonomous discovery floods the archive with trivial tautologies and low-value variants. Wrela reuses the **Pareto + MAP-Elites** retention infrastructure from PR-9 (`archive/policy/src/frontier.rs`), scoring discovered artifacts along multiple dimensions:

- Proof-checking cost saved (`ProofOp` / fuel reduction on replay and generation)
- Downstream reuse fan-in (`RefThm` citations across theories and obligations)
- Generality (universally quantified variables / type polymorphism)
- Syntactic description length (conciseness)
- Novelty niche (operator profile, theory signature, behavioral class)
- Execution-cost reduction enabled in compiled modules
- Newly tractable propositions and unlocked search niches

**Stepping-stone protection:** Do not prune discoveries solely for lacking immediate compilation utility. MAP-Elites preserves compact, novel theorems in under-populated niches so they remain available to unlock later discoveries. Meanwhile, `core/`'s CAS ledger remains append-only; retention controls indexing and prover/optimizer exposure, never mutating historical ledger truth.

---

## 4. The Gödel-Machine Boundary: What Can and Cannot Self-Improve

A central design question is how far this architecture goes toward a **true Gödel machine** (Schmidhuber, *cs/0309048*), where *all* software — not just search policies and application code — is subject to provably optimal self-modification.

It is essential to separate two very different capabilities that are easy to conflate:

1. **Automatically replacing the trusted checker kernel (implementation & proof format)**, and
2. **Automatically increasing the logical strength of the axiomatic foundation**.

### Capability matrix

| Capability | Archive-owned (PR-16..PR-31) | True Gödel machine / Stage 3 | Why |
|---|---|---|---|
| Discover proofs faster | **Yes** | **Yes** | Search and tactic policies evolve in the archive. |
| Produce shorter, cheaper proofs | **Yes** | **Yes** | Proof compression + `DefConst` abstractions + `RefThm` reuse. |
| Reuse previously proved results | **Yes** | **Yes** | Content-addressed theorem library in CAS. |
| Discover specialized decision procedures | **Yes** | **Yes** | Certified checkers + soundness theorems over fragments. |
| Expand what is *practically* provable within budget | **Yes** | **Yes** | Complexity frontier grows continuously without touching axioms. |
| Optimize compilers, optimizers & discovery policies | **Yes** | **Yes** | Metered Wasm policies upgraded via `Activator::activate`. |
| **Replace the trusted kernel automatically** | **No** *(fixed Rust TCB)* | **Yes** *(via relative soundness on a smaller fixed substrate)* | Provable via behavioral equivalence or proof-translating admissibility (`Prov_{K'}(φ) → Prov_K(φ)`), which does **not** violate Gödel's Second Incompleteness Theorem. |
| **Increase foundational logical strength with a soundness proof** | **No** | **No** *(hard deductive ceiling)* | Blocked by **Gödel's Second Incompleteness Theorem** and **Löb's Theorem**: no consistent (Σ₁-sound) system `T` can prove the soundness or consistency of a strictly stronger foundation `T' ⊃ T`. |

### Why replacing the kernel *can* become "Yes" without violating Gödel II

By Gödel's Second Incompleteness Theorem (and Löb's Theorem), a consistent formal system `K` capable of arithmetic cannot prove its own consistency (`Con(K)`) or its own unrestricted reflection principle (`∀φ, Prov_K(⌜φ⌝) → φ`).

However, replacing kernel `K_i` with a faster or more expressive checker `K_{i+1}` does **not** require `K_i` to prove `Con(K_i)`. It only requires `K_i` to prove **relative soundness** (simulation / proof-translating admissibility):

1. **Behavioral equivalence (verified kernel optimization):**

   ```text
   K_i ⊢ ∀π, K_{i+1}(π) = K_i(π)
   ```

   This allows automatically swapping in a faster kernel implementation (better hash-consing, tighter memory layout, SIMD-accelerated checking, compiled native/Wasm backend) while guaranteeing identical acceptance behavior.

2. **Admissible derived rules & compressed proof formats (reflective kernel upgrade):**

   ```text
   K_i ⊢ ∀π' φ, K_{i+1}(π', φ) = ok  →  ∃π, K_i(π, φ) = ok
   ```

   For example, if `K_i` proves a constructive proof-compiler theorem showing that whenever a native `PolyWasm` check succeeds inside `K_{i+1}`, a valid (potentially huge) `K_i`-derivation *exists*, then `K_{i+1}` can execute the fast 34-probe check directly **without ever materializing the expanded `K_i`-proof at runtime**.

Paired with a continuation-comparing switch theorem over the metered stack:

```text
K_i ⊢ Admissible(K_{i+1}, K_i) ∧ V_D(s, install(K_{i+1})) > V_D(s, continue(K_i))
```

an atomic substrate swap installs `K_{i+1}`. Later, `K_{i+1}` can similarly justify `K_{i+2}`, forming an inductively sound chain:

```text
Thm(K_0) ⊇ Thm(K_1) ⊇ Thm(K_2) ⊇ ...
```

where the set of **theoretically provable** sentences never exceeds `K_0`'s logic, while checking speed and the **practically provable** frontier grow recursively.

**What remains fixed even in a true Gödel machine:** Even Schmidhuber's fully self-referential Gödel machine has an unchangeable bottom layer — the physical hardware / execution semantics executing mutable memory, the atomic state transition, the deployment utility specification `U_D`, and the initial axiom system `A_0` that grounds the very first switch. Self-hosting pushes the fixed trust root *down* (from a multi-thousand-line Rust HOL+Wasm checker to a minimal deterministic execution substrate + bootstrap anchor), never to zero.

### Why foundational logical strength remains "No" — and why it rarely blocks us

If a consistent (Σ₁-sound) foundation `T` could prove that a strictly stronger foundation `T' ⊃ T` is sound, then `T` would prove `Con(T')` and therefore `Con(T)`, contradicting Gödel's Second Incompleteness Theorem. Even in Schmidhuber's original formulation, global optimality is proved **relative to the fixed initial axiom system `A_0`**.

Three practical nuances keep this mathematical ceiling from limiting Wrela:

1. **HOL-W is already logically massive.** Higher-order logic with `HolEta`, `HolChoice`, and `HolInfinity` far exceeds Peano Arithmetic and already suffices for virtually all discrete mathematics, data structures, algorithms, and verified systems. What Wrela hits in practice is almost never foundational weakness — it is either:
   - **Missing computational/bridge axioms** describing what the machine actually executes (for example, connecting decoded Wasm bytes to symbolic denotations in PR-25, or modeling the host ISA and clock), or
   - **Computational complexity** (proof search time and proof length), which the three archive loops and Stage 3 kernel upgrades directly attack.
2. **Expected-utility switches vs. deductive soundness:** In Schmidhuber's pure utility formulation, a Gödel machine *can* switch to a successor that adopts empirical or heuristic assumptions *if* the fixed initial axioms `A_0` (modeling the environment) prove that doing so increases expected utility — consciously trading deductive certainty for expected reward. Wrela keeps those worlds strictly separated: unproved hypotheses may be explored freely as **conditional theorems** (`H ⊢ P`), never silently promoted into unconditional truths. Adding a genuinely stronger foundational axiom remains an explicit human/governance trust-root transition.
3. **Conservative extensions (`DefConst` / `DefType`) are free.** Introducing new concepts, types, and representations conservatively adds enormous expressive and proof-compression power without adding logical strength or risk of inconsistency.

---

## 5. Three-Stage Architectural Trajectory

| Stage | Scope | Fixed trust root | Self-improving surface |
|---|---|---|---|
| **Stage 1** *(PR-9..PR-15, landed)* | Contract-first `.wrela` machines (`Seats`, `Store`, `Universe`), staged `DetWasm` (`narrow`→`mem`→`simd`), Pareto/MAP-Elites/Levin search, bounded model-relative Gödel switch, Lean metatheory. | Rust `core/` + Lean 4.36 metatheory (audited and transitioned to [tcb.md](tcb.md) in PR-23..PR-24). | Implementation search, mined `Prog2` checkers, model-level Levin policy priors. |
| **Stage 2** *(PR-16..PR-31, active plan)* | Archive-owned optimizers, provers, theories, decision procedures, autonomous mathematical discovery, joint program/proof search, and recursively improving discovery policies; rigorous TCB audit (PR-23); Lean metatheory retired in favor of [tcb.md](tcb.md) (PR-24). | Audited, zero-dependency Rust `core/` (`holw-core`) + fixed deployment contracts & `Activator::activate` invariants ([tcb.md](tcb.md)). | Everything above `core/`: mathematics, checking strategies, optimizers, lowerers, proof compression, and discovery policies. |
| **Stage 3** *(Post-PR-31 horizon)* | **Self-hosted reflective kernel** approaching a full Gödel machine. | Minimal immutable execution substrate (deterministic VM / hardware ISA + atomic swap) + initial axiom system `A_0` + fixed utility/contract anchor. | All software above the substrate, **including the HOL-W checker implementation, proof format, and certified built-in decision procedures**, upgraded via proved relative soundness + full-stack continuation dominance. |

### Concrete prerequisites to reach Stage 3

Moving from Stage 2 to Stage 3 requires four explicit engineering and formal milestones — none of which are prerequisites for PR-16..PR-31:

1. **Minimal immutable substrate:** Extract the smallest possible trusted host runner (deterministic VM + content-addressed immutable store + atomic active-kernel pointer swap + pinned deployment utility `U_D`).
2. **Self-hosted bootstrap kernel (`K_0`):** Compile a clean reference HOL-W checker to the substrate's verified bytecode (`K_0.wasm`) so the checker itself is an addressable artifact with formal execution semantics.
3. **Bytecode-to-logic reflection bridge (extending PR-25):** Prove (or minimally axiomatize at the substrate boundary) the correspondence between executing decoded bytecode on the substrate and its symbolic denotation in HOL-W, covering the subset needed to reason about `K_0` and its successors `K_i`.
4. **Full-stack switch proofs:** Extend the PR-21 / PR-31 switch model to reflect the actual running checker and searcher costs, enabling `K_i` to check `Admissible(K_{i+1}, K_i) ∧ V_D(install(K_{i+1})) > V_D(continue(K_i))` before the substrate atomically swaps `K_i` for `K_{i+1}`.
