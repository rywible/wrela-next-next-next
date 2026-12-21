---
name: wrela-rsi
description: >-
  2-step Coordinator/Builder/Blind-Curator RSI workflow, mechanical boundary gates,
  CLI tooling, and high-leverage archive design patterns for building Wrela search,
  checking, and theories across any paradigm (symbolic, algebraic, neural, evolutionary,
  SAT/SMT, compression, or hybrid). Load alongside /poteto-mode or directly when pushing
  RSI on search, checking, or lemma mining.
---

# Wrela RSI Framework

Pairs with `/poteto-mode` and also runs standalone. Delegate execution mechanics to `poteto-mode` playbooks (`Hillclimb`, `Arena`, `Feature`, `Prototype`) and `worker.md`. Do not restate `poteto-mode` rules here.

## Mechanical Gates (Enforced by Code, Not Prose)

Soundness and isolation are enforced mechanically. Do not bypass or weaken them; let the tools reject bad work:

- **Soundness:** `Core::admit` and `Core::register_checker` reject any unproved theorem or checker by construction (`conditional_bridges=0`).
- **Unified architecture gate & write zones:** run [check-rsi-boundaries.sh](./scripts/check-rsi-boundaries.sh) (`--base <ref> --zone builder|curator`), which invokes [check-arch-gate.sh](../../../scripts/check-arch-gate.sh) `--fast` (enforcing `scripts/check-core-gate.sh`, per-commit `scripts/check-scope-isolation.sh`, `cargo metadata` zone DAG checks, and zero committed Category-3b scratch) and blocks any edits to `core/`, `docs/tcb.*`, `AGENTS.md`, `.agents/`, `.githooks/`, `.github/`, or gate scripts.
- **Utility & non-Goodharting:** submit upgrades only through `wrela submit --json` (backed by `PinnedUtilityAnchor`, real `GodelSwitch` + `Activator::activate`, and the frozen procedural held-out suite with disjoint train vs held-out seeds).
- **Proof-assistant-free runtime & merges to `main`:** Cargo builds, tests, and genesis replay must pass with `lean`, `lake`, `elan`, `coqc`, `ccomp`, `clightgen`, `charon`, and `aeneas` absent from `PATH`. Run `./scripts/check-arch-gate.sh --base main --full` (which automatically scrubs `PATH` before `wrela catalog validate`, `clippy -D warnings`, and `--release` workspace tests), and merge verified branches to `main` strictly via `./scripts/merge-to-main.sh <branch>` (enforced by `.githooks/`).

## Tooling (`--json` First)

Use these CLI tools instead of writing ad-hoc harnesses or parsing prose:

- **Target radar & diagnostics:**
  - `wrela profile-archive --cas <dir> --json` — ranks top replay `ProofOp`/fuel hogs, highest-fan-in lemmas, and worst search/fallback families.
  - `wrela explain <file.wrela> --json --profile-constraints --cas <dir>` — verified scope, `CostModel` breakdown, alpha band, and constraint-profiler bottlenecks.
  - `wrela check <file.wrela> --json` — structured machine contract validation.
  - `wrela diagnose-proof <file.holb|file.wchk> --cas <dir> --json` — pinpoints failing `ProofOp` index with pretty-printed HOL-W terms/types or failing Wasm PC, stack, and memory diff.
- **Prototype, search & submit:**
  - `wrela checker-bench <proto.wasm> --corpus <dir> --json` — fast 1-second check of false positives, fallback rate, certificate size, and `check_fuel` speedup before proving soundness.
  - `wrela submit --cas <dir> --suite <suite> --json` — single Step-1 verdict oracle (CAS admission, `CostModel` Pareto / MAP-Elites niche check, `GodelSwitch`, genesis `Core::replay`, per-family deltas, and `new_thm_hashes`).
  - `wrela compile <file.wrela> --joint --budget <fuel> --cas <dir>` — unified program + proof search.
  - `wrela mine --machine <file.wrela> --cas <dir>`, `wrela theory {admit|reuse|bench}`, `wrela evolve --cas <dir> --generations <n>` — discovery, theory reuse, and policy evolution.
- **Catalog (Step 1 lookup & Step 2 blind curation):**
  - `wrela catalog sync --cas <dir> --out archive/catalog/mechanical.jsonl` — regenerate mechanical index from `Core::replay`.
  - `wrela catalog query --catalog archive/catalog --json` & `wrela catalog show <name-or-hash> --catalog archive/catalog --json` — search admitted theorems for `ProofOp::RefThm` reuse.
  - `wrela catalog queue --cas <dir> --catalog archive/catalog --limit <n> --json` — emit blinded mathematical dossiers for Step 2 curators.
  - `wrela catalog validate --catalog archive/catalog --cas <dir>` — verify curated cards against `mechanical.jsonl` and `Core::replay`.
- **Independent kernel verification:**
  - `holw-core replay --cas <dir>` & `holw-core inspect --cas <dir>` — zero-dependency genesis replay and ledger inspection.

## The 2-Step Coordinator / Subagent Loop

After the TCB is locked, build archive capabilities through a strict 2-step loop separating **proof/speedup admission** from **blind semantic naming**:

### Coordinator
- Owns the isolated RSI worktree branched from `main`, the gitignored `decision.tsv`, parallel fan-out, and paradigm selection. Never writes bulk archive/proof code itself.
- Starts each cycle with `wrela profile-archive --cas <dir> --json` and `wrela explain <file.wrela> --json --profile-constraints` to pick the highest-leverage bottleneck.
- Bootstraps only missing substrate before the first hillclimb step (`search_engine.wrela`, `certified_checker.wrela`, pure step-trampoline, `CheckerForge`, procedural multi-family benchmark suite covering `Compile`, `Prove`, `MineLemma`, `SynthChecker`, `UpgradeSelf`).

### Step 1 — Builder Subagent(s) (`--zone builder`, parallel worktrees)
Kickoff opens with:
```text
Read <poteto-mode-dir>/worker.md before anything else.
Read <repo-root>/.agents/skills/wrela-rsi/SKILL.md before touching code.
```
- Fan out 1..N competing hypotheses in parallel worktrees via `Hillclimb` or `Arena`.
- Query `wrela catalog query --json` first to reuse admitted lemmas via `ProofOp::RefThm`.
- Prototype new checkers with `wrela checker-bench --json` before discharging soundness proofs; debug failures with `wrela diagnose-proof --json`.
- Write selectable archive components, lemmas, search blueprints, or checkers under `archive/`. Never touch `archive/catalog/curated/`, `specs/`, `core/`, `AGENTS.md`, `.agents/`, `.githooks/`, or gate scripts.
- **Submit gate (all required to merge into the RSI branch):**
  1. `wrela submit --cas <dir> --suite <suite> --json` returns `accepted: true` (`conditional_bridges=0`, strict `CostModel` Pareto frontier on held-out tasks without family collapse + real `GodelSwitch` + `Activator::activate`, or Pareto/MAP-Elites stepping-stone niche for pure lemmas/`DefConst`s).
  2. `holw-core replay --cas <dir>` passes from genesis.
  3. `wrela catalog sync --cas <dir> --out archive/catalog/mechanical.jsonl` is clean.
  4. [check-rsi-boundaries.sh](./scripts/check-rsi-boundaries.sh) `--base <base> --zone builder` and `./scripts/check-arch-gate.sh --base <base> --full` (proof-assistant-free `--release` tests) pass.
- Merge only accepted winners onto the RSI branch; revert everything else and record `wrela submit --json` metrics in `decision.tsv`.

### Step 2 — Blind Curator Subagent (`--zone curator`, fresh subagent after Step 1 merges)
Kickoff opens with `worker.md`, this file, and **only** the `wrela catalog queue --json` output — **never** pass the builder's prompt, commit message, PR notes, Rust source, or file paths:
- Spawn a fresh subagent per accepted Step 1 merge (or batch) over `wrela catalog queue --json`, prioritizing exported, Pareto-winning, and reused `thm_hash` entries (skip private one-off proof-step internals).
- Inspect only the kernel-replayed canonical statement, unfolded `DefConst` definitions, and direct `used_thms` statements.
- Add honest `canonical_name`, `meaning`, `aliases`, and `tags` to `archive/catalog/curated/<domain>/<thm_hash_16>.json`. If a theorem proves something weaker or different than expected, name what was *actually* proved and flag it to the coordinator.
- Pass `wrela catalog validate --catalog archive/catalog --cas <dir>` and [check-rsi-boundaries.sh](./scripts/check-rsi-boundaries.sh) `--base <step1-sha> --zone curator`, then commit.
- Feed the updated catalog, lemmas, and registered `K_i`s into the next Step 1 cycle so search, checking, and math compound together.

## High-Leverage Design Patterns

- **Selectable archive components, never host hardcoding:** Put every new search, checking, or math idea into `archive/theories/` as selectable `DefConst` + `Theorem` components indexed in the catalog. Never wire strategies via host Rust `if/else` branches.
- **Keep the three `.wrela` contract shapes distinct:**
  - *User apps:* exact I/O or `effect_equiv`.
  - *Checkers (`certified_checker.wrela`):* **one-sided soundness** (`Accept ==> Prov_HOLW`), stateless and modular (one `checker_id` per abstraction in `Core::checker_registry`). Arbitrary certificate formats `pi` are the point; never force two-sided `K' == K_0` or one monolithic checker.
  - *Search (`search_engine.wrela`):* intentionally under-specified (determinism, memory/fuel bounds, typed `Proposal` effects) running through a pure step-trampoline (`step(in) -> Effect`) over ephemeral episode scratch plus frozen parameter/weight blobs (zero host imports in `DetVm`, zero cross-upgrade heap migration).
- **Zero-reproof guidance trick for checkers:** To put evolving heuristics inside a checker (neural weights, evolved decision trees, pivot tables, proof sketches) without re-proving `K_i.wasm` on every mutation, read the mutable guidance blob `g` from the `.wchk` input (`pi = g || cert`) and prove `K_i.wasm` once universally over `pi`. Inside `K_i`, `g` only proposes hints/orderings/witnesses; `K_i` returns `1` strictly after a verified check (else `0` or `2` `Fallback`).
- **Build `CheckerForge`, don't hand-prove Wasm opcodes:** Express new checkers in structured `CheckIR` plus a concise high-level HOL-W soundness lemma, and emit `(DetWasm, DetVm refinement proof)` compositionally from shared `detvm_step` / `detvm_sem` combinators. Push hard search into untrusted `pi`/`g`; keep `K_i.wasm` tiny.
- **Diverge on plateaus:** Never spend a whole run tuning scalar knobs. After 2 plateaued iterations, jump paradigms across the full space: e-graph/rewrite learners, wake-sleep `DefConst` compression, superoptimizers, SAT/SMT/CDCL encodings, MCTS, evolutionary/GP bytecode searchers, quantized neural / ternary BitNet / hyperdimensional scorers, congruence closure, LRAT/RUP, Gröbner/ring/separating-set/SIMD normalizers, reflection/NbE, DAG-compressed `.holb`, and inductive checker stacks (`K_j ==> Prov_{K_i}`).

## Structural References

- Target post-Stage 4 & Stage 5 architecture: [wrela-target-architecture.md](../../../docs/wrela-target-architecture.md)
- Unified repository architecture gate: [check-arch-gate.sh](../../../scripts/check-arch-gate.sh)
- Stage 4 trust, catalog & write-zone plan: [wrela-stage4-trust-architecture-plan.md](../../../docs/wrela-stage4-trust-architecture-plan.md)
- Architecture & Gödel boundary (Stage 1–3 context): [wrela-self-improving-architecture.md](../../../docs/wrela-self-improving-architecture.md)
- TCB specification, hooks & Ruleset runbook: [tcb.md](../../../docs/tcb.md), [check-core-gate.sh](../../../scripts/check-core-gate.sh)
- Companion specs-authoring skill: [wrela-specs/SKILL.md](../wrela-specs/SKILL.md)
- Kernel checker registry & WCHK dispatch: [core.rs](../../../core/src/core.rs)
