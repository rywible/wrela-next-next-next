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

- **Soundness:** Layer-0 `core/seed/` (`holw-seed`, bridged via `holw_core::seed::SeedCore`) enforces `0x07` HOL-W admission (`admit_holb`, `register_checker`, `admit_chk`) with `v2:sha512+sha3_512` dual-family digests and zero conditional checker bridges (`conditional_bridges=0`). Any unproved theorem or checker is rejected by construction.
- **Unified architecture gate & write zones:** run [check-rsi-boundaries.sh](./scripts/check-rsi-boundaries.sh) (`--base <ref> --zone builder|curator`), which invokes [check-arch-gate.sh](../../../scripts/check-arch-gate.sh) `--fast` (enforcing `scripts/check-core-gate.sh`, per-commit `scripts/check-scope-isolation.sh`, `cargo metadata` zero-edge `specs/ -> archive/|tools/` DAG checks, and zero committed Category-3b scratch) and blocks any edits to `core/`, `docs/tcb.*`, `AGENTS.md`, `.agents/`, `.githooks/`, `.github/`, or gate scripts.
- **Utility & non-Goodharting:** submit upgrades only through `wrela submit --json` (backed by `PinnedUtilityAnchor`, real `GodelSwitch` + `specs/policy/{policy_laws.hol,launcher.c}` + `K_policy`, and the frozen procedural held-out suite with disjoint train vs held-out seeds).
- **Proof-assistant-free runtime & merges to `main`:** Cargo builds, tests, and genesis replay must pass with `lean`, `lake`, `elan`, `coqc`, `ccomp`, `clightgen`, `charon`, and `aeneas` absent from `PATH`. Run `./scripts/check-arch-gate.sh --base main --full` (which automatically scrubs `PATH` before `wrela catalog validate`, `clippy -D warnings`, and `--release` workspace tests), and merge verified branches to `main` strictly via `./scripts/merge-to-main.sh <branch>` (enforced by `.githooks/`).

## Tooling (`--json` First)

Use these CLI tools instead of writing ad-hoc harnesses or parsing prose:

- **Target radar & diagnostics:**
  - `wrela profile-archive --cas <dir> --json` — ranks top replay `ProofOp`/fuel hogs, highest-fan-in lemmas, and worst search/fallback families.
  - `wrela explain <file.wrela> --json --profile-constraints --cas <dir>` — verified scope, `CostModel` breakdown, alpha band, and constraint-profiler bottlenecks.
  - `wrela explain --hol --check-pinned` — verifies byte-for-byte elaboration parity against pinned `specs/contracts/*.hol` formulas.
  - `wrela check <file.wrela> --json` — structured machine contract validation.
  - `wrela diagnose-proof <file.holb|file.chk> --cas <dir> --json` — pinpoints failing `ProofOp` index with pretty-printed HOL-W terms/types or failing `ChkISA` PC, registers, trap code, and memory diff.
- **Prototype, search & submit:**
  - `wrela checker-bench <proto.chk> --corpus <dir> --json` — fast 1-second check of false positives, fallback rate, certificate size, and `ChkISA` fuel speedup before proving soundness.
  - `wrela submit --cas <dir> --suite <suite> --json` — single Step-1 verdict oracle (CAS admission, `CostModel` Pareto / MAP-Elites niche check, `GodelSwitch` + `specs/policy/launcher.c`, genesis `holw-seed replay`, per-family deltas, and `new_thm_hashes`).
  - `wrela compile <file.wrela> --joint --budget <fuel> --cas <dir>` — unified program + proof search.
  - `wrela mine --machine <file.wrela> --cas <dir>`, `wrela theory {admit|reuse|bench}`, `wrela evolve --cas <dir> --generations <n>` — discovery, theory reuse, and policy evolution.
- **Catalog (Step 1 lookup & Step 2 blind curation):**
  - `wrela catalog sync --cas <dir> --out archive/catalog/mechanical.jsonl` — regenerate mechanical `v2:sha512+sha3_512` index from `holw-seed` replay.
  - `wrela catalog query --catalog archive/catalog --json` & `wrela catalog show <name-or-hash> --catalog archive/catalog --json` — search admitted theorems for `ProofOp::RefThm` reuse.
  - `wrela catalog queue --cas <dir> --catalog archive/catalog --limit <n> --json` — emit blinded mathematical dossiers for Step 2 curators.
  - `wrela catalog validate --catalog archive/catalog --cas <dir>` — verify curated cards against `mechanical.jsonl` and `holw-seed` replay.
- **Independent Layer-0 kernel verification:**
  - `core/seed/build/holw-seed replay --cas <dir>` (or `holw-core replay --cas <dir>`, thin CLI wrapper forwarding directly to `holw-seed`) and `holw-seed has-thm --cas <dir> <256hex>` — zero-dependency C99 genesis replay and theorem query.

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
- Write selectable archive components, lemmas, search blueprints, or `ChkISA` checkers under `archive/`. Never touch `archive/catalog/curated/`, `specs/`, `core/`, `AGENTS.md`, `.agents/`, `.githooks/`, or gate scripts.
- **Submit gate (all required to merge into the RSI branch):**
  1. `wrela submit --cas <dir> --suite <suite> --json` returns `accepted: true` (`conditional_bridges=0`, strict `CostModel` Pareto frontier on held-out tasks without family collapse + real `GodelSwitch` + `specs/policy/launcher.c`, or Pareto/MAP-Elites stepping-stone niche for pure lemmas/`DefConst`s).
  2. `core/seed/build/holw-seed replay --cas <dir>` passes from genesis.
  3. `wrela catalog sync --cas <dir> --out archive/catalog/mechanical.jsonl` is clean.
  4. [check-rsi-boundaries.sh](./scripts/check-rsi-boundaries.sh) `--base <base> --zone builder` and `./scripts/check-arch-gate.sh --base <base> --full` (proof-assistant-free `--release` tests) pass.
- Merge only accepted winners onto the RSI branch; revert everything else and record `wrela submit --json` metrics in `decision.tsv`.

### Step 2 — Blind Curator Subagent (`--zone curator`, fresh subagent after Step 1 merges)
Kickoff opens with `worker.md`, this file, and **only** the `wrela catalog queue --json` output — **never** pass the builder's prompt, commit message, PR notes, Rust source, or file paths:
- Spawn a fresh subagent per accepted Step 1 merge (or batch) over `wrela catalog queue --json`, prioritizing exported, Pareto-winning, and reused `thm_hash` entries (skip private one-off proof-step internals).
- Inspect only the kernel-replayed canonical statement, unfolded `DefConst` definitions, and direct `used_thms` statements.
- Add honest `canonical_name`, `meaning`, `aliases`, and `tags` to `archive/catalog/curated/<domain>/<thm_hash_16>.json`. If a theorem proves something weaker or different than expected, name what was *actually* proved and flag it to the coordinator.
- Pass `wrela catalog validate --catalog archive/catalog --cas <dir>` and [check-rsi-boundaries.sh](./scripts/check-rsi-boundaries.sh) `--base <step1-sha> --zone curator`, then commit.
- Feed the updated catalog, lemmas, and registered `ChkISA` checkers (`K_wasm_eval`, `K_policy`, `K_1`, `K_2`, ...) into the next Step 1 cycle so search, checking, and math compound together.

## High-Leverage Design Patterns

- **Selectable archive components, never host hardcoding:** Put every new search, checking, or math idea into `archive/theories/` as selectable `DefConst` + `Theorem` components indexed in the catalog. Never wire strategies via host Rust `if/else` branches.
- **Keep the three `.wrela` contract shapes distinct:**
  - *User apps:* exact I/O or `effect_equiv`.
  - *Checkers (`certified_checker.wrela`):* **one-sided soundness** (`vm_run_spec(code, env) = ACCEPT ==> Prov_HOLW(claim)`), stateless and modular (one `checker_hash` per abstraction registered in `core/seed/` via `.reg`). Arbitrary certificate formats `pi` are the point; never force two-sided `K' == K_0` or one monolithic checker.
  - *Search (`search_engine.wrela`):* intentionally under-specified (determinism, memory/fuel bounds, typed `Proposal` effects) running through a pure step-trampoline (`step(in) -> Effect`) over ephemeral episode scratch plus frozen parameter/weight blobs (zero host imports, zero cross-upgrade heap migration).
- **Zero-reproof guidance trick for checkers:** To put evolving heuristics inside a `ChkISA` checker (neural weights, evolved decision trees, pivot tables, proof sketches) without re-proving its bytecode on every mutation, read the mutable guidance blob `g` from the `.chk` certificate payload (`pi = g || cert`) and prove the `ChkISA` program once universally over `pi` against `vm_run_spec`. Inside the checker, `g` only proposes hints/orderings/witnesses; the checker halts with `VM_ACCEPT (1)` strictly after a verified check (else `VM_REJECT (0)` or `VM_FALLBACK (2)`).
- **Build on `CheckerForge` (`CheckIR -> ChkISA`), don't hand-prove raw opcodes:** Express new checkers in structured `CheckIR` (`archive/compilers/checker_forge/`) plus a concise high-level `0x07` HOL-W soundness lemma, and emit `(23-opcode 64-bit ChkISA bytecode, vm_run_spec soundness proof)` compositionally via `vm_run_compose` and `vm_run_loop_ind`. Push hard search into untrusted `pi`/`g`; keep `ChkISA` checker bytecode tiny.
- **Diverge on plateaus:** Never spend a whole run tuning scalar knobs. After 2 plateaued iterations, jump paradigms across the full space: e-graph/rewrite learners, wake-sleep `DefConst` compression, superoptimizers, SAT/SMT/CDCL encodings, MCTS, evolutionary/GP bytecode searchers, quantized neural / ternary BitNet / hyperdimensional scorers, congruence closure, LRAT/RUP, Gröbner/ring/separating-set/SIMD normalizers, reflection/NbE, DAG-compressed `.holb`, and inductive `ChkISA` checker stacks (`K_j ==> Prov_{K_i}`).

## Structural References

- Target post-Stage 4 & Stage 5 architecture: [wrela-target-architecture.md](../../../docs/wrela-target-architecture.md)
- Unified repository architecture gate: [check-arch-gate.sh](../../../scripts/check-arch-gate.sh)
- Stage 4 trust, catalog & write-zone plan: [wrela-stage4-trust-architecture-plan.md](../../../docs/wrela-stage4-trust-architecture-plan.md)
- Architecture & Gödel boundary (Stage 1–3 context): [wrela-self-improving-architecture.md](../../../docs/wrela-self-improving-architecture.md)
- TCB specification, hooks & Ruleset runbook: [tcb.md](../../../docs/tcb.md), [check-core-gate.sh](../../../scripts/check-core-gate.sh)
- Companion specs-authoring skill: [wrela-specs/SKILL.md](../wrela-specs/SKILL.md)
- Sole Layer-0 C99 kernel & Rust IPC bridge: [core.h](../../../core/seed/core.h), [seed.rs](../../../core/src/seed.rs)
