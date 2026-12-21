---
name: wrela-specs
description: >-
  Authoring, auditing, and evolving human-audited Category-2 specifications under specs/
  (.wrela declarative machine contracts, SafeDefaultsV1 overrides, catalog-pinned domain math,
  non-vacuity witness and counterexample suites, wrela explain --prose / diff-spec audits,
  flat target ISA tables, and Layer-2 policy boundaries) with strict specs-zone isolation.
---

# Wrela Specifications Skill (`specs/`)

Use this skill whenever designing, editing, or auditing anything under `specs/` (`specs/contracts/`, `specs/targets/`, `specs/policy/`, or legacy `specs/bridges/`). Delegate general execution mechanics to `/poteto-mode` and `worker.md`.

## Epistemic Boundary & Mechanical Gates

`specs/` is **Category 2** (human-audited external reality and human intent, CODEOWNERS-locked to `@rywible`). Its failure mode is **fidelity mismatch** with real hardware, runtimes, or human requirements — never logical inconsistency, because every definition in `specs/` must be conservative (`ProofOp::DefConst` and witnessed `ProofOp::DefType`, zero new axioms).

- **Write-zone isolation (`zone=specs`):** A commit touching `specs/` must **never** touch `core/`, `docs/tcb.lock`, `docs/tcb.md`, `AGENTS.md`, `.agents/`, `.githooks/`, `.github/`, `archive/`, `tools/`, `tests/`, or `scripts/`. When a `specs/` contract or API change requires accompanying updates in `archive/` or `tools/` (such as adding sanity tests in `tools/wrela_ir/tests/`), split them cleanly into sequential single-zone commits/PRs following the additive-first rule in [tcb.md](../../../docs/tcb.md).
- **Zero `specs/` -> `archive/` or `tools/` Cargo dependencies:** Never introduce any dependency (normal, build, or dev) from any `specs/` crate onto any `archive/` or `tools/` crate. `scripts/check-arch-gate.sh` parses `cargo metadata --offline --locked --no-deps` and fails immediately on any new edge beyond the temporary legacy `specs-policy` allowlist (which is deleted completely in Stage 4 `PR-50b`).
- **Never weaken specs to pass benchmarks:** Do not relax contract invariants, deployment obligations, rollout dominance bounds, entropy validation, or probabilistic module binding to make an archive candidate pass.

## Authoring `.wrela` Machine Contracts (`specs/contracts/`)

Keep contracts in `specs/contracts/` tiny, declarative, and auditable by humans:

1. **Declarative intent seeds vs. derived operational specs:** Put pure end-to-end user intent in `specs/contracts/<machine>.wrela` (and its pinned canonical `0x07` formula `<machine>.hol` from `PR-50b` onward). Put large operational refinements (WAL batching protocols, maintained indexes, dirty-rect algorithms, bitset state machines) in `archive/theories/` proved to refine the intent seed (`OperationalSpec ==> IntentSeed`).
2. **Match contract strength to epistemic role:**
   - *User applications (`Seats`, `Store`, `Universe`, `DurableStore`, `Renderer`, `WrappingI32`):* exact I/O, state invariants, or `effect_equiv` bounds.
   - *Checkers:* one-sided soundness (`Accept ==> Prov_HOLW`), stateless, modular, arbitrary certificate format.
   - *Search engines:* intentionally under-specified (determinism, `DetParVm` data-race freedom, bounded fuel/memory, typed `Proposal` effects) so search algorithms can evolve freely.
   - *Miners / discovery:* under-specified plus strict non-authority (cannot emit `CoreAdmit`, `CoreRegisterChecker`, or `Activate`).

### `SafeDefaultsV1` and Explicit Overrides

Every contract targets the pinned conservative baseline `SafeDefaultsV1` (`EffectiveContract(M) = DomainLogic(M) ∧ (ProjectDefaults \ ExplicitOverrides(M))`), covering 11 orthogonal laws:

| Bucket | Law | Default guarantee |
| --- | --- | --- |
| Data & arithmetic | `NoSilentWrap` | Integer arithmetic never silently wraps or truncates |
| Data & arithmetic | `ExactArithmetic` | Exact evaluation (`ε = 0`) |
| Data & arithmetic | `InBounds` | All array/buffer/map accesses stay in bounds; zero div-by-zero traps |
| State & execution | `AtomicStep` | Events commit all `next` updates and effects atomically or change nothing |
| State & execution | `DeterministicTotal` | Identical inputs yield identical replies/views/effects within bounded fuel/memory |
| State & execution | `ValidMigration` | Live upgrades preserve observable state (`abs_new(migrate(s)) == abs_old(s)`) |
| Persistence & chaos | `DurableOnAck` | Acknowledged/committed state survives `crash()` |
| Persistence & chaos | `ExactEffectOrder` | Effects execute in exact order without batching, reordering, or dropping |
| Persistence & chaos | `FailClosedExternal` | Violated external assumptions fail closed and log the real-world trace |
| Authority & isolation | `ClosedEffects` | Zero ambient I/O or effects outside declared `effect` blocks |
| Authority & isolation | `StrictIsolation` | Composed `part`s own disjoint state and communicate via acyclic views/atomic events |

Rules for defaults and overrides:
- **Monotonic `ProjectDefaults`:** Project-wide defaults (`specs/contracts/project_defaults.wrela`) may only strengthen `SafeDefaultsV1` (`ProjectDefaults ==> SafeDefaultsV1`), never weaken or drop any of the 11 laws.
- **Visible per-contract `override`:** Any relaxation (e.g., modular wrapping for `WrappingI32`, numerical tolerance for `Universe`, 8-tick WAL batching for `DurableStore`, `dirty_rect` coalescing for `Renderer`) must be an explicit per-contract `override` stating its exact replacement bound and rationale, audited repo-wide via `wrela defaults --audit --prose` / `--json`.

### No Inline Cowboy Math (Catalog-Pinned Domain Definitions)

Inline boolean logic, sets, maps, and exact integer arithmetic/comparisons are allowed directly in `.wrela` contracts. Any nontrivial domain math (physics integrators, crypto primitives, statistical estimators, custom algebraic structures) is **forbidden inline** in `specs/contracts/` and must enter through the three-step pipeline:

1. **Conservative `0x07` definition + proved sanity laws** in `archive/theories/` (`archive-proofs` PR): define via `DefConst`/`DefType` and admit defining laws (symmetries, conservation identities, error bounds, limits, non-vacuity witnesses) in `core/`.
2. **Blind semantic curation** (`catalog-curation` PR): a fresh curator assigns an honest `canonical_name` and `meaning` from the blinded `wrela catalog queue --json` dossier.
3. **Immutable `def_hash` pinning** (`specs` PR): reference the readable concept name in `.wrela` (`use <domain>.<name>`) while pinning its immutable `core/` `def_hash` in `specs/contracts/<machine>.hol`. Mutable curated catalog names (Category 3b) never enter the TCB.

## Mandatory Sanity & Fidelity Verification

Every `.wrela` contract change must satisfy all three assurance checks:

1. **Non-vacuity witness (`∃ x. Spec(x)`) and non-triviality counterexample (`∃ y. ¬Spec(y)`):**
   - A contradictory contract proves everything vacuously; a tautological contract proves nothing.
   - Every contract under `specs/contracts/` must have both a passing valid execution/model witness AND a rejected buggy/violating counterexample in `tools/wrela_ir/tests/specs_contracts_sanity.rs` (added in a paired `archive-proofs` PR when introducing a new contract).
2. **Structured inspection & Controlled-English / behavioral-diff audits:**
   - Run `wrela check <file.wrela> --json` and `wrela explain <file.wrela> --json` to verify parsing, typing, obligations, and verified scope.
   - Once pinned `.hol` formulas land (`PR-50b`), verify byte-for-byte elaboration parity with `wrela explain --hol --check-pinned`.
   - Once Stage 5 Controlled-English and spec-diff tools land, audit every contract edit with `wrela explain <file.wrela> --prose` (bijective `parse_prose(render_prose(ir)) == Some(ir)` round-trip fidelity, proved-redundancy hiding, and kernel-checked `## Examples`) and `wrela diff-spec old.wrela new.wrela --json` / `--prose` (concrete distinguishing traces accepted by one contract and rejected by the other).
3. **Target tables (`specs/targets/`) and Layer-2 policy (`specs/policy/`):**
   - Keep `specs/targets/<isa>/` strictly to flat audited binding tables (`decode`, `validate`, `exec_op`) over shared `0x07` math plus thin dumb syscall effect launchers, backed by official conformance suites (W3C `.wast` + 4-engine differential fuzzing for `wasm/`).
   - Keep `specs/policy/` fail-closed on snapshot freshness, hash chains, migration verification, grounded rollout dominance, entropy bounds, probabilistic module binding, and dyadic risk budgets.

## Pre-Commit & Merge Checklist

```bash
# Fast structural & write-zone check (must report zone=specs and 0 new specs->archive edges)
./scripts/check-arch-gate.sh --base main --fast

# Full proof-assistant-free check before merging via scripts/merge-to-main.sh
./scripts/check-arch-gate.sh --base main --full
```

All merges onto `main` must go through `./scripts/merge-to-main.sh <branch>` (enforced locally by `.githooks/` and remotely by CI + `@rywible` `CODEOWNERS`).

## Structural References

- Target architecture (`SafeDefaultsV1`, Controlled English, minimal `specs/`): [wrela-target-architecture.md](../../../docs/wrela-target-architecture.md)
- Stage 4 trust & write-zone plan: [wrela-stage4-trust-architecture-plan.md](../../../docs/wrela-stage4-trust-architecture-plan.md)
- Specs layout & sanity rules: [specs/README.md](../../../specs/README.md)
- TCB specification & governance: [tcb.md](../../../docs/tcb.md), [check-arch-gate.sh](../../../scripts/check-arch-gate.sh)
- Companion archive/RSI skill: [wrela-rsi/SKILL.md](../wrela-rsi/SKILL.md)
