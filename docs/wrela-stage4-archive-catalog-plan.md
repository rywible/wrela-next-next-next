# Wrela Stage 4 archive catalog and scope isolation plan (PR-42 to PR-45)

This standalone plan extends [wrela-stage3-godel-machine-plan.md](wrela-stage3-godel-machine-plan.md) (PR-32 to PR-41) into Stage 4. It addresses two structural gaps in how agents and humans grow the archive over time.

1. **Disjoint write zones for kernel and curation integrity (PR-42).** Blocks any commit or PR from editing `core/` and `archive/` together, and blocks naming a theorem in the same scope that admits it. Enforces both rules mechanically in CI and in `scripts/check-core-gate.sh`.
2. **Machine-readable archive catalog with blind semantic curation (PR-43 to PR-45).** Splits catalog data into a mechanical index derived directly from `Core` replay (`archive/catalog/mechanical.jsonl`) and domain-sharded curated cards (`archive/catalog/curated/*.jsonl`) written from blinded `holw-core` dossiers. Exposes deterministic JSON search (`wrela catalog query --json`) and feeds matching `thm_hash` entries into `archive/provers/` and `archive/discovery/` as `ProofOp::RefThm` premises.

All four PRs make zero edits to `core/src/`. `Core::entries`, `Core::dependents_of`, `Core::kernel`, `Kernel::get_thm`, `Kernel::arena`, and `Kernel::const_def` already provide every read-only value the catalog needs. `core/` never reads `archive/catalog/`.

Companion documents:

- Prior Stage 3 plan (PR-32 to PR-41): [wrela-stage3-godel-machine-plan.md](wrela-stage3-godel-machine-plan.md)
- Prior Stage 2 plan (PR-16 to PR-31): [wrela-archive-evolution-plan.md](wrela-archive-evolution-plan.md)
- Completed Stage 1 history and roadmap index: [wrela-roadmap.md](wrela-roadmap.md)
- Target system model: [wrela-self-improving-architecture.md](wrela-self-improving-architecture.md)
- Trusted computing base reference: [tcb.md](tcb.md)

## Core data shapes and write-zone contract

### Disjoint write zones

Every PR or agent task diff may edit files in at most one write zone. Neutral documentation outside `docs/tcb.*` and `archive/catalog/curated/` may appear alone or alongside one zone without unlocking a second zone.

| Zone | Allowed paths | Blocked paths | Purpose |
| --- | --- | --- | --- |
| `kernel` | `core/`, `docs/tcb.md`, `docs/tcb.lock`, `scripts/check-core-gate.sh`, `scripts/check-scope-isolation.sh`, `.github/CODEOWNERS`, `.github/workflows/`, offline Aeneas proof directories for `core/` | `archive/`, `tools/`, `tcb-targets/` | Keep Layer 1 kernel and CI gate changes small, general, and free of archive-tailored shortcuts |
| `archive-proofs` | `archive/` excluding `archive/catalog/curated/`, plus `tools/` and `tests/` | `core/`, `docs/tcb.lock`, `archive/catalog/curated/`, `tcb-targets/` | Admit proofs, checkers, optimizers, mined lemmas, and mechanical index rows against a frozen kernel |
| `catalog-curation` | `archive/catalog/curated/` | `core/`, `docs/tcb.lock`, `tcb-targets/`, all non-curated paths under `archive/` and `tools/` | Inspect replayed HOL-W statements blind and assign canonical names, meanings, and tags to prior `thm_hash` entries |
| `tcb-targets` | `tcb-targets/` | `core/`, `archive/`, `tools/` | Isolate Layer 4 target specifications and launchers from both the kernel and the archive |

When a `kernel` PR must change a public Rust signature that `archive/` calls, follow an additive-first sequence. Add the new API alongside the existing one in a `kernel` PR, migrate callers in an `archive-proofs` PR, and delete the old API in a follow-up `kernel` PR.

Private Rust helper functions inside `archive/theories/src/*.rs` remain local proof-builder code and do not require two scopes. The two-scope curation rule applies strictly to published entries under `archive/catalog/curated/`.

### Two-file catalog storage

Separate machine-extracted facts from curator-authored prose so proof builders and curators never mutate the same file. Domain-sharded curation files also let parallel curators label distinct theorem families without merge conflicts.

**Mechanical index (`archive/catalog/mechanical.jsonl`).** One deterministic JSON line per admitted `thm_hash`, sorted by `entry_id` and regenerated purely from `Core::replay` with zero human prose.

```json
{
	"schema_version": 1,
	"entry_id": 42,
	"thm_hash": "<64-hex>",
	"proof_hash": "<64-hex>",
	"checker_id": 0,
	"relationship": {"kind": "theorem"},
	"used_axioms": 8,
	"proof_scope": "deductive",
	"used_thms": ["<64-hex>"],
	"used_modules": [],
	"canonical_statement": "forall x:u32. (x ^ x) = 0",
	"statement_sha256": "<64-hex>",
	"type_signature": "u32 -> bool",
	"head_symbols": ["eq", "xor"],
	"binder_arity": 1,
	"term_nodes": 7,
	"reuse_count": 14,
	"admitted_commit": "<git-sha>"
}
```

**Curated semantic cards (`archive/catalog/curated/<domain>.jsonl`).** One JSON line per curated `thm_hash`, sorted by `canonical_name` within each domain file and edited only in `catalog-curation` scopes.

```json
{
	"schema_version": 1,
	"thm_hash": "<64-hex>",
	"statement_sha256": "<64-hex>",
	"canonical_name": "arith.bv32.xor_self_zero",
	"aliases": ["xor_self_cancel"],
	"meaning": "Bitwise XOR of any 32-bit word with itself equals zero.",
	"tags": ["arith", "bv32", "xor", "identity"],
	"status": "curated",
	"superseded_by": null,
	"curated_by": "curator-agent",
	"curated_commit": "<git-sha>"
}
```

**Soundness invariant.** Curated names are untrusted lookup hints. `ProofOp::RefThm`, `AdmitEntry`, and `Core::register_checker` keep resolving `thm_hash` directly. A wrong name or summary in `archive/catalog/curated/` can waste untrusted search fuel, but it can never forge an admission in `holw-core`.

## PRs in landing order

| Phase | PR | Title | Write zone | Review-gated |
| --- | --- | --- | --- | --- |
| J. Scope isolation and catalog | PR-42 | Enforce disjoint write-zone isolation in CI and core gate | `kernel` | Yes |
| J. Scope isolation and catalog | PR-43 | Add mechanical CAS theorem index and `wrela catalog sync` | `archive-proofs` | No |
| J. Scope isolation and catalog | PR-44 | Add blind curation dossiers, curated overlay schema, and scope-locked validation | `archive-proofs` | Yes |
| J. Scope isolation and catalog | PR-45 | Add `wrela catalog query --json` and catalog-backed `RefThm` reuse | `archive-proofs` | No |

One real `catalog-curation` PR lands between PR-44 and PR-45 to seed curated cards over existing `mechanical.jsonl` entries and prove the two-scope handoff in CI.

## Dependency graph

```text
PR-23 (TCB lock & gate) ────────────────────────────────────────► PR-42 (Write-zone isolation gate)
                                                                       │
PR-27 (Lemma mining) + PR-39 (Composite checkers) ─────────────────────┼──► PR-43 (Mechanical CAS index & catalog sync)
                                                                       │         │
                                                                       └─────────┴──► PR-44 (Blind dossiers & curated validation)
                                                                                           │
                                                                                   [Zone 3 curation PR]
                                                                                           │
                                                                                           ▼
                                                                                      PR-45 (Catalog query & RefThm reuse)
```

### File ownership summary

| PR | Primary directories and files touched |
| --- | --- |
| PR-42 | `scripts/check-scope-isolation.sh`, `scripts/check-core-gate.sh`, `.github/workflows/ci.yml`, `.github/CODEOWNERS`, `docs/tcb.md` |
| PR-43 | `archive/discovery/src/catalog.rs`, `archive/discovery/src/lib.rs`, `tools/wrela_cli/src/`, `archive/catalog/mechanical.jsonl` |
| PR-44 | `archive/discovery/src/catalog.rs`, `tools/wrela_cli/src/` |
| PR-45 | `archive/discovery/src/catalog.rs`, `archive/discovery/src/mining.rs`, `archive/provers/src/`, `tools/wrela_cli/src/` |

Note on PR-44 write-zone cleanliness. Keep `scripts/check-scope-isolation.sh` ready in PR-42 to invoke `wrela catalog validate` automatically whenever `archive/catalog/curated/` changes and the subcommand exists. That avoids mixing `kernel` gate edits into PR-44's `archive-proofs` diff.

### Trust-boundary placement

| Mechanism | `core/` (Layer 1 TCB) | `archive/policy/` (Layer 2 Gate) | `archive/` (Layer 3 Evolvable) | Repo CI Gate |
| --- | --- | --- | --- | --- |
| Write-zone isolation (`PR-42`) | Zero changes | Zero changes | Zero changes | Rejects multi-zone diffs and same-scope theorem admission plus naming |
| Mechanical theorem index (`PR-43`) | Zero changes (read-only `Core` replay) | Zero changes | Deterministic `mechanical.jsonl` extraction from replayed `Core` arena | Verifies reproducible `wrela catalog sync --check` |
| Blind curation and validation (`PR-44`) | Zero changes | Zero changes | Blind dossier exporter (`wrela catalog queue`) and schema validator (`wrela catalog validate`) | Enforces `thm_hash` pre-existence in base ref and `statement_sha256` match on curated diffs |
| Query and `RefThm` reuse (`PR-45`) | Zero changes | Zero changes | `wrela catalog query --json` and prover premise preloading over `archive/catalog/` | Verifies replay passes with `archive/catalog/` deleted |

---

## PR-42. Enforce disjoint write-zone isolation in CI and core gate

- [ ] **Depends on.** PR-23 (plus Stage 3 `core/` hardening freeze).
- [ ] **Write zone.** `kernel`.
- [ ] **Files.** `scripts/check-scope-isolation.sh`, `scripts/check-core-gate.sh`, `.github/workflows/ci.yml`, `.github/CODEOWNERS`, `docs/tcb.md`.
- [ ] **Change.** Add `scripts/check-scope-isolation.sh <base-ref>` that classifies every changed path in `git diff --name-only <base-ref>...HEAD` into `kernel`, `archive-proofs`, `catalog-curation`, `tcb-targets`, or `neutral`. Fail with a non-zero exit code if a diff touches more than one non-neutral zone. When a diff touches `catalog-curation`, inspect every added or modified line in `archive/catalog/curated/*.jsonl` and fail if any `thm_hash` was absent from `<base-ref>` in `archive/catalog/mechanical.jsonl` or if duplicate active `canonical_name` entries exist. Add an optional `--base <ref>` flag to `scripts/check-core-gate.sh` that runs `scripts/check-scope-isolation.sh`, add `/scripts/check-scope-isolation.sh` to `.github/CODEOWNERS`, wire the PR base check into `.github/workflows/ci.yml`, and document the four write zones and additive-first `core/` migration rule in `docs/tcb.md`. Make zero edits to `core/src/*.rs` and `archive/`.
- [ ] **Result you see.** CI rejects any PR that modifies `core/` and `archive/` together, and rejects any PR that creates a theorem and names it in `archive/catalog/curated/` in the same diff.
- [ ] **Unit.** Add shell fixture tests running `scripts/check-scope-isolation.sh` on temporary git commits covering single-zone `kernel`, single-zone `archive-proofs`, single-zone `catalog-curation`, neutral-plus-one-zone, mixed `kernel` plus `archive-proofs` (must fail), mixed `archive-proofs` plus `catalog-curation` (must fail), curated entry referencing a brand-new `thm_hash` not in `<base-ref>` (must fail), and duplicate active `canonical_name` (must fail).
- [ ] **Live.** Run `./scripts/check-core-gate.sh --base HEAD~1` on the PR branch itself and confirm exit code 0 with `kernel` detected as the sole touched zone.
- [ ] **Perf.** Measure `scripts/check-scope-isolation.sh` wall time on a 500-file synthetic diff. Fail if classification and JSONL checks exceed 500 ms.
- [ ] **Review gate.** Operator approves the four write-zone path rules, neutral-path list, and additive-first `core/` API policy before merge.

## PR-43. Add mechanical CAS theorem index and `wrela catalog sync`

- [ ] **Depends on.** PR-27, PR-39, PR-42.
- [ ] **Write zone.** `archive-proofs`.
- [ ] **Files.** `archive/discovery/src/catalog.rs`, `archive/discovery/src/lib.rs`, `tools/wrela_cli/src/`, `archive/catalog/mechanical.jsonl`.
- [ ] **Change.** Add a read-only mechanical catalog builder in `archive/discovery/src/catalog.rs` that takes `&Core`, iterates `Core::entries()`, looks up each theorem via `Core::kernel().get_thm(&entry.thm_hash)` and `Core::kernel().arena()`, prints a deterministic canonical HOL-W term string and type signature, computes `statement_sha256`, extracts `head_symbols`, `binder_arity`, `term_nodes`, `used_axioms`, `proof_scope`, and `reuse_count` via `Core::dependents_of(&entry.thm_hash).len()`, and writes sorted lines to `archive/catalog/mechanical.jsonl`. Add `wrela catalog sync --cas <dir> --out <path>` and `wrela catalog sync --cas <dir> --out <path> --check` in `tools/wrela_cli/src/`. Make zero edits to `core/`, `archive/policy/`, and `archive/catalog/curated/`.
- [ ] **Result you see.** Every admitted theorem from `archive/theories/`, mined lemmas, and composite checkers gets a deterministic, bit-reproducible mechanical catalog row backed by `Core::replay` with zero manual prose.
- [ ] **Unit.** Verify deterministic byte-identical output across repeated runs on the same CAS, verify `reuse_count` matches actual `RefThm` dependents, verify `ProbabilisticBound` theorems carry `proof_scope: "probabilistic"` rather than `"deductive"`, and verify `--check` fails on any single-character drift in `mechanical.jsonl`.
- [ ] **Live.** Run `wrela catalog sync` on a freshly replayed CAS populated with seeded theories and mined lemmas, verify `holw-core replay --cas <dir>` passes, and confirm `./scripts/check-scope-isolation.sh` reports only `archive-proofs`.
- [ ] **Perf.** Measure `wrela catalog sync` wall time on a 1,000-entry CAS store. Fail if mechanical extraction and serialization exceed 250 ms in release mode.

## PR-44. Add blind curation dossiers, curated overlay schema, and scope-locked validation

- [ ] **Depends on.** PR-42, PR-43.
- [ ] **Write zone.** `archive-proofs`.
- [ ] **Files.** `archive/discovery/src/catalog.rs`, `tools/wrela_cli/src/`.
- [ ] **Change.** Add `wrela catalog queue --cas <dir> --catalog <dir> --limit <n> --json` to rank uncurated `thm_hash` entries by `reuse_count` descending (then `entry_id` ascending) and emit a blinded curation dossier for each entry. Each dossier contains only kernel-replayed data (`thm_hash`, `statement_sha256`, `canonical_statement`, `type_signature`, `used_axioms`, `proof_scope`, `relationship`, unfolded definitions from `Kernel::const_def` for constants referenced in the conclusion, and canonical statements of direct `used_thms` dependencies). Strip all commit messages, PR descriptions, file paths, and Rust helper names from dossier output. Add `wrela catalog validate --catalog <dir> [--cas <dir>]` verifying that every record in `archive/catalog/curated/*.jsonl` matches an existing `thm_hash` and exact `statement_sha256` in `mechanical.jsonl`, uses a valid dotted `canonical_name` with no active duplicates across domain files, points `superseded_by` (when non-null) to an admitted `thm_hash`, and stays sorted for minimal diffs. PR-42's hook in `scripts/check-scope-isolation.sh` invokes `wrela catalog validate` automatically once the subcommand exists. Make zero edits to `core/`, `.github/workflows/`, and `archive/catalog/curated/`.
- [ ] **Result you see.** A curator agent or human receives a self-contained, prose-free mathematical dossier for the highest-value uncurated lemmas and writes curated cards in a separate `catalog-curation` PR that CI validates mechanically against `Core` replay.
- [ ] **Unit.** Verify `wrela catalog queue` excludes already-curated hashes, sorts strictly by `reuse_count`, includes referenced `Kernel::const_def` expansions, and never leaks source filenames or Rust identifier strings from proof builders. Verify `wrela catalog validate` rejects an unknown `thm_hash`, a mismatched `statement_sha256`, a duplicate active `canonical_name` across two domain files, and a dangling `superseded_by` hash.
- [ ] **Live.** Run `wrela catalog queue` on the PR-43 CAS snapshot, feed the blinded dossier to an isolated curation pass in a separate temporary branch touching only `archive/catalog/curated/`, confirm `wrela catalog validate` and `scripts/check-scope-isolation.sh` both exit 0, and confirm combining admission plus curation in one commit fails `scripts/check-scope-isolation.sh`.
- [ ] **Perf.** Measure `wrela catalog queue` and `wrela catalog validate` on a 1,000-entry mechanical index with 500 curated cards. Fail if either command exceeds 100 ms in release mode.
- [ ] **Review gate.** Operator audits the blind-dossier field allowlist and curated JSONL schema before opening `archive/catalog/curated/` to curation PRs.

## PR-45. Add `wrela catalog query --json` and catalog-backed `RefThm` reuse

- [ ] **Depends on.** PR-43, PR-44, and one merged `catalog-curation` PR seeding curated cards under `archive/catalog/curated/`.
- [ ] **Write zone.** `archive-proofs`.
- [ ] **Files.** `archive/discovery/src/catalog.rs`, `archive/discovery/src/mining.rs`, `archive/provers/src/`, `tools/wrela_cli/src/`.
- [ ] **Change.** Add `wrela catalog query --catalog <dir> --json` and `wrela catalog show <name-or-hash> --catalog <dir> --json` combining `mechanical.jsonl` with `curated/*.jsonl` at read time. Support filters for text query (matching `canonical_name`, `aliases`, `tags`, and `meaning`), `head_symbol`, `max_axioms`, `proof_scope`, `relationship`, `status`, and `min_reuse`, returning deterministic ranked JSON results carrying exact `thm_hash` and `canonical_statement`. Add a catalog loader in `archive/provers/` that resolves queried `thm_hash` entries into initial `LemmaLibrary` premises so provers and coding agents cite prior mined and hand-authored theorems directly via `ProofOp::RefThm`. Keep `archive/catalog/` strictly optional so provers and `Core::replay` still function when `archive/catalog/` is absent. Make zero edits to `core/` and `archive/catalog/curated/`.
- [ ] **Result you see.** An agent or prover queries the archive in one CLI or Rust call, retrieves verified `thm_hash` building blocks by meaning or structure, emits shorter `.holb` proofs using `RefThm`, and replays those proofs from genesis in `holw-core` with `archive/catalog/` deleted.
- [ ] **Unit.** Verify query filtering by tag, alias, head symbol, `proof_scope`, and `max_axioms`, verify `ProbabilisticBound` entries are excluded when `proof_scope=deductive` is requested, verify corrupted or misleading curated text cannot cause an unsound proof admission (the prover rejects the type mismatch or `Core` rejects the proof), and verify `holw-core replay` succeeds after deleting `archive/catalog/`.
- [ ] **Live.** Run a downstream proof benchmark in a fresh CAS directory comparing cold proof search (seed theories only) against catalog-preloaded search (seeding `LemmaLibrary` from `archive/catalog/`), admit both proofs, delete `archive/catalog/`, and pass `holw-core replay --cas <dir>` from genesis.
- [ ] **Perf.** Measure query latency on 1,000 catalog entries and compare downstream `ProofOp` count plus search fuel with and without catalog-backed `RefThm` reuse. Fail if `wrela catalog query --json` exceeds 50 ms in release mode or if catalog-preloaded search fails to reduce `ProofOp` count on the downstream reuse suite.

---

## Intentionally deferred scope

- **Symbolic names inside `.holb` or `ProofOp::RefThm`.** Rejected. Keeping Layer 1 strictly hash-addressed guarantees that curated names can never become a soundness boundary.
- **Two-scope naming for private local proof steps.** Deferred and likely unwanted. Local helper functions inside `archive/theories/src/*.rs` are internal implementation detail, not shared archive entries.
- **Dense embedding similarity search over theorems.** Deferred until the curated catalog exceeds several thousand entries and exact tag, symbol, and keyword lookup stops finding relevant lemmas.

## What stays unproven

- Whether blind curators reading only `canonical_statement`, unfolded `Kernel::const_def` terms, and direct `used_thms` statements produce accurate names for complex multi-layer proofs (such as `DetVm` loop invariants) without needing a canonical proof-sketch summary.
- Whether additive-first `core/` API evolution stays practical during large kernel refactors or occasionally needs a narrow, explicitly audited compatibility shim.
- Whether catalog-preloaded `RefThm` premises improve hit rate on genuinely new theorem domains rather than only closely related algebraic families.
