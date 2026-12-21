# Wrela Repository Agent Rules

Every agent and subagent working in this repository must obey these epistemic boundaries and mechanical gates (see [wrela-target-architecture.md](docs/wrela-target-architecture.md) and [tcb.md](docs/tcb.md)):

1. **Four epistemic tiers and disjoint write zones:**
   - **Category 1 — Trusted, formally verified kernel (`core/`, `docs/tcb.lock`, `docs/tcb.md`, `verification/`, plus protected `kernel` governance paths `AGENTS.md`, `.agents/`, `.githooks/`, `.github/CODEOWNERS`, `.github/workflows/`, `rust-toolchain.toml`, and `scripts/{check-core-gate,check-scope-isolation,test-scope-isolation,check-arch-gate,test-arch-gate,merge-to-main,verify-kseed-release}.sh`):** Immutable Layer-0 HOL-W + checker VM kernel (migrating from Rust Layer 1 to ~800 LOC CompCert C99 `core/seed/` with `ChkISA` in Stage 4 Milestone 2) and its enforcement rules. Zero external dependencies in `core/`, zero edits for archive/RSI features, and zero edits to `AGENTS.md`, `.agents/`, `.githooks/`, or gate scripts from `specs`, `archive-proofs`, or `catalog-curation` commits.
   - **Category 2 — Trusted, human-audited specifications (`specs/`):** External target ISA/runtime binding tables (`specs/targets/`), Layer-2 policy gates (`specs/policy/`), declarative `.wrela` contracts (`specs/contracts/`), and temporary legacy reflection bridges (`specs/bridges/`, retired in PR-50). Conservative definitions only (`DefConst`, witnessed `DefType`, zero axioms). Never weaken contracts, obligations, or rollout grounding to pass a benchmark, and never add any new `specs/` -> `archive/` or `specs/` -> `tools/` Cargo dependency (the temporary legacy `specs-policy` allowlist is enforced mechanically and deleted in PR-50b).
   - **Category 3a — Untrusted, kernel-verified artifacts (CAS ledger + `archive/catalog/mechanical.jsonl` + `archive/` producers):** Zero TCB, full logical authority strictly through `core/` admission (`conditional_bridges=0`). Lives in the `archive-proofs` write zone (`archive/` excluding `archive/catalog/curated/`, plus `tools/` and `tests/`).
   - **Category 3b — Untrusted, unverified scratch and blind-curated prose (`archive/catalog/curated/` + ephemeral gitignored scratch):** Zero TCB, zero logical authority. Ephemeral 3b scratch (`conjectures.jsonl`, unverified `.holb`/`.wchk` outside fixtures, `cas/`, `target/`, `decision.tsv`, `*.tmp`) must **never** be committed. `archive/catalog/curated/` lives in its own isolated `catalog-curation` write zone and is authored strictly from blinded `wrela catalog queue --json` dossiers referencing pre-existing `thm_hash` entries.
   - Every single commit must touch at most **one** non-neutral write zone (`kernel`, `specs`, `archive-proofs`, or `catalog-curation`).

2. **Zero proof assistants in runtime, Cargo, or daily tests:**
   - `verification/` (offline Lean 4 / Coq / CompCert audit proofs; `verification/core_aeneas/` retired in Stage 4 Milestone 2) is offline audit only.
   - Cargo manifests, runtime binaries, and daily workspace tests must never depend on or invoke `lean`, `lake`, `elan`, `coqc`, `ccomp`, `clightgen`, `charon`, or `aeneas`. `scripts/check-arch-gate.sh --full` scrubs all of these from `PATH` before running `wrela catalog validate`, `clippy -D warnings`, and `--release` workspace tests.

3. **Unified architecture gate and `main` merge discipline:**
   - Enable versioned local Git hooks once per clone: `git config core.hooksPath .githooks`. Never bypass hooks (`--no-verify`) or force-push `main`.
   - Before committing, run `./scripts/check-arch-gate.sh --base main --fast` (or `--base HEAD~1 --fast`).
   - **All merges to `main` must go through `./scripts/merge-to-main.sh <branch>`**, which runs `./scripts/check-arch-gate.sh --base main --full --stamp-tree` on a branch rebased onto `main`, stamps `<git-common-dir>/wrela-gate-pass/<tree-oid>`, and merges `--no-ff`. `.githooks/reference-transaction` and `.githooks/pre-merge-commit` enforce this locally even against `git merge --ff-only`, direct commits on `main`, and unverified `git reset`.

4. **Domain skills and `/poteto-mode` subagent handoffs:**
   - Before designing or editing `archive/`, `.wrela` search/checker loops, selectable theories (algebraic, search, neural, evolutionary, SAT/SMT, checking, compression), lemma mining, catalog curation, or RSI experiments, read [`.agents/skills/wrela-rsi/SKILL.md`](.agents/skills/wrela-rsi/SKILL.md).
   - Before authoring, editing, or auditing `.wrela` contracts, `SafeDefaultsV1` overrides, catalog-pinned domain math, target binding tables, or Layer-2 policy under `specs/`, read [`.agents/skills/wrela-specs/SKILL.md`](.agents/skills/wrela-specs/SKILL.md).
   - When spawning any subagent under `/poteto-mode`, open its kickoff with:
     - `Read <poteto-mode-dir>/worker.md before anything else.`
     - For `archive/` / RSI / prover / discovery work: `Read <repo-root>/.agents/skills/wrela-rsi/SKILL.md before touching code.`
     - For `specs/` / contract / target-spec / policy work: `Read <repo-root>/.agents/skills/wrela-specs/SKILL.md before touching code.`
