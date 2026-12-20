# Wrela Stage 4 trust architecture, archive catalog, crypto agility, and `K_seed` plan (PR-42 to PR-52)

This standalone plan extends [wrela-stage3-godel-machine-plan.md](wrela-stage3-godel-machine-plan.md) (PR-32 to PR-41) into Stage 4. It merges four tightly connected upgrades into one sequenced execution plan:

1. **Epistemic repository separation and write-zone isolation (PR-42 to PR-43).** Moves every human-audited specification out of `archive/` into top-level `specs/` (`targets/`, `bridges/`, `policy/`, `contracts/`) so `archive/` stays 100% untrusted with zero exceptions, and enforces disjoint write zones mechanically in CI so no PR or agent can mix `core/`, `specs/`, `archive/`, and curated catalog names.
2. **Machine-readable archive catalog with blind semantic curation and RSI CLI tooling (PR-44 to PR-46b).** Splits catalog data into a kernel-derived mechanical index (`archive/catalog/mechanical.jsonl`, regenerated on rebase via `wrela catalog sync`) and per-theorem conflict-free curated cards (`archive/catalog/curated/<domain>/<thm_hash_16>.json`) authored from blinded `holw-core` dossiers, uses versioned digest tags from day one, wires deterministic JSON search (`wrela catalog query --json`) into `archive/provers/` and `archive/discovery/` for `ProofOp::RefThm` reuse, and adds `--json` RSI tooling (`submit`, `profile-archive`, `diagnose-proof`, `checker-bench`) with hash-addressed checker resolution for conflict-free multi-worktree execution.
3. **Zero-glue Aeneas core hardening, kernel shrinkage, and crypto-agile dual-family hashing (PR-47 to PR-50).** Audits the Stage 3 Aeneas statements, proves the pinned canonical `C_PROV_HOLW` encoding sound in Lean 4, extracts the remaining unextracted Rust glue inside `core/src/` (`holb.rs`, `relation.rs`, FIPS 180-4 `sha256.rs`, and the replay state machine), moves `DetVm` block lifting plus derived algebraic laws out of `core/` into `archive/theories/`, and adds versioned dual-family digests (`v2:sha512+sha3_512`) with exact byte and AST collision guards so no single hash break can compromise `core/`.
4. **Two-tier `K_seed` verified bootstrap surpassing seL4, CompCert, and Candle (PR-51 to PR-52).** Demotes `DetWasm` from foundational axioms to a conservative `DefConst` specification in `specs/targets/wasm/`, builds a ~300-line pure HOL-W seed checker `K_seed` (`0x07` axioms only, using `v2:sha512+sha3_512`) compiled via CompCert C or CakeML (removing `rustc` and LLVM from Layer 0), verifies `K_seed` independently in two proof assistants, and cross-checks release checkpoints across two clean-room implementations and two CPU architectures (x86_64 and ARM64) while keeping daily execution fast on `holw-core` (`K_fast`) plus `K_1.wasm` and `K_2.wasm`.

Preserving the Gödel machine. Shrinking the immutable anchor toward a ~300-line `K_seed` expands the self-modifiable archive (checkers, provers, optimizers, discovery policies, and compilers) while removing wireheading paths. Wrela remains a bounded finite-horizon, model-relative Gödel machine with fast daily execution.

Companion documents:

- Prior Stage 3 plan (PR-32 to PR-41): [wrela-stage3-godel-machine-plan.md](wrela-stage3-godel-machine-plan.md)
- Prior Stage 2 plan (PR-16 to PR-31): [wrela-archive-evolution-plan.md](wrela-archive-evolution-plan.md)
- Completed Stage 1 history and roadmap index: [wrela-roadmap.md](wrela-roadmap.md)
- Target system model: [wrela-self-improving-architecture.md](wrela-self-improving-architecture.md)
- Trusted computing base reference: [tcb.md](tcb.md)

## Assurance target vs. seL4, CompCert, and Candle

| Assurance dimension | seL4 | CompCert | Candle | Wrela after Stage 4 (PR-52) |
| --- | --- | --- | --- | --- |
| Logic and core kernel size | ~10k LOC C OS kernel | ~100k LOC Coq compiler | ~400 LOC CakeML HOL kernel | ~300 LOC pure HOL-W `K_seed` (Layer 0) plus Aeneas-verified `holw-core` (`K_fast`, Layer 1) |
| Compiler TCB for seed binary | GCC plus binary translation validation | Trusts OCaml runtime and unverified parser | Verified CakeML to x86_64 and ARM64 | Verified CompCert C or CakeML to x86_64 and ARM64 (zero LLVM in Layer 0) |
| Proof-assistant diversity | Single prover (Isabelle) | Single prover (Coq) | Single prover (HOL4) | Dual provers (Lean 4 plus Coq or HOL4) over `K_seed` |
| Implementation and CPU diversity | Single C kernel | Single compiler | Single binary | Two clean-room checkers replayed on x86_64 and ARM64 |
| Cryptographic hash resilience | Not a content-addressed CAS | Not a content-addressed CAS | Not a content-addressed CAS | Crypto-agile versioned dual-family combiner (`v2:sha512+sha3_512`, 256-bit collision resistance per unrelated family) plus exact byte and AST collision checks |
| Specification-fidelity defenses | Manual audit | Manual audit | Manual audit | Isolated `specs/` folder, write-zone CI gate, blind catalog curation, and distinguishing traces |
| Practical daily speed and self-improvement | OS microkernel only | C compiler only | Interactive prover only | Fast Rust `K_fast`, O(1) `K_1` and `K_2` checkers, `.wrela` machines, calibrated multi-silicon `CostModel`, autonomous search |

## Epistemic folder structure and write-zone contract

### Three epistemic categories

Every file in Wrela belongs to one epistemic category with one clear failure mode and audit method:

1. **Immutable logic and replay kernel (`core/`).** Failure mode is logical inconsistency (`FALSE`). Verified by machine-checked soundness proofs in `verification/` (Aeneas and Lean 4 for `K_fast`, plus dual proof assistants and CompCert C or CakeML for `K_seed`).
2. **Audited specifications (`specs/`).** Failure mode is fidelity mismatch with external hardware, runtimes, or human intent. Conservative definitions (`DefConst` and `DefType`) inside `specs/` cannot break logical consistency, so reviewers audit fidelity against the W3C Wasm spec, target silicon, and user requirements.
3. **Untrusted producers and derived facts (`archive/`).** Failure mode is wasted search fuel or rejected proofs, never unsoundness. Every admitted theorem in the CAS is an immutable mathematical consequence of the exact axioms and `specs/` hashes it cites.

```text
core/                 # Category 1: Immutable logic & replay kernel (docs/tcb.lock)
                      # Layer 0 (PR-51..52): pure HOL-W K_seed (~300 LOC, 0x07 axioms, v2 dual-family digest)
                      # Layer 1: Aeneas-verified holw-core (K_fast) for daily speed

specs/                # Category 2: Human-audited specifications (CODEOWNERS-locked, never axioms)
  ├── targets/        # Pay-per-target ISA & runtime binding tables + thin launchers (absorbs tcb-targets/)
  │   ├── wasm/       # Flat W3C binding tables (decode, validate, exec_wasm_op over 0x07 math) + W3C .wast suite + V8/Wasmtime host boundary
  │   ├── arm64/      # Opt-in ARM64 ISA binding tables + native launcher (post-Stage-4)
  │   ├── x86_64/     # Opt-in x86_64 ISA binding tables + native launcher (post-Stage-4)
  │   ├── webgpu/     # Opt-in WebGPU/WGSL compute binding tables + launcher (post-Stage-4)
  │   └── ptx/        # Opt-in NVIDIA PTX Tensor Core binding tables + launcher (post-Stage-4)
  ├── bridges/        # Pinned reflection specs checked by core/ (Prov_HOLW, WCHK layout, evalRollout)
  ├── policy/         # Audited Layer-2 activation, obligation, and risk-budget gate rules
  └── contracts/      # Human-audited declarative .wrela intent seeds (Seats, Store, Universe, DurableStore)

archive/              # Category 3: 100% untrusted producers & derived facts (zero TCB forever)
  ├── theories/       # Derived 0x07 math (Bv32/Bv64/Bv128, LinMem, abstract VM), derived operational specs, refinements, DetVm proofs
  ├── provers/        # Untrusted proof search and composite checker drivers
  ├── optimizers/     # Untrusted e-graphs and schedule search
  ├── discovery/      # Untrusted conjecture mining and policy search
  ├── checkers/       # Untrusted K_1/K_2 generators (trusted only after core/ checks soundness)
  └── catalog/        # Stage 4 mechanical index + blind-curated semantic cards

verification/         # Offline formal audit proofs (never in Cargo workspace, runtime, or CI tests)
  ├── core_aeneas/    # Charon + Aeneas + Lean 4 proofs over core/src/
  └── seed_proofs/    # Dual-prover (Lean 4 + Coq or HOL4) proofs over K_seed (PR-52)
```

### Specification derivation and target-binding split

Keep human-audited files under `specs/` tiny by separating pure mathematical derivation (inside `archive/theories/` under `0x07` axioms) from external reality bindings (inside `specs/`):

- **Declarative intent seeds vs. derived operational specs.** Contracts in `specs/contracts/` stay small declarative laws built strictly from conservative `DefConst` and witnessed `DefType`, paired with machine-checked **satisfiability** (`∃ x. Spec(x)`, ruling out vacuous contradictions) and **non-triviality** (`∃ y. ¬Spec(y)`, ruling out tautologies) theorems. Large operational specifications (WAL batching protocols, maintained indexes, bitset state machines) live in `archive/theories/` with HOL-W refinement proofs showing `OperationalSpec ==> IntentSeed`.
- **Target-agnostic derived machine vs. flat target-binding tables.** Construct fixed-width bitvectors (`Bv32`, `Bv64`, `Bv128`), linear memory (`load_u32_le`, `store_u32_le`, bounded page growth), and generic stack stepping once in `archive/theories/` using only `0x07` (`HOL_ETA`, `HOL_CHOICE`, `HOL_INFINITY`). Prove `Bv32` unique up to isomorphism via exact cardinality (`2^32`), modular ring laws, two's-complement bijection onto `[-2^31, 2^31 - 1]`, bitwise projection, and little-endian byte serialization. Every target in `specs/targets/<isa>/` then supplies only three flat, human-audited `DefConst` tables over that shared `0x07` library: wire decoding (`decode_wasm`), static validation (`validate_wasm`), and edge-case opcode dispatch (`exec_wasm_op`, binding each opcode such as `0x6A -> bv32_add` and `0x6D -> bv32_sdiv_trap` with W3C's exact shift-mask and trap rules).
- **External fidelity boundary.** Pure `0x07` math proves internal consistency, isomorphism of `Bv32`, and all former `WASM_*` algebraic and fuel laws as ordinary theorems. External fidelity to W3C WebAssembly, Wasmtime, and V8 is grounded by auditing the flat binding tables in `specs/targets/wasm/`, passing the official W3C `.wast` conformance suite (`i32.wast`, `i64.wast`, `memory.wast`, `br.wast`, `simd_*.wast`), and running 4-engine differential fuzzing.

### Structured data-parallel foundation (`DetParVm`)

Prepare the `0x07` derived machine to lower cleanly to single-core Wasm, SIMD, multi-core CPUs, WebGPU, and future NVIDIA PTX Tensor Cores without adding shared-memory threads, locks, or relaxed atomics to the baseline VM.

- **Four deterministic bulk-parallel combinators (`archive/theories/src/detpar.rs`).** Layer four pure higher-order array operators over `Bv32`, `Bv64`, `Bv128`, and `LinMem` on immutable and disjoint buffers `Buf<T, N>`:
  1. `par_map(N, f)` computes `out[i] = f(i, readonly_inputs)` for `0 <= i < N`, guaranteeing data-race freedom by construction.
  2. `par_reduce(N, init, op, f)` folds `f(0)` through `f(N - 1)` and requires a HOL-W associativity proof for `op`, ensuring bit-identical outputs across sequential loops, SIMD lanes, multi-core CPU trees, and GPU shared-memory reductions.
  3. `par_scan(N, init, op, f)` computes parallel prefix sums over an associative `op`, enabling stream compaction, radix sort, BVH construction, and parallel conjecture filtering inside `.wrela`-hosted search (`search.wrela`).
  4. `par_scatter_reduce(N, M, init, op, idx_val)` accumulates `out[k]` over an operator proved both associative and commutative in HOL-W, covering histograms, physics spatial grids (`Universe`), tiled rendering (`Renderer`), and MAP-Elites updates (`search.wrela`).
  Dense GEMM, convolutions, and 2D or 3D stencils are nested compositions of `par_map` and `par_reduce`, requiring zero extra VM axioms.
- **Parametric runtime lane dispatch.** Never hardcode core counts, SIMD widths, or GPU sizes inside correctness specs. Prove three reusable lowering lemmas once in `0x07` for every logical work size `N >= 0` and every legal runtime width `(W, C, WG, G)`:
  1. **SIMD strip-mining plus scalar tail** (`W >= 1`) matching compile-time SIMD lane width selected at startup via `CPUID` or `HWCAP`.
  2. **Disjoint CPU range slices plus partial-reduce merge** (`0 = s_0 <= ... <= s_C = N`) partitioned dynamically at runtime across `C` available CPU cores.
  3. **GPU grid-stride bijection** (`i = gid; while i < N { ...; i += total_threads }`) proving every index in `[0, N)` runs exactly once for any `total_threads >= 1`, paired with startup `device.limits` checks and Pareto variant selection (`WG = 64, 128, 256`) in future `specs/targets/webgpu/` or `specs/targets/ptx/` launchers.
- **Self-hosted `.wrela` search compatibility.** Future `.wrela`-hosted search engines (`search.wrela`) compile through this exact same data-parallel foundation, needing only determinism, data-race freedom, and bounded fuel or memory in their contract while `core/` verifies every discovered proof or candidate.

### Disjoint write zones

After PR-42 hoists audited specifications into `specs/`, every PR or agent diff may edit at most one non-neutral write zone. Neutral documentation outside `docs/tcb.*` and `archive/catalog/curated/` may appear alone or alongside one zone without unlocking a second zone.

| Zone | Allowed paths | Blocked paths | Purpose |
| --- | --- | --- | --- |
| `kernel` | `core/`, `docs/tcb.md`, `docs/tcb.lock`, `scripts/check-core-gate.sh`, `scripts/check-scope-isolation.sh`, `.github/CODEOWNERS`, `.github/workflows/`, `verification/` | `specs/`, `archive/`, `tools/` | Keep Layer 0 and Layer 1 kernel, CI gate, and offline verification proofs general and free of archive-tailored shortcuts |
| `specs` | `specs/` | `core/`, `docs/tcb.lock`, `archive/`, `tools/`, `verification/` | Isolate human-audited ISA specs, pinned reflection bridges, Layer-2 gates, and `.wrela` contracts |
| `archive-proofs` | `archive/` excluding `archive/catalog/curated/`, plus `tools/` and `tests/` | `core/`, `docs/tcb.lock`, `specs/`, `archive/catalog/curated/`, `verification/` | Admit proofs, checkers, optimizers, mined lemmas, and mechanical catalog rows against a frozen kernel and frozen specs |
| `catalog-curation` | `archive/catalog/curated/` | `core/`, `docs/tcb.lock`, `specs/`, `verification/`, all non-curated paths under `archive/` and `tools/` | Inspect replayed HOL-W statements blind and attach names, meanings, and tags to prior `thm_hash` entries |

When a `kernel` or `specs` PR changes a public Rust signature that `archive/` calls, follow an additive-first sequence. Add the new API alongside the existing one in a `kernel` or `specs` PR, migrate callers in an `archive-proofs` PR, and delete the deprecated API in a follow-up `kernel` or `specs` PR.

Private Rust helper functions inside `archive/theories/src/*.rs` remain local proof-builder code and do not require two scopes. The two-scope curation rule governs published entries under `archive/catalog/curated/`.

### Conflict-free two-layer catalog storage

Separate machine-extracted facts from curator-authored prose so builders and curators never mutate the same file, and store one deterministic curated card file per `thm_hash` so parallel RSI worktrees never hit git merge conflicts.

**Mechanical index (`archive/catalog/mechanical.jsonl`).** One deterministic JSON line per admitted `thm_hash`, sorted by `entry_id` and regenerated purely from `Core::replay` with zero human prose (never hand-merged on rebase; always regenerated via `wrela catalog sync`).

```json
{
	"schema_version": 1,
	"digest_alg": "v1:sha256",
	"entry_id": 42,
	"thm_hash": "<hex-digest>",
	"proof_hash": "<hex-digest>",
	"checker_id": 0,
	"relationship": {"kind": "theorem"},
	"used_axioms": 7,
	"proof_scope": "deductive",
	"used_thms": ["<hex-digest>"],
	"used_modules": [],
	"canonical_statement": "forall x:u32. (x ^ x) = 0",
	"statement_digest": "<hex-digest>",
	"type_signature": "u32 -> bool",
	"head_symbols": ["eq", "xor"],
	"binder_arity": 1,
	"term_nodes": 7,
	"reuse_count": 14,
	"admitted_commit": "<git-sha>"
}
```

**Curated semantic cards (`archive/catalog/curated/<domain>/<thm_hash_16>.json`).** One pretty-printed deterministic JSON card per curated `thm_hash` (filename is the first 16 lowercase hex characters of `thm_hash`), edited only in `catalog-curation` scopes. Because paths derive strictly from `(domain, thm_hash)`, blind curators need zero knowledge of builder lanes and concurrent worktrees naming distinct theorems in the same domain never collide in git; `wrela catalog validate` catches duplicate active `canonical_name` entries across all cards.

```json
{
	"schema_version": 1,
	"digest_alg": "v1:sha256",
	"thm_hash": "<hex-digest>",
	"statement_digest": "<hex-digest>",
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

**Soundness invariant.** Curated names are untrusted lookup hints. `ProofOp::RefThm`, `AdmitEntry`, and `Core::register_checker` keep resolving `thm_hash` directly. `core/` never reads `archive/catalog/`.

## Autonomous milestone cadence and branching

Execute Stage 4 in three self-contained milestones so `main` receives clean, verified checkpoints and side experiments can branch off fresh `main` snapshots without colliding with in-flight work:

| Milestone | Branch name | Scope | Exit gate before merging into `main` |
| --- | --- | --- | --- |
| **Milestone 1** | `feat/stage4-m1-specs-catalog` | PR-42, PR-43, PR-44, PR-45, initial `catalog-curation` commit, PR-46, PR-46b | `check-core-gate.sh`, `check-scope-isolation.sh` per commit from PR-43 onward, clippy, Lean-free `--release` workspace tests, RSI CLI tooling checks (`submit`, `profile-archive`, `diagnose-proof`, `checker-bench`), and genesis replay pass; merge into `main`, then branch `feat/stage4-m2-zero-glue-crypto` from `main`. |
| **Milestone 2** | `feat/stage4-m2-zero-glue-crypto` | PR-47, PR-48, PR-49 (`archive-proofs` then `kernel`), PR-50 (`kernel` then `archive-proofs`) | Offline Aeneas/Lean 4 verification (`0 sorry`, standard axioms only, zero drift), `docs/tcb.lock` + `docs/tcb.md` audit entries, `check-core-gate.sh`, `check-scope-isolation.sh`, clippy, Lean-free `--release` workspace tests, and both `v1:sha256` and `v2:sha512+sha3_512` genesis replay pass; merge into `main`, then branch `feat/stage4-m3-kseed-bootstrap` from `main`. |
| **Milestone 3** | `feat/stage4-m3-kseed-bootstrap` | PR-51 (`archive-proofs`, `specs`, `kernel`, `archive-proofs`), PR-52 (`kernel`) | `0x07` derived machine & `DetParVm` proofs, 100% W3C `.wast` `DetWasm` suite + 10k 4-engine differential fuzzing, `K_seed` CompCert/CakeML build, dual-prover (Lean 4 + Coq/HOL4) `0 sorry` proofs, 4-cell x86_64/ARM64 release replay, and Lean-free `--release` workspace tests pass; merge into `main`. |

During autonomous execution, satisfy each PR's review gate by recording the required audit checklist and verification evidence in `docs/tcb.md` (and running independent self-review) without pausing between PRs unless blocked on a real soundness defect, missing external credential/toolchain blocker, or ambiguous trade-off. Keep each commit inside its single write zone once PR-43 lands.

## PRs in landing order

| Phase | PR | Title | Write zone | Review-gated |
| --- | --- | --- | --- | --- |
| J. Epistemic layout and write zones | PR-42 | Separate audited specifications into `specs/` so `archive/` is 100% untrusted | Pre-gate structural migration | Yes |
| J. Epistemic layout and write zones | PR-43 | Enforce disjoint write-zone isolation in CI and core gate | `kernel` | Yes |
| K. Archive catalog and blind curation | PR-44 | Add mechanical CAS theorem index and `wrela catalog sync` | `archive-proofs` | No |
| K. Archive catalog and blind curation | PR-45 | Add blind curation dossiers, curated overlay schema, and scope-locked validation | `archive-proofs` | Yes |
| K. Archive catalog and blind curation | PR-46 | Add `wrela catalog query --json` and catalog-backed `RefThm` reuse | `archive-proofs` | No |
| K. Archive catalog and blind curation | PR-46b | Add RSI `--json` CLI tooling (`submit`, `profile-archive`, `diagnose-proof`, `checker-bench`) | `archive-proofs` | No |
| L. Zero-glue Aeneas core hardening | PR-47 | Audit Aeneas statements, prove canonical `C_PROV_HOLW` sound, and bound core DoS inputs | `kernel` | Yes |
| L. Zero-glue Aeneas core hardening | PR-48 | Extract remaining unextracted `core/src/` glue and FIPS 180-4 SHA-256 via Aeneas | `kernel` | Yes |
| L. Zero-glue Aeneas core hardening | PR-49 | Shrink `core/` by moving `DetVm` block lifting and derived laws into `archive/theories/` | Two-step (`archive-proofs` then `kernel`) | Yes |
| L. Zero-glue Aeneas core hardening | PR-50 | Add crypto-agile dual-family digests (`SHA-512 \|\| SHA3-512`) and exact-equality collision guards | Two-step (`kernel` then `archive-proofs`) | Yes |
| M. Two-tier `K_seed` bootstrap | PR-51 | Separate the `0x07` derived machine from flat W3C Wasm binding tables and build pure HOL-W `K_seed` | Sequenced (`archive-proofs`, `specs`, `kernel`, `archive-proofs`) | Yes |
| M. Two-tier `K_seed` bootstrap | PR-52 | Compile `K_seed` with CompCert C or CakeML, verify in two provers, and cross-check on x86_64 and ARM64 | `kernel` | Yes |

One real `catalog-curation` PR lands between PR-45 and PR-46 to seed curated cards over existing `mechanical.jsonl` entries and prove the two-scope handoff in CI.

## Dependency graph

```text
Stage 3 + Aeneas baseline
  └──► PR-42 (Separate audited specs/ from untrusted archive/)
         └──► PR-43 (Disjoint write-zone isolation gate in CI)
                ├──► PR-44 (Mechanical CAS index & catalog sync)
                │      └──► PR-45 (Blind dossiers & curated validation)
                │             └──► [Zone catalog-curation PR]
                │                    └──► PR-46 (Catalog query & RefThm reuse)
                │                           └──► PR-46b (RSI CLI: submit, profile-archive, diagnose-proof, checker-bench)
                └──► PR-47 (Statement audit, C_PROV_HOLW soundness, DoS bounds)
                       └──► PR-48 (Zero-glue Aeneas extraction + FIPS 180-4 SHA-256)
                              └──► PR-49 (Shrink core/: move block lifting to archive/)
                                     └──► PR-50 (Crypto-agile SHA-512 || SHA3-512 + collision guards)
                                            └──► PR-51 (DefConst DetWasm spec + ~300 LOC K_seed)
                                                   └──► PR-52 (CompCert/CakeML K_seed + dual-prover + dual-CPU replay)
```

### File ownership summary

| PR | Primary directories and files touched |
| --- | --- |
| PR-42 | `specs/{README.md,targets/,bridges/,policy/,contracts/}`, `Cargo.toml`, `.github/CODEOWNERS`, `scripts/check-core-gate.sh`, `docs/tcb.md`, path updates in `archive/` and `tools/` (zero edits to `core/src/*.rs`) |
| PR-43 | `scripts/check-scope-isolation.sh`, `scripts/check-core-gate.sh`, `.github/workflows/ci.yml`, `.github/CODEOWNERS`, `docs/tcb.md` |
| PR-44 | `archive/discovery/src/catalog.rs`, `archive/discovery/src/lib.rs`, `tools/wrela_cli/src/`, `archive/catalog/mechanical.jsonl` |
| PR-45 | `archive/discovery/src/catalog.rs`, `tools/wrela_cli/src/` |
| PR-46 | `archive/discovery/src/catalog.rs`, `archive/discovery/src/mining.rs`, `archive/provers/src/`, `tools/wrela_cli/src/` |
| PR-46b | `tools/wrela_cli/src/`, `archive/policy/src/`, `archive/discovery/src/`, `archive/provers/src/` |
| PR-47 | `verification/core_aeneas/`, `core/src/{hol.rs,holb.rs,relation.rs}`, `docs/tcb.md`, `docs/tcb.lock` |
| PR-48 | `core/src/{holb.rs,relation.rs,sha256.rs,core.rs}`, `verification/core_aeneas/`, `docs/tcb.md`, `docs/tcb.lock` |
| PR-49 | Step 1 (`archive-proofs`): `archive/theories/src/{detvm_sem.rs,detvm_k1.rs,detvm_k2.rs}`. Step 2 (`kernel`): `core/src/{wasm.rs,hol.rs,wasm_axioms.rs}`, `verification/core_aeneas/`, `docs/tcb.md`, `docs/tcb.lock` |
| PR-50 | Step 1 (`kernel`): `core/src/{digest.rs,sha256.rs,sha512.rs,sha3.rs,cas.rs,hol.rs,holb.rs,core.rs}`, `verification/core_aeneas/`, `scripts/check-core-gate.sh`, `docs/tcb.md`, `docs/tcb.lock`. Step 2 (`archive-proofs`): `archive/discovery/src/catalog.rs`, `tools/wrela_cli/src/` |
| PR-51 | Step 1 (`archive-proofs`): `archive/theories/src/{bv.rs,linmem.rs,abstract_vm.rs,detpar.rs}` (`0x07` derived machine and `DetParVm`). Step 2 (`specs`): `specs/targets/wasm/{decode.hol,validate.hol,exec_wasm_op.hol,conformance/}`. Step 3 (`kernel`): `core/seed/`, `docs/tcb.md`, `docs/tcb.lock`. Step 4 (`archive-proofs`): `archive/theories/src/detwasm_laws.rs`, `tools/wrela_cli/src/` pure HOL-W proof export |
| PR-52 | `core/seed/`, `verification/seed_proofs/`, `scripts/verify-kseed-release.sh`, `.github/workflows/`, `docs/tcb.md`, `docs/tcb.lock` |

### Trust-boundary placement

| Mechanism | `core/` (Layer 0 and Layer 1) | `specs/` (Audited Reality and Intent) | `archive/` (100% Untrusted) | `verification/` and CI |
| --- | --- | --- | --- | --- |
| Epistemic separation (`PR-42`) | Zero edits to `core/src/*.rs` | Owns `targets/`, `bridges/`, `policy/`, and `contracts/` | Pure untrusted builders, provers, optimizers, discovery, checkers | `.github/CODEOWNERS` and `check-core-gate.sh` guard `/specs/` |
| Write-zone isolation (`PR-43`) | Zero edits to `core/src/*.rs` | Isolated `specs` zone | Isolated `archive-proofs` and `catalog-curation` zones | Rejects multi-zone diffs and same-scope admission plus naming |
| Archive catalog (`PR-44` to `PR-46b`) | Read-only `Core` replay only | Zero changes | `mechanical.jsonl`, blind dossiers, curated cards, `RefThm` query, RSI `--json` CLI tooling (`submit`, `profile-archive`, `diagnose-proof`, `checker-bench`) | Enforces `thm_hash` pre-existence, `statement_digest` match, and Pareto/MAP-Elites submit verdicts |
| Zero-glue Aeneas (`PR-47` to `PR-49`) | Pure extractable Rust for `holb`, `relation`, `sha256`, and replay, plus removal of block lifting | `C_PROV_HOLW` proved sound in Lean 4 | Absorbs block-lifting tactics and derived algebraic lemmas | Proves extraction coverage and zero drift on every `kernel` PR |
| Crypto-agile dual hashing (`PR-50`) | Versioned `v1:sha256` and `v2:sha512+sha3_512` combiner plus exact byte and AST collision checks | Zero changes | Emits `v2` digests in catalog and CLI tools | Proves `SHA-512` (FIPS 180-4) and `SHA3-512` (FIPS 202) in Lean 4 and locks dual hashes in `docs/tcb.lock` |
| `K_seed` bootstrap (`PR-51` to `PR-52`) | ~300 LOC pure HOL-W `K_seed` (`0x07` axioms, `v2` dual digest) compiled via CompCert C or CakeML | Flat W3C binding tables (`decode`, `validate`, `exec_wasm_op`) plus W3C `.wast` suite in `specs/targets/wasm/` | Derives `Bv32`, `Bv64`, and `Bv128` machine plus former `WASM_*` laws in `0x07` and exports release proofs from `K_fast` | Dual-prover proofs (Lean 4 plus Coq or HOL4) and x86_64 plus ARM64 release replay |

---

## PR-42. Separate audited specifications into `specs/` so `archive/` is 100% untrusted

- [ ] **Depends on.** Stage 3 hardening and initial `tcb-targets/` layout.
- [ ] **Write zone.** Pre-gate structural migration (lands immediately before PR-43 enables write-zone CI).
- [ ] **Files.** `specs/{README.md,targets/,bridges/,policy/,contracts/}`, `Cargo.toml`, `.github/CODEOWNERS`, `scripts/check-core-gate.sh`, `docs/tcb.md`, plus mechanical import updates in `archive/` and `tools/`.
- [ ] **Change.** Create top-level `specs/` with `specs/README.md` explaining the audited-specification boundary, the conservative `DefConst` requirement (plus non-vacuity and non-triviality sanity theorems for declarative contracts), and the split between target-agnostic derived math in `archive/theories/` and flat target-binding tables in `specs/targets/`. Move `tcb-targets/` into `specs/targets/{wasm,arm64,x86_64,webgpu}/`. Extract the kernel-pinned reflection definitions (`prov_holw.rs` and canonical `Nat` plus `evalRollout` definitions from `godel_switch.rs`) into a focused `specs/bridges/` crate, leaving derived proofs in `archive/theories/`. Extract Layer-2 audited activation, obligation, and risk-budget gate rules (`activate.rs`, `obligation.rs`, and the policy boundary of `risk_ledger.rs`) into `specs/policy/`, leaving untrusted search and scoring in `archive/policy/`. Move human-authored `.wrela` machine contracts from `archive/machines/` into `specs/contracts/` and require each contract to keep a non-vacuity witness and counterexample test. Update `.github/CODEOWNERS` and `scripts/check-core-gate.sh` to guard `/specs/` instead of individual paths inside `archive/`. Make zero edits to `core/src/*.rs` and `docs/tcb.lock`.
- [ ] **Result you see.** Every human-audited specification sits under `specs/`, every file under `archive/` is 100% untrusted with zero exceptions, and `core/src/` stays untouched.
- [ ] **Unit.** Verify the entire Cargo workspace compiles with zero clippy warnings, all existing unit and negative-control tests pass with identical theorem hashes, and `./scripts/check-core-gate.sh` passes with `/specs/` enforced in `.github/CODEOWNERS`.
- [ ] **Live.** Run `holw-core replay --cas <dir>` from genesis on existing Stage 3 fixtures and verify `wrela check` and `wrela deploy` resolve contracts from `specs/contracts/`.
- [ ] **Perf.** Measure workspace test and release replay wall time before and after the move. Fail if moving modules regresses replay wall time by more than 1%.
- [ ] **Review gate.** Operator approves the exact split between `specs/bridges/`, `specs/policy/`, `specs/contracts/`, `specs/targets/`, and untrusted `archive/` before merge.

## PR-43. Enforce disjoint write-zone isolation in CI and core gate

- [ ] **Depends on.** PR-42.
- [ ] **Write zone.** `kernel`.
- [ ] **Files.** `scripts/check-scope-isolation.sh`, `scripts/check-core-gate.sh`, `.github/workflows/ci.yml`, `.github/CODEOWNERS`, `docs/tcb.md`.
- [ ] **Change.** Add `scripts/check-scope-isolation.sh <base-ref>` that classifies every changed path in `git diff --name-only <base-ref>...HEAD` into `kernel`, `specs`, `archive-proofs`, `catalog-curation`, or `neutral`. Fail with a non-zero exit code if a diff touches more than one non-neutral zone. When a diff touches `catalog-curation`, inspect every added or modified card in `archive/catalog/curated/**/*.json`, fail if any `thm_hash` was absent from `<base-ref>` in `archive/catalog/mechanical.jsonl` or if duplicate active `canonical_name` entries exist, and run `wrela catalog validate` automatically once PR-45 adds it. Add an optional `--base <ref>` flag to `scripts/check-core-gate.sh` that invokes `scripts/check-scope-isolation.sh`, add `/scripts/check-scope-isolation.sh` and `/.github/workflows/` to `.github/CODEOWNERS`, wire the PR base check into `.github/workflows/ci.yml`, and document the four write zones and additive-first API migration rule in `docs/tcb.md`. Make zero edits to `core/src/*.rs`, `specs/`, and `archive/`.
- [ ] **Result you see.** CI rejects any PR that mixes `core/`, `specs/`, `archive/`, or `archive/catalog/curated/`, and rejects any PR that admits and names a theorem in the same scope.
- [ ] **Unit.** Add shell fixture tests running `scripts/check-scope-isolation.sh` on temporary git commits covering each single zone, neutral-plus-one-zone, mixed `kernel` plus `archive-proofs` (must fail), mixed `specs` plus `archive-proofs` (must fail), mixed `archive-proofs` plus `catalog-curation` (must fail), curated entry naming a newly introduced `thm_hash` (must fail), and duplicate active `canonical_name` (must fail).
- [ ] **Live.** Run `./scripts/check-core-gate.sh --base HEAD~1` on the PR branch itself and confirm exit code 0 with `kernel` detected as the sole touched zone.
- [ ] **Perf.** Measure `scripts/check-scope-isolation.sh` wall time on a 500-file synthetic diff. Fail if classification and JSONL checks exceed 500 ms.
- [ ] **Review gate.** Operator approves the four write-zone path rules, neutral-path list, and additive-first API migration policy before merge.

## PR-44. Add mechanical CAS theorem index and `wrela catalog sync`

- [ ] **Depends on.** PR-27, PR-39, PR-43.
- [ ] **Write zone.** `archive-proofs`.
- [ ] **Files.** `archive/discovery/src/catalog.rs`, `archive/discovery/src/lib.rs`, `tools/wrela_cli/src/`, `archive/catalog/mechanical.jsonl`.
- [ ] **Change.** Add a read-only mechanical catalog builder in `archive/discovery/src/catalog.rs` that takes `&Core`, iterates `Core::entries()`, reads each theorem via `Core::kernel().get_thm(&entry.thm_hash)` and `Core::kernel().arena()`, formats a deterministic canonical HOL-W term string and type signature, computes `statement_digest` with an explicit `digest_alg` tag, extracts `head_symbols`, `binder_arity`, `term_nodes`, `used_axioms`, `proof_scope`, and `reuse_count` via `Core::dependents_of(&entry.thm_hash).len()`, and writes sorted lines to `archive/catalog/mechanical.jsonl`. Add `wrela catalog sync --cas <dir> --out <path>` and `--check` in `tools/wrela_cli/src/`. Make zero edits to `core/`, `specs/`, and `archive/catalog/curated/`.
- [ ] **Result you see.** Every admitted theorem gets a bit-reproducible mechanical catalog row backed by `Core::replay` with zero manual prose.
- [ ] **Unit.** Verify deterministic byte-identical output across repeated runs on the same CAS, verify `reuse_count` matches `RefThm` dependents, verify `ProbabilisticBound` theorems carry `proof_scope: "probabilistic"`, and verify `--check` fails on single-character drift.
- [ ] **Live.** Run `wrela catalog sync` on a freshly replayed CAS populated with seeded theories and mined lemmas, verify `holw-core replay --cas <dir>` passes, and confirm `./scripts/check-scope-isolation.sh` reports only `archive-proofs`.
- [ ] **Perf.** Measure `wrela catalog sync` wall time on a 1,000-entry CAS store. Fail if extraction and serialization exceed 250 ms in release mode.

## PR-45. Add blind curation dossiers, curated overlay schema, and scope-locked validation

- [ ] **Depends on.** PR-43, PR-44.
- [ ] **Write zone.** `archive-proofs`.
- [ ] **Files.** `archive/discovery/src/catalog.rs`, `tools/wrela_cli/src/`.
- [ ] **Change.** Add `wrela catalog queue --cas <dir> --catalog <dir> --limit <n> --json` ranking uncurated `thm_hash` entries by `reuse_count` descending (then `entry_id` ascending) and emitting blinded dossiers containing only kernel-replayed data (`digest_alg`, `thm_hash`, `statement_digest`, `canonical_statement`, `type_signature`, `used_axioms`, `proof_scope`, `relationship`, unfolded definitions from `Kernel::const_def` for referenced constants, and canonical statements of direct `used_thms` dependencies). Strip all commit messages, PR notes, source file paths, and Rust helper identifiers from dossiers. Add `wrela catalog validate --catalog <dir> [--cas <dir>]` verifying that every card in `archive/catalog/curated/**/*.json` has filename `<thm_hash_16>.json` matching its `thm_hash`, matches an existing `thm_hash`, `digest_alg`, and exact `statement_digest` in `mechanical.jsonl`, uses a unique active dotted `canonical_name` across all domain directories, points non-null `superseded_by` to an admitted `thm_hash`, and uses canonical JSON formatting. Make zero edits to `core/`, `specs/`, `.github/workflows/`, and `archive/catalog/curated/`.
- [ ] **Result you see.** A curator agent or human receives a prose-free mathematical dossier for high-reuse uncurated lemmas and writes conflict-free per-theorem curated cards in a separate `catalog-curation` PR that CI validates against `Core::replay`.
- [ ] **Unit.** Verify `wrela catalog queue` excludes curated hashes, sorts by `reuse_count`, includes `Kernel::const_def` expansions, and leaks zero source filenames or Rust identifiers. Verify `wrela catalog validate` rejects unknown `thm_hash`, filename/hash prefix mismatch, mismatched `statement_digest` or `digest_alg`, duplicate active `canonical_name` across domain directories, and dangling `superseded_by` hashes.
- [ ] **Live.** Run `wrela catalog queue`, apply curated cards in two parallel temporary branches touching distinct theorems in the same domain under `archive/catalog/curated/`, confirm clean zero-conflict merge plus `wrela catalog validate` and `scripts/check-scope-isolation.sh` pass, and confirm combining admission plus curation in one commit fails `scripts/check-scope-isolation.sh`.
- [ ] **Perf.** Measure `wrela catalog queue` and `wrela catalog validate` on 1,000 mechanical entries with 500 curated cards. Fail if either command exceeds 100 ms in release mode.
- [ ] **Review gate.** Operator audits the blind-dossier field allowlist and curated card schema before opening `archive/catalog/curated/` to curation PRs.

## PR-46. Add `wrela catalog query --json` and catalog-backed `RefThm` reuse

- [ ] **Depends on.** PR-44, PR-45, and one merged `catalog-curation` PR seeding curated cards under `archive/catalog/curated/`.
- [ ] **Write zone.** `archive-proofs`.
- [ ] **Files.** `archive/discovery/src/catalog.rs`, `archive/discovery/src/mining.rs`, `archive/provers/src/`, `tools/wrela_cli/src/`.
- [ ] **Change.** Add `wrela catalog query --catalog <dir> --json` and `wrela catalog show <name-or-hash> --catalog <dir> --json` merging `mechanical.jsonl` with `archive/catalog/curated/**/*.json` at read time. Support filters for text query (`canonical_name`, `aliases`, `tags`, `meaning`), `head_symbol`, `max_axioms`, `proof_scope`, `relationship`, `status`, and `min_reuse`, returning deterministic ranked JSON results carrying exact `thm_hash` and `canonical_statement`. Add a catalog loader in `archive/provers/` preloading matched `thm_hash` entries into `LemmaLibrary` so provers and coding agents cite prior mined and hand-authored theorems via `ProofOp::RefThm`. Keep `archive/catalog/` optional so provers and `Core::replay` work with `archive/catalog/` deleted. Make zero edits to `core/`, `specs/`, and `archive/catalog/curated/`.
- [ ] **Result you see.** Agents and provers query verified archive lemmas in one call, emit shorter `.holb` proofs citing `RefThm`, and replay cleanly from genesis in `holw-core` after deleting `archive/catalog/`.
- [ ] **Unit.** Verify all query filters, confirm `proof_scope=deductive` excludes `ProbabilisticBound` entries, confirm misleading curated text cannot cause an unsound admission, and verify `holw-core replay` passes after deleting `archive/catalog/`.
- [ ] **Live.** Compare cold proof search (seed theories only) against catalog-preloaded search on a downstream reuse benchmark in a fresh CAS directory, delete `archive/catalog/`, and pass `holw-core replay --cas <dir>` from genesis.
- [ ] **Perf.** Measure query latency on 1,000 catalog entries and downstream `ProofOp` count plus search fuel. Fail if `wrela catalog query --json` exceeds 50 ms in release mode or if catalog-preloaded search fails to reduce `ProofOp` count on the downstream reuse suite.

## PR-46b. Add RSI `--json` CLI tooling (`submit`, `profile-archive`, `diagnose-proof`, `checker-bench`)

- [ ] **Depends on.** PR-46.
- [ ] **Write zone.** `archive-proofs`.
- [ ] **Files.** `tools/wrela_cli/src/`, `archive/policy/src/`, `archive/discovery/src/`, `archive/provers/src/`.
- [ ] **Change.** Add four untrusted, deterministic, `--json`-first CLI subcommands in `tools/wrela_cli/src/` powering the 2-step Coordinator/Builder/Blind-Curator RSI workflow (documented in `.agents/skills/wrela-rsi/SKILL.md`):
  1. `wrela submit --cas <dir> --suite <suite> --json` — single Step-1 verdict oracle that runs CAS admission (`conditional_bridges=0`), scores on the frozen procedural held-out suite under `CostModel` + `PinnedUtilityAnchor`, checks strict Pareto frontier dominance (or MAP-Elites stepping-stone niche admission for pure lemmas and `DefConst` abstractions), checks real `GodelSwitch` + `Activator::activate` for search/checker upgrades, runs clean-slate genesis `Core::replay`, and prints structured JSON (`accepted`, `reason`, per-family `before`/`after`/`delta`, `exec_fuel`, `check_fuel`, `proof_ops`, `code_size`, `godel_switch`, `genesis_replay`, `new_thm_hashes`).
  2. `wrela profile-archive --cas <dir> --json` — scans the replayed CAS corpus and ranks top replay `ProofOp`/fuel hogs, highest-fan-in `RefThm` lemmas, and highest rejection/fallback-rate families so the coordinator targets the highest-leverage RSI bottlenecks.
  3. `wrela diagnose-proof <file.holb|file.wchk> --cas <dir> --json` — untrusted archive-side proof and `DetVm` stepper that pinpoints the exact failing `ProofOp` index with pretty-printed expected vs. actual HOL-W terms and types, or failing Wasm PC, stack, and linear-memory diff.
  4. `wrela checker-bench <proto.wasm> --corpus <dir> --json` — fast empirical pre-check of an unproved prototype checker binary against positive claims and negative controls, reporting false-positive count, fallback rate, certificate size, and `check_fuel` speedup versus `K_0..K_n` before spending effort proving soundness.
  Resolve all registered checkers dynamically by content-addressed `checker_hash` (Wasm SHA-256 via `Core::checker_registry()`) rather than hardcoded sequential `checker_id` numbers so concurrent checker worktrees merge in any order without ID collisions, default `--cas` to a worktree-local gitignored directory (never a shared cross-worktree CAS), and regenerate `archive/catalog/mechanical.jsonl` cleanly via `wrela catalog sync` on rebase. Make zero edits to `core/`, `specs/`, and `archive/catalog/curated/`.
- [ ] **Result you see.** Agents run the full 2-step RSI loop across concurrent worktrees through structured `--json` one-liners with zero ad-hoc test harnesses, zero `checker_id` collisions on merge, and zero edits to `core/` or `specs/`.
- [ ] **Unit.** Verify JSON schemas and deterministic outputs for all four subcommands. Confirm `wrela submit --json` rejects non-Pareto regressions, family collapse, and conditional bridges while accepting Pareto winners and MAP-Elites stepping-stone lemmas; confirm `checker_hash` resolution finds registered checkers regardless of registration order; confirm `wrela diagnose-proof --json` reports the exact failing op/PC on mutated `.holb` and `.wchk` fixtures; confirm `wrela checker-bench --json` catches an always-accepting `K_evil.wasm` via negative controls; confirm `wrela profile-archive --json` ranks injected high-cost proofs first.
- [ ] **Live.** Run all four commands against a freshly replayed CAS directory in release mode, verify `holw-core replay --cas <dir>` passes, and confirm `./scripts/check-scope-isolation.sh` reports only `archive-proofs`.
- [ ] **Perf.** Measure release wall time on a 1,000-entry CAS store. Fail if `profile-archive` exceeds 250 ms, `diagnose-proof` exceeds 100 ms on a 1,000-op proof, or `checker-bench` exceeds 1 second on a 100-claim corpus.

## PR-47. Audit Aeneas statements, prove canonical `C_PROV_HOLW` sound, and bound core DoS inputs

- [ ] **Depends on.** PR-43 and Stage 3 Aeneas core verification.
- [ ] **Write zone.** `kernel`.
- [ ] **Files.** `verification/core_aeneas/`, `core/src/{hol.rs,holb.rs,relation.rs}`, `docs/tcb.md`, `docs/tcb.lock`.
- [ ] **Change.** Perform an independent cross-vendor statement and extraction-coverage audit of `verification/core_aeneas/`, confirming every admission path in `core/src/` calls the extracted Rust functions and every top-level Lean theorem statement is non-vacuous. Add a Lean 4 soundness proof in `verification/core_aeneas/` proving that the canonical pinned `C_PROV_HOLW` inductive definition (from `specs/bridges/`) preserves semantic validity in the HOL-W model for every one of its 10 rules and 6 axiom constructors, ruling out `Prov_HOLW(FALSE)` by construction. Audit and bound non-soundness DoS paths in `core/src/` (stack recursion depth during term traversal, canonical hashing, `.holb` and `.wchk` decoding, and JSON line parsing) with explicit iterative or depth-capped loops and negative regression tests. Regenerate `docs/tcb.lock` and update `docs/tcb.md`. Keep Lean strictly offline under `verification/` with zero runtime, Cargo, or CI test dependency.
- [ ] **Result you see.** Our own pinned `C_PROV_HOLW` encoding is machine-checked sound in Lean 4 with zero `sorry` and zero custom axioms, extraction coverage gaps are inventoried explicitly, and crafted deep `.holb`, `.wchk`, or JSON inputs fail cleanly with deterministic errors instead of stack overflows.
- [ ] **Unit.** Add hostile deep-nesting and worst-case parsing tests across `holb.rs`, `hol.rs`, and `relation.rs` asserting bounded memory, bounded time, and clean `Err` returns. Pass `verification/core_aeneas/verify.sh` with `AuditAxioms.lean` confirming only standard Lean axioms.
- [ ] **Live.** Run Lean-free workspace tests (`env -i` with `lean`, `lake`, `charon`, and `aeneas` absent from `PATH`), run `./scripts/check-core-gate.sh --base HEAD~1`, and replay genesis `K_0 -> K_1 -> K_2` with `conditional_bridges=0`.
- [ ] **Perf.** Measure hostile-input rejection latency and legacy `.holb` replay wall time on trunk before edits. Fail if legacy `.holb` replay regresses by more than 1% or hostile 16 MiB input rejection exceeds 100 ms.
- [ ] **Review gate.** Operator and an independent cross-vendor model sign off on the Lean statement audit report and `C_PROV_HOLW` soundness theorem.

## PR-48. Extract remaining unextracted `core/src/` glue and FIPS 180-4 SHA-256 via Aeneas

- [ ] **Depends on.** PR-47.
- [ ] **Write zone.** `kernel`.
- [ ] **Files.** `core/src/{holb.rs,relation.rs,sha256.rs,core.rs}`, `verification/core_aeneas/`, `docs/tcb.md`, `docs/tcb.lock`.
- [ ] **Change.** Refactor remaining unextracted pure logic inside `core/src/` (`holb.rs` binary codec and canonical term serializer, `relation.rs` JSON cursor and `AdmitEntry` parser, `sha256.rs`, and the `Core::replay` chronological registration and rollback state machine) into pure Rust modules extractable by Charon and Aeneas and executed directly on `core/src/`'s production paths. Leave only a minimal (~50-line) OS filesystem and CLI wrapper (`cas.rs` file syscalls and `main.rs` argument dispatch) outside Lean. Prove in `verification/core_aeneas/` that `sha256.rs` matches the FIPS 180-4 bit-level specification, `holb.rs` canonical encoding is injective and panic-free, `relation.rs` parses and serializes `AdmitEntry` faithfully, and `Core::replay` enforces chronological `checker_id` heights and full rollback on failure. Add an extraction-coverage manifest check to `verification/core_aeneas/verify.sh` that fails if any non-syscall file in `core/src/` loses Charon extraction coverage. Regenerate `docs/tcb.lock` and update `docs/tcb.md`.
- [ ] **Result you see.** Nearly the entire Layer-1 admission and replay path in `core/src/` is formally verified in Lean 4 directly from extracted Rust MIR, with only thin OS filesystem calls left unextracted.
- [ ] **Unit.** Pass all existing `holw-core` unit, conformance, and red-team tests plus `verification/core_aeneas/verify.sh` (0 `sorry`, 0 custom axioms, 0 extraction drift, coverage check green).
- [ ] **Live.** Run Lean-free `--release` workspace tests, `./scripts/check-core-gate.sh --base HEAD~1`, and full genesis `holw-core replay --cas <dir>`.
- [ ] **Perf.** Measure release `.holb` replay wall time on the `K_0` benchmark corpus before and after refactoring. Fail if extraction-friendly refactors regress legacy `.holb` replay by more than 1%.
- [ ] **Review gate.** Operator audits the remaining unextracted filesystem-wrapper line inventory in `docs/tcb.md` and verifies `docs/tcb.lock`.

## PR-49. Shrink `core/` by moving `DetVm` block lifting and derived laws into `archive/theories/`

- [ ] **Depends on.** PR-46, PR-48.
- [ ] **Write zone.** Two sequential single-zone PRs (`archive-proofs` first, then `kernel`) obeying PR-43 write-zone isolation.
- [ ] **Files.** Step 1 (`archive-proofs`): `archive/theories/src/{detvm_sem.rs,detvm_k1.rs,detvm_k2.rs}`. Step 2 (`kernel`): `core/src/{wasm.rs,hol.rs,wasm_axioms.rs}`, `verification/core_aeneas/`, `docs/tcb.md`, `docs/tcb.lock`.
- [ ] **Change.** In Step 1 (`archive-proofs`), replace calls to `core/`'s multi-instruction `lift_detvm_block`, `lift_detvm_init`, and derived algebraic axioms in `archive/theories/` with archive-proved block-composition lemmas built over minimal single-instruction `DetVm` stepping and `WASM_BYTES`, keeping `K_1.wasm` and `K_2.wasm` unconditionally proved (`conditional_bridges=0`). In Step 2 (`kernel`), delete the now-unused block-lifting code and derived algebraic axiom schemas from `core/src/{wasm.rs,hol.rs,wasm_axioms.rs}`, re-verify the smaller `core/src/` with `verification/core_aeneas/verify.sh`, and update `docs/tcb.md` and `docs/tcb.lock`.
- [ ] **Result you see.** `core/src/` drops substantially in line count and Lean proof complexity while `K_0 -> K_1 -> K_2` continues to register and replay unconditionally with zero `--allow-checker-bridge` flags.
- [ ] **Unit.** Pass all Step 1 `archive-theories` and `archive-provers` tests (including 1-byte mutation rejection on `K_1.wasm` and `K_2.wasm`), then pass Step 2 `verification/core_aeneas/verify.sh` and `./scripts/check-core-gate.sh --base HEAD~1`.
- [ ] **Live.** Run clean-slate genesis `holw-core replay --cas <dir>` across `K_0 -> K_1 -> K_2` with zero conditional bridges and zero Lean tools on `PATH`.
- [ ] **Perf.** Measure `core/src/` LOC, legacy `.holb` replay wall time, and `Poly34` corpus speedup before and after both steps. Fail if `core/src/` LOC does not shrink by at least 1,500 lines, if legacy `.holb` replay regresses by more than 1%, or if `K_1.wasm` fails to beat `K_0` by at least 5x on `Poly34`.
- [ ] **Review gate.** Operator verifies Step 1 migration completeness before authorizing Step 2 `core/` deletion and updated `docs/tcb.lock`.

## PR-50. Add crypto-agile dual-family digests (`SHA-512 || SHA3-512`) and exact-equality collision guards

- [ ] **Depends on.** PR-49.
- [ ] **Write zone.** Two sequential single-zone PRs (`kernel` first, then `archive-proofs`) obeying PR-43 write-zone isolation and additive-first evolution.
- [ ] **Files.** Step 1 (`kernel`): `core/src/{digest.rs,sha256.rs,sha512.rs,sha3.rs,cas.rs,hol.rs,holb.rs,core.rs}`, `verification/core_aeneas/`, `scripts/check-core-gate.sh`, `docs/tcb.md`, `docs/tcb.lock`. Step 2 (`archive-proofs`): `archive/discovery/src/catalog.rs`, `tools/wrela_cli/src/`.
- [ ] **Change.** In Step 1 (`kernel`), add zero-dependency, `#![forbid(unsafe_code)]`, panic-free pure Rust implementations of `SHA-512` (FIPS 180-4) and `SHA3-512` (Keccak-f[1600], FIPS 202, ~110 LOC with zero lookup tables) alongside existing `sha256.rs`, and prove both implementations against their bit-level FIPS specifications in `verification/core_aeneas/`. Introduce a versioned `Digest` type (`v1:sha256` for backward-compatible legacy replay and `v2:sha512+sha3_512` 128-byte dual-family digests for new admissions, `.holb` and `.wchk` v2 headers, `ledger.jsonl`, and `docs/tcb.lock`) so future rotation to `v3` needs no protocol rewrite. Enforce **exact byte and AST equality on every hash match** inside `CasStore::put_blob_hashed`, `Kernel::verify_ops`, and `Core::admit`, returning `CoreError::HashCollisionDetected` if two distinct inputs ever map to the same digest. Update `scripts/check-core-gate.sh` to verify dual-family digests in `docs/tcb.lock`. In Step 2 (`archive-proofs`), switch `tools/wrela_cli/` and `archive/catalog/` writers to emit `v2:sha512+sha3_512` digests by default while still reading legacy `v1:sha256` snapshots.
- [ ] **Result you see.** Breaking either SHA-2 or SHA-3 completely still leaves 256-bit collision resistance from the unrelated family, exact-equality checks trap any hash collision on existing CAS or theorem entries, and versioned digest tags allow clean future algorithm rotation.
- [ ] **Unit.** Verify `sha512.rs` and `sha3.rs` against official NIST FIPS 180-4 and FIPS 202 test vectors and system `sha512sum` and `sha3sum`. Add negative tests injecting a simulated digest collision into `CasStore` and `Core` and confirming `CoreError::HashCollisionDetected` rejects silent substitution. Verify `v1:sha256` legacy fixtures replay identically alongside new `v2:sha512+sha3_512` stores. Pass `verification/core_aeneas/verify.sh` with zero `sorry` and zero custom axioms.
- [ ] **Live.** Run clean-slate genesis `holw-core replay --cas <dir>` on both a legacy `v1:sha256` store and a new `v2:sha512+sha3_512` `K_0 -> K_1 -> K_2` store with `conditional_bridges=0`, verify `./scripts/check-core-gate.sh --base HEAD~1` passes, and run Lean-free `--release` workspace tests.
- [ ] **Perf.** Measure release replay wall time on the `K_0` benchmark corpus for `v1:sha256` and `v2:sha512+sha3_512`. Fail if legacy `v1:sha256` replay regresses by more than 1% or if `v2:sha512+sha3_512` dual-family hashing adds more than 5% total replay overhead.
- [ ] **Review gate.** Operator audits `sha512.rs`, `sha3.rs`, versioned `Digest` encoding, exact-equality collision guards, and the Lean 4 FIPS 180-4 and FIPS 202 proofs before merge.

## PR-51. Separate the `0x07` derived machine from flat W3C Wasm binding tables and build pure HOL-W `K_seed`

- [ ] **Depends on.** PR-50.
- [ ] **Write zone.** Four sequential single-zone PRs (`archive-proofs`, then `specs`, then `kernel`, then `archive-proofs`) obeying PR-43 write-zone isolation.
- [ ] **Files.** Step 1 (`archive-proofs`): `archive/theories/src/{bv.rs,linmem.rs,abstract_vm.rs,detpar.rs}`. Step 2 (`specs`): `specs/targets/wasm/{decode.hol,validate.hol,exec_wasm_op.hol,conformance/}`. Step 3 (`kernel`): `core/seed/` (`K_seed` source and binary format spec), `docs/tcb.md`, `docs/tcb.lock`. Step 4 (`archive-proofs`): `archive/theories/src/detwasm_laws.rs`, `tools/wrela_cli/src/` (`wrela export-seed-proof`).
- [ ] **Change.** In Step 1 (`archive-proofs`), construct the target-agnostic mathematical machine library purely from `0x07` axioms (`HOL_ETA`, `HOL_CHOICE`, `HOL_INFINITY`) using conservative `DefConst` and witnessed `DefType`: `Bv32`, `Bv64`, `Bv128`, total linear memory (`load_u32_le`, `store_u32_le`, bounded page growth), generic stack and control-frame stepping, and the four `DetParVm` bulk-parallel combinators (`par_map`, `par_reduce`, `par_scan`, `par_scatter_reduce`) in `detpar.rs`. Prove `Bv32` unique up to isomorphism via exact cardinality (`2^32`), modular ring laws, two's-complement bijection onto `[-2^31, 2^31 - 1]`, bitwise projection, and little-endian byte serialization, and prove the three parametric runtime lane-dispatch lemmas once in `0x07` (SIMD strip-mining plus scalar tail for all `W >= 1`, disjoint CPU slice partitioning plus associative partial-reduce merge for all `C >= 1`, and GPU grid-stride bijection for all `total_threads >= 1`, plus sequential Wasm loop equivalence). In Step 2 (`specs`), define `DetWasm` under `specs/targets/wasm/` as three small, flat `DefConst` tables binding W3C WebAssembly onto that `0x07` library: `decode_wasm` (wire format, LEB128, opcode byte map), `validate_wasm` (static typing), and `exec_wasm_op` (1-line opcode dispatch encoding W3C edge cases such as shift masking `mod 32`, `I32DivS` traps on `0` and `INT32_MIN / -1`, and `MemoryGrow` returning `-1`). Validate external fidelity with the official W3C `.wast` conformance suite (`i32.wast`, `i64.wast`, `memory.wast`, `br.wast`, `simd_*.wast` for the `DetWasm` subset) plus 4-engine differential fuzzing across `specs/targets/wasm/`, the W3C OCaml reference interpreter, Wasmtime, and Node V8. In Step 3 (`kernel`), implement a minimal ~300-line pure HOL-W seed checker `K_seed` under `core/seed/` in strict C (ready for CompCert) or CakeML with zero Wasm interpreter, zero SIMD, zero JSON, zero `HashMap`, and zero `WASM_*` axioms, outputting `v2:sha512+sha3_512` theorem digests. In Step 4 (`archive-proofs`), prove all former `WASM_SMALL_STEP` and `WASM_BYTECODE_BRIDGE` laws (`AluIdentity`, `FuelMonotonicity`, `OkIsOk`, `U32RingArith`, `VmFuelInd`, determinism, memory isolation, and type soundness) as ordinary `0x07` theorems over `specs/targets/wasm/`, and add `wrela export-seed-proof` so `K_fast` (`holw-core`) exports pure `0x07` release certificates checked directly by `K_seed`.
- [ ] **Result you see.** Zero Wasm axioms remain in Layer 0, `Bv32` is proved mathematically isomorphic to 32-bit two's-complement integers under `0x07`, the `DetParVm` combinators and parametric SIMD, multi-core, and GPU dispatch lemmas are proved once for all future targets, W3C opcode alignment is audited via three flat tables plus official `.wast` and 4-engine fuzzing, and a ~300-line `K_seed` binary independently checks exported release proofs without trusting `K_fast` or any Wasm runtime.
- [ ] **Unit.** Verify all `Bv32`, `Bv64`, `Bv128` isomorphism theorems, `detpar.rs` strip-mine, slice-merge, and grid-stride lemmas, and derived `detwasm_laws.rs` theorems replay under `used_axioms <= 0x07`. Verify the W3C `.wast` `DetWasm` suite passes 100% with zero trap or boundary mismatches. Verify `K_seed` accepts valid `0x07` proofs, rejects every single-rule violation (bad type, free-variable capture in `Abs`, dropped hypothesis, duplicate `DefConst`, non-Boolean `DefType` predicate, forbidden axiom bit), and matches `holw-core`'s canonical `v2:sha512+sha3_512` theorem digest byte for byte.
- [ ] **Live.** Run 4-engine differential fuzzing (at least 10,000 random valid `DetWasm` modules across `specs/targets/wasm/`, W3C reference interpreter, Wasmtime, and Node V8 with zero divergences), export pure `0x07` release certificates via `wrela export-seed-proof`, check them with `K_seed`, and confirm identical dual-family digests against `holw-core replay`.
- [ ] **Perf.** Measure `K_seed` core logic line count (excluding standard FIPS 180-4 and FIPS 202 hash routines) and release-certificate verification wall time. Fail if `K_seed` proof-checking logic exceeds 450 non-blank, non-comment lines or if checking a 10,000-step exported proof exceeds 2 seconds.
- [ ] **Review gate.** Operator audits `K_seed` line by line and audits the three flat binding tables in `specs/targets/wasm/` against the W3C WebAssembly specification before proceeding to PR-52.

## PR-52. Compile `K_seed` with CompCert C or CakeML, verify in two provers, and cross-check on x86_64 and ARM64

- [ ] **Depends on.** PR-51.
- [ ] **Write zone.** `kernel`.
- [ ] **Files.** `core/seed/`, `verification/seed_proofs/`, `scripts/verify-kseed-release.sh`, `.github/workflows/`, `docs/tcb.md`, `docs/tcb.lock`.
- [ ] **Change.** Eliminate single-compiler, single-prover, and single-CPU trust from Layer 0 (`K_seed`) through three independent checks:
  1. **Verified compilation (zero LLVM in Layer 0).** Compile `core/seed/` to verified x86_64 and ARM64 binaries using **CompCert** (`ccomp`) or **CakeML** (the Candle pattern), recording exact compiler versions and dual-family binary digests in release manifests.
  2. **Dual proof-assistant verification.** Verify `K_seed` soundness (`K_seed(proof) = Accept(h)` implies semantic validity in HOL and `¬ K_seed_proves_false`, plus FIPS 180-4 `SHA-512` and FIPS 202 `SHA3-512` conformance) independently in **two proof assistants** under `verification/seed_proofs/`: Lean 4 AND a second independent prover (Coq or HOL4), both passing zero-`sorry`, standard-axioms-only checks offline.
  3. **Clean-room dual-implementation and dual-architecture release replay.** Add a second independent clean-room checker in a different language (sharing zero code with `core/seed/`) and a release verification workflow (`scripts/verify-kseed-release.sh`) that runs both checkers on both x86_64 and ARM64 (reusing existing multi-silicon GCP Spot runner patterns from PR-33) and requires bit-identical `v2:sha512+sha3_512` output theorem digests across all four `(implementation x CPU)` cells.
  Keep `holw-core` (`K_fast`), `K_1.wasm`, `K_2.wasm`, `.wrela`, and all daily `cargo test` runs 100% offline with zero dependency on CompCert, CakeML, Lean, Coq, or HOL4.
- [ ] **Result you see.** Layer 0 removes `rustc` and LLVM, eliminates single-prover and single-hash trust (going past seL4, CompCert, and Candle individually), and guards release theorems against single-CPU hardware errata, while developers and agents still run at full native speed on `K_fast` plus `K_1` and `K_2`.
- [ ] **Unit.** Run offline verification scripts in `verification/seed_proofs/` for both proof assistants (confirming zero `sorry`, zero `Admitted`, zero custom axioms), verify the clean-room checker passes the full positive and negative HOL-W conformance corpus (`tests/fixtures/hol_conformance.tsv`), and verify CompCert or CakeML builds reproduce deterministic dual-family binary digests.
- [ ] **Live.** Run `scripts/verify-kseed-release.sh` on a release proof bundle across x86_64 and ARM64 for both `K_seed` and the clean-room checker, confirming all four cells print the exact same `v2:sha512+sha3_512` theorem digest and exit 0, while Lean-free and CompCert-free `cargo test --offline --locked --release --workspace` stays green.
- [ ] **Perf.** Measure full dual-architecture release verification wall time. Fail if a complete 4-cell release check exceeds 5 minutes wall time or adds any measurable overhead to daily `holw-core` replay.
- [ ] **Review gate.** Operator signs off on both proof assistants' top-level theorem statements, the verified compiler toolchain manifest, and the updated Layer 0 through Layer 4 summary in `docs/tcb.md`.

---

## Intentionally deferred scope

- **Implementing additional target backends beyond Wasm (`specs/targets/{arm64,x86_64,webgpu,ptx}/`).** Deferred past Stage 4. PR-51 establishes the full `0x07` sequential and `DetParVm` data-parallel foundation (including SIMD strip-mining, multi-core slice merging, and GPU grid-stride proofs) so later target PRs only add flat ISA binding tables, untrusted lowering schedules, and thin audited launchers without modifying `core/` or re-proving high-level theories.
- **Shared-memory threads, locks, and relaxed atomics inside the baseline VM.** Rejected. Structured data-parallel combinators (`par_map`, `par_reduce`, `par_scan`, `par_scatter_reduce`) preserve bit-exact determinism and data-race freedom across single-core Wasm, SIMD, multi-core CPUs, and GPUs without weak-memory axioms.
- **Proving LLVM-compiled x86_64 or ARM64 machine code of Rust `K_fast` inside `K_seed`.** Rejected. Rust compiles through unverified LLVM C++, making machine-code verification of `K_fast` a multi-year effort. Exporting pure HOL-W release certificates checked by CompCert-compiled or CakeML-compiled `K_seed` achieves the same zero-LLVM assurance in weeks instead of years.
- **Lazy memoized Merkle-DAG term hashing (`v3` digest tag).** Deferred until profiling shows flat `hash_thm_concl` exceeds 5% of replay time or hits `MAX_CANON_BYTES` on large shared theorem DAGs. Versioned digest tags from PR-50 leave a clean opt-in migration path without altering proof semantics.
- **Symbolic names inside `.holb` or `ProofOp::RefThm`.** Rejected. Keeping `core/` strictly hash-addressed guarantees curated catalog names can never become a soundness boundary.
- **Two-scope naming for private local proof steps.** Deferred and unwanted. Local helper functions inside `archive/theories/src/*.rs` are internal implementation detail, not shared catalog entries.
- **Dense embedding similarity search over theorems.** Deferred until the curated catalog exceeds several thousand entries and exact tag, symbol, and keyword lookup stops finding relevant lemmas.

## What stays unproven

- Whether blind curators reading only `canonical_statement`, unfolded `Kernel::const_def` terms, and direct `used_thms` statements produce accurate names for complex multi-layer proofs (such as `DetVm` loop invariants) without a canonical proof-sketch summary.
- Whether `K_1.wasm` and `K_2.wasm` proof generation stays fast enough after PR-49 removes `lift_detvm_block` from `core/src/` without adding an intermediate archive tactic cache.
- Whether exporting pure `0x07` HOL-W certificates for large `DetVm` proofs in PR-51 stays compact enough for `K_seed` to check within release time budgets, or whether `K_seed` should verify a CompCert-compiled `K_fast` binary directly instead of replaying unfolded `DetVm` derivations.
- Whether fidelity of `specs/targets/{wasm,arm64,x86_64,webgpu}/` and `specs/contracts/*.wrela` to external silicon and human intent holds without continuous differential conformance testing and human review (mathematically unprovable by any proof assistant).
