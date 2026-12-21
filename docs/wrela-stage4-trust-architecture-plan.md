# Wrela Stage 4 trust architecture, archive catalog, crypto agility, and unified Layer-0 `ChkISA` kernel plan (PR-42 to PR-52)

This standalone plan extends [wrela-stage3-godel-machine-plan.md](wrela-stage3-godel-machine-plan.md) (PR-32 to PR-41) into Stage 4. It merges four connected upgrades into one sequenced execution plan:

1. **Epistemic repository separation and write-zone isolation (PR-42 to PR-43).** Moves every human-audited specification out of `archive/` into top-level `specs/` (`targets/`, `bridges/`, `policy/`, `contracts/`) so `archive/` stays 100% untrusted with zero exceptions, and enforces disjoint write zones mechanically in CI so no PR or agent can mix `core/`, `specs/`, `archive/`, and curated catalog names.
2. **Machine-readable archive catalog with blind semantic curation and RSI CLI tooling (PR-44 to PR-46b).** Splits catalog data into a kernel-derived mechanical index (`archive/catalog/mechanical.jsonl`, regenerated on rebase via `wrela catalog sync`) and per-theorem conflict-free curated cards (`archive/catalog/curated/<domain>/<thm_hash_16>.json`) authored from blinded `holw-core` dossiers, uses versioned digest tags from day one, wires deterministic JSON search (`wrela catalog query --json`) into `archive/provers/` and `archive/discovery/` for `ProofOp::RefThm` reuse, and adds `--json` RSI tooling (`submit`, `profile-archive`, `diagnose-proof`, `checker-bench`) with hash-addressed checker resolution for conflict-free multi-worktree execution.
3. **Unified Layer-0 reflective kernel with `ChkISA`, crypto agility, and minimal verified policy boundary (PR-47 to PR-50b).** Drops Rust Layer 1 (`holw-core` duplicated verifier) and Aeneas extraction completely. Separates the checker execution VM from WebAssembly by building one ~800-line strict CompCert C99 Layer-0 kernel (`core/seed/`: `hol.c`, `vm.c`, `ledger.c`, plus ~200 lines of pure FIPS 180-4 `SHA-512` and FIPS 202 `SHA3-512` in `hash.c`) supporting only `0x07` axioms, one `ReflectChecker` rule over a 23-opcode fixed-width 64-bit register VM (`ChkISA`), versioned dual-family digests (`v2:sha512+sha3_512`), and exact byte and AST collision guards. Moves `DetWasm` out of `core/` into conservative `DefConst` binding tables in `specs/targets/wasm/` over `0x07` math (`Bv32`, `Bv64`, `Bv128`, `LinMem`, `DetParVm`), ports `K_1`, `K_2`, and `K_wasm_eval` onto `ChkISA` via an untrusted `CheckIR -> ChkISA` compiler (`CheckerForge`), retires `specs/bridges/` and `verification/core_aeneas/`, collapses the ~15,200-line Rust `specs/policy/` crate into ~150 lines of declarative `0x07` policy laws (`ActivateAuthorized`) plus a ~100-line dumb C99 atomic launcher (with zero `specs/` dependencies on `archive/`), and pins canonical `0x07` HOL-W contract formulas under `specs/contracts/` so unverified `tools/wrela_ir/` leaves the TCB.
4. **Dual-prover CompCert verification and dual-architecture replay (PR-51 to PR-52).** Verifies `core/seed/` (`hol.c`, `vm.c`, `ledger.c`, `hash.c`, and pinned `C_PROV_HOLW`) independently in two proof assistants (Coq targeting CompCert Clight semantics and Lean 4 verifying the independent specification), compiles `core/seed/` with CompCert `ccomp` to verified x86_64 and ARM64 binaries (removing `rustc` and LLVM from the TCB), and cross-checks release replay across two clean-room implementations and two CPU architectures (x86_64 and ARM64).

Preserving the Gödel machine. Collapsing Layer 0 and Layer 1 into one ~800-line C99 reflective kernel removes Rust, LLVM, Aeneas, WebAssembly parsing, SIMD, and rollout utility checks from the TCB while keeping native-speed O(1) reflective checking for `K_1`, `K_2`, `K_wasm_eval`, and future archive checkers.

Companion documents:

- Unified post-Stage 4 and Stage 5 architecture reference: [wrela-target-architecture.md](wrela-target-architecture.md)
- Next Stage 5 plan (PR-53 to PR-59, self-hosted composite `.wrela` compiler): [wrela-stage5-self-hosted-compiler-plan.md](wrela-stage5-self-hosted-compiler-plan.md)
- Prior Stage 3 plan (PR-32 to PR-41): [wrela-stage3-godel-machine-plan.md](wrela-stage3-godel-machine-plan.md)
- Prior Stage 2 plan (PR-16 to PR-31): [wrela-archive-evolution-plan.md](wrela-archive-evolution-plan.md)
- Completed Stage 1 history and roadmap index: [wrela-roadmap.md](wrela-roadmap.md)
- Target system model: [wrela-self-improving-architecture.md](wrela-self-improving-architecture.md)
- Trusted computing base reference: [tcb.md](tcb.md)

## Assurance target vs. seL4, CompCert, and Candle

| Assurance dimension | seL4 | CompCert | Candle | Wrela after Stage 4 (PR-52) |
| --- | --- | --- | --- | --- |
| Logic and core kernel size | ~10k LOC C OS kernel | ~100k LOC Coq compiler | ~400 LOC CakeML HOL kernel | Single ~800 LOC C99 Layer-0 kernel (`hol.c` + 23-opcode 64-bit `ChkISA` `vm.c` + `ledger.c`, plus ~200 LOC FIPS `hash.c`) with zero Layer 1 duplication |
| Compiler TCB for core binary | GCC plus binary translation validation | Trusts OCaml runtime and unverified parser | Verified CakeML to x86_64 and ARM64 | Verified CompCert C (`ccomp`) to x86_64 and ARM64 (zero `rustc` and zero LLVM in the TCB) |
| Proof-assistant diversity | Single prover (Isabelle) | Single prover (Coq) | Single prover (HOL4) | Dual provers (Coq over CompCert Clight plus Lean 4) over `core/seed/` and `C_PROV_HOLW` |
| Implementation and CPU diversity | Single C kernel | Single compiler | Single binary | Two clean-room checkers replayed on x86_64 and ARM64 |
| Cryptographic hash resilience | Not a content-addressed CAS | Not a content-addressed CAS | Not a content-addressed CAS | Crypto-agile versioned dual-family combiner (`v2:sha512+sha3_512`, 256-bit collision resistance per unrelated family) plus exact byte and AST collision checks |
| Specification-fidelity defenses | Manual audit | Manual audit | Manual audit | Minimal `specs/` (~150 LOC `0x07` policy laws + ~100 LOC atomic launcher, zero `specs/` -> `archive/` deps, pinned canonical HOL-W contract formulas, flat W3C tables + `.wast` + 4-engine fuzzing), write-zone CI gate, blind catalog curation, and distinguishing traces |
| Practical daily speed and self-improvement | OS microkernel only | C compiler only | Interactive prover only | Native CompCert C99 speed, O(1) `ChkISA` reflective checkers (`K_wasm_eval`, `K_1`, `K_2`), `.wrela` machines, calibrated multi-silicon `CostModel`, autonomous search |

## Epistemic folder structure and write-zone contract

### Three epistemic categories

Every file in Wrela belongs to one epistemic category with one clear failure mode and audit method:

1. **Immutable logic and checker-VM kernel (`core/`).** Failure mode is logical inconsistency (`FALSE`) or VM execution diverging from `vm_run_spec`. Verified by machine-checked soundness and refinement proofs in `verification/seed_proofs/` (Coq over CompCert Clight plus Lean 4) and compiled via CompCert `ccomp`.
2. **Audited specifications (`specs/`).** Failure mode is fidelity mismatch with external hardware, runtimes, or human intent. Conservative definitions (`DefConst` and `DefType`) inside `specs/` cannot break logical consistency, so reviewers audit fidelity against the W3C Wasm spec, target silicon, and user requirements.
3. **Untrusted producers and derived facts (`archive/`).** Failure mode is wasted search fuel or rejected proofs, never unsoundness. Every admitted theorem in the CAS is an immutable mathematical consequence of the exact `0x07` axioms and `specs/` hashes it cites.

```text
core/                 # Category 1: Sole Layer-0 logic & ChkISA VM kernel (docs/tcb.lock)
                      # ~800 LOC strict CompCert C99 (hol.c, vm.c, ledger.c) + ~200 LOC hash.c
                      # 0x07 axioms only, one ReflectChecker rule, v2:sha512+sha3_512 digests
                      # Zero Wasm parser, zero SIMD, zero rollout utility checks, zero Aeneas

specs/                # Category 2: Minimal external-reality & human-intent specs (CODEOWNERS-locked, zero axioms, zero archive/ deps)
  ├── targets/        # Pay-per-target ISA & runtime binding tables + thin ~50 LOC dumb syscall effect launchers
  │   ├── wasm/       # Flat W3C binding tables (decode, validate, exec_wasm_op over 0x07 math) + W3C .wast suite + dumb effect launcher
  │   ├── arm64/      # Opt-in ARM64 ISA binding tables + native launcher (post-Stage-4)
  │   ├── x86_64/     # Opt-in x86_64 ISA binding tables + native launcher (post-Stage-4)
  │   ├── webgpu/     # Opt-in WebGPU/WGSL compute binding tables + launcher (post-Stage-4)
  │   └── ptx/        # Opt-in NVIDIA PTX Tensor Core binding tables + launcher (post-Stage-4)
  ├── policy/         # ~150 LOC declarative 0x07 policy laws (ActivateAuthorized) + ~100 LOC dumb C99 atomic pointer launcher (PR-50b)
  └── contracts/      # Human-audited declarative .wrela intent seeds + pinned canonical 0x07 HOL-W contract formulas (removing wrela_ir from TCB)
                      # Note: specs/bridges/ is temporary for legacy Rust core/src/pins.rs in Milestone 1 and deleted in PR-50.

archive/              # Category 3: 100% untrusted producers & derived facts (zero TCB forever)
  ├── theories/       # Derived 0x07 math (Bv32/Bv64/Bv128, LinMem, DetParVm), Prov_HOLW & vm_run_spec builders (hash-pinned in core/), ChkISA proof combinators, DetWasm laws
  ├── provers/        # Untrusted proof search and composite checker drivers
  ├── optimizers/     # Untrusted e-graphs and schedule search
  ├── discovery/      # Untrusted conjecture mining and policy search
  ├── compilers/      # Untrusted compilers (CheckIR -> ChkISA CheckerForge, Wrela -> target ISAs)
  ├── checkers/       # Untrusted ChkISA checkers (K_wasm_eval, K_1, K_2; trusted only after core/ checks soundness)
  └── catalog/        # Stage 4 mechanical index + blind-curated semantic cards

verification/         # Offline formal audit proofs (never in Cargo workspace, runtime, or CI tests)
  └── seed_proofs/    # Dual-prover (Coq/CompCert Clight + Lean 4) proofs over core/seed/ and C_PROV_HOLW (PR-51)
```

### Unified Layer-0 architecture (`hol.c` + `ChkISA` `vm.c`)

Decouple the kernel's checker execution VM from target execution ISAs (`DetWasm`, ARM64, x86_64, WebGPU, PTX):

- **Fixed-width 23-opcode 64-bit `ChkISA` (`vm.c`, ~250 LOC C99).** Every instruction is a 4-byte struct `Instr { uint8_t op, dst, a, b }` executing over 16 `uint64_t` registers, a `pc`, a `fuel_left` counter, and a flat bounded linear byte array `[claim_hash(64) | claim_len(4) | cert_len(4) | claim | cert | scratch]`. Opcodes cover `CONST`, `MOV`, `ADD`, `SUB`, `MUL`, `DIVU`, `MODU`, `AND`, `OR`, `XOR`, `SHL`, `SHRU`, `EQ`, `LTU`, `LOAD8`, `LOAD32`, `LOAD64`, `STORE8`, `STORE32`, `STORE64`, `JZ`, `JMP`, and `HALT`, returning `VM_ACCEPT (1)`, `VM_REJECT (0)`, `VM_FALLBACK (2)`, `VM_TRAP (3)`, or `VM_OOF (4)`. There is zero LEB128 decoding, zero Wasm section parsing, zero call stack or structured label stack, zero floating point, and zero SIMD inside `core/`.
- **Single reflection rule (`hol.c`, ~350 LOC C99).** Layer 0 supports the 10 HOL-W inference rules, conservative `DefConst`, witnessed `DefType`, the `0x07` axioms (`HOL_ETA`, `HOL_CHOICE`, `HOL_INFINITY`), `RefThm`, and one reflection rule `ReflectChecker(checker_id, claim, cert, fuel)`. Registering checker `K_i` requires one closed admitted theorem `forall pi phi f. vm_run_spec(K_i_bytes, pack(pi, phi), f) = ACCEPT ==> Prov_HOLW(phi)` over the cryptographic definition-graph hashes pinned in `hol.c` for `vm_run_spec` (~60 lines of `0x07` `DefConst`) and `Prov_HOLW` (both constructed in `archive/theories/` and formally proved sound and faithful to `core/seed/` in `verification/seed_proofs/`). `ReflectChecker` executes `vm_run(K_i, pack(cert, encode(claim)), fuel)` and admits `claim` only when `vm_run` returns `VM_ACCEPT`.
- **Clean Layer-0 vs. Layer-2 split.** Layer 0 enforces logical soundness only. Gödel switch rollout utility checks (`ROLLOUT` / `V_D(install) > V_D(continue)`) stay in Layer-2 `specs/policy/` (`Activator`), removing `verify_switch_thm` and the `ROLLOUT` pin from `core/`. Target ISA evaluation (`DetWasm`, future ARM64/x86_64/GPU) lives in `archive/checkers/` as ordinary `ChkISA` checkers (starting with `K_wasm_eval`) proved sound against `specs/targets/<isa>/`.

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
| `kernel` | `core/`, `docs/tcb.md`, `docs/tcb.lock`, `scripts/check-core-gate.sh`, `scripts/check-scope-isolation.sh`, `scripts/test-scope-isolation.sh`, `scripts/check-arch-gate.sh`, `scripts/merge-to-main.sh`, `scripts/verify-kseed-release.sh`, `.githooks/`, `.github/CODEOWNERS`, `.github/workflows/`, `AGENTS.md`, `.agents/`, `verification/` | `specs/`, `archive/`, `tools/` | Keep Layer 0 kernel, architectural enforcement hooks/CI gates, agent governance rules, and offline verification proofs isolated from archive-tailored shortcuts |
| `specs` | `specs/` | `core/`, `docs/tcb.lock`, `archive/`, `tools/`, `verification/` | Isolate human-audited external ISA specs, Layer-2 gates, and `.wrela` contracts (plus temporary `specs/bridges/` until PR-50 retires it) |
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
| **Milestone 1** | `feat/stage4-m1-specs-catalog` | PR-42, PR-43, PR-43b (`specs` Layer-2 soundness & rollout grounding), PR-43c (`archive-proofs` band calibration & measured promote), PR-44, PR-45, initial `catalog-curation` commit, PR-46, PR-46b | `check-core-gate.sh`, `check-scope-isolation.sh` per commit from PR-43 onward, clippy, Lean-free `--release` workspace tests, probabilistic module-binding + entropy + grounded-rollout negative controls, RSI CLI tooling checks (`submit`, `profile-archive`, `diagnose-proof`, `checker-bench`), and genesis replay pass; merge into `main`. |
| **Post-M1 Arch Gate** | `feat/stage4-arch-gate` | PR-46c (`kernel`) | Unified `scripts/check-arch-gate.sh` (core gate, per-commit zone isolation across PRs and pushes, `cargo metadata` zone dependency DAG with temporary 3-edge `specs/policy` allowlist until `PR-50b`, zero committed 3b scratch, `wrela catalog validate`, clippy `-D warnings`, clean-`PATH` proof-assistant-free tests), versioned `.githooks/` (`pre-commit`, `pre-merge-commit`, `reference-transaction`, `pre-push`) + `scripts/merge-to-main.sh` wired via `core.hooksPath`, `AGENTS.md` + `.agents/` + `.githooks/` moved into protected `kernel` zone and `CODEOWNERS` (fixing `@ryanwible` -> `@rywible`), `.agents/skills/wrela-specs/SKILL.md` added, and GitHub Ruleset + non-admin agent bot-account runbook documented in `docs/tcb.md` (and Ruleset applied on `refs/heads/main` if credentials allow); merge into `main` via `scripts/merge-to-main.sh`, then branch `feat/stage4-m2-layer0-chkvm` from `main`. |
| **Milestone 2** | `feat/stage4-m2-layer0-chkvm` | PR-47 (`archive-proofs` then `specs`), PR-48 (`kernel`), PR-49 (`archive-proofs`), PR-50 (`kernel`, then `specs`, then `archive-proofs`), PR-50b (`specs`, then `archive-proofs`, then `specs`, then `kernel`) | `0x07` derived machine, `DetParVm`, real `Prov_HOLW`, and `ChkISA` `vm_run_spec` proofs, 100% W3C `.wast` `DetWasm` suite plus 10k 4-engine differential fuzzing, strict C99 Layer-0 `core/seed/` (`hol.c`, `vm.c`, `ledger.c`, `hash.c`) <= 950 LOC logic with `v2:sha512+sha3_512` and collision guards, `CheckIR -> ChkISA` (`CheckerForge`) with unconditional `K_wasm_eval`, `K_1`, `K_2`, `K_policy` (`conditional_bridges=0`), retired Rust Layer 1, `specs/bridges/`, and `verification/core_aeneas/`, collapsed `specs/policy/` (~150 LOC `0x07` `policy_laws.hol` + <= 150 LOC C99 `launcher.c`, 0-edge `specs/` -> `archive/` DAG allowlist in `check-arch-gate.sh`), pinned canonical HOL-W contract formulas under `specs/contracts/`, `docs/tcb.lock`, and `scripts/check-arch-gate.sh --base main --full` pass; merge into `main` via `scripts/merge-to-main.sh`, then branch `feat/stage4-m3-verified-bootstrap` from `main`. |
| **Milestone 3** | `feat/stage4-m3-verified-bootstrap` | PR-51 (`kernel`), PR-52 (`kernel` then `archive-proofs`) | Offline dual-prover (`verification/seed_proofs/`: Coq over CompCert Clight plus Lean 4, `0 sorry`, `0 Admitted`, standard axioms only) over `hol.c`, `vm.c`, `ledger.c`, `hash.c`, and `C_PROV_HOLW`; CompCert `ccomp` x86_64 and ARM64 builds; clean-room second implementation passing HOL-W conformance; 4-cell `(implementation x CPU)` release replay printing bit-identical `v2:sha512+sha3_512` digests; GitHub Release workflow publishing `x86_64` and `arm64` toolchain binaries + pruned `wrela-cas-<tag>.tar.zst` + dual checksums; committed `archive/cas/manifest.json` + `wrela cas {fetch,publish}` (`--verify-genesis`); and `scripts/check-arch-gate.sh --base main --full` (CompCert-free, Coq-free, Lean-free `--release` workspace tests) passes; merge into `main` via `scripts/merge-to-main.sh`. |

During autonomous execution, satisfy each PR's review gate by recording the required audit checklist and verification evidence in `docs/tcb.md` (and running independent self-review) without pausing between PRs unless blocked on a real soundness defect, missing external credential/toolchain blocker, or ambiguous trade-off. Keep each commit inside its single write zone once PR-43 lands.

## PRs in landing order

| Phase | PR | Title | Write zone | Review-gated |
| --- | --- | --- | --- | --- |
| J. Epistemic layout and write zones | PR-42 | Separate audited specifications into `specs/` so `archive/` is 100% untrusted | Pre-gate structural migration | Yes |
| J. Epistemic layout and write zones | PR-43 | Enforce disjoint write-zone isolation in CI and core gate | `kernel` | Yes |
| J. Epistemic layout and write zones | PR-43b | Harden Layer-2 probabilistic module binding, entropy bounds, and grounded Activator rollout measurement | `specs` | Yes |
| J. Epistemic layout and write zones | PR-43c | Fix `default_calibrated_band_for`, `calibrate-band` cell-max alpha, and measured `CheckerStack::try_promote` | `archive-proofs` | No |
| K. Archive catalog and blind curation | PR-44 | Add mechanical CAS theorem index and `wrela catalog sync` | `archive-proofs` | No |
| K. Archive catalog and blind curation | PR-45 | Add blind curation dossiers, curated overlay schema, and scope-locked validation | `archive-proofs` | Yes |
| K. Archive catalog and blind curation | PR-46 | Add `wrela catalog query --json` and catalog-backed `RefThm` reuse | `archive-proofs` | No |
| K. Archive catalog and blind curation | PR-46b | Add RSI `--json` CLI tooling (`submit`, `profile-archive`, `diagnose-proof`, `checker-bench`) | `archive-proofs` | No |
| K. Archive catalog and blind curation | PR-46c | Enforce repo architecture invariants on local and PR merges (`check-arch-gate.sh`, `.githooks/`, `merge-to-main.sh`, `AGENTS.md`, `.agents/skills/wrela-specs/`, GitHub Ruleset) | `kernel` | Yes |
| L. Unified Layer-0 `ChkISA` kernel and crypto agility | PR-47 | Build the `0x07` derived machine, `DetParVm`, `ChkISA` `vm_run_spec`, and flat W3C `DetWasm` binding tables | Two-step (`archive-proofs` then `specs`) | Yes |
| L. Unified Layer-0 `ChkISA` kernel and crypto agility | PR-48 | Build the ~800 LOC CompCert C99 Layer-0 kernel (`hol.c`, `vm.c`, `ledger.c`, `hash.c`) with `v2:sha512+sha3_512` and collision guards | `kernel` | Yes |
| L. Unified Layer-0 `ChkISA` kernel and crypto agility | PR-49 | Build `CheckIR -> ChkISA` (`CheckerForge`), port `K_wasm_eval`, `K_1`, `K_2`, and derive `DetWasm` laws in `0x07` | `archive-proofs` | No |
| L. Unified Layer-0 `ChkISA` kernel and crypto agility | PR-50 | Retire Rust Layer-1 verifier, `specs/bridges/`, and `verification/core_aeneas/` so C99 Layer 0 is the sole TCB | Three-step (`kernel`, then `specs`, then `archive-proofs`) | Yes |
| L. Unified Layer-0 `ChkISA` kernel and crypto agility | PR-50b | Collapse `specs/policy/` to ~150 LOC `0x07` laws + ~100 LOC C99 atomic launcher, pin canonical HOL-W contract formulas, and ban `specs/` -> `archive/` deps | Four-step (`specs`, `archive-proofs`, `specs`, `kernel`) | Yes |
| M. Dual-prover CompCert bootstrap | PR-51 | Verify `core/seed/` (`hol.c`, `vm.c`, `ledger.c`, `hash.c`) and `C_PROV_HOLW` in Coq (CompCert Clight) and Lean 4 | `kernel` | Yes |
| M. Dual-prover CompCert bootstrap | PR-52 | Compile `core/seed/` with CompCert `ccomp` to x86_64 and ARM64, cross-check clean-room 4-cell replay, and ship GitHub Releases (`x86_64`/`arm64` toolchain + durable CAS manifest and `wrela cas fetch`) | Two-step (`kernel` then `archive-proofs`) | Yes |

One real `catalog-curation` PR lands between PR-45 and PR-46 to seed curated cards over existing `mechanical.jsonl` entries and prove the two-scope handoff in CI.

## Dependency graph

```text
Stage 3 baseline
  └──► PR-42 (Separate audited specs/ from untrusted archive/)
         └──► PR-43 (Disjoint write-zone isolation gate in CI)
                ├──► PR-44 (Mechanical CAS index & catalog sync)
                │      └──► PR-45 (Blind dossiers & curated validation)
                │             └──► [Zone catalog-curation PR]
                │                    └──► PR-46 (Catalog query & RefThm reuse)
                │                           └──► PR-46b (RSI CLI: submit, profile-archive, diagnose-proof, checker-bench)
                │                                  └──► PR-46c (Post-M1 arch gate: check-arch-gate.sh, .githooks/, merge-to-main.sh, GitHub Ruleset, AGENTS.md + wrela-specs skill)
                └──► PR-47 (0x07 derived machine + DetParVm + ChkISA vm_run_spec + flat W3C DetWasm tables; branches after PR-46c merges to main)
                       └──► PR-48 (Layer-0 C99 core/seed/: hol.c, vm.c, ledger.c, hash.c + v2 dual digest + collision guards)
                              └──► PR-49 (CheckerForge CheckIR->ChkISA + K_wasm_eval, K_1, K_2 + 0x07 DetWasm laws)
                                     └──► PR-50 (Retire Rust Layer-1 verifier, specs/bridges/, & verification/core_aeneas/)
                                            └──► PR-50b (Collapse specs/policy/ to 0x07 laws + ~100 LOC launcher, pin HOL-W contracts, ban specs/->archive/ deps)
                                                   └──► PR-51 (Dual-prover Coq/Clight + Lean 4 proofs over core/seed/ & C_PROV_HOLW)
                                                          └──► PR-52 (CompCert x86_64/ARM64 builds + clean-room 4-cell replay)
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
| PR-46c | `scripts/check-arch-gate.sh`, `scripts/merge-to-main.sh`, `scripts/check-scope-isolation.sh`, `scripts/test-scope-isolation.sh`, `.githooks/{pre-commit,pre-merge-commit,reference-transaction,pre-push}`, `.github/workflows/ci.yml`, `.github/CODEOWNERS`, `AGENTS.md`, `.agents/skills/wrela-specs/SKILL.md`, `.agents/skills/wrela-rsi/{SKILL.md,scripts/check-rsi-boundaries.sh}`, `docs/tcb.md` |
| PR-47 | Step 1 (`archive-proofs`): `archive/theories/src/{proof_combinators.rs,bv.rs,linmem.rs,abstract_vm.rs,detpar.rs,prov_holw_v2.rs,chkvm.rs}`. Step 2 (`specs`): `specs/targets/wasm/{decode.hol,validate.hol,exec_wasm_op.hol,conformance/}` |
| PR-48 | `core/seed/{hol.c,vm.c,ledger.c,hash.c,core.h,main.c,Makefile}`, `scripts/check-core-gate.sh`, `docs/tcb.md`, `docs/tcb.lock` |
| PR-49 | `archive/compilers/checker_forge/`, `archive/checkers/`, `archive/theories/src/detwasm_laws.rs`, `archive/discovery/src/catalog.rs`, `tools/wrela_cli/src/` |
| PR-50 | Step 1 (`kernel`): `core/` (thin FFI/bridge to `core/seed/`, delete duplicated Rust verifier + `wasm.rs`/`wasm_axioms.rs`/`isa.rs`/`pins.rs`/`decisions.rs`), delete `verification/core_aeneas/`, `scripts/check-core-gate.sh`, `AGENTS.md`, `.agents/skills/wrela-rsi/{SKILL.md,scripts/check-rsi-boundaries.sh}`, `docs/tcb.md`, `docs/tcb.lock`. Step 2 (`specs`): move `rollout.rs` into `specs/policy/`, delete `specs/bridges/`. Step 3 (`archive-proofs`): `Cargo.toml`, `archive/sdk/holw_sdk/`, `archive/`, `tools/`, `tests/` |
| PR-50b | Step 1 (`specs`): `specs/policy/{policy_laws.hol,launcher.c}`, `specs/contracts/*.hol`, `specs/targets/wasm/effect_launcher.c`. Step 2 (`archive-proofs`): `archive/policy/` (absorb imperative proof builders), `archive/checkers/` (`K_policy`), `tools/wrela_cli/` (`wrela explain --hol --check-pinned`), `tests/`. Step 3 (`specs`): delete legacy Rust `specs/policy/{Cargo.toml,src/}`, update `Cargo.toml` and `specs/README.md`. Step 4 (`kernel`): `scripts/check-core-gate.sh`, `scripts/check-arch-gate.sh` (drop 3-edge `specs/` -> `archive/` allowlist to 0, enforce `launcher.c` <= 150 LOC, `effect_launcher.c` <= 80 LOC, pinned `.hol` coverage), `AGENTS.md`, `.agents/skills/wrela-specs/SKILL.md`, `docs/tcb.md`, `docs/tcb.lock` |
| PR-51 | `verification/seed_proofs/{coq/,lean4/,verify.sh}`, `core/seed/` (proof-friendly cleanups if needed), `docs/tcb.md`, `docs/tcb.lock` |
| PR-52 | Step 1 (`kernel`): `core/seed/`, `verification/seed_proofs/cleanroom/`, `scripts/verify-kseed-release.sh`, `.github/workflows/release.yml`, `scripts/check-arch-gate.sh`, `docs/tcb.md`, `docs/tcb.lock`. Step 2 (`archive-proofs`): `archive/cas/manifest.json`, `tools/wrela_cli/src/` (`wrela cas {fetch,publish}`), `tests/` |

### Trust-boundary placement

| Mechanism | `core/` (Sole Layer-0 TCB) | `specs/` (Audited Reality and Intent) | `archive/` (100% Untrusted) | `verification/` and CI |
| --- | --- | --- | --- | --- |
| Epistemic separation (`PR-42`) | Zero edits to `core/src/*.rs` | Owns `targets/`, `bridges/`, `policy/`, and `contracts/` | Pure untrusted builders, provers, optimizers, discovery, checkers | `.github/CODEOWNERS` and `check-core-gate.sh` guard `/specs/` |
| Write-zone isolation (`PR-43`) | Zero edits to `core/src/*.rs` | Isolated `specs` zone | Isolated `archive-proofs` and `catalog-curation` zones | Rejects multi-zone diffs and same-scope admission plus naming |
| Archive catalog (`PR-44` to `PR-46b`) | Read-only replay only | Zero changes | `mechanical.jsonl`, blind dossiers, curated cards, `RefThm` query, RSI `--json` CLI tooling (`submit`, `profile-archive`, `diagnose-proof`, `checker-bench`) | Enforces `thm_hash` pre-existence, `statement_digest` match, and Pareto/MAP-Elites submit verdicts |
| Repo architecture enforcement (`PR-46c`) | Zero edits to `core/src/*.rs` | Zero changes | Zero changes | `scripts/check-arch-gate.sh`, `.githooks/{pre-commit,pre-merge-commit,reference-transaction,pre-push}`, `scripts/merge-to-main.sh`, CI on push + PR, `CODEOWNERS` over governance paths, clean-`PATH` proof-assistant-free tests, GitHub Ruleset on `refs/heads/main` |
| `0x07` machine & target tables (`PR-47`) | Zero changes | Flat W3C `DetWasm` binding tables in `specs/targets/wasm/` | Derives `Bv32`, `Bv64`, `Bv128`, `LinMem`, `DetParVm`, real `Prov_HOLW`, and `ChkISA` `vm_run_spec` in `0x07` | Official W3C `.wast` suite plus 10k 4-engine differential fuzzing |
| Unified Layer-0 `ChkISA` kernel & crypto (`PR-48` to `PR-50b`) | ~800 LOC C99 (`hol.c`, `vm.c`, `ledger.c`) + ~200 LOC FIPS `hash.c` (`v2:sha512+sha3_512`), collision guards, `0x07` + `ReflectChecker` pinning `Prov_HOLW` & `vm_run_spec`; retires Rust Layer 1 and Aeneas | Zero Wasm axioms; `specs/bridges/` deleted; `specs/policy/` collapsed to ~150 LOC `0x07` `policy_laws.hol` + ~100 LOC C99 `launcher.c`; canonical `specs/contracts/*.hol` pinned; zero `specs/` -> `archive/` deps | `CheckIR -> ChkISA` (`CheckerForge`), `K_wasm_eval`, `K_1`, `K_2`, `K_policy`, imperative policy proof builders, derived `DetWasm` laws, untrusted `holw_sdk` & `wrela_ir`, `v2` catalog writers | Enforces C99 line caps (`core/seed/` <= 950, `launcher.c` <= 150), `-Werror`, zero `specs/` -> `archive/` deps, dual-family `docs/tcb.lock`, DoS and collision rejection tests |
| Verified CompCert bootstrap (`PR-51` to `PR-52`) | CompCert `ccomp` verified x86_64 and ARM64 binaries | Zero changes | Runs daily at native C99 + `ChkISA` checker speed | Dual-prover proofs (Coq/CompCert Clight plus Lean 4) and 4-cell x86_64 plus ARM64 clean-room replay |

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

## PR-43b. Harden Layer-2 probabilistic module binding, entropy validation, and grounded Activator rollouts

- [ ] **Depends on.** PR-43.
- [ ] **Write zone.** `specs`.
- [ ] **Files.** `specs/policy/src/{obligation.rs,risk_ledger.rs,activate.rs}`.
- [ ] **Change.** Close two adversarial-audit Layer-2 bypasses inside `specs/policy/`:
  1. **Probabilistic module binding and entropy checks.** Pass `candidate_module_hash` into `verify_probabilistic_claim_binding` and require an admitted HOL-W bridge/equivalence theorem binding `candidate_module_hash` to the checked polynomial or matrix AST (removing the unconditional `Ok(())` bypass in `verify_implements_clause` for `ObligationDomain::ProbabilisticClaim`). Tighten `ChallengeReceipt::validate_entropy` to reject low-entropy degenerate buffers such as `[1, 0, ..., 0]` via minimum distinct byte count and bit-popcount sanity bounds.
  2. **Grounded Activator rollout costs and default error band.** Verify `ContinuationRollout` candidate and incumbent worker sweep costs directly against CAS Wasm execution (rejecting fabricated rollout costs that underreport candidate cost or overreport incumbent cost), and enable a non-zero `CalibratedErrorBand` by default on `Activator::with_pinned_utility_anchor`.
- [ ] **Unit.** Add negative regression tests proving an always-trapping `DivByZero` Wasm binary masquerading behind an unrelated polynomial identity is rejected, `[1, 0, ..., 0]` entropy is rejected, and a `50x` slower worker with fabricated rollout costs is rejected under `alpha = 0.2737`.

## PR-43c. Fix `default_calibrated_band_for`, `calibrate-band` cell-max alpha, and measured `CheckerStack::try_promote`

- [ ] **Depends on.** PR-43b.
- [ ] **Write zone.** `archive-proofs`.
- [ ] **Files.** `archive/policy/src/{cost_model.rs,horizon.rs}`, `archive/policy/calibration/default_band.json`, plus caller/test updates in `archive/` and `tools/`.
- [ ] **Change.** Fix `default_calibrated_band_for(cost_model)` so it respects the requested `cost_model` (never returning `throughput_x86` silently for `unit_fuel` or `simd_weighted`), ensure `CalibrationBandManifest::aggregate` sets `global_alpha_bps >= max(cell_p99_alpha_bps)` and rejects cells with `>50%` discarded pairs, and replace hardcoded `ContinuationRollout::for_worker_upgrade(2, 1, 1, 0, 0, 0)` in `archive/policy/src/horizon.rs` with real measured costs.
- [ ] **Unit.** Verify `default_calibrated_band_for` distinguishes cost models, `CalibrationBandManifest::aggregate` enforces `global_alpha_bps >= max(cell_p99_alpha_bps)` and rejects `>50%` discarded-pair cells, and `CheckerStack::try_promote` rejects slower challengers.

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
  1. `wrela submit --cas <dir> --suite <suite> --json`: single Step-1 verdict oracle that runs CAS admission (`conditional_bridges=0`), scores on the frozen procedural held-out suite under `CostModel` + `PinnedUtilityAnchor`, checks strict Pareto frontier dominance (or MAP-Elites stepping-stone niche admission for pure lemmas and `DefConst` abstractions), checks real `GodelSwitch` + `Activator::activate` for search/checker upgrades, runs clean-slate genesis `Core::replay`, and prints structured JSON (`accepted`, `reason`, per-family `before`/`after`/`delta`, `exec_fuel`, `check_fuel`, `proof_ops`, `code_size`, `godel_switch`, `genesis_replay`, `new_thm_hashes`).
  2. `wrela profile-archive --cas <dir> --json`: scans the replayed CAS corpus and ranks top replay `ProofOp`/fuel hogs, highest-fan-in `RefThm` lemmas, and highest rejection/fallback-rate families so the coordinator targets the highest-impact RSI bottlenecks.
  3. `wrela diagnose-proof <file.holb|file.wchk> --cas <dir> --json`: untrusted archive-side proof and `DetVm` stepper that pinpoints the exact failing `ProofOp` index with pretty-printed expected vs. actual HOL-W terms and types, or failing Wasm PC, stack, and linear-memory diff.
  4. `wrela checker-bench <proto.wasm> --corpus <dir> --json`: fast empirical pre-check of an unproved prototype checker binary against positive claims and negative controls, reporting false-positive count, fallback rate, certificate size, and `check_fuel` speedup versus `K_0..K_n` before spending effort proving soundness.
  Resolve all registered checkers dynamically by content-addressed `checker_hash` (Wasm SHA-256 via `Core::checker_registry()`) rather than hardcoded sequential `checker_id` numbers so concurrent checker worktrees merge in any order without ID collisions, default `--cas` to a worktree-local gitignored directory (never a shared cross-worktree CAS), and regenerate `archive/catalog/mechanical.jsonl` cleanly via `wrela catalog sync` on rebase. Make zero edits to `core/`, `specs/`, and `archive/catalog/curated/`.
- [ ] **Result you see.** Agents run the full 2-step RSI loop across concurrent worktrees through structured `--json` one-liners with zero ad-hoc test harnesses, zero `checker_id` collisions on merge, and zero edits to `core/` or `specs/`.
- [ ] **Unit.** Verify JSON schemas and deterministic outputs for all four subcommands. Confirm `wrela submit --json` rejects non-Pareto regressions, family collapse, and conditional bridges while accepting Pareto winners and MAP-Elites stepping-stone lemmas; confirm `checker_hash` resolution finds registered checkers regardless of registration order; confirm `wrela diagnose-proof --json` reports the exact failing op/PC on mutated `.holb` and `.wchk` fixtures; confirm `wrela checker-bench --json` catches an always-accepting `K_evil.wasm` via negative controls; confirm `wrela profile-archive --json` ranks injected high-cost proofs first.
- [ ] **Live.** Run all four commands against a freshly replayed CAS directory in release mode, verify `holw-core replay --cas <dir>` passes, and confirm `./scripts/check-scope-isolation.sh` reports only `archive-proofs`.
- [ ] **Perf.** Measure release wall time on a 1,000-entry CAS store. Fail if `profile-archive` exceeds 250 ms, `diagnose-proof` exceeds 100 ms on a 1,000-op proof, or `checker-bench` exceeds 1 second on a 100-claim corpus.

## PR-46c. Enforce repository architecture invariants on local and PR merges (`check-arch-gate.sh`, `.githooks/`, `merge-to-main.sh`, `AGENTS.md`, GitHub Ruleset)

- [ ] **Depends on.** PR-46b and Milestone 1 merged into `main`.
- [ ] **Write zone.** `kernel` (dedicated commit merged into `main` right after Milestone 1, before branching `feat/stage4-m2-layer0-chkvm`).
- [ ] **Files.** `scripts/check-arch-gate.sh`, `scripts/merge-to-main.sh`, `scripts/check-scope-isolation.sh`, `scripts/test-scope-isolation.sh`, `.githooks/{pre-commit,pre-merge-commit,reference-transaction,pre-push}`, `.github/workflows/ci.yml`, `.github/CODEOWNERS`, `AGENTS.md`, `.agents/skills/wrela-specs/SKILL.md`, `.agents/skills/wrela-rsi/{SKILL.md,scripts/check-rsi-boundaries.sh}`, `docs/tcb.md`.
- [ ] **Change.** Close every structural enforcement gap across local merges and GitHub PR merges using one unified gate script:
  1. **Unified architecture gate (`scripts/check-arch-gate.sh [--base <ref>] [--fast | --full] [--stamp-tree]`).** Runs: (a) `scripts/check-core-gate.sh`; (b) per-commit `scripts/check-scope-isolation.sh` across every commit in `<base>..HEAD` (allowing multi-PR milestone branches while guaranteeing each individual commit touches at most one non-neutral write zone); (c) `cargo metadata` zone dependency DAG check (`core/` has 0 dependencies; `specs/` has 0 dependencies on `archive/` or `tools/` except an explicit, temporary 3-edge allowlist for `specs/policy -> {holw_sdk, archive-theories, mini_rust_to_wasm}` deleted in `PR-50b`); (d) zero committed 3b scratch check rejecting `conjectures.jsonl`, unverified `.holb`/`.wchk` scratch blobs outside pinned fixtures, or stray build dumps; (e) in `--full` mode, `wrela catalog validate`, `cargo clippy --offline --locked --workspace --all-targets -- -D warnings`, and workspace tests executed with a scrubbed `PATH` hiding `lean`, `lake`, `coqc`, `ccomp`, `charon`, and `aeneas`; and (f) when `--stamp-tree` passes, writes a verified local receipt `.git/wrela-gate-pass/<tree-oid>` bound to the exact Git tree hash.
  2. **Lock governance and hook paths.** Update `scripts/check-scope-isolation.sh`, `scripts/test-scope-isolation.sh`, and `.github/CODEOWNERS` so `AGENTS.md`, `.agents/`, `.githooks/`, `scripts/check-arch-gate.sh`, `scripts/merge-to-main.sh`, and `scripts/test-scope-isolation.sh` sit in the protected `kernel` zone (never `neutral`), fix the owner handle in `.github/CODEOWNERS` from `@ryanwible` to `@rywible` (matching `github.com/rywible/wrela-next-next-next`), and require `@rywible` ownership on all protected paths. Update `.github/workflows/ci.yml` to run `scripts/check-arch-gate.sh --full` on both `pull_request` AND `push` events (closing the `GITHUB_BASE_REF` push-skip gap).
  3. **Versioned local Git hooks (`.githooks/`) and `scripts/merge-to-main.sh`.** Add `.githooks/pre-commit` (fast staged check blocking mixed zones, 3b scratch, and unlocked `core/` edits), `.githooks/pre-merge-commit` (runs `scripts/check-arch-gate.sh --base main --full` before any merge commit onto `main`), `.githooks/reference-transaction` (ignores non-`main` refs immediately; during `prepared` on `refs/heads/main`, checks `<old-oid>..<new-oid>` and `<new-oid>` in pure read-only Git and requires a valid `.git/wrela-gate-pass/<new-tree-oid>` receipt so even `--ff-only` merges, direct commits on `main`, and `git reset` cannot advance `main` without passing the gate), and `.githooks/pre-push` (re-checks before `main` leaves the machine). Add `scripts/merge-to-main.sh <branch>` running `scripts/check-arch-gate.sh --base main --full --stamp-tree` and merging `--no-ff`. Wire `git config core.hooksPath .githooks` locally.
  4. **Tighten agent guidance, refresh RSI skill helper, and document Ruleset + agent bot-account scoping.** Commit and tighten `AGENTS.md` to encode the four epistemic tiers, zero-TCB rules, `scripts/merge-to-main.sh` merge rule, and subagent handoff lines referencing both `wrela-rsi` and `wrela-specs`; add `.agents/skills/wrela-specs/SKILL.md` covering `.wrela` contract authoring, `SafeDefaultsV1` overrides, catalog-pinned domain math, non-vacuity/counterexample tests, and `wrela explain --prose` / `wrela diff-spec` audits; update `.agents/skills/wrela-rsi/scripts/check-rsi-boundaries.sh` to invoke `scripts/check-arch-gate.sh --fast`, block edits to `AGENTS.md`, `.agents/`, `.githooks/`, `.github/`, and gate scripts from builder/curator zones, and forbid `coqc`/`ccomp`/`clightgen` alongside `lean`/`lake`/`charon`/`aeneas`; and link `docs/wrela-target-architecture.md` and `scripts/check-arch-gate.sh` in `.agents/skills/wrela-rsi/SKILL.md`. Document the exact GitHub Repository Ruleset payload for `refs/heads/main` (`block direct pushes and force-pushes`, `zero bypass list`, `required status check: CI / check-and-test`, `pull_request` with `required_approving_review_count: 0`, `require_code_owner_review: true`, `dismiss_stale_reviews_on_push: true`, `require_last_push_approval: true`) and the operator post-bootstrap identity-isolation runbook in `docs/tcb.md`: create a separate non-admin `Write`-only GitHub bot account (such as `rywible-agent`) for coding agents, switch `gh` and Git on the coding environment (ideally a dedicated Linux user, Docker container, or dev VM) to that bot token once Stage 4/Stage 5 lock the TCB, and keep `@rywible` (with 2FA/passkey) browser-only for `CODEOWNERS` approvals so `archive/` PRs auto-merge on green CI while any touch to `/core/`, `/specs/`, `AGENTS.md`, `.agents/`, `.githooks/`, or CI hard-blocks on `@rywible`. Apply the remote Ruleset via `gh api` only if appropriate without blocking autonomous Milestone 2/3 local execution; otherwise record the exact one-command `gh api` activation script in `docs/tcb.md`. Make zero edits to `core/src/*.rs`, `specs/`, and `archive/`.
- [ ] **Result you see.** Every PR merge on GitHub and every local merge onto `main` (including `--ff-only` merges) enforces the exact same architecture gate, agent rules cannot be silently weakened from an archive PR, and proof-assistant-free testing is mechanically verified on every run.
- [ ] **Unit.** Add shell fixture tests proving: (a) `scripts/check-arch-gate.sh` catches mixed-zone commits, new illegal `specs/` -> `archive/` Cargo edges, committed `conjectures.jsonl`, edits to `AGENTS.md` or `.agents/` inside an `archive-proofs` diff, and fake `lean` on `PATH` leaks; (b) `.githooks/reference-transaction` blocks an unverified `--ff-only` merge onto `main` in a temporary clone while allowing `scripts/merge-to-main.sh` after a green `--stamp-tree` run; and (c) non-`main` branch commits stay fast (< 2s).
- [ ] **Live.** Activate `git config core.hooksPath .githooks`, run `./scripts/check-arch-gate.sh --base main --full --stamp-tree`, merge `feat/stage4-arch-gate` into `main` via `./scripts/merge-to-main.sh`, and confirm GitHub Ruleset status (applied or exact `gh api` command logged in `docs/tcb.md`).
- [ ] **Perf.** Measure `.githooks/reference-transaction` overhead on a non-`main` branch commit and `scripts/check-arch-gate.sh --fast` wall time. Fail if non-`main` ref overhead exceeds 20 ms or `--fast` exceeds 2 seconds.
- [ ] **Review gate.** Operator audits `scripts/check-arch-gate.sh`, `.githooks/*`, updated `.github/CODEOWNERS`, `AGENTS.md`, `.agents/skills/wrela-specs/SKILL.md`, and the remote GitHub Ruleset on `refs/heads/main`.

## PR-47. Build the `0x07` derived machine, `DetParVm`, `ChkISA` `vm_run_spec`, and flat W3C `DetWasm` binding tables

- [ ] **Depends on.** PR-43.
- [ ] **Write zone.** Two sequential single-zone PRs (`archive-proofs` first, then `specs`) obeying PR-43 write-zone isolation.
- [ ] **Files.** Step 1 (`archive-proofs`): `archive/theories/src/{proof_combinators.rs,bv.rs,linmem.rs,abstract_vm.rs,detpar.rs,prov_holw_v2.rs,chkvm.rs}`. Step 2 (`specs`): `specs/targets/wasm/{decode.hol,validate.hol,exec_wasm_op.hol,conformance/}`.
- [ ] **Change.** In Step 1 (`archive-proofs`), first add reusable `0x07` proof combinators in `proof_combinators.rs` (algebraic sum/product `DefType` builders, structural induction, equational rewrite chains over `Trans`/`Sym`/`MkComb`/`InstTerm`, and `RefThm` factoring) so downstream proofs stay compact and readable. Then construct the target-agnostic mathematical machine library and the two Layer-0 reflection definitions purely from `0x07` axioms (`HOL_ETA`, `HOL_CHOICE`, `HOL_INFINITY`) using conservative `DefConst` and witnessed `DefType`: (a) `Bv32`, `Bv64`, `Bv128`, total linear memory (`load_u32_le`, `store_u32_le`, bounded page growth), generic stepping, and the four `DetParVm` bulk-parallel combinators (`par_map`, `par_reduce`, `par_scan`, `par_scatter_reduce`) in `detpar.rs`, proving `Bv32` unique up to isomorphism and proving the three parametric runtime lane-dispatch lemmas once in `0x07` (SIMD strip-mining plus scalar tail for all `W >= 1`, disjoint CPU slice partitioning plus associative partial-reduce merge for all `C >= 1`, and GPU grid-stride bijection for all `total_threads >= 1`, plus sequential loop equivalence); (b) in `prov_holw_v2.rs`, replace the Potemkin `Prov_HOLW` stub (`TY_HOLW_RULE` unit type, hardcoded `b"HOLW:REFL"`, and `Poly34`-only shortcut) with a real conservative `0x07` formalization of HOL-W syntax, typing, substitution, equality, and 10-rule + `0x07` provability over flat integer-indexed de Bruijn terms and types (matching `hol.c`'s representation 1-to-1 to eliminate alpha-renaming overhead and simplify `PR-51`); and (c) in `chkvm.rs`, define the 23-opcode fixed-width 4-byte `ChkISA` instruction format (`Instr { op, dst, a, b }`), 16-register `uint64_t` `VmState`, flat envelope layout, the ~60-line conservative `DefConst` `vm_run_spec(prog, input, fuel)`, and two reusable compositional lemmas (`vm_run_compose` for sequential basic blocks and `vm_run_loop_ind` for fuel-bounded loops). Both `Prov_HOLW` and `vm_run_spec` live in `archive/theories/` with zero soundness trust on their file path because `core/seed/hol.c` pins their cryptographic definition-graph hashes in PR-48 and `verification/seed_proofs/` proves them sound and faithful in PR-51. In Step 2 (`specs`), define `DetWasm` under `specs/targets/wasm/` as three flat, human-audited `DefConst` tables binding W3C WebAssembly onto `0x07` math (`decode_wasm`, `validate_wasm`, `exec_wasm_op`), validated against the official W3C `.wast` conformance suite (`i32.wast`, `i64.wast`, `memory.wast`, `br.wast`, `simd_*.wast` for the `DetWasm` subset) plus 4-engine differential fuzzing across `specs/targets/wasm/`, the W3C reference interpreter, Wasmtime, and Node V8.
- [ ] **Result you see.** Both the Layer-0 checker VM (`ChkISA`) and real 10-rule + `0x07` `Prov_HOLW` have compact conservative `0x07` definitions ready for Layer-0 hash pinning, and W3C `DetWasm` is isolated as three flat audited binding tables in `specs/targets/wasm/` with zero new axioms in `core/`.
- [ ] **Unit.** Verify all `Bv32`, `Bv64`, `Bv128` isomorphism theorems and `detpar.rs` strip-mine, slice-merge, and grid-stride lemmas replay under `used_axioms <= 0x07`. Verify `vm_run_spec` unit traces cover all 23 `ChkISA` opcodes, out-of-bounds traps, division-by-zero traps, and out-of-fuel traps. Verify the W3C `.wast` `DetWasm` suite passes 100% with zero trap or boundary mismatches.
- [ ] **Live.** Run 4-engine differential fuzzing (at least 10,000 random valid `DetWasm` modules across `specs/targets/wasm/`, W3C reference interpreter, Wasmtime, and Node V8 with zero divergences), verify Lean-free `--release` workspace tests, and confirm `./scripts/check-scope-isolation.sh` passes per commit.
- [ ] **Perf.** Measure Step 1 theory admission and Step 2 `.wast` conformance runtime in release mode. Fail if Step 1 theory replay exceeds 2 seconds or the W3C `.wast` suite exceeds 10 seconds.
- [ ] **Review gate.** Operator audits `archive/theories/src/{prov_holw_v2.rs,chkvm.rs}` (`Prov_HOLW` and `vm_run_spec`) and the three flat W3C tables in `specs/targets/wasm/` before pinning their hashes in `core/seed/` in PR-48.

## PR-48. Build the ~800 LOC CompCert C99 Layer-0 kernel (`hol.c`, `vm.c`, `ledger.c`, `hash.c`) with `v2:sha512+sha3_512` and collision guards

- [ ] **Depends on.** PR-47.
- [ ] **Write zone.** `kernel`.
- [ ] **Files.** `core/seed/{hol.c,vm.c,ledger.c,hash.c,core.h,main.c,Makefile}`, `scripts/check-core-gate.sh`, `docs/tcb.md`, `docs/tcb.lock`.
- [ ] **Change.** Implement the unified Layer-0 kernel in strict CompCert-compatible C99 under `core/seed/` with zero external libraries, zero Wasm parser, zero SIMD, zero JSON, zero `ROLLOUT` utility checks, and zero `ConditionalBridge` paths:
  1. `hol.c` (~350 LOC): 10 HOL-W inference rules, conservative `DefConst`, witnessed `DefType`, `0x07` foundational axioms only (`HOL_ETA`, `HOL_CHOICE`, `HOL_INFINITY`), `RefThm`, and one reflection rule `ReflectChecker(checker_id, claim, cert, fuel)` gated by the real pinned `Prov_HOLW` and `vm_run_spec` definition graphs (any non-vacuity/accept witness check binds a valid packed checker input envelope so an always-rejecting checker cannot register). Store types, terms, constants, and theorems in flat integer-indexed arrays with zero `malloc`/pointer graphs inside the proof kernel so CompCert Clight proofs in `PR-51` stay simple and alias-free.
  2. `vm.c` (~250 LOC): exact 23-opcode fixed-width 64-bit `ChkISA` VM (`CONST`, `MOV`, `ADD`, `SUB`, `MUL`, `DIVU`, `MODU`, `AND`, `OR`, `XOR`, `SHL`, `SHRU`, `EQ`, `LTU`, `LOAD8`, `LOAD32`, `LOAD64`, `STORE8`, `STORE32`, `STORE64`, `JZ`, `JMP`, `HALT`) over 16 `uint64_t` registers, flat bounded memory, and overflow-safe fuel metering.
  3. `ledger.c` (~150 LOC): binary `.holb` and `.chk` v2 decoder with explicit iterative depth and size DoS caps (`MAX_AST_DEPTH`, `MAX_HOLB_BYTES`, `MAX_CANON_BYTES`), chronological `checker_registry[]`, transactional rollback on failure, and **exact byte and AST equality collision guards** returning `ERR_HASH_COLLISION` if two distinct blobs or terms ever share a digest.
  4. `hash.c` (~200 LOC): pure zero-table C99 FIPS 180-4 `SHA-512` and FIPS 202 `SHA3-512` (`Keccak-f[1600]`) implementing versioned `v2:sha512+sha3_512` 128-byte dual-family digests.
  Expose a clean C ABI (`core_c_new`, `core_c_admit`, `core_c_register_checker`, `core_c_replay`) and standalone CLI (`holw-seed`) compilable cleanly with `-std=c99 -Wall -Wextra -Werror` under both `cc`/`gcc`/`clang` and CompCert `ccomp`. Update `scripts/check-core-gate.sh` to enforce `core/seed/` dual-family digests in `docs/tcb.lock` and a strict <= 950 LOC logic cap (excluding `hash.c`).
- [ ] **Result you see.** One self-contained ~800-line C99 Layer-0 kernel checks `0x07` HOL-W proofs, runs `ChkISA` reflective checkers at native speed, defends against single-hash breaks and DoS inputs, and builds cleanly offline with any C99 compiler.
- [ ] **Unit.** Verify `hash.c` against official NIST FIPS 180-4 and FIPS 202 test vectors and system `sha512sum`/`sha3sum`. Verify `hol.c` passes the full positive and negative HOL-W conformance corpus (`tests/fixtures/hol_conformance.tsv`) and rejects every single-rule violation (bad type, free-variable capture in `Abs`, dropped hypothesis, duplicate `DefConst`, non-Boolean `DefType` predicate, forbidden axiom bit). Verify `vm.c` matches `vm_run_spec` across all 23 opcodes and traps. Add hostile deep-nesting DoS tests (16 MiB crafted inputs) and simulated hash-collision injection tests asserting clean `ERR_HASH_COLLISION` rejection.
- [ ] **Live.** Build and run `holw-seed` in release mode on a freshly generated `v2:sha512+sha3_512` ledger with a registered `ChkISA` checker, verify `./scripts/check-core-gate.sh --base HEAD~1` passes, and run Lean-free workspace tests.
- [ ] **Perf.** Measure `core/seed/` non-blank, non-comment LOC (excluding `hash.c`), hostile 16 MiB rejection latency, and 10,000-step `.holb` replay wall time. Fail if logic LOC exceeds 950, if hostile input rejection exceeds 100 ms, or if 10,000-step proof checking exceeds 250 ms.
- [ ] **Review gate.** Operator audits `hol.c`, `vm.c`, `ledger.c`, and `hash.c` line by line and verifies `docs/tcb.lock` before porting archive checkers in PR-49.

## PR-49. Build `CheckIR -> ChkISA` (`CheckerForge`), port `K_wasm_eval`, `K_1`, `K_2`, and derive `DetWasm` laws in `0x07`

- [ ] **Depends on.** PR-46b, PR-48.
- [ ] **Write zone.** `archive-proofs`.
- [ ] **Files.** `archive/compilers/checker_forge/`, `archive/checkers/`, `archive/theories/src/detwasm_laws.rs`, `archive/discovery/src/catalog.rs`, `tools/wrela_cli/src/`.
- [ ] **Change.** Build an untrusted ~200-line `CheckIR -> ChkISA` compiler (`archive/compilers/checker_forge/`) that lowers structured checker IR into 23-opcode 64-bit `ChkISA` instruction arrays and emits compositional `0x07` HOL-W soundness proofs against `archive/theories/src/chkvm.rs` (`vm_run_spec`) using `vm_run_compose` (sequential basic blocks) and `vm_run_loop_ind` (fuel-bounded loops). Validate `CheckerForge` on smaller checkers first, then compile and unconditionally prove three foundational archive checkers registered in `core/seed/` (`conditional_bridges=0`) in this order:
  1. `K_1` (`Poly34`): direct 34-probe universal polynomial ring equivalence checker in `ChkISA` restricted strictly to ring operations (`ADD`, `SUB`, `MUL`) with degree/separating-set soundness (rejecting bitwise `I32And`/`I32Xor` impostors such as `x & 63` vs `x`).
  2. `K_2`: improved/scheduled `Poly34` ring checker (such as Horner evaluation) proved sound directly in `ChkISA` with `RefThm` reuse from `K_1`.
  3. `K_wasm_eval`: certified `DetWasm` interpreter over `specs/targets/wasm/` proved compositionally per opcode against `specs/targets/wasm/exec_wasm_op.hol` and assembled via `vm_run_compose` and `vm_run_loop_ind`, proving `vm_run_spec(K_wasm_eval, (wasm_bytes, input, fuel)) = ACCEPT ==> eval_detwasm_spec(wasm_bytes, input, fuel) = outcome` targeting the real 10-rule + `0x07` `Prov_HOLW`.
  Prove all former `WASM_SMALL_STEP` and `WASM_BYTECODE_BRIDGE` laws (`AluIdentity`, `FuelMonotonicity`, `OkIsOk`, `U32RingArith`, `VmFuelInd`, determinism, memory isolation, type soundness) as ordinary `0x07` theorems in `archive/theories/src/detwasm_laws.rs`. Update `tools/wrela_cli/` and `archive/catalog/` writers to emit `v2:sha512+sha3_512` digests by default while reading legacy `v1:sha256` snapshots cleanly.
- [ ] **Result you see.** `DetWasm` evaluation, `K_1`, and `K_2` run as unconditionally proved `ChkISA` checkers inside Layer-0 `core/seed/` with zero Wasm code or axioms in the kernel, and every former Wasm axiom law is proved from `0x07`.
- [ ] **Unit.** Verify all derived `detwasm_laws.rs` theorems replay under `used_axioms <= 0x07`. Verify 1-byte mutation rejection on `K_wasm_eval`, `K_1`, and `K_2` bytecode. Verify `K_wasm_eval` reproduces exact verdicts on `Seats`, `Store`, and `Universe` fixtures. Verify `archive/catalog/` emits valid `v2:sha512+sha3_512` rows.
- [ ] **Live.** Replay a clean-slate genesis `v2:sha512+sha3_512` store containing `K_0 -> K_wasm_eval -> K_1 -> K_2` directly in `holw-seed` (`conditional_bridges=0`) and verify `./scripts/check-scope-isolation.sh` reports only `archive-proofs`.
- [ ] **Perf.** Measure `Poly34` 30-claim corpus check latency and full genesis replay time on `holw-seed`. Fail if `K_1` or `K_2` fails to beat `K_0` by at least 10x on `Poly34` checking or if `v2:sha512+sha3_512` hashing adds more than 5% total replay overhead.

## PR-50. Retire Rust Layer-1 verifier, `specs/bridges/`, and `verification/core_aeneas/` so C99 Layer 0 is the sole TCB

- [ ] **Depends on.** PR-49.
- [ ] **Write zone.** Three sequential single-zone PRs (`kernel`, then `specs`, then `archive-proofs`) obeying PR-43 write-zone isolation (or `specs` before `archive-proofs` with additive-first moves so every commit compiles cleanly).
- [ ] **Files.** Step 1 (`kernel`): `core/` (thin Rust FFI/process bridge over `core/seed/`, deleting duplicated Rust verifier `core/src/{hol.rs,holb.rs,wasm.rs,wasm_axioms.rs,isa.rs,pins.rs,decisions.rs,core.rs,sha256.rs}`), delete `verification/core_aeneas/`, `scripts/check-core-gate.sh`, `AGENTS.md`, `.agents/skills/wrela-rsi/{SKILL.md,scripts/check-rsi-boundaries.sh}`, `docs/tcb.md`, `docs/tcb.lock`. Step 2 (`specs`): fold `rollout.rs` into `specs/policy/`, update `specs/README.md`, and delete `specs/bridges/` once `archive/` callers migrate. Step 3 (`archive-proofs`): `Cargo.toml`, `archive/sdk/holw_sdk/`, `archive/theories/` (absorb remaining `prov_holw` builders), `archive/`, `tools/`, `tests/`.
- [ ] **Change.** In Step 1 (`kernel`), replace the duplicated ~7,500-LOC Rust Layer-1 verifier inside `core/` with a thin FFI/bridge crate calling `core/seed/` (compiled via C99), move read-only term/proof-construction data types to `archive/sdk/holw_sdk/` if not already there, and delete `verification/core_aeneas/` completely so Charon and Aeneas are retired from the repository. Update `scripts/check-core-gate.sh`, `docs/tcb.md`, `docs/tcb.lock`, `AGENTS.md`, and `.agents/skills/wrela-rsi/{SKILL.md,scripts/check-rsi-boundaries.sh}` so `core/seed/` is the sole locked Layer-0 TCB (zero Wasm axioms, zero Layer 1 duplication, zero Aeneas) and agent skills point to `holw-seed`, 23-opcode 64-bit `ChkISA`, `CheckIR -> ChkISA` (`CheckerForge`), `vm_run_spec`, and `v2:sha512+sha3_512` rather than retired `holw-core`, `K_i.wasm`, or `core/src/core.rs`. Across the `specs` and `archive-proofs` commits (following PR-43 additive-first ordering), fold `rollout.rs` into `specs/policy/` (its sole Layer-2 consumer), move remaining `prov_holw` builders into `archive/theories/` (still hash-pinned by `core/seed/hol.c` and proved sound in PR-51), delete `specs/bridges/` so `specs/` holds strictly unprovable external-reality and human-intent specifications (`targets/`, `policy/`, `contracts/`), and migrate remaining workspace crates onto Layer-0 `core/seed/` and `K_wasm_eval` so every `.wrela` machine (`Seats`, `Store`, `Universe`, `DurableStore`, `Renderer`), catalog command, and RSI CLI test runs cleanly through Layer 0.
- [ ] **Result you see.** Wrela has one ~800-line Layer-0 C99 TCB with zero Rust verifier duplication, zero Wasm/SIMD in `core/`, zero Aeneas maintenance, and a three-folder `specs/` (`targets/`, `policy/`, `contracts/`) containing only genuinely unprovable external-reality and human-intent specifications.
- [ ] **Unit.** Pass `cargo clippy --offline --locked --workspace --all-targets -- -D warnings`, all workspace unit and negative-control tests, and `./scripts/check-core-gate.sh --base HEAD~1` with zero references to `core_aeneas`, `specs/bridges`, or `WASM_*` axioms in `core/`.
- [ ] **Live.** Run full end-to-end `wrela check`, `wrela compile`, `wrela submit --json`, `wrela catalog sync`, and `holw-seed replay --cas <dir>` from genesis with `lean`, `lake`, `coqc`, `ccomp`, `charon`, and `aeneas` absent from `PATH`.
- [ ] **Perf.** Measure full workspace test wall time and `Poly34` / `Seats` genesis replay latency against pre-PR-50 baselines. Fail if `core/seed/` logic exceeds 950 LOC or if daily `K_1`/`K_2` checking regresses compared to PR-49.
- [ ] **Review gate.** Operator verifies the deletion of Layer 1 Rust verifier code, `specs/bridges/`, and `verification/core_aeneas/`, and signs off on the single-layer `docs/tcb.md` and `docs/tcb.lock`.

## PR-50b. Collapse `specs/policy/` to declarative `0x07` laws + ~100 LOC atomic launcher and pin canonical HOL-W contract formulas

- [ ] **Depends on.** PR-50.
- [ ] **Write zone.** Four sequential single-zone PRs (`specs`, then `archive-proofs`, then `specs`, then `kernel`) obeying PR-43 additive-first write-zone isolation.
- [ ] **Files.** Step 1 (`specs`): `specs/policy/{policy_laws.hol,launcher.c}`, `specs/contracts/*.hol`, `specs/targets/wasm/effect_launcher.c`. Step 2 (`archive-proofs`): `archive/policy/` (absorb imperative proof-construction, `ExactBigUint`/`DyadicRisk`, obligation, and log-parsing Rust modules), `archive/checkers/` (`K_policy` on `ChkISA`), `tools/wrela_cli/` (`wrela explain --hol --check-pinned`), `tests/`. Step 3 (`specs`): delete legacy ~15,200-LOC Rust `specs/policy/{Cargo.toml,src/}`, update `Cargo.toml` (neutral) and `specs/README.md`. Step 4 (`kernel`): `scripts/check-core-gate.sh`, `scripts/check-arch-gate.sh`, `AGENTS.md`, `.agents/skills/wrela-specs/SKILL.md`, `docs/tcb.md`, `docs/tcb.lock`.
- [ ] **Change.** Eliminate the remaining ~15,200 lines of unverified Rust inside `specs/policy/`, sever all `specs/` dependencies on `archive/`, and remove `tools/wrela_ir/` from the TCB:
  1. **Step 1 (`specs`):** Author `specs/policy/policy_laws.hol` (~150 LOC conservative `0x07` `DefConst` defining `ActivateAuthorized(H_policy, H_contract, S_cur, S_new)` covering fresh snapshot, monotonic hash chain, verified migration, rollout interval dominance `V_D_lower(installNow) > V_D_upper(continueCurrent)`, cumulative dyadic risk <= budget, zero governance-tamper flags, and deductive `RefThm` isolation). Author `specs/policy/launcher.c` (~100 LOC strict CompCert-compatible C99 dumb atomic pointer swapper that queries `core/seed/` solely for whether `ActivateAuthorized(H_policy, H_contract, S_cur, S_new)` is admitted and atomically `fsync`s and renames the active pointer, performing zero arithmetic or AST inspection itself). Pin canonical `0x07` HOL-W contract formulas (`specs/contracts/*.hol`) alongside every `.wrela` contract so humans audit the exact formula `core/seed/` verifies rather than trusting `tools/wrela_ir/`. Keep external host effect execution (`DurableStore` `fsync`, `Renderer` present) in a dumb ~50-line syscall loop (`specs/targets/wasm/effect_launcher.c`), with all batching and dirty-rect logic inside the verified `.wrela` machines.
  2. **Step 2 (`archive-proofs`):** Move the ~15,000 lines of imperative Rust arithmetic (`ExactBigUint`, `DyadicRisk`), hash-chain serialization, obligation building, and rollout evaluation back into untrusted `archive/policy/` as proof producers that emit `ActivateAuthorized` proofs. Compile and unconditionally prove a `ChkISA` checker `K_policy` via `CheckerForge` against `specs/policy/policy_laws.hol`. Add `wrela explain --hol --check-pinned` verifying that `tools/wrela_ir/` elaboration matches every pinned `specs/contracts/*.hol` byte for byte. Migrate all activation callers and negative-control tests to invoke `specs/policy/launcher.c` backed by `core/seed/`.
  3. **Step 3 (`specs`):** Delete the retired Rust `specs/policy/{Cargo.toml,src/}` crate (removing all three `specs/` -> `archive/` Cargo dependencies) and update `Cargo.toml` and `specs/README.md`.
  4. **Step 4 (`kernel`):** Tighten `scripts/check-core-gate.sh` and `scripts/check-arch-gate.sh` to drop the temporary 3-edge `specs/policy` dependency allowlist to empty (`0` allowed edges from `specs/` to `archive/` or `tools/`), enforce hard LOC caps (`core/seed/` logic <= 950 LOC, `specs/policy/launcher.c` <= 150 LOC, `specs/targets/wasm/effect_launcher.c` <= 80 LOC), and fail if any `.wrela` contract in `specs/contracts/` lacks a matching pinned `.hol` formula. Update `AGENTS.md`, `.agents/skills/wrela-specs/SKILL.md`, `docs/tcb.md`, and `docs/tcb.lock` to reflect `specs/policy/{policy_laws.hol,launcher.c}`, `specs/targets/wasm/effect_launcher.c`, `wrela explain --hol --check-pinned`, and the zero-edge `specs/` -> `archive/` boundary.
- [ ] **Result you see.** Unverified host policy code drops from ~15,200 lines of Rust to ~150 lines of `0x07` policy laws plus a ~100-line C99 atomic launcher, `specs/` has zero dependencies on `archive/`, and `tools/wrela_ir/` is removed from the TCB.
- [ ] **Unit.** Verify all existing Layer-2 activation, risk-ledger, rollout-dominance, and probabilistic-binding negative-control tests reject forged or stale upgrades through `core/seed/` + `launcher.c`. Verify `wrela explain --hol --check-pinned` passes on every contract in `specs/contracts/` and fails on a 1-character contract mutation. Verify `scripts/check-core-gate.sh` rejects a synthetic `specs/` dependency on an `archive/` crate.
- [ ] **Live.** Run a full activation sequence (`cold_install` -> `ProvedUpgrade`) end to end through `archive/policy/` proof production, `core/seed/` admission (via `K_policy`), and `specs/policy/launcher.c` atomic pointer swap, confirm clean genesis replay, and verify `./scripts/check-scope-isolation.sh` passes per commit.
- [ ] **Perf.** Measure `specs/policy/launcher.c` non-blank, non-comment LOC, `specs/policy/policy_laws.hol` LOC, and end-to-end activation verification latency. Fail if `launcher.c` exceeds 150 LOC or if `K_policy` activation verification exceeds 50 ms.
- [ ] **Review gate.** Operator audits `specs/policy/policy_laws.hol`, `specs/policy/launcher.c`, `specs/targets/wasm/effect_launcher.c`, and all pinned `specs/contracts/*.hol` formulas before starting Milestone 3.

## PR-51. Verify `core/seed/` (`hol.c`, `vm.c`, `ledger.c`, `hash.c`) and `C_PROV_HOLW` in Coq (CompCert Clight) and Lean 4

- [ ] **Depends on.** PR-50b.
- [ ] **Write zone.** `kernel`.
- [ ] **Files.** `verification/seed_proofs/{coq/,lean4/,verify.sh}`, `core/seed/` (minimal proof-friendly cleanups if needed), `docs/tcb.md`, `docs/tcb.lock`.
- [ ] **Change.** Prove Layer-0 soundness independently in **two proof assistants** under `verification/seed_proofs/` (strictly offline, never in Cargo, runtime, or daily CI tests):
  1. **Coq over CompCert Clight (`verification/seed_proofs/coq/`):** parse `core/seed/{hol.c,vm.c,ledger.c,hash.c}` through CompCert `clightgen` and prove that (a) `vm_run` refines `vm_run_spec` for all 23 `ChkISA` opcodes, bounds, and fuel checks, (b) `hash.c` matches FIPS 180-4 `SHA-512` and FIPS 202 `SHA3-512`, (c) `C_PROV_HOLW` preserves semantic validity in HOL for all 10 rules and 3 `0x07` axioms, and (d) `hol.c` plus `ReflectChecker` plus `ledger.c` never admit `FALSE` (`Accept(h)` implies semantic validity in HOL).
  2. **Lean 4 (`verification/seed_proofs/lean4/`):** independently formalize and prove the same top-level soundness theorem (`C_PROV_HOLW` soundness, `vm_run_spec` / `vm.c` semantics correspondence, FIPS 180-4 `SHA-512` and FIPS 202 `SHA3-512` equivalence, and `hol.c` + `ReflectChecker` soundness ruling out `FALSE`), with an axiom-audit script confirming only `{propext, Classical.choice, Quot.sound}`.
  Add `verification/seed_proofs/verify.sh` rejecting any `sorry`, `Admitted`, `axiom`, `Axiom`, `Parameter`, `unsafe`, or `opaque` across both proof trees.
- [ ] **Result you see.** The entire ~800-line Layer-0 kernel, its 23-opcode 64-bit `ChkISA` VM, its dual-family hash routines, and `C_PROV_HOLW` are verified independently in Coq (tied directly to CompCert Clight) and Lean 4 with zero `sorry` and zero `Admitted`.
- [ ] **Unit.** Run `verification/seed_proofs/verify.sh` offline and confirm both Coq and Lean 4 pass with standard axioms only and zero proof-drift against `core/seed/`.
- [ ] **Live.** Run Lean-free and Coq-free `cargo test --offline --locked --release --workspace` and `./scripts/check-core-gate.sh --base HEAD~1`.
- [ ] **Perf.** Measure offline `verification/seed_proofs/verify.sh` build time and confirm zero impact on daily `core/seed/` replay runtime.
- [ ] **Review gate.** Operator and an independent cross-vendor model audit the top-level Coq and Lean 4 theorem statements to confirm non-vacuity and exact correspondence with `core/seed/`.

## PR-52. Compile `core/seed/` with CompCert `ccomp` to x86_64 and ARM64, cross-check clean-room 4-cell replay, and publish durable CAS + toolchain releases

- [ ] **Depends on.** PR-51.
- [ ] **Write zone.** Two sequential single-zone PRs (`kernel`, then `archive-proofs`) obeying PR-43 write-zone isolation.
- [ ] **Files.** Step 1 (`kernel`): `core/seed/`, `verification/seed_proofs/cleanroom/`, `scripts/verify-kseed-release.sh`, `.github/workflows/release.yml`, `scripts/check-arch-gate.sh`, `docs/tcb.md`, `docs/tcb.lock`. Step 2 (`archive-proofs`): `archive/cas/manifest.json`, `tools/wrela_cli/src/` (`wrela cas {fetch,publish}`), `tests/`.
- [ ] **Change.** Eliminate single-compiler, single-implementation, and single-CPU trust from Layer 0 and make both the x86_64/ARM64 toolchain and the content-addressed CAS durable on GitHub Releases:
  1. **Verified compilation (Step 1 `kernel`, zero `rustc` and zero LLVM in the TCB).** Compile `core/seed/` (`holw-seed`), `specs/policy/launcher.c`, and `specs/targets/wasm/effect_launcher.c` to verified x86_64 and ARM64 binaries using CompCert (`ccomp`), recording exact compiler versions and deterministic `v2:sha512+sha3_512` binary digests in release manifests.
  2. **Clean-room second verification and zero-Python repo gate (Step 1 `kernel`).** Enforce **zero `*.py` files repo-wide** in `scripts/check-arch-gate.sh` (removing the 5 legacy `specs/` `.py` test scripts) and lock strict path allowlists + hard LOC caps on all non-`.wrela`/`.hol` files (allowing refactoring within the cap while forbidding growth or new files; gitignored Category 3b scratch remains unrestricted for local CAS exploration). Restrict checked-in C99 outside offline `verification/` strictly to the two TCB modules (`core/seed/` `<= 1,150` code LOC + frozen `core/seed/tests/`, and `specs/policy/{launcher.c,hash_abi.h}` with `launcher.c <= 160` LOC, plus temporary `specs/targets/wasm/effect_launcher.c <= 80` LOC deleted in Stage 6 `PR-63`). For Stage 4 4-cell release verification, run an independent clean-room second Layer-0 checker (`hol` + 23-opcode 64-bit `ChkISA` VM + `SHA-512`/`SHA3-512`, zero shared code with `core/seed/`, compiled with `clang`/`gcc` rather than CompCert `ccomp` strictly inside offline `verification/seed_proofs/cleanroom/`, and replaced by a `.wrela` clean-room checker in Stage 6 `PR-66` so final checked-in C99 exists exclusively in `core/seed/` and `specs/policy/launcher.c`).
  3. **Dual-architecture 4-cell release replay and GitHub Release publishing (Step 1 `kernel`).** Add `scripts/verify-kseed-release.sh` and `.github/workflows/release.yml` running both `core/seed/` (CompCert binary) and the clean-room checker on both x86_64 and ARM64 (locally via `qemu-aarch64` plus native ARM64 GCP Spot runner reusing PR-33 patterns), requiring bit-identical `v2:sha512+sha3_512` output theorem digests across all four `(implementation x CPU)` cells on the full corpus (`K_0 -> K_wasm_eval -> K_1 -> K_2`), and publishing immutable release assets to GitHub Releases (never Git LFS): `wrela-toolchain-linux-x86_64.tar.zst`, `wrela-toolchain-linux-arm64.tar.zst`, pruned `wrela-cas-<tag>.tar.zst` (reachable admitted blobs only, zero 3b scratch), `SHA512SUMS`, `SHA3-512SUMS`, and the 4-cell attestation transcript. Keep `scripts/check-arch-gate.sh --full`, daily `cargo test --offline --locked --release --workspace`, and `holw-seed` dev builds 100% offline with zero dependency on CompCert, Coq, or Lean (using system `cc` when `ccomp` is absent and verifying clean-`PATH` execution with all proof-assistant binaries hidden), while wiring `archive/cas/manifest.json` consistency checks into `scripts/check-arch-gate.sh`.
  4. **Durable CAS manifest and zero-trust hydration CLI (Step 2 `archive-proofs`).** Commit `archive/cas/manifest.json` pinning exact `v2:sha512+sha3_512` hashes of all reachable admitted `.holb`, `.chk`, and registered `checker_hash` blobs plus the GitHub Release tag (keeping local `/cas` gitignored so parallel worktrees never collide). Add `wrela cas fetch [--verify-genesis]` (downloads the release blob pack via plain HTTPS/`gh`, verifies every `v2:sha512+sha3_512` digest against `archive/cas/manifest.json`, and with `--verify-genesis` replays every fetched blob cold from genesis in `holw-seed` so GitHub Releases adds zero trust) and `wrela cas publish` (prunes unreachable scratch, packs deterministic `wrela-cas-<tag>.tar.zst`, and updates `archive/cas/manifest.json`).
- [ ] **Result you see.** Layer 0 has zero `rustc` and zero LLVM, eliminates single-prover, single-implementation, single-hash, and single-CPU trust, ships reproducible `x86_64` and `arm64` toolchain + CAS bundles on GitHub Releases, and lets any fresh clone hydrate and cold-verify the entire CAS with one command.
- [ ] **Unit.** Verify the clean-room checker passes the full positive and negative HOL-W conformance corpus (`tests/fixtures/hol_conformance.tsv`) and `ChkISA` opcode corpus, verify CompCert builds reproduce deterministic `v2:sha512+sha3_512` binary digests, and verify `wrela cas fetch` rejects a 1-byte tampered `.tar.zst` or mismatched manifest digest while passing `--verify-genesis` on a valid archive.
- [ ] **Live.** Run `scripts/verify-kseed-release.sh` on a release proof bundle across x86_64 and ARM64 for both CompCert `core/seed/` and the clean-room checker, confirm all four cells print the exact same `v2:sha512+sha3_512` theorem digest and exit 0, test `wrela cas publish` + `wrela cas fetch --verify-genesis` into a clean empty directory, and confirm Lean-free, Coq-free, and CompCert-free `scripts/check-arch-gate.sh --base main --full` stays green.
- [ ] **Perf.** Measure full 4-cell release verification wall time. Fail if a complete 4-cell release check exceeds 5 minutes wall time or if CompCert `ccomp` adds more than 40% overhead relative to `cc -O2` on `Poly34` replay.
- [ ] **Review gate.** Operator signs off on the verified compiler toolchain manifest, the clean-room audit summary, `.github/workflows/release.yml`, and the updated Layer 0 through Layer 4 documentation in `docs/tcb.md`.

---

## Intentionally deferred scope

- **Implementing additional target backends beyond Wasm (`specs/targets/{arm64,x86_64,webgpu,ptx}/`).** Deferred past Stage 4. PR-47 establishes the full `0x07` sequential and `DetParVm` data-parallel foundation (including SIMD strip-mining, multi-core slice merging, and GPU grid-stride proofs) so later target PRs only add flat ISA binding tables, untrusted lowering schedules, `ChkISA` target evaluators, and thin audited launchers without modifying `core/` or re-proving high-level theories.
- **Shared-memory threads, locks, and relaxed atomics inside the baseline VM.** Rejected. Structured data-parallel combinators (`par_map`, `par_reduce`, `par_scan`, `par_scatter_reduce`) preserve bit-exact determinism and data-race freedom across single-core Wasm, SIMD, multi-core CPUs, and GPUs without weak-memory axioms.
- **Maintaining a separate Aeneas-verified Rust Layer-1 kernel (`K_fast`) alongside Layer 0.** Rejected. Once Layer 0 combines the ~350-line HOL-W kernel with the ~250-line `ChkISA` VM in CompCert C99, native C99 plus O(1) `ChkISA` reflection is already fast enough for daily execution, making Rust Layer 1 and Aeneas redundant TCB surface that still trusted `rustc` and LLVM.
- **Putting a WebAssembly binary parser or structured-control VM inside Layer 0.** Rejected. Separating the 23-opcode 64-bit `ChkISA` checker VM (`core/seed/vm.c`) from target ISAs (`specs/targets/wasm/`) eliminates LEB128 parsing, Wasm section handling, label stacks, SIMD, and `lift_detvm_block` from Layer 0 while letting `K_wasm_eval` run as an ordinary archive checker.
- **CompCert AOT compilation of hot `ChkISA` checkers.** Deferred past Stage 4. If interpreter dispatch ever becomes a bottleneck on large checker workloads, any proved-sound `ChkISA` checker can be translated 1-to-1 into flat C99 (charging fuel once per basic block) and compiled with CompCert `ccomp -O2` to recover near-native speed with zero custom JIT TCB.
- **Lazy memoized Merkle-DAG term hashing (`v3` digest tag).** Deferred until profiling shows flat `hash_thm_concl` exceeds 5% of replay time or hits `MAX_CANON_BYTES` on large shared theorem DAGs. Versioned digest tags from PR-48 leave a clean opt-in migration path without altering proof semantics.
- **Symbolic names inside `.holb` or `ProofOp::RefThm`.** Rejected. Keeping `core/` strictly hash-addressed guarantees curated catalog names can never become a soundness boundary.
- **Two-scope naming for private local proof steps.** Deferred and unwanted. Local helper functions inside `archive/theories/src/*.rs` are internal implementation detail, not shared catalog entries.
- **Dense embedding similarity search over theorems.** Deferred until the curated catalog exceeds several thousand entries and exact tag, symbol, and keyword lookup stops finding relevant lemmas.

## What stays unproven

- Whether blind curators reading only `canonical_statement`, unfolded `Kernel::const_def` terms, and direct `used_thms` statements produce accurate names for complex multi-layer proofs (such as `ChkISA` loop invariants) without a canonical proof-sketch summary.
- Whether `K_wasm_eval` running on the 23-opcode 64-bit `ChkISA` VM executes large `.wrela` test traces fast enough during daily development without CompCert AOT compilation or a specialized symbolic translation-validation checker for hot workloads.
- Whether fidelity of `specs/targets/{wasm,arm64,x86_64,webgpu}/` and `specs/contracts/*.wrela` to external silicon and human intent holds without continuous differential conformance testing and human review (mathematically unprovable by any proof assistant).
