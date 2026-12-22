# Wrela trusted computing base

This reference is the sole trusted computing base (TCB) specification for Wrela. Following Stage 4 `PR-50` and `PR-50b`, Wrela has **one** Layer-0 proof and checker-VM kernel (`kernel/c99/`, `949/950` CompCert-compatible C99 logic LOC), bridged into Rust strictly through a thin zero-dependency IPC/CLI wrapper (`kernel/src/{lib,main,seed}.rs`), paired with a minimal human-audited Layer-2 specification surface (`specs/policy/{policy_laws.hol,launcher.c,hash_abi.h}`, `specs/contracts/*.{wrela,hol}`, and `specs/targets/`). The duplicated Rust Layer-1 verifier (`kernel/src/{cas,core,decisions,hol,holb,isa,pins,relation,sha256,wasm,wasm_axioms}.rs`), `verification/core_aeneas/`, `specs/bridges/`, and legacy ~15,200-LOC Rust `specs/policy/` crate are permanently retired.

A defect in any TCB component can cause Wrela to accept an invalid proof, miscompute a `ChkISA` checker execution, or activate an uncertified artifact. Components outside the TCB (`archive/`, `tools/`, `tests/`) cannot break soundness because `kernel/c99/` (`holw-seed`) verifies every theorem and checker before admission and `specs/contracts/*.hol` pins the canonical formulas humans audit (`tools/wrela_ir/` is outside the TCB).

## TCB layers

Wrela splits trust into four layers (Layer 1 is retired into Layer 0):

0. **Layer-0 sole reflective C99 kernel (`kernel/c99/`, locked in `docs/tcb.lock` under `# v2:sha512+sha3_512`).** Unified `949`-LOC (hard cap `<= 950`, excluding `hash.{h,c}`) CompCert-compatible C99 HOL-W `0x07` + 23-opcode 64-bit `ChkISA` VM reflective kernel (`holw-seed`), with zero dynamic allocation (`malloc`/`calloc`/`realloc`/`free` banned), zero WebAssembly code or axioms, and dual-family `v2:sha512+sha3_512` digests. Bridged into Rust via the thin zero-dependency `holw-core` crate (`kernel/Cargo.toml` + `kernel/src/{lib,main,seed}.rs`, `#![forbid(unsafe_code)]`, `KERNEL_ABI_VERSION = 2`, 0 non-test panic paths, locked by SHA-256 in `docs/tcb.lock`).
2. **Layer-2 declarative policy & contract boundary (`specs/policy/` and `specs/contracts/`, CODEOWNERS-locked under `/specs/`).**
   - `specs/policy/policy_laws.hol`: declarative conservative `0x07` `DefConst` laws defining `ActivateAuthorized(H_policy, H_contract, S_cur, S_new)` (fresh snapshot, monotonic hash chain, verified migration, rollout interval dominance `V_D_lower(installNow) > V_D_upper(continueCurrent)`, cumulative dyadic risk `<= budget`, zero governance-tamper flags, and deductive `RefThm` isolation).
   - `specs/policy/launcher.c` (`146/160` nbnc LOC) + `specs/policy/hash_abi.h` (`35/55` nbnc LOC): strict CompCert-compatible C99 dumb atomic pointer swapper that hashes the canonical `ActivateAuthorized(...)` goal, queries `holw-seed has-thm --cas <dir> <256hex> --defgraph <roots-hex> <pin>`, and atomically `fsync`s + renames the active pointer — performing zero policy arithmetic, zero AST inspection, and zero `malloc`.
   - `specs/contracts/*.wrela` + pinned `specs/contracts/*.hol`: every `.wrela` contract has a sibling `.hol` file ending with `(pin <256hex>)`, checked byte-for-byte against `tools/wrela_ir/` elaboration by `wrela explain --hol --check-pinned` and enforced mechanically by `scripts/check-core-gate.sh`.
3. **Layer-3 platform and toolchain TCB.** Compiles and runs `holw-seed`, `specs/policy/launcher.c`, and optional target launchers (CompCert `ccomp` in Stage 4 Milestone 3 `PR-52`, removing `rustc`/LLVM from Layer-0/Layer-2 binary TCB), OS filesystem durability (`fsync`), CPU hardware, and CI gate enforcement (`scripts/check-core-gate.sh`, `scripts/check-arch-gate.sh`, `.github/workflows/ci.yml`).
4. **Layer-4 optional native/external execution TCB (`specs/targets/`, CODEOWNERS-locked under `/specs/`).** Flat audited target binding tables (`specs/targets/wasm/{decode,validate,exec_wasm_op}.hol`, with placeholders for `arm64/`, `x86_64/`, and `webgpu/`) plus the temporary dumb host-effect syscall loop `specs/targets/wasm/effect_launcher.c` (`75/80` nbnc LOC, retired in Stage 6 `PR-63`). Zero Cargo dependencies from `specs/` onto `archive/` or `tools/` are allowed (`TEMPORARY_SPECS_ALLOWLIST = set()`).

## Layer 0: Sole CompCert-compatible C99 reflective kernel (`kernel/c99/`)

`kernel/c99/` implements the unified Layer-0 reflective kernel (`holw-seed`) in strict CompCert-compatible C99 (`-std=c99 -pedantic -Wall -Wextra -Werror -O2`), with flat integer-indexed state in caller-owned/static `CoreState`, zero dynamic memory allocation (`malloc`/`calloc`/`realloc`/`free` banned), zero pointer graphs, zero VLAs, zero `_Static_assert` (uses `typedef char sa_*[(cond)?1:-1];`), zero `__int128`, zero bitfields/unions/function pointers/recursion/`goto`/`float`/`double`/`restrict`/inline asm, and zero `<stdio.h>`/`<stdlib.h>` outside `main.c`.

### Logic LOC breakdown & dual-family lock (`docs/tcb.lock` `# v2:sha512+sha3_512`)

Non-blank, non-comment lines across the 5 logic files are hard-capped at `<= 950` by `scripts/check-core-gate.sh`; cryptographic primitives (`hash.h`, `hash.c`) and unit tests (`kernel/c99/tests/`) are excluded from the logic cap, while all 8 production source/build files are locked by plain untagged `SHA-512` + `SHA3-512` dual-family digests under `# v2:sha512+sha3_512` in `docs/tcb.lock` (independently verifiable with `sha512sum` and `openssl dgst -sha3-512`):

| File | Logic LOC | Counted in `<= 950` cap | Responsibility |
| --- | ---: | :---: | --- |
| `kernel/c99/core.h` | 90 | Yes | Flat integer-indexed `CoreState` arrays, capacities, `ERR_*` codes (`0..-13`), `VmOut`, `ALLOWED_AXIOMS = 7`, and C ABI declarations |
| `kernel/c99/hol.c` | 536 | Yes | `0x07` HOL-W kernel (`TY_BOOL`, `TY_FUN`, `TY_IND`; `CONST_EQ`, `CONST_CHOICE`; 14 `ProofOp`s `0..13`), LIFO hash-consing with 4-line rollback, `(fvar_id, ty)` identity, 3 epoch-stamped non-reentrant memo tables (`MAX_TC_STEPS = 262,144`), `defgraph_digest`, `PIN_REFLECT_DEFGRAPH`, iterative `ProgTree` + `soundness_template`, `core_c_register_checker` (with live operational non-vacuity witness execution), and `reflect_checker` |
| `kernel/c99/vm.c` | 85 | Yes | 23-opcode fixed-width 4-byte `ChkISA` VM (`0..22`: `CONST` MOVZ/MOVK lanes, ALU, `& 63u` shifts, LE loads/stores, `JZ`/`JMP`, `HALT 0|1|2`), 16x`u64` regs, 8 MiB flat memory, 4 MiB max envelope, read-only prefix `[0..ro_end)`, `mem_hi` zeroing before pack, overflow-safe bounds, exact `TRAP_*` sub-codes |
| `kernel/c99/ledger.c` | 150 | Yes | Zero-I/O interleaved `.holb`/`.chk`/`.reg` v2 decoders, streaming mid-stream `MAX_CANON_BYTES`-capped canonicalizer + `encode_pkg`, 272-byte `"LDG2"` records, `WRELA-V2-LEDGER\0` tip chain, transactional LIFO rollback, and AST/bytecode/ledger collision guards (`ERR_HASH_COLLISION = -8`) |
| `kernel/c99/main.c` | 88 | Yes | Thin CLI shell (`replay --cas D`, `has-thm --cas D <256hex> [--defgraph <roots-hex> <pin>]`, `serve` binary IPC framing) and v2 sharded CAS (`<D>/v2/<hex[0:2]>/<hex[2:128]>.<ext>`) with full 128-byte digest collision check |
| **Logic total** | **949** | **<= 950 PASS** | Enforced mechanically by `scripts/check-core-gate.sh` |
| `kernel/c99/hash.h` | 32 | Excluded | `Digest128` (`sha512[64] \|\| sha3_512[64]`) and `hv2_*` streaming API |
| `kernel/c99/hash.c` | 151 | Excluded | Pure zero-table FIPS 180-4 `SHA-512` + FIPS 202 `SHA3-512` + test-only `-DWRELA_TEST_WEAK_HASH` shim (banned in release builds) |
| `kernel/c99/Makefile` | — | Locked in `tcb.lock` | Atomic `tmp.$$` + `mv -f` build target `build/holw-seed` (`-std=c99 -pedantic -Wall -Wextra -Werror -O2`, zero test flags) + `make test` target |

### Thin Rust Layer-0 bridge (`kernel/Cargo.toml`, `kernel/src/{lib,main,seed}.rs`)

`holw-core` holds **zero** verifier or WebAssembly logic — only the thin IPC/CLI bridge locked by SHA-256 in `docs/tcb.lock` and verified by `scripts/check-core-gate.sh`:

- `kernel/Cargo.toml`: zero external dependencies, zero `build.rs`, zero proc-macros.
- `kernel/src/lib.rs`: `#![forbid(unsafe_code)]`, exports strictly `pub mod seed;` and `pub mod kernel` (`KERNEL_ABI_VERSION = 2`).
- `kernel/src/seed.rs`: `SeedCore` IPC client communicating with `kernel/c99/build/holw-seed serve` over 8-byte little-endian stdin/stdout framing plus `seed_binary_path()` (resolving `$HOLW_SEED_BIN` or building `kernel/c99/build/holw-seed` via `make -s -C kernel/c99`). Zero `unsafe`, zero non-test panic paths.
- `kernel/src/main.rs`: `#![forbid(unsafe_code)]`, thin zero-panic CLI wrapper forwarding args directly to `holw-seed` and propagating its exit code.

### Layer-0 trusted foundation & reflection pin

- **Logical foundation (`ALLOWED_AXIOMS = 0x07`):** Only the three classical HOL axioms (`AX_ETA = 1`, `AX_CHOICE = 2`, `AX_INFINITY = 4`), built-in types `{TY_BOOL=0, TY_FUN=1, TY_IND=2}`, built-in constants `{CONST_EQ=0, CONST_CHOICE=1}`, and 14 `ProofOp`s (`0..13`: `Refl`, `Trans`, `MkComb`, `Abs`, `Beta`, `Assume`, `EqMp`, `DeductAntisym`, `InstType`, `InstTerm`, `DefConst`, `DefType`, `FoundationalAxiom`, `RefThm`). Zero WebAssembly axioms (`WASM_EVAL_REFL`, `WASM_SMALL_STEP`, `WASM_BYTECODE_BRIDGE`, `WasmAxiomKind`), zero Wasm interpreters, and zero lifters exist anywhere in `kernel/`.
- **Reflective `ChkISA` checkers (`.reg` / `.chk`):** `core_c_register_checker` verifies all 25 reflection root constants against `PIN_REFLECT_DEFGRAPH[128]` (`-DWRELA_TEST_CUSTOM_PIN` is test-only and banned from release builds by `scripts/check-core-gate.sh`), checks exact hash-consed `TermId` equality against `soundness_template(code)`, and executes a real kernel-packed witness envelope via `vm_run` to `VM_ACCEPT` (blocking vacuous or always-rejecting checkers). Certified `ChkISA` checkers (`K_wasm_eval`, `K_policy`, `K_1` Poly34, `K_2` Horner) are compiled and proved unconditionally from `0x07` via `CheckerForge` (`archive/compilers/checker_forge/`) with `conditional_bridges=0`.

### Core invariants enforced by `scripts/check-core-gate.sh`

1. **Exact file inventories & lockfile parity:** `kernel/src/` contains strictly `["kernel/src/lib.rs", "kernel/src/main.rs", "kernel/src/seed.rs"]` (SHA-256 locked in `docs/tcb.lock`); `kernel/c99/` contains strictly the 7 `.c`/`.h` files plus `Makefile` (`v2:sha512+sha3_512` locked in `docs/tcb.lock`).
2. **Retired legacy paths stay deleted:** `verification/core_aeneas`, `specs/bridges`, `specs/policy/Cargo.toml`, and `specs/policy/src` must not exist; zero occurrences of `WASM_EVAL_REFL`, `WASM_SMALL_STEP`, `WASM_BYTECODE_BRIDGE`, or `WasmAxiomKind` may appear anywhere in `kernel/`.
3. **Hard C99 LOC caps & strictness:** `kernel/c99/` logic `<= 950` LOC (`949/950`), `specs/policy/launcher.c <= 160` nbnc LOC (`146/160`), `specs/policy/hash_abi.h <= 55` nbnc LOC (`35/55`), and `specs/targets/wasm/effect_launcher.c <= 80` nbnc LOC (`75/80`, guarded when deleted in Stage 6 `PR-63`). Zero dynamic allocation or banned C99 constructs in `kernel/c99/`.
4. **Pinned `.hol` coverage:** every `specs/contracts/*.wrela` must have a sibling `specs/contracts/<stem>.hol` ending with a valid `(pin <256hex>)`.
5. **Rust bridge hygiene:** `#![forbid(unsafe_code)]`, zero `unsafe` tokens, zero Cargo deps, zero `build.rs`, zero non-test panic paths, zero escape-hatch visibility, and full `.github/CODEOWNERS` coverage.

## Layer 2 & Layer 4: Minimal human-audited specifications (`specs/`)

`specs/` holds strictly unprovable external-reality and human-intent specifications across three folders (`specs/targets/`, `specs/policy/`, `specs/contracts/`), with **zero** Rust Cargo crates and **zero** dependencies on `archive/` or `tools/`:

| Component | Location | Cap / Verification | Trust responsibility |
| --- | --- | --- | --- |
| Declarative policy laws | `specs/policy/policy_laws.hol` | Conservative `0x07` `DefConst` | Defines `ActivateAuthorized(H_policy, H_contract, S_cur, S_new)` covering snapshot freshness, monotonic hash chain, verified migration, rollout interval dominance, dyadic risk budget, zero tamper flags, and deductive `RefThm` isolation. |
| Atomic pointer launcher | `specs/policy/launcher.c`, `specs/policy/hash_abi.h` | `146/160`, `35/55` nbnc LOC (`check-core-gate.sh`) | Strict CompCert-compatible C99; encodes canonical `ActivateAuthorized(...)`, hashes with `v2:sha512+sha3_512`, queries `holw-seed has-thm`, and atomically `fsync`s + renames the active pointer. |
| Declarative contracts & pins | `specs/contracts/*.wrela` + `specs/contracts/*.hol` | 1-to-1 `(pin <256hex>)` in `check-core-gate.sh` + `wrela explain --hol --check-pinned` | Human-audited machine intent specifications paired with canonical `0x07` pinned formulas and non-vacuity witness/counterexample suites (`tools/wrela_ir/tests/specs_contracts_sanity.rs`). |
| Target ISA tables & effect loop | `specs/targets/wasm/{decode,validate,exec_wasm_op}.hol`, `effect_launcher.c` | `effect_launcher.c` `75/80` nbnc LOC (`check-core-gate.sh`) | Flat audited target semantics over `0x07` math plus dumb bounded host-effect syscall loop (`WAL_APPEND`, `WAL_FSYNC`, `RENDER_PRESENT`). |

The launcher pins the transitive definitions of `ActivateAuthorized`, the three byte-list constructors and all sixteen nibble constants. The seed compares the definition digest and the theorem in the **same replay**: an alternative ledger defining authorization as true can contain the same theorem digest. The seed still uses the original fixed 25 roots for checker registration. The operator must supply the trusted seed binary, policy and contract identifiers, and a protected pointer directory. The pointer contains the hex-encoded new state, not an unrelated deployment path. An exclusive temporary file serializes writers; before replacing an existing pointer the launcher requires its full contents to equal the authorized current state. A stale temporary file blocks activation until operator recovery.

## Explicitly outside the TCB

All proof producers, compilers, search engines, policy proof generators, and host CLI tools are 100% untrusted:

- `archive/sdk/holw_sdk/` (read-only term/proof-construction builders and legacy DetWasm helpers; zero logical authority),
- `archive/compilers/checker_forge/` (`CheckIR -> ChkISA` compiler and soundness proof synthesizer),
- `archive/policy/` (imperative `ExactBigUint`/`DyadicRisk`, obligation/rollout proof production, and `K_policy` checker generation),
- `archive/theories/`, `archive/checkers/`, `archive/provers/`, `archive/optimizers/`, `archive/discovery/`, `archive/experiment/`, `archive/submit/`, `archive/catalog/`,
- `tools/wrela_ir/` (elaboration verified byte-for-byte against pinned `specs/contracts/*.hol` via `wrela explain --hol --check-pinned`), `tools/wrela_lower/`, `tools/wrela_cli/`, `tools/spec_compiler/`,
- PR-33 multi-silicon calibration runs outside the verification loop. `.github/workflows/cost-calibration.yml` and `scripts/calibrate-gcp-batch.sh` use keyless Workload Identity Federation and ephemeral GCP Spot workers (`c3-standard-4`, `c3d-standard-4`, `c4a-standard-4`, `n1-standard-4`). Measurements inform cost estimates only. Replaying a ledger never needs cloud credentials or a network connection.

## Historical retirement ledger (PR-24, PR-50, PR-50b)

- **PR-24 (Lean metatheory retirement):** Retired `metatheory/` and historical `docs/trust-gap.md` (preserved at git revision `8522080`). `MachineRefinement` (28 theorems) and `GodelSwitch` (23 theorems) were ported to conservative `.holb` theories (`archive/theories/src/{simulation,seats,godel_switch}.rs`); 5,302+ SHA-256-locked conformance fixtures remain in `tests/fixtures/`.
- **PR-50 (Rust Layer-1 verifier, `specs/bridges/`, and `verification/core_aeneas/` retirement):** Deleted the duplicated ~7,500-LOC Rust Layer-1 verifier (`kernel/src/{cas,core,decisions,hol,holb,isa,pins,relation,sha256,wasm,wasm_axioms}.rs` and legacy `core/tests/`), deleted `verification/core_aeneas/` (retiring Charon/Aeneas), and deleted `specs/bridges/`. All former `WASM_SMALL_STEP` and `WASM_BYTECODE_BRIDGE` laws are now proved as ordinary `0x07` theorems in `archive/theories/src/detwasm_laws.rs` and checked by `ChkISA` `K_wasm_eval` inside Layer-0 `kernel/c99/`. Offline dual-prover verification of `kernel/c99/` (`verification/seed_proofs/{coq,lean4}` over CompCert Clight and Lean 4) lands in Stage 4 `PR-51` and never enters Cargo, runtime, or daily tests.
- **PR-50b (Rust `specs/policy/` retirement):** Deleted the ~15,200-LOC unverified Rust `specs/policy/{Cargo.toml,src/}` crate, moved imperative proof construction to untrusted `archive/policy/` + `ChkISA` `K_policy`, replaced Layer-2 activation with `specs/policy/{policy_laws.hol,launcher.c,hash_abi.h}`, pinned `specs/contracts/*.hol` formulas (`wrela explain --hol --check-pinned`), and dropped `TEMPORARY_SPECS_ALLOWLIST` in `scripts/check-arch-gate.sh` to `set()` (`0` allowed `specs/ -> archive/|tools/` Cargo edges).

## Stage 4 Epistemic Separation & Disjoint Write Zones (PR-42, PR-43, PR-46c, PR-50, PR-50b)

| Write zone | Allowed paths | Blocked paths | Purpose |
| --- | --- | --- | --- |
| `kernel` | `kernel/`, `docs/tcb.md`, `docs/tcb.lock`, `rust-toolchain.toml`, `AGENTS.md`, `.agents/`, `.githooks/`, `.github/CODEOWNERS`, `.github/workflows/`, `scripts/check-core-gate.sh`, `scripts/check-scope-isolation.sh`, `scripts/test-scope-isolation.sh`, `scripts/check-arch-gate.sh`, `scripts/test-arch-gate.sh`, `scripts/merge-to-main.sh`, `scripts/verify-kseed-release.sh`, `verification/` | `specs/`, `archive/`, `tools/` | Isolate immutable Layer-0 C99 kernel, thin Rust bridge, architectural enforcement hooks/CI gates, agent governance rules, and offline verification proofs |
| `specs` | `specs/` | `kernel/`, `docs/tcb.lock`, `archive/`, `tools/`, `verification/`, `AGENTS.md`, `.agents/`, `.githooks/` | Isolate human-audited ISA tables, declarative policy laws + C99 launchers, and `.wrela`/`.hol` contracts |
| `archive-proofs` | `archive/` (excluding `archive/catalog/curated/`), `tools/`, `tests/`, non-kernel `scripts/` | `kernel/`, `docs/tcb.lock`, `specs/`, `archive/catalog/curated/`, `verification/`, `AGENTS.md`, `.agents/`, `.githooks/` | Isolate untrusted provers, `CheckerForge`, optimizers, discovery, `ChkISA` checkers, and mechanical catalog rows |
| `catalog-curation` | `archive/catalog/curated/` | `kernel/`, `docs/tcb.lock`, `specs/`, `verification/`, `Cargo.toml`, `Cargo.lock`, `AGENTS.md`, `.agents/`, `.githooks/`, all non-curated `archive/` and `tools/` paths | Enforce blind semantic naming strictly over pre-existing `thm_hash` rows from `<base-ref>:archive/catalog/mechanical.jsonl` with unique active `canonical_name` |

- **Neutral paths.** Non-TCB documentation under `docs/` (excluding `docs/tcb.md` and `docs/tcb.lock`), `LICENSE`, `.gitignore`, `README.md`, and workspace manifests (`Cargo.toml`, `Cargo.lock` — explicitly forbidden in `catalog-curation`) may appear alone or alongside one active zone without unlocking a second zone. `AGENTS.md`, `.agents/`, `.githooks/`, and `rust-toolchain.toml` are strictly `kernel` (never `neutral`). Unclassified paths fail closed.
- **Additive-first cross-zone API migration.** Whenever a `kernel` or `specs` PR changes a public interface called by `archive/` or `tools/`, it lands in three single-zone steps: (1) add the new API alongside the legacy signature, (2) migrate callers in `archive-proofs`, and (3) remove the deprecated signature in a follow-up `kernel` or `specs` PR.

## Unified Architecture Gate, Local Git Hooks & Remote Ruleset Runbook

Wrela's repository invariants are enforced identically across local development, local `main` merges, and GitHub CI (`push` and `pull_request`):

1. **Unified architecture gate (`scripts/check-arch-gate.sh [--base <ref>] [--head <ref>] [--fast | --full] [--stamp-tree]`):**
   - **(a) Core gate:** runs `./scripts/check-core-gate.sh` (sole Layer-0 `kernel/c99/` `v2:sha512+sha3_512` lock, `949/950` logic LOC, `0x07` axioms, thin Rust bridge SHA-256 lock and exact 3-file inventory, retired-path bans, PR-50b C99 launcher caps, 1-to-1 pinned `.hol` contract coverage, and `.github/CODEOWNERS`).
   - **(b) Per-commit write-zone isolation:** audits every non-merge commit `c` in `<base>..<head>` individually against its parent (`./scripts/check-scope-isolation.sh --base c^1 --head c`) plus combined-diff single-zone checks on merge commits.
   - **(c) `cargo metadata` zone dependency DAG:** enforces `0` dependencies on `kernel/` (`holw-core`) and `0` dependencies from `specs/` onto `archive/` or `tools/` (`TEMPORARY_SPECS_ALLOWLIST = set()`).
   - **(d) Zero committed Category-3b scratch & proof-assistant subprocess ban:** rejects `conjectures.jsonl`, unverified `.holb`/`.wchk` blobs outside fixtures, temporary `cas/` (outside `archive/cas/manifest.json`), `target/`, `decision.tsv`, `ledger.jsonl`/`scores.jsonl` outside fixtures, and `*.tmp`/`*.swp`/`*.bak`, and rejects `Command::new("(lean|lake|elan|coqc|ccomp|clightgen|charon|aeneas)")` across `kernel/`, `specs/`, `archive/`, and `tools/`.
   - **(e) `--full` mode:** scrubs `lean`, `lake`, `elan`, `coqc`, `ccomp`, `clightgen`, `charon`, and `aeneas` from `PATH`, then runs `wrela catalog validate --catalog archive/catalog`, `cargo clippy --offline --locked --workspace --all-targets -- -D warnings`, and `cargo test --offline --locked --release --workspace`.
   - **(f) `--stamp-tree`:** requires `--full` and a clean working tree/index matching `<head>^{tree}` 1-to-1; atomically writes `<git-common-dir>/wrela-gate-pass/<tree-oid>`.

2. **Versioned local Git hooks (`.githooks/`) & `scripts/merge-to-main.sh`:**
   Activate once per local clone with `git config core.hooksPath .githooks`:
   - `.githooks/pre-commit`: fast staged check enforcing `check-scope-isolation.sh --staged`, rejecting staged 3b scratch, and verifying staged `kernel/` blobs against staged `docs/tcb.lock` + `check-core-gate.sh`.
   - `.githooks/pre-merge-commit` & `.githooks/reference-transaction`: enforce verified `<git-common-dir>/wrela-gate-pass/<tree-oid>` receipts on all `refs/heads/main` updates (blocking unverified `--ff-only`, direct commits on `main`, and unverified `git reset`).
   - `.githooks/pre-push`: verifies local `main` receipt before push.
   - `scripts/merge-to-main.sh <branch>`: requires a clean tree and `main` as an ancestor of `<branch>`, runs `scripts/check-arch-gate.sh --base main --full --stamp-tree`, and merges `--no-ff`.

3. **CI & `CODEOWNERS` governance:**
   - `.github/CODEOWNERS` assigns `@rywible` to `/core/`, `/specs/`, `/AGENTS.md`, `/.agents/`, `/.githooks/`, `/scripts/check-core-gate.sh`, `/scripts/check-scope-isolation.sh`, `/scripts/test-scope-isolation.sh`, `/scripts/check-arch-gate.sh`, `/scripts/test-arch-gate.sh`, `/scripts/merge-to-main.sh`, `/docs/tcb.lock`, `/docs/tcb.md`, `/.github/workflows/`, and `/.github/CODEOWNERS`.
   - `.github/workflows/ci.yml` runs `test-scope-isolation.sh`, `test-arch-gate.sh`, and `scripts/check-arch-gate.sh --base ... --full` on both `pull_request` and `push`.

### GitHub Repository Ruleset activation script (`refs/heads/main`)

When ready to lock `refs/heads/main` remotely, run as `@rywible`:

```sh
gh api \
  --method POST \
  -H "Accept: application/vnd.github+json" \
  -H "X-GitHub-Api-Version: 2022-11-28" \
  /repos/rywible/wrela-next-next-next/rulesets \
  --input - <<'JSON'
{
  "name": "Protect main (TCB & architecture gate)",
  "target": "branch",
  "enforcement": "active",
  "bypass_actors": [],
  "conditions": {
    "ref_name": {
      "include": ["refs/heads/main"],
      "exclude": []
    }
  },
  "rules": [
    { "type": "deletion" },
    { "type": "non_fast_forward" },
    {
      "type": "pull_request",
      "parameters": {
        "required_approving_review_count": 0,
        "dismiss_stale_reviews_on_push": true,
        "require_code_owner_review": true,
        "require_last_push_approval": true,
        "required_review_thread_resolution": false
      }
    },
    {
      "type": "required_status_checks",
      "parameters": {
        "strict_required_status_checks_policy": true,
        "required_status_checks": [
          { "context": "CI / check-and-test" }
        ]
      }
    }
  ]
}
JSON
```

### Post-bootstrap operator bot-account identity-isolation runbook

1. Create a non-admin bot account (e.g. `rywible-agent`) with **Write** permission only.
2. Isolate autonomous coding agents in a Linux user/container/VM holding zero `@rywible` keys or tokens.
3. Authenticate `gh` and Git in the coding environment strictly with the bot token (contents + PRs only).
4. Keep `@rywible` browser-only behind hardware passkey / 2FA for reviewing and approving `CODEOWNERS`-guarded PRs.
5. With the Ruleset active (`bypass_actors: []`, `require_code_owner_review: true`), `archive/`-only PRs auto-merge once CI is green while any edit to `/core/`, `/specs/`, governance scripts, or `.github/` hard-blocks server-side until `@rywible` approves.
