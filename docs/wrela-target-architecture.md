# Wrela target architecture (post-Stage 4 and Stage 5)

This document defines the unified target architecture for Wrela across Stage 4 ([wrela-stage4-trust-architecture-plan.md](wrela-stage4-trust-architecture-plan.md)), Stage 5 ([wrela-stage5-self-hosted-compiler-plan.md](wrela-stage5-self-hosted-compiler-plan.md)), Stage 6 ([wrela-stage6-native-targets-plan.md](wrela-stage6-native-targets-plan.md)), and Stage 7 ([wrela-stage7-challenge-ladder-plan.md](wrela-stage7-challenge-ladder-plan.md), executing the 14-pillar RSI benchmark suite in [wrela-challenge-ladder.md](wrela-challenge-ladder.md)). It supersedes the earlier two-tier Rust Layer-1 design in [wrela-self-improving-architecture.md](wrela-self-improving-architecture.md) and records the exact trust boundary between the Layer-0 kernel, minimal audited specifications, untrusted archive producers, and the self-hosted composite compiler.

## Design principles

1. **One tiny formally verified kernel.** Collapse Layer 0 and Layer 1 into one ~800-line strict C99 kernel (`core/seed/`) verified in Coq (CompCert Clight) and Lean 4 and compiled with CompCert `ccomp` to x86_64 and ARM64. Zero `rustc`, zero LLVM, zero Aeneas, zero WebAssembly parsing, and zero rollout utility checks remain in Layer 0.
2. **Decouple the checker VM from target ISAs.** Layer 0 executes a fixed-width 23-opcode 64-bit register VM (`ChkISA`) built exclusively to run proved-sound proof checkers. Target ISAs (`DetWasm`, ARM64, x86_64, WebGPU, NVIDIA PTX) live outside `core/` as flat conservative `DefConst` binding tables in `specs/targets/<isa>/` over shared `0x07` math.
3. **Every new checker is a theorem.** Adding a faster checker (`K_wasm_eval`, `K_1`, `K_2`, `K_policy`, LRAT, Gröbner) never changes `core/` and never requires a host `if/else` dispatcher. Each checker is a `ChkISA` program proved sound once against `vm_run_spec` and registered by content hash (`checker_hash`) in `core/seed/`.
4. **Shrink `specs/` to genuinely unprovable boundaries.** Keep only external hardware/runtime binding tables (`specs/targets/`), ~150 lines of declarative `0x07` activation laws plus a ~100-line dumb C99 atomic pointer launcher (`specs/policy/`), and declarative `.wrela` contracts pinned to canonical `0x07` HOL-W formulas (`specs/contracts/`). Ban all Cargo dependencies from `specs/` onto `archive/`.
5. **Self-host the compiler and eliminate free-form unverified code.** Define `WrelaCompiler` as four `part`s (`lex_parse`, `check`, `search`, `mine`) with distinct contract strengths, driven by a CODEOWNERS-locked ~150-line dumb OS CLI effect shell (`tools/wrela_shell/`). Once `WrelaCompiler` reaches `stage1 == stage2`, delete all hand-written Rust compiler and archive glue so zero executable unverified code remains editable by RSI agents. Skip genesis replay during daily commands while retaining cold genesis replay and `stage1 == stage2` fixed-point checks for releases.

## Four epistemic tiers

Separate **trust** (TCB vs. non-TCB) from **logical authority** (verified by `core/seed/` vs. unverified). Every artifact in Wrela sits in one of four tiers, and membership in Category 3a is enforced mechanically by `core/seed/`'s CAS ledger rather than by directory name.

| Tier | Where it lives | Size target (post-Stage 5) | Trust and logical authority | Assurance method |
| --- | --- | --- | --- | --- |
| **Category 1: Trusted, formally verified** | `core/seed/` (`docs/tcb.lock`) | ~800 LOC C99 logic + ~200 LOC FIPS `hash.c` | Sole Layer-0 TCB | Coq (CompCert Clight) + Lean 4 (`0 sorry`, `0 Admitted`), CompCert `ccomp` x86_64/ARM64, 4-cell clean-room dual-CPU replay |
| **Category 2: Trusted, human-audited (frozen to RSI agents)** | `specs/{targets,policy,contracts}/`, frozen `tools/wrela_shell/`, frozen `stage0` seed | ~750 LOC total (~150 LOC `0x07` policy laws, ~100 LOC C99 `launcher.c`, ~300 to 500 LOC per target table, ~50 LOC effect launcher, ~300 LOC contracts, ~150 LOC CLI shell) | External-reality and human-intent boundary; CODEOWNERS-locked | Human audit, CODEOWNERS, disjoint write-zone CI gate, official W3C `.wast` conformance, 10k 4-engine differential fuzzing, non-vacuity and counterexample tests, LOC caps in `check-core-gate.sh` |
| **Category 3a: Untrusted, kernel-verified** | `core/seed/` CAS ledger (`thm_hash`, `checker_registry[]`, certified `WrelaCompiler` `part` binaries, `ActivateAuthorized` proofs) + `archive/catalog/mechanical.jsonl` | Unbounded (content-addressed in CAS) | **Zero TCB**, **full logical authority** (`RefThm`, `ReflectChecker`, `launcher.c` activation) | Every byte is admitted and replayable from genesis by `core/seed/` (`conditional_bridges=0`); active `WrelaCompiler` `part`s (`lex_parse`, `check`, `search`, `mine`) are verified against `specs/contracts/wrela_compiler.hol` |
| **Category 3b: Untrusted, unverified** | Ephemeral gitignored runtime scratch (`Proposal`s, `Conjecture`s, prototype checkers, candidate weights) + `archive/catalog/curated/` | Zero committed executable code post-Stage 5; only blind-curated JSON cards in Git | **Zero TCB**, **zero logical authority** (cannot enter `RefThm`, `checker_registry[]`, or `launcher.c`) | One-way promotion valve: ephemeral 3b guesses can enter 3a only by passing `core/seed/`; `archive/catalog/curated/` is isolated in its own blind `catalog-curation` write zone and never read by `core/seed/` |
| **Offline audit proofs** | `verification/seed_proofs/` | Offline only (zero runtime/CI test dependency) | Verifies Category 1 offline | Offline `verify.sh` checking zero `sorry`/`Admitted`/custom axioms and zero source drift |

The **only** promotion bridge from Category 3b into Category 3a is `core/seed/` (`CoreAdmit` and `CoreRegisterChecker`). Never represent 3a versus 3b as two source folders (such as `archive/verified/` vs. `archive/unverified/`), because a folder name drifts on the first edit; derive 3a strictly from `core/seed/` CAS admission.

### Structural repository enforcement

Repository architecture invariants are enforced through one unified gate script (`scripts/check-arch-gate.sh`, added in Stage 4 `PR-46c` and tightened in `PR-50b`, `PR-52`, and Stage 5 `PR-59`) running across three layers:

1. **Unified gate (`scripts/check-arch-gate.sh`):** verifies `docs/tcb.lock` and kernel invariants (`scripts/check-core-gate.sh`), per-commit disjoint write-zone isolation across `<base>..HEAD` (including locking `AGENTS.md`, `.agents/`, `.githooks/`, and gate scripts inside the `kernel` zone), zero-dependency `cargo metadata` DAG checks (`core/` has 0 deps; `specs/` has 0 deps on `archive/` or `tools/` from `PR-50b` onward), hard LOC caps on minimal TCB and glue files, zero committed 3b scratch artifacts, `wrela catalog validate`, `clippy -D warnings`, and clean-`PATH` workspace tests with proof-assistant binaries hidden.
2. **Local merge guardrails (`.githooks/` + `scripts/merge-to-main.sh`):** versioned Git hooks wired via `git config core.hooksPath .githooks` block mixed-zone commits (`pre-commit`), run `--full` checks on merges (`pre-merge-commit` and `pre-push`), and use `.githooks/reference-transaction` (`prepared` phase on `refs/heads/main`) to require a fresh verified tree receipt so even `--ff-only` merges or direct commits on `main` abort if unverified.
3. **Unbypassable remote boundary (GitHub Rulesets + separate agent bot identity):** local Git hooks stop accidental drift and guide compliant agents, but any agent holding your personal repo-owner token or sharing your OS user can bypass local hooks and admin Rulesets. To enforce a hard server-side boundary during unattended RSI runs, separate identities: give coding agents a dedicated non-admin `Write`-only GitHub bot account (for example, `rywible-agent`, ideally isolated in a separate Linux user, container, or dev VM with zero personal credentials), keep the human owner (`@rywible`, 2FA/passkey) browser-only, and enforce a GitHub Repository Ruleset on `refs/heads/main` (zero bypass list, no direct pushes or force-pushes, required `CI / check-and-test` running `scripts/check-arch-gate.sh --full`, and `pull_request` with `required_approving_review_count: 0`, `require_code_owner_review: true`, `dismiss_stale_reviews_on_push: true`, `require_last_push_approval: true`). Under this ruleset, `archive/`-only PRs auto-merge as soon as CI passes while any edit to `/core/`, `/specs/`, `AGENTS.md`, `.agents/`, `.githooks/`, or CI hard-blocks on `@rywible` approval.

```text
core/seed/                # Category 1: Sole Layer-0 TCB (docs/tcb.lock)
  ├── hol.c (~350 LOC)    # 10 HOL-W rules, DefConst, witnessed DefType, 0x07 axioms, RefThm, ReflectChecker
  ├── vm.c (~250 LOC)     # 23-opcode fixed-width 64-bit register ChkISA VM, flat bounded memory, fuel
  ├── ledger.c (~150 LOC) # Binary .holb/.chk v2 codec, DoS caps, checker_registry[], collision guards
  └── hash.c (~200 LOC)   # Pure zero-table FIPS 180-4 SHA-512 + FIPS 202 SHA3-512 (v2:sha512+sha3_512)

specs/                    # Category 2: Bare-minimum unprovable boundaries (CODEOWNERS-locked, zero archive/ deps)
  ├── targets/            # Flat ISA binding tables over 0x07 + dumb ~50 LOC syscall effect launchers
  │   ├── wasm/           # decode_wasm, validate_wasm, exec_wasm_op + W3C .wast + effect_launcher.c
  │   └── {arm64,x86_64,webgpu,ptx}/  # Opt-in future pay-per-target tables & launchers
  ├── clouds/             # Flat declarative cloud VM/disk/region/pricing tables (Stage 7: aws, gcp, hetzner, baremetal; 3 dumb primitives only)
  ├── policy/             # policy_laws.hol (~150 LOC 0x07 ActivateAuthorized) + launcher.c (~100 LOC C99)
  └── contracts/          # Declarative .wrela contracts + pinned .hol formulas + SafeDefaultsV1 (defaults.hol) + monotonic project_defaults.wrela + ~30-template cnl_grammar.hol

tools/wrela_shell/        # Category 2 (frozen <= 200 LOC dumb OS CLI effect runner, CODEOWNERS-locked)

archive/                  # Category 3a artifacts (verified by core/seed/) + blind-curated 3b catalog cards
  ├── cas/                # Category 3a: admitted 0x07 theorems, ChkISA checkers (K_wasm_eval, K_1, K_2, K_policy), certified WrelaCompiler parts
  ├── catalog/
  │   ├── mechanical.jsonl  # Category 3a: regenerated purely from core/seed/ replay
  │   └── curated/          # Category 3b: ONLY committed 3b files post-Stage 5 (blind-curated prose, zero logical authority)
  └── compilers/wrela_self/ # Source of the active certified WrelaCompiler parts (every merge must pass core/seed/ + stage1 == stage2)
                          # All unproved conjectures, prototype checkers, and search traces stay ephemeral and gitignored (never committed).

verification/
  └── seed_proofs/        # Offline Coq (CompCert Clight) + Lean 4 proofs + clean-room second checker
```

## Layer 0: unified reflective kernel (`core/seed/`)

### Fixed-width 64-bit `ChkISA` (`vm.c`)

`vm.c` executes deterministic checker programs with zero parsing overhead.

```c
	typedef struct {
		uint8_t op;
		uint8_t dst;
		uint8_t a;
		uint8_t b;
	} Instr;

	typedef struct {
		uint64_t regs[16];
		uint32_t pc;
		uint64_t fuel_left;
		uint8_t *mem;       /* [claim_hash(64) | claim_len(4) | cert_len(4) | claim | cert | scratch] */
		uint32_t mem_len;
	} VmState;

	typedef enum {
		VM_REJECT = 0,
		VM_ACCEPT = 1,
		VM_FALLBACK = 2,
		VM_TRAP = 3,
		VM_OOF = 4
	} VmResult;

	VmResult vm_run(const Instr *prog, uint32_t prog_len, VmState *st);
```

The 23 opcodes are `CONST`, `MOV`, `ADD`, `SUB`, `MUL`, `DIVU`, `MODU`, `AND`, `OR`, `XOR`, `SHL`, `SHRU`, `EQ`, `LTU`, `LOAD8`, `LOAD32`, `LOAD64`, `STORE8`, `STORE32`, `STORE64`, `JZ`, `JMP`, and `HALT`. Native 64-bit registers match x86_64 and ARM64 word width so checkers avoid 4x multi-word emulation overhead on 64-bit arithmetic, pointers, and hashing. Every instruction charges fuel before execution and checks memory bounds before any load or store.

### Single reflection rule and why two hashes stay pinned (`hol.c`)

`hol.c` implements the 10 primitive HOL-W inference rules, conservative `DefConst`, witnessed `DefType`, the `0x07` foundational axioms (`HOL_ETA`, `HOL_CHOICE`, `HOL_INFINITY`), `RefThm`, and one reflection rule `ReflectChecker(checker_hash, claim, cert, fuel)`. All types, terms, constants, and theorems live in flat integer-indexed arrays with zero `malloc` or pointer graphs inside `hol.c` so CompCert Clight proofs stay alias-free.

To register a checker `K_i` in `checker_registry[]`, the archive admits one closed `0x07` theorem directly over `K_i`'s literal instruction bytes:

```text
	forall pi phi f. vm_run_spec(K_i_bytes, pack(pi, phi), f) = ACCEPT ==> Prov_HOLW(phi)
```

paired with a concrete non-vacuity accept witness over a valid packed envelope.

Two mathematical constraints explain why reflection cannot collapse below this exact seam:

1. **Unquoting `Prov_HOLW(phi)` into `⊢ phi`.** By Löb's Theorem and Gödel's Second Incompleteness Theorem, consistent HOL-W cannot prove its own global reflection principle `forall phi. Prov_HOLW(phi) ==> phi`, because setting `phi = FALSE` would prove `Con(HOL-W)` inside HOL-W. `ReflectChecker` therefore stays in `hol.c` and is proved sound externally in Coq and Lean 4.
2. **Linking `vm.c` to `vm_run_spec`.** HOL-W cannot observe physical CPU execution directly. `hol.c` pins the `v2:sha512+sha3_512` definition-graph closure hashes of `Prov_HOLW` and `vm_run_spec` (both constructed as ordinary `0x07` `DefConst` definitions in `archive/theories/`), and `verification/seed_proofs/` proves in Coq (CompCert Clight) and Lean 4 that `C_PROV_HOLW` preserves HOL validity, `vm.c` refines `vm_run_spec`, and `hol.c` never admits `FALSE`.

Because `hol.c` checks cryptographic closure hashes rather than file paths, `specs/bridges/` is unnecessary once Stage 4 `PR-50` retires Rust Layer 1.

### Content-addressed checker registry and crypto agility (`ledger.c`, `hash.c`)

`ledger.c` maintains `checker_registry[]` keyed by `checker_hash` (128-byte `v2:sha512+sha3_512` digest of the `ChkISA` bytecode). Keeping a registry instead of one mutable active-checker slot delivers three guarantees:

- Adding a new checker (`K_lrat`, `K_grobner`, `K_ring_v2`) requires proving only the new checker sound, never re-proving `K_wasm_eval` or `K_policy`.
- Concurrent search agents register independent `checker_hash` entries with zero merge conflicts.
- Historical ledger entries replay cleanly from genesis against the exact `checker_hash` that verified them.

Every hash lookup in `ledger.c` enforces exact byte and AST equality on digest matches, returning `ERR_HASH_COLLISION` on any discrepancy. Breaking either SHA-2 or SHA-3 still leaves 256-bit collision resistance from the unrelated hash family.

## Minimal `specs/` boundary and verified Layer-2 activation

After `PR-50b`, every file under `specs/` represents an irreducible external-reality or human-intent boundary with zero dependencies on `archive/`:

1. **`specs/targets/<isa>/`:** three flat `DefConst` tables (`decode`, `validate`, `exec_op`) over the `0x07` machine library (`Bv32`, `Bv64`, `Bv128`, `LinMem`, `DetParVm`), validated against official conformance suites (W3C `.wast` plus 10k 4-engine differential fuzzing for `wasm/`) plus a dumb ~50-line OS syscall effect launcher (`effect_launcher.c`) enforcing `FailClosedExternal` boundary assumption monitors (failing closed and recording the violating real-world event trace whenever an external system violates a contract assumption).
2. **`specs/policy/`:** ~150 lines of conservative `0x07` `DefConst` rules (`policy_laws.hol`) defining `ActivateAuthorized(H_policy, H_contract, S_cur, S_new)` (fresh snapshot, monotonic hash chain, verified migration, rollout interval dominance `V_D_lower(installNow) > V_D_upper(continueCurrent)`, cumulative dyadic risk within budget, zero governance-tamper flags, deductive `RefThm` isolation) paired with a ~100-line CompCert-compiled C99 dumb atomic pointer swapper (`launcher.c`). All imperative Rust arithmetic (`ExactBigUint`, `DyadicRisk`), log parsing, and proof construction run untrusted in `archive/policy/` and prove `ActivateAuthorized` via `K_policy` in `core/seed/`. `launcher.c` asks `core/seed/` one yes/no question and atomically `fsync`s and renames the active pointer.
3. **`specs/contracts/`:** human-authored `.wrela` intent contracts paired with pinned canonical `0x07` HOL-W contract formulas (`*.hol`), `defaults.hol` (`SafeDefaultsV1`), optional monotonic `project_defaults.wrela`, and the ~30-template Controlled Natural Language phrase grammar (`cnl_grammar.hol`), plus non-vacuity and counterexample tests. Pinning canonical `.hol` formulas removes any unverified parser from the TCB.

## Human-readable contracts: `SafeDefaultsV1` and verified Controlled English

To keep human contract review focused on pure domain intent rather than boilerplate engineering constraints, every `.wrela` contract compiles against a pinned, conservative baseline (`SafeDefaultsV1` in `specs/contracts/defaults.hol`) plus optional monotonic project extensions (`specs/contracts/project_defaults.wrela`):

```text
	EffectiveContract(M) = DomainLogic(M) ∧ (ProjectDefaults \ ExplicitOverrides(M))
```

### Fourteen orthogonal laws in `SafeDefaultsV1`

| Bucket | Default law | What it enforces by default | Typical explicit `override` |
| --- | --- | --- | --- |
| **Data and arithmetic** | `NoSilentWrap` | Integer math never silently wraps or truncates | `WrappingI32` (modular 32-bit ALU) |
| **Data and arithmetic** | `ExactArithmetic` | Zero numerical error (`ε = 0`) and exact evaluation | `Universe` (`abs(x - position) <= 256`) |
| **Data and arithmetic** | `InBounds` | Every array, buffer, map, and range access stays in bounds; zero div-by-zero traps | None (rarely overridden) |
| **State and execution** | `AtomicStep` | Events commit all `next` updates and effects together, or change nothing on guard failure | None |
| **State and execution** | `DeterministicTotal` | Identical inputs yield identical replies, views, and effects within a proved worst-case fuel and allocation ceiling per step (zero `DetParVm` races, zero algorithmic-complexity DoS) | None |
| **State and execution** | `BoundedState` | Maps, queues, and logs in state declare hard capacity bounds plus explicit quota, backpressure, or eviction policies | Bounded archival logs with explicit rotation |
| **State and execution** | `ValidMigration` | Live upgrades (`Rep_old -> Rep_new`) preserve observable state (`abs_new(migrate(s)) == abs_old(s)`) | None |
| **Persistence and chaos** | `DurableOnAck` | Once a machine replies `Acked`/`Committed`, covered state survives `crash()` | Ephemeral caches, `BrowserLocalOnly` |
| **Persistence and chaos** | `ExactEffectOrder` | Effects execute in exact order with zero batching, coalescing, reordering, or dropping | `DurableStore` (8-tick WAL batching), `Renderer` (`dirty_rect`) |
| **Persistence and chaos** | `FailClosedExternal` | Malformed inputs or violated external assumptions at `effect_launcher.c` fail closed and log the real-world trace | None |
| **Authority and isolation** | `ClosedEffects` | Zero ambient I/O and zero effects outside declared `effect` blocks (`part mine` cannot emit `CoreAdmit`) | None |
| **Authority and isolation** | `StrictIsolation` | Composed `part`s own disjoint state and communicate only via acyclic `view`s and atomic events | None |
| **Authority and isolation** | `ExplicitAuthorization` | Every externally callable `event` declares an explicit `auth` guard (`auth public` or `auth <predicate>`); `auth public` endpoints list loudly in `explain --prose` and `defaults --audit` | None (mark `auth public` explicitly when intended) |
| **Authority and isolation** | `NoSecretLeak` | Fields tagged `secret` prove non-interference (cannot flow into logs, error replies, public views, or external `Fetch` effects unless routed through an approved catalog-pinned function or audited `override`) | Explicit audited export or redaction policy |

### Monotonic project defaults, technical capability triggers, and auditability

- **Zero silent weakening:** `core/seed/` enforces `EffectiveDefaults ==> SafeDefaultsV1`. Keep `SafeDefaultsV1` frozen at 14 universal laws; projects and technical targets may only monotonically strengthen it (`AND`), never weaken or drop any of the 14 universal laws. Any relaxation must stay a visible per-contract `override` with a replacement bound and reason inside CODEOWNERS-locked `specs/contracts/`.
- **Technical capability-triggered defaults (no global business-domain library, Stage 7 `PR-68b`):** avoid maintaining a giant global ontology of business-domain types (no global `finance.Money` or `auth.TenantId` registry). Automatic capability-triggered defaults attach **strictly to finite, objective technical boundaries** (effects and targets in `specs/targets/`), while business-domain types and invariants stay lightweight and local to each project:
  1. **Technical boundary triggers (automatic, zero global business ontology):** using a hardware/OS/boundary capability automatically injects its conservative technical laws monotonically on top of `SafeDefaultsV1`: `secret` + native ISA (`x86_64`/`arm64`) -> `ConstantTimeSecrets` + `ZeroizeOnDrop`; `PosixDisk` -> crash/tear/reorder/parent-dir-`fsync` durability; `NetChaos` (`NetSend`/`NetRecv`) -> `IdempotentDelivery` + `BoundedRetryBackoff`; `specs/targets/web/` (`DomPatch`/`Fetch`/`EvictableOriginStorage`) -> `TextEscapedByConstruction` + `EvictableOriginSafe` + `CsrfOriginBound`; `specs/targets/webgpu/` (`GpuBuf`/`SubmitComputeBatch`) -> `DetWorkgroupOrder` + `BoundedGpuAlloc` + `ZeroPerStepReadback`; and `UntrustedBytes` external byte inputs -> `LinearParseFuel` + `BoundedExpansionRatio`.
  2. **Target and refinement enforcement during cross-synthesis:** when `part search` lowers a pure spec onto a target ABI (for example, compiling a pure OLAP or physics spec onto WebGPU, lowering a `secret`-tagged spec onto `linux_x86_64`, or borrowing pure `0x07` `RefThm` math from `LatticeGeo` or `RigidSim`), target safety defaults (`ConstantTimeSecrets`, `DetWorkgroupOrder`, `BoundedGpuAlloc`, calibrated `ReadbackBuf` penalty, and `ExactArithmetic` forbidding lossy rounding unless overridden) apply automatically through the target ABI and refinement proof without leaking unrelated domain rules.
  3. **Project-local domain types and monotonic `ProjectDefaults`:** each project defines its own concise local refinement types (`type PositiveAmount = Int > 0`, `type TenantId`) and local monotonic `ProjectDefaults` (such as `TenantIsolated` or `ConserveValue`) in a few lines inside its own `specs/`. Objective mathematical concepts (such as integrators, lattices, or crypto primitives) remain content-addressed in the technical CAS (`def_hash`).
- **Repo-wide audit (`wrela defaults --audit --prose` and `--json`):** prints all 14 pinned `SafeDefaultsV1` laws with their `v2:sha512+sha3_512` hash, every active technical capability-triggered default pack (with the exact target or effect that triggered it), any project-local monotonic `ProjectDefaults`, every `auth public` endpoint, and one table listing every active `override` across all active defaults.

### No inline cowboy math (catalog-pinned domain definitions)

Basic total contract primitives (boolean logic, sets, maps, and exact integer comparisons and arithmetic) remain usable inline inside `.wrela` contracts. Any nontrivial domain math (physics equations, numerical integrators, crypto primitives, statistical estimators, or custom algebraic structures) is forbidden inline in `specs/contracts/` and must enter through a three-step pipeline:

1. **Conservative `0x07` definition plus proved sanity laws.** Define the concept once via `DefConst`/`DefType` and admit its defining mathematical laws in `core/seed/` (such as symmetries, conservation identities, error bounds, limits, and non-vacuity witnesses) so sign errors and broken formulas fail admission immediately.
2. **Blind semantic curation.** A fresh curator in `catalog-curation` inspects only the kernel-replayed definition and its proved laws (never the builder's prompt or filenames) to assign an honest canonical name and meaning.
3. **Immutable `def_hash` pinning in `.hol`.** `.wrela` displays the readable concept name (`use physics.verlet_step`), while `specs/contracts/<machine>.hol` pins the immutable `v2:sha512+sha3_512` `def_hash` in `core/seed/` (Category 3a). Mutable curated catalog names (Category 3b) never become a soundness dependency of any contract.

### Formally verified Controlled-English view (`wrela explain --prose`)

`wrela explain --prose` renders any `.wrela` contract into plain, code-free English organized into three readable blocks (`## Rules`, `## Deviations from SafeDefaultsV1`, and a `## Examples` Step/Action/Result table), hiding boilerplate defaults and type-entailed invariants unless `--all` is passed. Three theorems verified in `core/seed/` guarantee the English view never misrepresents the formal contract:

1. **Bijective round-trip fidelity (`parse_prose(render_prose(ir)) == Some(ir)`).** Using the fixed ~30-template phrase grammar in `specs/contracts/cnl_grammar.hol` (plain English for rules, guards, effects, and overrides, paired with standard infix notation such as `x + v * dt <= 256` for arithmetic expressions so numerical specs stay readable) and an injective 1-to-1 symbol phrase map, `part lex_parse` proves that `parse_prose` uniquely recovers the exact canonical `MachineIr` from the rendered English. Dropping a rule, flipping a sign, or omitting a crash loss is mathematically impossible.
2. **Proved redundancy for suppressed noise.** No invariant or default may be collapsed out of the primary view unless `core/seed/` admits `ActiveDefaults ∧ VisibleRules ==> HiddenClause`, preventing agents from hiding active constraints as "noise."
3. **Verified example tables.** Every row in the `## Examples` table is checked in `core/seed/` as an exact legal execution trace of `EffectiveContract(M)`, ranked by delete-one-clause observational sensitivity (`wrela falsify` / `wrela diff-spec --prose`). Any catalog-pinned domain math concept renders its blind-curated meaning alongside the `core/seed/`-proved sanity laws backing its pinned `def_hash`.

### Stage 7 spec review and zero-noise authoring ergonomics (`PR-68b`)

Building directly on `VerifiedSolver`, `core/seed/`, and bijective `render_prose` (zero extra TCB and zero unverified answer text), Stage 7 pushes both spec reviewability and noise-free authoring to their practical limits:

- **Safe Spec Slicing (four canonical lenses, zero blind spots):** `wrela explain --prose` supports default brief, `--as <actor>` / `--by-actor` (`auth public` pinned at top), `--about <field>` (proved-exhaustive writers, readers, and external sinks, plus `--dataflow <secret_field>`), and `--lifecycle <state>` / `--graph` / `--table` (proved-exhaustive reachable state graphs and guard decision tables). Every slice appends a mandatory **"Depends on (outside this slice)"** provenance footer (surfacing the write authority and external trust status of every referenced field so partial views never hide weak guards) plus a deterministic **Clause Coverage Meter** (`N / M clauses`) and click-to-pivot JSON.
- **Proved Behavioral Diffs (`wrela diff-spec --prose old new`):** proves `EffectiveContract(old) <==> EffectiveContract(new)` on pure refactors (`0 observable changes`), or auto-selects the minimum set of lenses covering 100% of changed clauses split strictly into **Newly Allowed**, **Newly Blocked**, and **Changed Output/Effect** with kernel-checked English traces.
- **Proof-Carrying `wrela ask` (free-form English querying that cannot lie):** an untrusted AI translator (external model initially, or Wrela's own deterministic `TensorCore` model in `PR-74`) maps any free-form English question into formal `0x07` claim(s) `Q` and drives `VerifiedSolver` / `wrela hammer` / `wrela probe`, with **zero free-text channel in the certified answer**. Wrela's verified renderer builds 100% of the certified card from `core/seed/` objects: bijective `render_prose(Q)` echo-back of the exact formula checked, kernel-only verdict (`PROVED NO`, `PROVED YES`, `DISPROVED (COUNTEREXAMPLE)`, or honest `UNPROVED WITHIN BUDGET`), auto-strengthened cleaner general guarantee when dropping qualifiers still proves, exact minimal proof-core citations, and kernel-checked counterexample traces (plus deterministic offline `wrela ask --formal <Q> --pin`).
- **Zero-noise executable specs:** source-of-truth `state` paired with pure derived `view`s lowered automatically into O(1) incremental materialized indices (DBSP/Z-set IVM), project-local conservative refinement types (`type PositiveAmount = Int > 0`, `type TenantId`, with zero global business-domain library), strict implicit frame law (`s'.f = s.f` elaborated and suppressed as proved noise), technical capability-triggered defaults + project-local monotonic `ProjectDefaults` packs (checked against `EffectiveDefaults ==> SafeDefaultsV1`), and gap-driven authoring (`wrela probe` numbered gaps + exact 1-line suggested `.wrela` clauses).
- **First-class `Durable<T>` state `part`s and declarative `deploy` cloud topology/budget (`PR-73b`):** replaces separate database servers and Terraform glue with language-level `Durable<T>` state `part`s (synthesizing checksummed `PosixDisk` WAL + B+/LSM + IVM storage or `GeoRaft`/CRDT replication directly into the compiled binary, with pinned versioned WAL/snapshot formats requiring proved bijective online migration on layout changes and read-only SQL/Parquet inspection adapters) paired with declarative `deploy { cloud, regions, survive, budget, slo }` blocks over flat Category-2 `specs/clouds/{aws,gcp,hetzner,baremetal}.{wrela,hol}` tables (3 dumb primitives only: compute VMs, raw block volumes, firewall/DNS; proved worst-case monthly spend envelope with backpressure/load-shedding; graph-derived deny-all firewalls and mTLS; proved zero-downtime mixed-version rolling upgrades; Jepsen-style cluster DST in `wrela probe`; and a thin pure-`.wrela` idempotent cloud reconciler keeping external cloud APIs explicitly outside `core/seed/`).

## Stage 5: self-hosted composite `WrelaCompiler`

Stage 5 replaces the hand-written Rust CLI, parser, lowerer, prover drivers, optimizers, and discovery binaries (`tools/wrela_*` and `archive/{provers,optimizers,discovery}` glue) with one composite `.wrela` machine (`specs/contracts/wrela_compiler.wrela` plus pinned `wrela_compiler.hol`) composed of four `part`s.

### End-to-end architecture

```text
User / Agent CLI invocation (compile, check, prove, mine, submit, catalog, explain, replay)
		|
		v
+-------------------------------------------------------------------+
| tools/wrela_shell/ (~150 LOC dumb OS CLI effect shell, untrusted) |
|   argv parsing · file read/write · stdout JSON · active CAS path  |
+-------------------------------------------------------------------+
		|  dispatches events & replays emitted effects
		v
+-------------------------------------------------------------------+
| machine WrelaCompiler (self-hosted .wrela composite machine)      |
|                                                                   |
|  +------------------+  exact spec   +--------------------------+  |
|  | part lex_parse   | ------------> | part check               |  |
|  | .wrela -> IR/HOL |               | pre-checks + CoreAdmit   |  |
|  +------------------+               +--------------------------+  |
|           |                                      ^                |
|           v                                      | (checker_hash, |
|  +------------------+   proposals   +------------+  claim, cert)  |
|  | part search      | --------------+                             |
|  | DetParVm search  | <-------------+                             |
|  | (under-spec)     |  conjectures  |                             |
|  +------------------+               |                             |
|                                     |                             |
|  +----------------------------------+--------------------------+  |
|  | part mine (under-spec, non-authoritative: Conjecture only)  |  |
|  | lemma mining · DefConst compression · CheckerForge · catalog|  |
|  +-------------------------------------------------------------+  |
+-------------------------------------------------------------------+
		|                                           |
		| CoreAdmit / CoreRegisterChecker           | Activate (active pointer swap)
		v                                           v
+-----------------------------------+   +---------------------------+
| core/seed/ (~800 LOC C99 Layer 0) |   | specs/policy/launcher.c   |
| hol.c · vm.c · ledger.c · hash.c  |   | (~100 LOC C99 atomic swap)|
| Coq + Lean 4 + CompCert verified  |   | checks ActivateAuthorized |
+-----------------------------------+   +---------------------------+
```

### Distinct contract strengths across the four `part`s

Treating all four `part`s as exact I/O specifications would freeze algorithms and block self-improvement. Each `part` carries the exact contract strength required by its epistemic role:

| `part` | Contract strength | Allowed effects | What it owns | What may evolve freely |
| --- | --- | --- | --- | --- |
| `lex_parse` | **Exact deterministic bijection** (`UTF-8 bytes -> MachineIr + 0x07 HOL-W formula` and `parse_prose(render_prose(ir)) == Some(ir)`) | None (pure) | Lexing, parsing, type checking, `SafeDefaultsV1` + monotonic `ProjectDefaults` elaboration, inline `witness`/`forbid` and explicit relaxation clauses (`override`, `choose`, `approx`, `terminal`, `allow_behavior`), verified Controlled-English `wrela explain --prose` (listing every relaxation at the top), and `wrela defaults --audit` | Internal AST layout, arena packing, parser speed, and target lowering schedules |
| `check` | **One-sided soundness** (`Accept ==> Prov_HOLW`) plus bounded fuel and memory | `CoreAdmit`, `CoreRegisterChecker`, `CoreQuery`, `EmitJson` | Automatic spec-cached `wrela probe` compile-time checks (vacuous/dead rules, inline `witness`/`forbid`, degenerate contracts, unmarked Differential Ambiguity `y1 != y2`, non-`terminal` deadlocks), ephemeral off-ledger typed proof holes (`wrela goals --json` and `wrela stitch --json`, never visible to `core/seed/`), compact ~40-line JSON failure dossiers, and submitting `(checker_hash, claim, cert, fuel)` to `core/seed/` with `VM_FALLBACK` fallback | Pre-check and probe heuristics, hole decomposition, fallback ordering, diagnostic rendering; actual proof checkers live as hash-addressed theorems in `core/seed/` |
| `search` | **Intentionally under-specified** (determinism, `DetParVm` data-race freedom, bounded fuel/memory, typed `Proposal` effects) | `EmitJson`, proposals to `check` | Unified deterministic-fuel program + proof search (`compile`, `prove`, `submit` using one consistent fuel budget across dev/CI/release so `explain --plan` always matches what ships), high-level `ProofSketch` (`calc`) equational proof compiler, `CheckIR -> ChkISA` `CheckerForge` with typed loops and invariants, lowering schedules, e-graphs, Pareto/MAP-Elites retention, `ActivateAuthorized` proof production, and compact `submit` failure dossiers | Entire search paradigm (e-graphs, SAT/SMT, MCTS, neural/BitNet scorers, Levin/OOPS, GP) via frozen weight blobs and pure step-trampoline |
| `mine` | **Under-specified + strict non-authority** (determinism, bounded fuel/memory, **cannot** emit `CoreAdmit`, `CoreRegisterChecker`, or `Activate`) | `EmitJson`, `Conjecture`, `CatalogEntry` | Counterexample-first falsification (`wrela falsify --json`), spec-level DST curiosity trace generation for `wrela probe`, goal-directed `wrela optimize <spec> --fuel <N>` (mining spec-targeted faster candidates and reusable lemmas handed to `search`/`check` for `core/seed/` CAS admission), behavioral contract diffs (`wrela diff-spec --json` distinguishing traces), structural unification lemma lookup (`wrela catalog match --goal --json`), conjecture generation, separating sets, `DefConst` compression, `checker-bench`, `profile-archive`, `diagnose-proof` failure dossiers, and `catalog {sync,query,show,queue,validate}` | Discovery strategies, fuzzing/DST/shrinking engines, unification indexing, curiosity/demand splits, probe schedules, neural/symbolic conjecture proposers |

### Agent-acceleration tooling (zero TCB cost)

Nine compiler-level interfaces inside `WrelaCompiler` speed up humans and autonomous coding agents without adding a single line to `core/seed/` or `specs/`:

1. **Counterexample-first checking (`wrela falsify --json`, `part mine`).** Runs boundary-word checks, shrinking fuzzers, and differential checks against `0x07` semantics in under 200 ms before proof search begins, surfacing minimal failing inputs or event traces immediately so agents stop trying to prove false lemmas or buggy checkers.
2. **Ephemeral typed proof holes (`wrela goals --json` + `wrela stitch --json`, `part check`).** Lets a coordinator draft a proof outline with named typed holes (`Hole(id, hyps, expected_concl)`), emit self-contained goal dossiers for parallel subagents, and splice closed subproofs into a zero-hole `.holb` admitted by `core/seed/` (`core/seed/` never accepts holes).
3. **Structural unification lookup (`wrela catalog match --goal <term> --json`, `part mine`).** Indexes `archive/catalog/mechanical.jsonl` with a discrimination tree over canonical HOL-W ASTs to return exact `RefThm` matches, polymorphic unifiers with exact `InstType`/`InstTerm` substitutions, and backward-chaining rules (`P ==> Q`) with remaining subgoal `P` in under 10 ms.
4. **High-level `CheckIR` + `ProofSketch` frontends (`part search`).** Agents write concise structured `CheckIR` loops with explicit invariants (`CheckerForge` emits `ChkISA` bytecode plus `vm_run_spec` step proofs) and equational `ProofSketch` chains (`calc { a == b by ref(thm); ... }`) rather than hand-coding raw 23-opcode assembly or de Bruijn `ProofOp` chains.
5. **Behavioral contract diffs (`wrela diff-spec old.wrela new.wrela --json`, `part mine`).** Emits concrete distinguishing event traces accepted by one contract version and rejected by the other so humans audit behavioral spec changes directly instead of reviewing thousands of lines of agent-generated implementation code.
6. **Typed failure dossiers (`--json` and `--prose`) plus untrusted `--hint` escalation (`part check`, `part search`, `part mine`).** Every failed `check`, `compile`, `submit`, or `diagnose-proof` emits one deterministic ~40-line JSON dossier (plus a matching plain-English `--prose` view for humans) classified into four actionable `FailureKind` variants:
   - `UnsatisfiableSpec`: minimal conflicting clause set (unsat core) plus the concrete counterexample trace (for example, `DurableOnAck` clashing with `EvictableOriginStorage`).
   - `BudgetMissedWithVerifiedFallback`: returns both the admitted slower verified artifact's CAS hash (runnable immediately via `--accept-verified-fallback`) and the per-view/per-event `CostModel` bottleneck.
   - `SearchBudgetExhausted`: emits a ready-to-run `ProofSketch` / typed-hole skeleton pre-populated with `failing_goal`, `top_catalog_matches`, and the exact `wrela goals` command so an agent can decompose and permanently bank the missing building block into the archive.
   - `DegenerateSpecWarning`: flags when a verified candidate satisfies the spec vacuously or trivially (such as an event always taking its guard/error branch) and points to the missing witness case.
   Users and agents may also pass untrusted hints (`wrela compile --hint <rep|sketch|def_hash>`) directly into `part search` with zero TCB cost (`core/seed/` still verifies 100% of the proof and rejects bad hints fail-closed).
7. **Execution and synthesis plan inspector (`wrela explain --plan --prose/--json`, `wrela explain --plan --diff <old-manifest>`, and `wrela compile --explain-plan --dry-run`, `part search` + `part mine`).** SQL-style `EXPLAIN PLAN` derived directly from the real `Rep` lowering IR, `core/seed/` `RefThm` dependency DAG (joined with blind-curated `archive/catalog/` provenance), `checker_hash` breakdown, CPU vs. GPU `SubmitComputeBatch`/`ReadbackBuf` execution tree, top rejected Pareto runners-up with exact `CostModel` deltas, and hottest un-optimized bottlenecks so humans and agents see exactly how `part search` fulfilled a spec and which cross-domain math to explore next.
8. **Automatic spec-cached `wrela probe` and inline `witness`/`forbid` scenarios (`part check` + `part mine`).** Replaces traditional unit tests and internal integration tests by attacking the `.wrela` spec itself before search can exploit a loophole:
   - Runs automatically on every `wrela compile` whenever `spec_digest` changes (~2 to 3 s of bounded SMT + compiled native in-memory spec DST over `PosixDisk`, `NetChaos`, and `EvictableOriginStorage`), caching its pass certificate in the CAS by `spec_digest` (`0 ms` when the spec is unchanged). A mandatory full-budget chaos DST pass runs automatically in `scripts/check-arch-gate.sh --full` / `merge-to-main.sh` / CI (also cached by `spec_digest`, avoiding optional `--deep` flags that get forgotten).
   - **Hard compile errors:** vacuous specs, dead/unreachable `on` transitions, failed inline `witness`/`forbid` scenarios, degenerate/monkey's-paw contracts (e.g., always returning `[]` or `Err` satisfies the whole spec), unmarked Differential Ambiguity (two distinct outputs `y1 != y2` for one input outside explicit `choose`/`approx`; falls back cleanly to bounded DST if SMT times out on nonlinear math), and unrecoverable deadlocks/stuck states outside states explicitly marked `terminal`.
   - **Surprising allowed behaviors:** surfaces the top 3 to 5 deduplicated plain-English 3-to-5-step boundary stories (`0`, `-1`, `MAX_INT`, `from == to`, duplicate retries) on compile, resolvable in `--strict` by tightening the spec, adding an intentional `witness`, or adding `allow_behavior`. Every explicit relaxation (`override`, `choose`, `approx`, `terminal`, `allow_behavior`) lives in Category 2 (`specs/`) and renders at the top of `wrela explain --prose` and `wrela diff-spec --prose` so agents cannot hide waivers.
9. **Unified deterministic compile fuel + goal-directed `wrela optimize <spec>` (`part search` + `part mine`, zero `.lock` files).** `wrela compile` always runs with one fast deterministic fuel budget over whatever is already in the CAS (identical across dev, CI, and release), guaranteeing that `wrela explain --plan` always matches what ships bit for bit. When you want deeper synthesis (10 minutes locally or overnight on a build box), `wrela optimize <spec> --fuel <N>` runs goal-directed `part mine` pointed at `<spec>`, routing discovered faster implementations and reusable lemmas through `part search`/`part check` -> `core/seed/` directly into the CAS. Every subsequent fast `wrela compile` picks up the admitted winner in milliseconds automatically, any general lemmas can upstream via `wrela archive propose`, and bit-exact historical reproducibility comes directly from `archive/cas/manifest.json` + fixed compile fuel.

### Daily snapshot boot vs. cold genesis and fixed-point bootstrap

Self-hosting changes how daily commands run without weakening cold-audit assurance:

1. **Daily commands skip genesis replay.** `tools/wrela_shell/` reads the active pointer written by `specs/policy/launcher.c`, opens the persisted CAS snapshot and registered `ChkISA` checkers in `core/seed/`, and executes `WrelaCompiler` commands incrementally with zero genesis startup latency.
2. **Releases and cold audits retain genesis replay.** Discarding genesis replay permanently would introduce Ken Thompson's "Trusting Trust" vulnerability, where a single corrupted snapshot or silent hardware fault would persist across every subsequent self-hosted compiler build. Release workflows and CI always keep clean-slate genesis replay in `core/seed/` runnable.
3. **Fixed-point self-hosting (`stage1 == stage2`).** Bootstrap builds compile `WrelaCompiler` with the frozen stage-0 compiler to produce `stage1`, compile `WrelaCompiler` with `stage1` to produce `stage2`, and require bit-identical `v2:sha512+sha3_512` digests for `stage1` and `stage2` before `specs/policy/launcher.c` promotes the release.

### Durable CAS distribution and x86_64/ARM64 GitHub Releases

Live `/cas` stays gitignored so parallel worktrees never collide and `.git/` never bloats with uncompressible binaries (and Git LFS is avoided to prevent bandwidth lockouts). Instead, durability and distribution split into two layers:

1. **Hash manifest in Git (`archive/cas/manifest.json`).** Commits only the deterministic text manifest pinning the `v2:sha512+sha3_512` hashes of every reachable admitted `.holb`, `.chk`, registered `checker_hash`, active `WrelaCompiler` `part`, and `ActivateAuthorized` proof, plus the immutable GitHub Release tag hosting the blob pack.
2. **Self-contained GitHub Releases (x86_64 and ARM64 + durable CAS).** Each release publishes:
   - `wrela-toolchain-linux-x86_64.tar.zst` and `wrela-toolchain-linux-arm64.tar.zst`: CompCert-compiled native `holw-seed` (`core/seed/`), `launcher` (`specs/policy/launcher.c`), and `effect_launcher`, the native `wrela` CLI (`tools/wrela_shell/`), and the verified self-hosted `stage2` `WrelaCompiler` (portable `DetWasm` executed natively on Wasmtime/V8 in Stage 5; compiling directly to native `x86_64` and `arm64` machine code once Stage 6 target ISA tables land).
   - `wrela-cas-<tag>.tar.zst` (plus incremental delta packs): pruned, content-addressed `v2:sha512+sha3_512` proof and checker blobs matching `archive/cas/manifest.json` (zero failed 3b scratch).
   - `SHA512SUMS`, `SHA3-512SUMS`, and the 4-cell `(implementation x CPU)` replay attestation transcript.
3. **Zero-trust hydration (`wrela cas fetch [--verify-genesis]`).** Any fresh clone pulls the release blob pack into local gitignored `/cas` and verifies every `v2:sha512+sha3_512` hash against `archive/cas/manifest.json`. Fast mode boots from the verified checkpoint snapshot in milliseconds; `--verify-genesis` replays every fetched proof from genesis through local `core/seed/`, so GitHub Releases adds zero trust to the TCB.

### Performance envelope and scaling path

- **Search and mining** run as untrusted compiled modules on a fast host execution engine (Wasmtime or V8 via `tools/wrela_shell/` in Stage 5, then native SIMD, multi-core x86_64/ARM64, and WebGPU/PTX once Stage 6 target tables land) over `DetParVm` (`par_map`, `par_reduce`, `par_scan`, `par_scatter_reduce`). They never run inside `vm.c` or `K_wasm_eval`, avoiding double-interpretation overhead while `core/seed/` verifies every admitted output.
- **Checking** runs at native CompCert C99 speed inside `vm.c` (~200M to 500M 64-bit `ChkISA` instructions/s per core, estimated). Because `ChkISA` has 23 fixed-width register opcodes, any hot proved-sound checker (`K_wasm_eval`, `K_lrat`, `K_poly34`) can later be translated 1-to-1 into flat C99 (charging fuel per basic block) and compiled with CompCert `ccomp -O2` to eliminate interpreter dispatch overhead without adding a custom JIT to the TCB.

### Stage 6 horizon: `0x07` algebraic effects, native OS ABIs, and retiring `tools/wrela_shell/`

Stage 5 retains `tools/wrela_shell/` (~150 LOC) and `effect_launcher.c` (~50 LOC) strictly because `DetWasm` cannot invoke raw OS interfaces directly. Across Stage 5 and Stage 6, OS effects and machine ISAs move almost entirely inside `0x07` (`archive/theories/`), leaving only flat bytecode and OS ABI mapping tables in `specs/targets/`:

1. **Pure `0x07` effect algebra and crash-consistent storage models (`archive/theories/`):** model effectful machines as interaction trees (`step(state, reply) -> (next_state, EffectReq)`) over parameterized storage crash models (`PosixDisk = (durable_blocks, volatile_cache)` modeling write reordering before sync, 512B/4KB sector tearing, and unsynced parent directories after `rename`). Every WAL, crash-recovery protocol, batching policy, and `FailClosedExternal` check is proved in `0x07` once and reused unchanged across all OS targets and drive types (HDDs, NVMe/SATA SSDs, SD/eMMC, and object stores). Against lying drives or silent bit rot, `v2:sha512+sha3_512` hash chains plus `FailClosedExternal` prove fail-closed corruption detection (never loading torn or corrupted state), while surviving a single lying disk requires multi-node quorum replication or an explicit `DurableOnAck` override in `specs/contracts/`.
2. **Flat OS ABI mappings per platform (`specs/targets/<os>_<arch>/`):** every native ISA table (`isa.hol` for `x86_64`, `arm64`, and future `riscv`) formalizes **only the ~45 to 60 clean instructions emitted by the compiler** (64-bit integer, memory, branch, `CMOV`, SIMD, and `syscall`/`svc #0`, never the full legacy CPU manual) with a 1-bit `is_constant_time` flag per opcode so `0x07` cryptographic constant-time leakage-trace proofs (`ConstantTimeSecrets`) plug in with zero ISA-table rewrites:
   - **Linux (`linux_x86_64`, `linux_arm64`):** flat ISA bytecode table (`isa.hol`, including `syscall` `0x0F 0x05` / `svc #0` `0xD4000001`) plus flat raw Linux syscall table (`syscalls.hol`: `read`, `write`, `fsync` on file and parent directory, `rename`, `exit`). Compiles `WrelaCompiler` directly to a standalone static native Linux ELF binary with zero `libc`, zero Wasmtime/V8, zero `tools/wrela_shell/`, and zero `effect_launcher.c`.
   - **macOS (`darwin_arm64`, `darwin_x86_64`):** Apple forbids unstable raw syscalls; `abi.hol` is a flat Mach-O dynamic-symbol import table into `libSystem.B.dylib` (`_read`, `_write`, `_fcntl(..., F_FULLFSYNC)` instead of plain `fsync`, `_rename`, `_exit`), still eliminating `tools/wrela_shell/` and `effect_launcher.c`.
   - **Windows (`windows_x86_64`, `windows_arm64`):** Microsoft changes NT syscall numbers across builds; `abi.hol` is a flat PE import table into `kernel32.dll` (`CreateFileW`, `ReadFile`, `WriteFile`, `FlushFileBuffers`, `MoveFileExW` with `MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH`, `ExitProcess`), reusing the exact same `0x07` effect proofs.
   - **Browser (`specs/targets/web/`):** browsers require crossing JavaScript to reach Web APIs, so the browser keeps a flat Web API table (`effects.hol`) plus a dumb JS runner (`effect_launcher.mjs`, zero business logic) supporting two rendering paths: typed `DomPatch` ops (~100 LOC, native accessibility/autofill/IME, ruling out raw `innerHTML` XSS by construction) for enterprise CRUD web apps, and direct WebGPU `<canvas>` scanout (~60 LOC, optionally paired with a hidden semantic input overlay) for games, CAD, and dense visual UIs. Untrusted `Fetch`/`WebSocket` traffic runs under `FailClosedExternal` + `ClosedEffects`, OPFS (`FileSystemSyncAccessHandle.flush()`) and IndexedDB (`durability: "strict"`) map honestly as `EvictableOriginStorage` (requiring remote server ack for `DurableOnAck` or an explicit `BrowserLocalOnly` override), heavy compute lowers via `DetParVm` to Wasm SIMD128, Web Workers, or WebGPU, and zero-syscall `core/seed/` also compiles to standalone `.wasm` for client-side verification.
3. **Theoretical TCB floor and pure `.wrela` + C99-TCB + `.hol` repo allowlist (post-Stage 6):** executable TCB locked strictly to the two CompCert-verified C99 modules (`core/seed/` `<= 1,150` code LOC + `specs/policy/launcher.c` `<= 160` LOC), plus purely declarative `.wrela` and `.hol` files everywhere else. `scripts/check-arch-gate.sh` enforces `0 *.py` immediately in Stage 4 and `0 *.rs` / `0 Cargo.toml` at Stage 6 `PR-66` (once `.wrela` tests and a `.wrela` clean-room checker retire the temporary Rust bootstrap crates), restricting C99 strictly to those two TCB modules and locking every unavoidable non-`.wrela`/`.hol` file (`specs/targets/web/effect_launcher.mjs <= 180` LOC, `scripts/*.sh`, `.githooks/*`, `.github/workflows/*.yml`, and offline `verification/seed_proofs/{coq,lean4}/`) by exact file-path allowlist and hard LOC cap (refactorable in place, never growable or proliferated). Gitignored Category 3b scratch stays unrestricted locally so agents can use any throwaway tooling to discover proofs and feed them through `core/seed/` into the CAS without checking non-`.wrela`/`.hol` code into Git.
