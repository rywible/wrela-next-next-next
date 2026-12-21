# Wrela Stage 7 Challenge Ladder, Agent Proof Assistant, In-Universe Neural RSI, and Federated Archive Plan (PR-67 to PR-75)

This execution plan extends Stage 6 ([wrela-stage6-native-targets-plan.md](wrela-stage6-native-targets-plan.md), `PR-60` to `PR-66`) into Stage 7, implementing the 14-Pillar Challenge Ladder ([wrela-challenge-ladder.md](wrela-challenge-ladder.md)), the speculatively pre-verified agent proof assistant (`wrela suggest` and `wrela hammer`), the in-universe neural search and offline neural synthesis/training loop (`part search` + `part mine` over `TensorCore`), and the zero-trust federated CAS archive.

## What changes

Stage 7 adds **zero lines** to the ~900 LOC executable TCB (`core/seed/` and `specs/policy/launcher.c`). All algorithms, checkers, proof assistants, and neural searchers live untrusted in `archive/` (Category 3a once admitted by `core/seed/`):

1. **CODEOWNERS-locked 14-Pillar Challenge Ladder (`PR-67`).** Pins all 14 deep pillar contracts and disjoint procedural held-out generators (`S`, `M`, `L` scales, Rungs 1 to 3) under `specs/contracts/challenge_ladder/` and locks `.audit/stage7_locked_abi_spec.md` (`Semiring`, `Lattice`, `ZSet`, `TensorBuf`, `NetChaos`, and `AgentProofAssistant` JSON schema) so pillars fan out in parallel.
2. **RSI multipliers and speculatively pre-verified Agent Proof Assistant (`PR-68` to `PR-70`).** Ships `VerifiedSolver` (`K_lrat`, `K_farkas`), `wrela suggest --hole --json` (top-K candidates pre-checked in `core/seed/` before returning), `wrela hammer --hole --budget 200ms --json` (closing ~70% to 80% of routine subgoals automatically), an in-memory branching proof cursor, `SuperOpt`, `VerifiedZstd`, `LatticeGeo` ($E_8$, $W(F_4)$, `VecSD-2`, $\Lambda_{24}$/Golay, NTT, polyhedral tiling, PGA), and `TensorCore` (verified GPU/SIMD inference + deterministic `ParAD` training).
3. **Full breadth of real computing pillars (`PR-71` to `PR-73`).** Fans out all nine remaining deep systems, crypto, physics, graphics, and enterprise pillars (`DurableKV`, `OlapEngine`, `GeoRaft`, `CryptoVault`, `NetStack`, `RigidSim`, `GpuCanvas`, `LedgerSaaS`) in parallel across disjoint directories using `wrela suggest` and `wrela hammer`.
4. **In-universe neural Gödel loop and zero-trust federated archive (`PR-74` to `PR-75`).** Connects `TensorCore` into `part search` (and `wrela suggest`) plus strictly non-authoritative `part mine` (offline neural dreaming, wake-sleep `DefConst` abstraction lifting, deterministic training over verified CAS proofs + falsification traces), proves cross-domain `RefThm` transfer via `wrela explain --plan`, and opens zero-trust public Master Archive admission (`wrela archive propose`, `wrela cas fetch --overlay`, and four mechanical anti-slop gates).

## Autonomous milestone cadence and branching

Execute Stage 7 in three self-contained milestones branched from `main` after Stage 6 (`PR-66`) merges:

| Milestone | Branch name | Scope | Exit gate before merging into `main` |
| --- | --- | --- | --- |
| **Milestone 1** | `feat/stage7-m1-multipliers-and-proof-assistant` | `PR-67` (`specs`), `PR-68` (`archive-proofs`), `PR-69` (`archive-proofs`), `PR-70` (`archive-proofs`) | All 14 Challenge Ladder contracts and procedural held-out suites pinned under `specs/contracts/challenge_ladder/`; `K_lrat` and `K_farkas` unconditionally admitted (`conditional_bridges=0`); `wrela suggest --hole --json` (100% pre-verified suggestions) and `wrela hammer --budget 200ms` passing; Pillars 2, 3, 4, 5, and 11 passing Rung 1 and Rung 2 gates; `scripts/check-arch-gate.sh --base main --full` passes; merge into `main` via `scripts/merge-to-main.sh`. |
| **Milestone 2** | `feat/stage7-m2-systems-graphics-enterprise` | `PR-71` (`archive-proofs`), `PR-72` (`archive-proofs`), `PR-73` (`archive-proofs`) | Pillars 6, 7, 8, 9, 10, 12, 13, and 14 passing Rung 1 (correctness + all adversarial negative controls) and Rung 2 (`CostModel` algorithmic targets, 0 intermediate `ReadbackBuf` stalls on GPU pillars, Wycheproof + `ConstantTimeSecrets` pass on `CryptoVault`, all 14 `SafeDefaultsV1` laws + `TenantIsolated`/`ConserveValue` pass on `LedgerSaaS`); `scripts/check-arch-gate.sh --base main --full` passes; merge into `main` via `scripts/merge-to-main.sh`. |
| **Milestone 3** | `feat/stage7-m3-neural-rsi-and-federated-cas` | `PR-74` (`archive-proofs`), blind `catalog-curation` commit, `PR-75` (`archive-proofs` then `kernel`) | In-universe `TensorCore` neural search (`part search` + `wrela suggest`) and strictly non-authoritative offline neural synthesis/training (`part mine`) verified in `0x07`; >= 3 distinct cross-pillar `RefThm` transfers verified in `wrela explain --plan --json`; >= 1 real `ActivateAuthorized` self-upgrade of `WrelaCompiler` / `W_search` on held-out Challenge Ladder seeds; blind-curated catalog updated; `wrela cas fetch --overlay`, `wrela archive propose`, `wrela bench-ladder --json`, and `.github/workflows/public-archive-gate.yml` enforcing all 4 mechanical anti-slop gates; `scripts/check-arch-gate.sh --base main --full` passes with zero edits to `core/seed/`; merge into `main` via `scripts/merge-to-main.sh`. |

## PRs in landing order

| Phase | PR | Title | Write zone | Review-gated |
| --- | --- | --- | --- | --- |
| T. Challenge Ladder contracts and RSI multipliers | `PR-67` | Pin all 14 Challenge Ladder contracts, 3-rung procedural held-out suites, and `.audit/stage7_locked_abi_spec.md` | `specs` | Yes |
| T. Challenge Ladder contracts and RSI multipliers | `PR-68` | Implement Pillar 2 (`VerifiedSolver`: CDCL + `K_lrat`, Farkas + `K_farkas`, `QF_BV`) and Agent Proof Assistant (`wrela suggest`, `wrela hammer`, branching proof cursor) | `archive-proofs` | No |
| T. Challenge Ladder contracts and RSI multipliers | `PR-69` | Implement Pillar 3 (`SuperOpt`: regalloc, SIMD, constant-time lowering) and Pillar 5 (`VerifiedZstd`: LZ77 + Huffman/tANS codec) | `archive-proofs` | No |
| T. Challenge Ladder contracts and RSI multipliers | `PR-70` | Implement Pillar 11 (`LatticeGeo`: $E_8$, $W(F_4)$, `VecSD-2`, $\Lambda_{24}$/Golay, NTT, polyhedral tiling, PGA) and Pillar 4 (`TensorCore`: verified GPU/SIMD inference + `ParAD` training) | `archive-proofs` | No |
| U. Systems, crypto, simulation, graphics, and enterprise pillars | `PR-71` | Implement Pillar 6 (`DurableKV`), Pillar 7 (`OlapEngine`), and Pillar 8 (`GeoRaft`) | `archive-proofs` | No |
| U. Systems, crypto, simulation, graphics, and enterprise pillars | `PR-72` | Implement Pillar 9 (`CryptoVault`: X25519, Ed25519, ChaCha20-Poly1305, BLAKE3, Noise/TLS 1.3) and Pillar 10 (`NetStack`: HTTP/2 + QUIC) | `archive-proofs` | No |
| U. Systems, crypto, simulation, graphics, and enterprise pillars | `PR-73` | Implement Pillar 12 (`RigidSim`), Pillar 13 (`GpuCanvas`: layout, SDF, Born-rule `Int16` HDR / symplectic optics, GPU tiles), and Pillar 14 (`LedgerSaaS`) | `archive-proofs` | No |
| V. In-universe neural RSI and zero-trust federated archive | `PR-74` | Wire `TensorCore` into in-universe `part search` (`wrela suggest`) and non-authoritative `part mine` (offline synthesis, wake-sleep `DefConst`, backprop), and run Pillar 1 self-upgrade | `archive-proofs` (+ follow-up `catalog-curation`) | Yes |
| V. In-universe neural RSI and zero-trust federated archive | `PR-75` | Add zero-trust federated CAS overlays (`wrela cas fetch --overlay`), `wrela archive propose`, 4 anti-slop public merge gates, and `wrela bench-ladder --json` | Two-step (`archive-proofs` then `kernel`) | Yes |

## Dependency graph

```text
Stage 6 (PR-66 merged on main)
  └──► PR-67 (specs/contracts/challenge_ladder/ 14 contracts + held-out suites + stage7_locked_abi_spec.md)
         ├──► PR-68 (VerifiedSolver K_lrat/K_farkas + Agent Proof Assistant: wrela suggest, wrela hammer, proof cursor)
         ├──► PR-69 (SuperOpt + VerifiedZstd)
         └──► PR-70 (LatticeGeo + TensorCore)
                └──► [Milestone 1 merged -> agents use suggest/hammer, K_lrat, LatticeGeo, TensorCore]
                       ├──► PR-71 (DurableKV + OlapEngine + GeoRaft)
                       ├──► PR-72 (CryptoVault + NetStack)
                       └──► PR-73 (RigidSim + GpuCanvas + LedgerSaaS)
                              └──► PR-74 (In-universe neural part search/mine + wake-sleep DefConst + Pillar 1 self-upgrade)
                                     └──► [Blind catalog-curation commit]
                                            └──► PR-75 (Federated CAS overlays + wrela archive propose + 4 public anti-slop gates)
```

`PR-68`, `PR-69`, and `PR-70` run in parallel immediately after `PR-67` locks `.audit/stage7_locked_abi_spec.md`. Once Milestone 1 lands, `PR-71`, `PR-72`, and `PR-73` (covering 8 pillars across disjoint directories) fan out in parallel across isolated worktrees while actively using `wrela suggest` and `wrela hammer`. Every commit obeys single-zone isolation and zero edits to `core/seed/` or `specs/policy/launcher.c`.

### File ownership summary

| PR | Primary directories and files touched |
| --- | --- |
| `PR-67` | `specs/contracts/challenge_ladder/*.{wrela,hol}`, `specs/contracts/challenge_ladder/suites/`, `specs/README.md` |
| `PR-68` | `archive/pillars/verified_solver/`, `archive/checkers/{k_lrat,k_farkas}/`, `archive/compilers/wrela_self/check/proof_assistant/`, `tests/stage7_solver_assistant_tests.rs` |
| `PR-69` | `archive/pillars/{superopt,verified_zstd}/`, `tests/stage7_superopt_zstd_tests.rs` |
| `PR-70` | `archive/pillars/{lattice_geo,tensor_core}/`, `tests/stage7_lattice_tensor_tests.rs` |
| `PR-71` | `archive/pillars/{durable_kv,olap_engine,geo_raft}/`, `archive/theories/src/net_chaos.rs`, `tests/stage7_systems_db_tests.rs` |
| `PR-72` | `archive/pillars/{crypto_vault,net_stack}/`, `tests/stage7_crypto_net_tests.rs` |
| `PR-73` | `archive/pillars/{rigid_sim,gpu_canvas,ledger_saas}/`, `tests/stage7_sim_graphics_saas_tests.rs` |
| `PR-74` | `archive/compilers/wrela_self/{search,mine}/neural/`, `archive/theories/src/wake_sleep/`, `archive/catalog/mechanical.jsonl`, `tests/stage7_neural_rsi_tests.rs` (+ separate `catalog-curation` commit under `archive/catalog/curated/`) |
| `PR-75` | Step 1 (`archive-proofs`): `archive/compilers/wrela_self/mine/federated/`, `archive/cas/manifest.json`, `tests/stage7_federated_archive_tests.rs`. Step 2 (`kernel`): `.github/workflows/public-archive-gate.yml`, `scripts/check-arch-gate.sh`, `AGENTS.md`, `.agents/skills/wrela-rsi/SKILL.md`, `docs/tcb.md` |

---

## PR-67. Pin all 14 Challenge Ladder contracts, 3-rung procedural held-out suites, and `.audit/stage7_locked_abi_spec.md`

- [ ] **Depends on.** Stage 6 `PR-66` merged on `main`.
- [ ] **Write zone.** `specs`.
- [ ] **Files.** `specs/contracts/challenge_ladder/*.{wrela,hol}`, `specs/contracts/challenge_ladder/suites/`, `specs/README.md`.
- [ ] **Change.** Author the 14 CODEOWNERS-locked Challenge Ladder contracts (`wrela_compiler`, `verified_solver`, `superopt`, `tensor_core`, `verified_zstd`, `durable_kv`, `olap_engine`, `geo_raft`, `crypto_vault`, `net_stack`, `lattice_geo`, `rigid_sim`, `gpu_canvas`, `ledger_saas`) under `specs/contracts/challenge_ladder/`, each paired with its pinned canonical `0x07` `.hol` formula, non-vacuity witness, adversarial counterexample suite, and 3-rung procedural held-out workload generator (`S`, `M`, `L` scales with disjoint train vs. held-out seeds). Lock `.audit/stage7_locked_abi_spec.md` defining shared algebraic interfaces (`Semiring`, `Lattice`, `ZSet`, `TensorBuf`, `NetChaos`, and the `wrela suggest` / `wrela hammer` / proof-cursor JSON schema) so `PR-68`..`PR-73` run in parallel. Make zero edits to `core/` and `archive/`.
- [ ] **Result you see.** All 14 deep benchmark contracts and adversarial held-out suites are frozen under `CODEOWNERS` so RSI agents cannot weaken any benchmark.
- [ ] **Unit.** Verify `wrela check` and `wrela explain --hol --check-pinned` pass on all 14 contracts, verify `wrela explain --prose` and `wrela defaults --audit --prose` list every active `override` (such as `ExactArithmetic` on `TensorCore`/`RigidSim` and `ExactEffectOrder` on `DurableKV`/`GpuCanvas`), and verify every adversarial negative control fails as expected.
- [ ] **Live.** Run `./scripts/check-arch-gate.sh --base HEAD~1 --fast` and confirm `zone=specs` with `0` `specs/` -> `archive/` dependencies.
- [ ] **Perf.** Measure `wrela check` across all 14 contracts. Fail if checking all 14 specs exceeds 2 seconds total.
- [ ] **Review gate.** Operator audits all 14 `wrela explain --prose` outputs, `wrela defaults --audit --prose`, and `.audit/stage7_locked_abi_spec.md`.

## PR-68. Implement Pillar 2 (`VerifiedSolver`: CDCL + `K_lrat`, Farkas + `K_farkas`, `QF_BV`) and Agent Proof Assistant (`wrela suggest`, `wrela hammer`, branching proof cursor)

- [ ] **Depends on.** `PR-67` (runs in parallel with `PR-69` and `PR-70`).
- [ ] **Write zone.** `archive-proofs`.
- [ ] **Files.** `archive/pillars/verified_solver/`, `archive/checkers/{k_lrat,k_farkas}/`, `archive/compilers/wrela_self/check/proof_assistant/`, `tests/stage7_solver_assistant_tests.rs`.
- [ ] **Change.** Deliver two tightly coupled multipliers in two parallel file shards:
  1. **Pillar 2 (`VerifiedSolver`):** build a deterministic CDCL SAT solver (watched literals, 1-UIP learning, VSIDS/LBD restarts) emitting LRAT proofs, a Simplex/Farkas linear integer arithmetic solver, and a `QF_BV` bitvector solver, backed by unconditionally proved **`K_lrat` and `K_farkas` `ChkISA` checkers** registered by `checker_hash` in `core/seed/` (`conditional_bridges=0`), and plug `VerifiedSolver` directly into Stage 5's `wrela probe` Differential Ambiguity (`y1 != y2`) and deadlock checks (keeping clean bounded-DST fallback if SMT times out on nonlinear transitions).
  2. **Speculatively pre-verified Agent Proof Assistant (`part check` + `part search`):**
     - `wrela suggest <proof-or-file> --hole <id> --json`: queries `wrela catalog match --goal`, single-step algebraic/e-graph normalizers, `K_lrat`/`K_farkas` probes, and a pluggable neural policy hook (`TensorCore` connected in `PR-74`), **speculatively checks every top-K candidate in `core/seed/` in memory before replying**, and returns **only guaranteed-valid next steps** ranked by remaining subgoal count and `proof_ops` delta (zero hallucinated lemma names or broken instantiations).
     - `wrela hammer <proof-or-file> --hole <id> --budget 200ms --json`: automatically closes routine arithmetic, bitvector, congruence, and propositional subgoals using `K_lrat`, `K_farkas`, e-graphs, and `catalog match`, returning a closed `.holb` snippet ready for `wrela stitch`.
     - Stateful in-memory branching proof cursor (`step`, `undo`, `branch`, `close_hole`, `export_holb`) executing steps in `< 1 ms` without disk re-compilation.
  Make zero edits to `core/` and `specs/`.
- [ ] **Result you see.** Coding agents tackling `PR-69`..`PR-75` get sub-50ms pre-verified proof-step autocomplete (`wrela suggest`) and 200 ms automated glue closing (`wrela hammer`) backed by real `K_lrat` and `K_farkas` checkers in `core/seed/`.
- [ ] **Unit.** Verify `K_lrat` and `K_farkas` reject forged clauses and overflow witnesses; verify `VerifiedSolver` passes Pillar 2 Rung 1 and Rung 2 held-out DIMACS/SMT-LIB suites; verify **100% of steps returned by `wrela suggest --hole --json` replay cleanly in `core/seed/`** (0 invalid suggestions across 500 sampled holes); verify `wrela hammer --budget 200ms` closes >= 70% of a 100-hole arithmetic/bitvector/congruence benchmark; verify branching cursor `undo`/`branch` matches clean-slate replay bit for bit.
- [ ] **Live.** Run an end-to-end decomposed proof using `wrela goals` -> `wrela hammer` -> `wrela suggest` -> `wrela stitch` -> `holw-seed replay`, and confirm `./scripts/check-arch-gate.sh --base HEAD~1 --fast` reports `zone=archive-proofs`.
- [ ] **Perf.** Measure `wrela suggest --hole --json` p95 latency, single cursor step time, and `K_lrat` speedup vs. `K_0`. Fail if `wrela suggest` exceeds 50 ms p95, cursor `step` exceeds 2 ms, or `K_lrat` fails to beat `K_0` by at least 20x on DIMACS UNSAT checks.

## PR-69. Implement Pillar 3 (`SuperOpt`) and Pillar 5 (`VerifiedZstd`)

- [ ] **Depends on.** `PR-67` (runs in parallel with `PR-68` and `PR-70`).
- [ ] **Write zone.** `archive-proofs`.
- [ ] **Files.** `archive/pillars/{superopt,verified_zstd}/`, `tests/stage7_superopt_zstd_tests.rs`.
- [ ] **Change.** Build two parallel compiler/CAS multipliers: (a) **Pillar 3 (`SuperOpt`):** SSA liveness and interference-graph register allocation, instruction scheduling, branchless/SWAR/SIMD vectorization, magic-number division, and `ConstantTimeSecrets` lowering across `linux_x86_64`, `linux_arm64`, `wasm`, and `webgpu`; and (b) **Pillar 5 (`VerifiedZstd`):** bidirectional streaming LZ77 sliding-window + canonical Huffman / tANS (FSE) lossless codec proved `decompress(compress(x)) == Ok(x)` in `0x07` with anti-zip-bomb memory bounds under `BoundedState` + `FailClosedExternal`, tested on both real corpora and Wrela `.holb`/CAS packs. Make zero edits to `core/` and `specs/`.
- [ ] **Result you see.** Compiled binaries across all targets get faster via verified register allocation and SIMD vectorization, and durable CAS bundles and `.holb` streams compress cleanly with proved bidirectional lossless recovery.
- [ ] **Unit.** Verify Pillar 3 and Pillar 5 pass Rung 1 and Rung 2 held-out suites, verify `SuperOpt` rejects register-clobber mutations and secret-dependent branches under `ConstantTimeSecrets`, and verify `VerifiedZstd` rejects 10 KiB -> 10 GiB zip bombs fail-closed and detects 1-bit frame corruption.
- [ ] **Live.** Run `SuperOpt` over `WrelaCompiler` + `Universe` and compress/decompress a real Stage 6 CAS pack through `VerifiedZstd`, verifying bit-identical `v2:sha512+sha3_512` hashes and `holw-seed` replay.
- [ ] **Perf.** Fail if `SuperOpt` fails to beat Stage 6 baseline native `x86_64`/`arm64` runtime by >= 15% on `Universe`/`WrelaCompiler`, or if `VerifiedZstd` fails to compress `.holb` streams by >= 2.5x while staying within Rung 2 throughput bounds.

## PR-70. Implement Pillar 11 (`LatticeGeo`) and Pillar 4 (`TensorCore`)

- [ ] **Depends on.** `PR-67` (runs in parallel with `PR-68` and `PR-69`).
- [ ] **Write zone.** `archive-proofs`.
- [ ] **Files.** `archive/pillars/{lattice_geo,tensor_core}/`, `tests/stage7_lattice_tensor_tests.rs`.
- [ ] **Change.** Build the core geometric/lattice math library and verified neural compute engine in parallel shards:
  1. **Pillar 11 (`LatticeGeo`):** $E_8$ 240-root-shell quantization (`1.0`/`0.375 b/w`, `WHT-8`, Conway-Sloane $D_8 \cup (D_8 + \frac{1}{2})$), 4D Coxeter $W(F_4)$ (`0.6875 b/e`, 3-coset $B_4 \sqcup H_4 B_4 \sqcup D_1 H_4 B_4$ isometry) and $B_4$ (`0.5625 b/e`), 2nd-order `VecSD-2` telescoping drift bound, 24D Leech ($\Lambda_{24}$) + Golay $G_{24}$ (`[24, 12, 8]`) $O(12)$ 3-error syndrome decoder, integral octonions (Degen 8-square norm), radix-2/4 NTT over prime fields, LLL/BKZ basis reduction, polyhedral integer-lattice loop-nest tiling transforms, Projective Geometric Algebra $\mathrm{Cl}(3,0,1)$ + exact adaptive geometric predicates (orientation, incircle, Delaunay), and sparse/dense tensor contractions (CSR/CSF).
  2. **Pillar 4 (`TensorCore`):** verified `DetParVm` + WebGPU quantized Transformer, ternary/BitNet, $W(F_4)$, and $E_8$ inference plus deterministic reversible integer reverse-mode autodiff (`ParAD` DeltaNet) and training (`GEMM`, FlashAttention tiled softmax, RMSNorm, RoPE, Signed Deadzone Extrinsic Cavity `<THINK>` heads, `VecSD-2` recurrence, paged KV-cache, AdamW/SGD) with GPU-resident weights/activations (`Rep = GpuBuf`, `0` per-layer `ReadbackBuf` stalls) and explicit quantization error bounds (`override ExactArithmetic`).
  Make zero edits to `core/` and `specs/`.
- [ ] **Result you see.** Pure-integer lattice geometry and verified GPU/SIMD neural inference and training live as reusable `0x07` CAS libraries ready to power Pillars 6 through 14 and in-universe neural RSI.
- [ ] **Unit.** Verify all `LatticeGeo` algebraic identities ($E_8$ root norms, $W(F_4)$ isometry and self-transpose, `VecSD-2` depth-independent bound, Golay 3-error correction, NTT round-trip, degenerate collinear/cocircular predicates) replay under `used_axioms <= 0x07`; verify `TensorCore` passes finite-difference gradient checks, quantization bounds, bit-exact `0-LSB` CPU SIMD == WebGPU training parity, and `0` per-layer `ReadbackBuf` stalls.
- [ ] **Live.** Run a full forward + `ParAD` backward training batch of an $E_8$/$W(F_4)$ model on CPU SIMD and headless WebGPU, confirm identical `v2:sha512+sha3_512` weight digests, and pass `./scripts/check-arch-gate.sh --base HEAD~1 --fast`.
- [ ] **Perf.** Measure $W(F_4)$/$E_8$ GEMM and `TensorCore` training step throughput against Rung 2 `CostModel` budgets. Fail if any Rung 2 gate fails or if per-layer `ReadbackBuf` count is non-zero.

## PR-71. Implement Pillar 6 (`DurableKV`), Pillar 7 (`OlapEngine`), and Pillar 8 (`GeoRaft`)

- [ ] **Depends on.** Milestone 1 (`PR-68`, `PR-69`, `PR-70`) merged on `main` (runs in parallel with `PR-72` and `PR-73`).
- [ ] **Write zone.** `archive-proofs`.
- [ ] **Files.** `archive/pillars/{durable_kv,olap_engine,geo_raft}/`, `archive/theories/src/net_chaos.rs`, `tests/stage7_systems_db_tests.rs`.
- [ ] **Change.** Fan out three disjoint systems shards using `wrela suggest` and `wrela hammer`: (a) **`DurableKV`:** ACID MVCC transactions, WAL over `PosixDisk` (reordering, sector tearing, parent-dir `fsync`), B+/LSM compaction with Bloom filters, and `ValidMigration`; (b) **`OlapEngine`:** GPU-resident columnar SoA (`Rep = GpuBuf`), `FILTER`/`PROJECT`/`JOIN`/`GROUP BY`/`TOP-K`, DBSP/Z-set incremental view maintenance, parallel radix sort, and ANN vector search with batched `SubmitComputeBatch` and `0` intermediate `ReadbackBuf` stalls; and (c) **`GeoRaft`:** `NetChaos` formal fault model (drops, duplicates, reorders, partitions) + `PosixDisk` over `2f + 1` nodes proving global linearizability, `f`-crash durability, joint-consensus membership changes, log snapshotting, and cross-region RTT-calibrated `CostModel` selection. Make zero edits to `core/` and `specs/`.
- [ ] **Result you see.** Verified transactional storage, GPU-accelerated relational/vector analytics, and linearizable geo-replicated consensus bank reusable `PosixDisk`, `ZSet`, and `NetChaos` blocks into the CAS.
- [ ] **Unit.** Pass all Pillar 6, 7, and 8 Rung 1 adversarial controls (power-loss crash injection at every write/rename point, write-skew rejection, lying-drive torn-sector detection, `0` intermediate GPU readbacks, split-brain and crash-before-`fsync(term, votedFor)` fault injection) and Rung 2 `CostModel` targets.
- [ ] **Live.** Run a 5-node `GeoRaft` partition/crash simulation over `DurableKV` plus an `OlapEngine` multi-stage GPU query, inspect `wrela explain --plan --prose`, and confirm `holw-seed` replay passes.
- [ ] **Perf.** Fail if any Rung 2 throughput/latency/readback gate fails across held-out `S`, `M`, and `L` workloads.

## PR-72. Implement Pillar 9 (`CryptoVault`) and Pillar 10 (`NetStack`)

- [ ] **Depends on.** Milestone 1 merged on `main` (runs in parallel with `PR-71` and `PR-73`).
- [ ] **Write zone.** `archive-proofs`.
- [ ] **Files.** `archive/pillars/{crypto_vault,net_stack}/`, `tests/stage7_crypto_net_tests.rs`.
- [ ] **Change.** Fan out two disjoint security/networking shards: (a) **`CryptoVault`:** RFC-conformant **X25519**, **Ed25519**, **ChaCha20-Poly1305**, **SHA-512**, and **BLAKE3** plus a zero-copy Noise IK / TLS 1.3 authenticated record layer enforcing nonce uniqueness, proved under `ConstantTimeSecrets` leakage-trace equivalence (`NoSecretLeak`) and `LatticeGeo` finite-field arithmetic; and (b) **`NetStack`:** streaming zero-copy HTTP/2 (HPACK + stream flow control) and QUIC-style packet numbering, ACK ranges, loss recovery, and congestion control proved free of request smuggling, HPACK memory bombs, and superlinear parsing under `BoundedState` + `BoundedStepCost` + `FailClosedExternal`. Make zero edits to `core/` and `specs/`.
- [ ] **Result you see.** Constant-time modern cryptography and anti-DoS multiplexed transport live in the CAS with zero timing leaks and zero parser-smuggling bugs.
- [ ] **Unit.** Pass official RFC + Wycheproof adversarial test vectors (low-order points, non-canonical encodings, malleability, nonce reuse), pass `ConstantTimeSecrets` static leakage-trace checks on emitted `x86_64` and `arm64` code, and reject HTTP request smuggling, HPACK memory bombs, and slowloris payloads fail-closed.
- [ ] **Live.** Run an end-to-end authenticated `CryptoVault` + `NetStack` session across native `x86_64` and `arm64`, confirm bit-identical transcripts and `holw-seed` replay, and pass `./scripts/check-arch-gate.sh --base HEAD~1 --fast`.
- [ ] **Perf.** Fail if any Rung 2 throughput, allocation, or `BoundedStepCost` worst-case fuel cap fails.

## PR-73. Implement Pillar 12 (`RigidSim`), Pillar 13 (`GpuCanvas`), and Pillar 14 (`LedgerSaaS`)

- [ ] **Depends on.** Milestone 1 merged on `main` (runs in parallel with `PR-71` and `PR-72`).
- [ ] **Write zone.** `archive-proofs`.
- [ ] **Files.** `archive/pillars/{rigid_sim,gpu_canvas,ledger_saas}/`, `tests/stage7_sim_graphics_saas_tests.rs`.
- [ ] **Change.** Fan out three disjoint application/simulation shards: (a) **`RigidSim`:** deterministic 3D rigid-body physics (parallel LBVH / Morton-code radix sort, spatial hash, GJK/EPA narrowphase, `Q32.32` + `Cl(3,0,1)` PGA impulse solver, energy-drift bounds, bit-exact across `x86_64`/`arm64`/`DetWasm`/WebGPU); (b) **`GpuCanvas`:** Flexbox/Grid constraint layout solver, Unicode line breaking, Bezier/SDF glyph and path rasterization, Born-rule `Int16` amplitude HDR + $H_4$ Parseval mux + exact symplectic Helmholtz reciprocity + 8-band `i16x8` spectral transport + Sweldens wavelet gating, GPU tile binning (`par_scatter_reduce`), and incremental dirty-region updates with `0` `ReadbackBuf` stalls; and (c) **`LedgerSaaS`:** multi-tenant double-entry multi-currency ledger, RBAC/ABAC approvals, idempotent external webhooks, and offline-first browser client (`specs/targets/web/` `DomPatch` + `EvictableOriginStorage` sync/reconciliation) exercising all 14 `SafeDefaultsV1` laws plus monotonic `TenantIsolated` and `ConserveValue`. Make zero edits to `core/` and `specs/`.
- [ ] **Result you see.** Deterministic 3D physics, hardware-accelerated zero-float rendering/layout, and an audited multi-tenant enterprise web application all compile cleanly from declarative `.wrela` specs.
- [ ] **Unit.** Pass all Pillar 12, 13, and 14 Rung 1 adversarial controls (tunneling/desync rejection across CPUs and GPU, cyclic layout + hostile UTF-8 rejection, `0` `ReadbackBuf` across 60 frames, IDOR cross-tenant rejection, missing `auth` rejection, `secret` leak rejection, penny-drop conservation rejection, `<script>` XSS rendered strictly as literal text, duplicate webhook replay idempotency, and `EvictableOriginStorage` eviction recovery) and Rung 2 `CostModel` budgets.
- [ ] **Live.** Run `RigidSim`, `GpuCanvas`, and `LedgerSaaS` end to end (including browser `DomPatch` and `<canvas>` conformance in headless Node/WebGPU), inspect `wrela explain --prose` and `wrela explain --plan --prose`, and pass `holw-seed` replay.
- [ ] **Perf.** Fail if `GpuCanvas` emits any `ReadbackBuf` across 60 render ticks or if any Rung 2 throughput/latency gate fails.

## PR-74. Wire `TensorCore` into in-universe `part search` (`wrela suggest`) and non-authoritative `part mine`, and run Pillar 1 self-upgrade

- [ ] **Depends on.** Milestone 2 (`PR-71`, `PR-72`, `PR-73`) merged on `main`.
- [ ] **Write zone.** `archive-proofs` (followed by one separate blind `catalog-curation` commit under `archive/catalog/curated/`).
- [ ] **Files.** `archive/compilers/wrela_self/{search,mine}/neural/`, `archive/theories/src/wake_sleep/`, `archive/catalog/mechanical.jsonl`, `tests/stage7_neural_rsi_tests.rs`.
- [ ] **Change.** Close the in-universe neural Gödel-machine loop inside `WrelaCompiler` (zero Python/PyTorch, zero TCB changes):
  1. **Wake-sleep `DefConst` compression (`part mine`):** scan the replayed CAS corpus across all 14 pillars (`wrela profile-archive --json`), factor recurring proof and algorithmic motifs into abstract algebraic `DefConst` laws (`Semiring`, `Lattice`, `ZSet`, `DetParVm`), and retain diverse paradigm champions in MAP-Elites niches.
  2. **Offline neural synthesis and deterministic training (`part mine`, strictly non-authoritative):** run `TensorCore` (`E8`/`W(F4)` quantized AST-GNN / Transformer + `ParAD` backprop over `DetParVm` on CPU SIMD and WebGPU) over verified CAS proof graphs and `wrela falsify` counterexamples to generate cross-domain conjectures (`Conjecture` only, pre-filtered by `wrela falsify`) and candidate next-generation weight blobs `W_search'` and `W_mine'`.
  3. **In-universe neural search and `wrela suggest` policy (`part search`):** wire the frozen deterministic weight blob `W_search` directly into `part search` (guiding MCTS, e-graphs, and `ProofSketch` synthesis) AND into **`wrela suggest --hole --json`** (ranking cross-domain candidate steps before `core/seed/` pre-verification).
  4. **Real self-upgrade on Pillar 1 (`WrelaCompiler`) and cross-domain transfer proof:** run `wrela submit --json` against the frozen held-out 14-Pillar Challenge Ladder to admit and activate at least one real `ActivateAuthorized` upgrade (`specs/policy/launcher.c`) improving `WrelaCompiler` / `W_search` on unseen held-out seeds, and verify at least three distinct cross-pillar `RefThm` transfers via `wrela explain --plan --json`. Follow up with a separate blind `catalog-curation` commit naming the newly lifted wake-sleep `DefConst` abstractions from blinded `wrela catalog queue --json` dossiers.
  Make zero edits to `core/` and `specs/`.
- [ ] **Result you see.** `part mine` dreams, compresses, and trains neural search weights deterministically inside `0x07`; `part search` and `wrela suggest` use those weights to pull verified cross-domain transfers across the 14 pillars; and `WrelaCompiler` self-upgrades cleanly via `ActivateAuthorized`.
- [ ] **Unit.** Verify `part mine` remains strictly non-authoritative (negative test attempting `CoreAdmit`/`Activate` fails `0x07` check); verify bit-exact deterministic `W_search'` training across repeated runs; verify neural-backed `wrela suggest --hole --json` still maintains 100% `core/seed/` validity (0 invalid suggestions); verify >= 3 distinct cross-pillar `RefThm` entries appear in `wrela explain --plan --json` across held-out tasks; verify `ActivateAuthorized` rejects a non-improving weight blob and accepts the winning upgrade.
- [ ] **Live.** Run one complete wake-sleep + neural-train + `wrela submit --json` + `specs/policy/launcher.c` activation + blind curation cycle end to end on a fresh CAS snapshot, verify `stage1 == stage2` native self-hosting still holds, and pass cold genesis replay in `holw-seed`.
- [ ] **Perf.** Measure held-out Challenge Ladder solve rate, search fuel, and `wrela suggest` p95 latency before and after neural guidance. Fail if neural-backed `wrela suggest` exceeds 50 ms p95 or if the activated `W_search` upgrade fails to strictly beat the pre-neural symbolic incumbent on held-out search fuel.
- [ ] **Review gate.** Operator audits the `wrela explain --plan --json` cross-domain transfer report, the `ActivateAuthorized` upgrade transcript, and the blind-curated wake-sleep catalog cards.

## PR-75. Add zero-trust federated CAS overlays, `wrela archive propose`, 4 anti-slop public merge gates, and `wrela bench-ladder --json`

- [ ] **Depends on.** `PR-74` and its follow-up `catalog-curation` commit.
- [ ] **Write zone.** Two sequential single-zone PRs (`archive-proofs` first, then `kernel`).
- [ ] **Files.** Step 1 (`archive-proofs`): `archive/compilers/wrela_self/mine/federated/`, `archive/cas/manifest.json`, `tests/stage7_federated_archive_tests.rs`. Step 2 (`kernel`): `.github/workflows/public-archive-gate.yml`, `scripts/check-arch-gate.sh`, `AGENTS.md`, `.agents/skills/wrela-rsi/SKILL.md`, `docs/tcb.md`.
- [ ] **Change.** Enable zero-trust global federation and anti-slop public contributions to the Master Archive:
  1. **Step 1 (`archive-proofs`):**
     - Add `wrela cas fetch --overlay <repo-or-url> [--verify-genesis]` allowing any project to pull domain-specific federated CAS overlays and verify every fetched `v2:sha512+sha3_512` blob locally in `core/seed/` with zero trust in the remote host.
     - Add `wrela archive propose --cas <dir> --master <manifest> --json` that strips app-specific identifiers, lifts reusable local proofs (including general lemmas discovered during local app `wrela optimize <spec>` runs) to abstract `0x07` terms, proves one of three objective utility gates (**Pareto win** on Challenge Ladder / existing master theorem, **MDL archive compression win** strictly shrinking total proof bytes or replay fuel across >= `K` distinct existing master proofs with `delta_total_bytes < 0`, or **faster registered `ChkISA` checker**), checks canonical `statement_digest` deduplication (allowing re-proofs strictly when shorter/faster to replay), and packages a zero-prose Category 3a proposal bundle.
     - Add `wrela bench-ladder --json` producing a cold-reproducible 14-pillar Rung 1 to 3 scoreboard comparing Wrela against calibrated baselines.
  2. **Step 2 (`kernel`):**
     - Add `.github/workflows/public-archive-gate.yml` enforcing all four mechanical anti-slop gates on public archive PRs (pure `core/seed/` `0x07` admission + replay DoS caps with zero arbitrary Rust/C/JS code, objective Pareto/MDL/checker win, canonical deduplication + proof-shrinking replacement, and zero prose / zero edits to `archive/catalog/curated/` so blind curators assign all names).
     - Update `scripts/check-arch-gate.sh`, `AGENTS.md`, `.agents/skills/wrela-rsi/SKILL.md`, and `docs/tcb.md` documenting `wrela suggest`, `wrela hammer`, `wrela cas fetch --overlay`, `wrela archive propose`, and the public archive gate, with zero edits to `core/seed/` or `specs/policy/launcher.c`.
- [ ] **Result you see.** Developers worldwide can build `.wrela` apps, share federated domain CAS overlays with zero trust, and automatically upstream general verified math, algorithms, and checkers to the Master Archive while mechanical anti-slop gates reject tautology spam, proof bloat, app-specific junk, and name squatting.
- [ ] **Unit.** Verify `wrela cas fetch --overlay --verify-genesis` accepts valid federated overlays and rejects a 1-byte tampered blob; verify `wrela archive propose` and the public gate reject tautology spam (`(x + 0) + 0 = x`), bloated duplicate proofs, single-app struct lemmas failing cross-proof MDL compression, arbitrary non-`0x07` code, and self-named curated cards, while accepting a genuine shorter proof (shrinking the master ledger), a cross-proof MDL `DefConst`, and a faster `ChkISA` checker.
- [ ] **Live.** Run a simulated external app repo proposing one genuine MDL compression lemma and one spam lemma against a local Master Archive checkout, confirm clean pass/reject verdicts, run `wrela bench-ladder --json`, and pass `scripts/check-arch-gate.sh --base main --full`.
- [ ] **Perf.** Measure `wrela archive propose` and `public-archive-gate` validation time on a 2,000-entry CAS store. Fail if anti-slop gate checking exceeds 30 seconds or if canonical deduplication exceeds 250 ms.
- [ ] **Review gate.** Operator audits `.github/workflows/public-archive-gate.yml`, the MDL compression threshold `K`, the final 14-pillar `wrela bench-ladder --json` scoreboard, and [tcb.md](tcb.md).

---

## Intentionally deferred scope

- **Reaching Rung 3 parity with 20-year hand-tuned C/CUDA baselines on every single pillar simultaneously during the initial Stage 7 pass.** Stage 7 requires Rung 1 and Rung 2 across all 14 pillars plus real neural RSI self-improvement and federated upstreaming; Rung 3 frontier pushing continues open-endedly via autonomous RSI and public submissions after `PR-75`.
- **NVIDIA PTX / CUDA Tensor Core backend (`specs/targets/ptx/`).** Deferred until WebGPU compute benchmarks on `TensorCore` and `OlapEngine` justify vendor-specific PTX tables.
- **Downstream end-user applications (such as custom workstations or domain products).** Built outside the core compiler roadmap as real consumer projects dogfooding Wrela and upstreaming reusable discoveries via `wrela archive propose`.

## What stays unproven

- Whether in-universe `TensorCore` neural search outperforms pure symbolic `wrela catalog match` + e-graphs + `K_lrat` across all 14 pillars before the CAS exceeds tens of thousands of curated theorems.
- Whether the MDL cross-proof compression threshold (`K` distinct existing master proofs) needs empirical tuning once real external developers start submitting domain libraries via `wrela archive propose`.
- How much Rung 3 headroom remains on `TensorCore`, `OlapEngine`, and `GpuCanvas` under WebGPU compute versus native Vulkan/PTX without CompCert AOT compilation of hot `ChkISA` checkers.
