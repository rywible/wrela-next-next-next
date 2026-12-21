# Wrela 14-Pillar Challenge Ladder and In-Universe Neural RSI (Post-Stage 6)

This document defines the post-Stage-6 recursive self-improvement (RSI) benchmark suite and cross-domain knowledge-building architecture for Wrela, extending [wrela-target-architecture.md](wrela-target-architecture.md) and [wrela-stage6-native-targets-plan.md](wrela-stage6-native-targets-plan.md), and executed in Stage 7 ([wrela-stage7-challenge-ladder-plan.md](wrela-stage7-challenge-ladder-plan.md), `PR-67` to `PR-75`).

## Purpose and anti-Goodharting design

Undirected theory mining stalls by filling the archive with trivial identities that never help synthesize real systems. The Challenge Ladder anchors autonomous RSI, paradigm-seeding agent swarms, and in-universe neural search on **14 deep, orthogonal computing pillars** spanning compilers, solvers, databases, distributed systems, cryptography, AI inference/training, lattice/tensor geometry, physics, graphics, networking, and enterprise web software.

Every pillar obeys four mechanical rules:

1. **CODEOWNERS-locked specifications (`specs/contracts/challenge_ladder/`):** every pillar contract lives in Category 2 (`specs/`) under all 14 `SafeDefaultsV1` laws (with any relaxation listed explicitly in `wrela explain --prose` and `wrela defaults --audit`). RSI agents can never edit or weaken a benchmark to pass it.
2. **Disjoint procedural held-out suites:** each pillar ships with a frozen deterministic workload generator producing unseen tasks across scales (`S`, `M`, `L` with disjoint train vs. held-out seeds) plus hostile adversarial inputs (`FailClosedExternal`, crash points, partitions, timing probes, XSS, IDOR, zip bombs, packet smuggling).
3. **Three progressive rungs per pillar:**
   - **Rung 1 (Correctness + Adversarial Negative Controls):** proves all functional, security, and crash invariants and rejects every adversarial test.
   - **Rung 2 (Real Algorithms Required):** hits strict calibrated `CostModel` latency, memory, and throughput caps that brute-force implementations cannot pass (forcing B-trees/LSMs, CDCL+LRAT, GPU residency, BVH, tANS, NTT, graph-coloring regalloc).
   - **Rung 3 (Multi-Silicon Frontier):** matches or beats hand-tuned C, Rust, and WebGPU industry baselines across `x86_64`, `arm64`, and WebGPU with zero soundness compromises.
4. **Zero TCB growth:** every algorithm, data structure, proof checker, neural model, and training loop lives untrusted in `archive/` (Category 3a once admitted by `core/seed/`). Zero lines are added to `core/seed/` (~800 LOC) or `specs/policy/launcher.c` (~100 LOC).

---

## The 14 Challenge Pillars

### Group A: Direct RSI multipliers (improving these accelerates every other pillar)

#### 1. `WrelaCompiler` + `CheckerForge` (Self-Hosting Compiler & Prover)
- **Core specification:** full `.wrela` lexing, parsing, 14-law `SafeDefaultsV1` elaboration, bijective Controlled-English rendering, e-graph equality saturation, `CheckIR -> ChkISA` compilation, `ProofSketch` (`calc`) elaboration, and native `stage1 == stage2` self-compilation over `WrelaCompiler` itself.
- **Adversarial and negative controls:** 1-byte tamper rejection, non-vacuity and counterexample checks, forged `ProofSketch` / hole rejection, and determinism across `x86_64` and `arm64`.
- **Deep algorithms required (Rung 2 to 3):** congruence closure, normalization-by-evaluation (NbE), DAG-compressed `.holb`, discrimination-tree unification indexing, and wake-sleep `DefConst` library compression.
- **Reusable `0x07` CAS blocks banked:** general AST/IR rewriting, verified parser combinators, equational proof automation, and reusable `ChkISA` checker templates.

#### 2. `VerifiedSolver` (CDCL SAT + Linear Arithmetic + `QF_BV`)
- **Core specification:** DPLL/CDCL SAT solver emitting kernel-checkable **LRAT** proofs, Simplex/Farkas linear integer arithmetic solver emitting Farkas certificates, and bitvector theory solver (`QF_BV`) evaluated on unseen DIMACS and SMT-LIB families.
- **Adversarial and negative controls:** forged LRAT proof clauses, unsatisfiable-on-sat claims, integer-overflow Farkas witnesses, and exponential blowup caps (`BoundedStepCost`).
- **Deep algorithms required (Rung 2 to 3):** watched-literal unit propagation, 1-UIP conflict-driven clause learning, VSIDS/LBD restarts, clause deletion, and unconditional **`K_lrat` and `K_farkas` `ChkISA` proof checkers** registered in `core/seed/`.
- **Reusable `0x07` CAS blocks banked:** a verified SAT/SMT/ILP decision oracle directly callable by `part search` to discharge scheduling, register allocation, type checking, and RBAC policy proofs across all other pillars.

#### 3. `SuperOpt` (Native Register Allocator, Vectorizer & Superoptimizer)
- **Core specification:** native code generator targeting `specs/targets/{linux_x86_64,linux_arm64,wasm,webgpu}/` with graph-coloring/linear-scan register allocation, instruction scheduling, branchless/SWAR/SIMD auto-vectorization, magic-number division, and `ConstantTimeSecrets` lowering.
- **Adversarial and negative controls:** register-clobber mutation tests, secret-dependent branch/load rejection under `ConstantTimeSecrets`, and 10k differential execution tests on real silicon.
- **Deep algorithms required (Rung 2 to 3):** SSA liveness and interference graphs, register coalescing, instruction peephole superoptimization, and SIMD strip-mining over `DetParVm`.
- **Reusable `0x07` CAS blocks banked:** faster native lowering passes that directly speed up `WrelaCompiler` and Pillars 4 through 14.

#### 4. `TensorCore` (Verified AI Inference & Deterministic Training Engine)
- **Core specification:** quantized and block-scaled Transformer, ternary/BitNet, Coxeter `W(F4)` (`0.6875 b/e`), and `E8` root-shell (`1.0`/`0.375 b/w`) inference plus deterministic reversible integer reverse-mode autodiff (`ParAD` DeltaNet) and training (`GEMM`, FlashAttention-style tiled attention, RMSNorm, RoPE, Signed Deadzone Extrinsic Cavity `<THINK>` heads, `VecSD-2` bounded recurrence, paged KV-cache, AdamW/SGD) over `DetParVm` and WebGPU with explicit quantization error bounds (`override ExactArithmetic`).
- **Adversarial and negative controls:** gradient-check finite-difference negative controls, NaN/overflow trap rejection, quantization bound violations, and bit-exact training reproducibility across CPU SIMD and WebGPU.
- **Deep algorithms required (Rung 2 to 3):** shared-memory tiled GEMM, FlashAttention online softmax fusion (`par_map_fuse` + `par_reduce`), GPU-resident weight/activation buffers (`Rep = GpuBuf`), and zero per-layer `ReadbackBuf` stalls.
- **Reusable `0x07` CAS blocks banked:** verified GPU/SIMD neural forward and backward engines that run Wrela's **own in-universe neural search (`part search`) and offline neural synthesis/training (`part mine`)** with zero Python or PyTorch runtime dependency.

#### 5. `VerifiedZstd` (Lossless Compression Codec)
- **Core specification:** bidirectional streaming lossless compression (`decompress(compress(x)) == Ok(x)`) with LZ77 sliding-window match finding, Huffman and tANS (FSE) entropy coding, checksum framing, and strict memory bounds on adversarial inputs.
- **Adversarial and negative controls:** crafted zip bombs (10 KiB -> 10 GiB expansion rejected fail-closed under `BoundedState` + `FailClosedExternal`), truncated/corrupted frames, and 1-bit flip detection.
- **Deep algorithms required (Rung 2 to 3):** hash-chain/binary-tree LZ77 matchers, prefix-free canonical Huffman tables, tabled asymmetric numeral systems (tANS), and fast branchless bit-stream decoders.
- **Reusable `0x07` CAS blocks banked:** entropy-coding bijections and fast verified compression directly shrinking Wrela's durable CAS packs and `.holb` proof streams.

---

### Group B: Systems, databases, distributed systems, and cryptography

#### 6. `DurableKV` (ACID MVCC Transactional Storage Engine)
- **Core specification:** multi-key Serializable and Snapshot-Isolation ACID transactions, crash-consistent WAL over `PosixDisk`, point lookups, range scans, atomic prefix deletes, background compaction, and verified live schema migration (`ValidMigration`).
- **Adversarial and negative controls:** power-loss crash injection at every write, reorder, sector-tear, and pre-`fsync(parent_dir)` point; lying-drive torn-sector corruption detection via `v2:sha512+sha3_512` hash chains; write-skew anomaly tests.
- **Deep algorithms required (Rung 2 to 3):** MVCC version chains, B+ tree or LSM-tree leveled compaction with Bloom filters, group-commit WAL batching (explicit `override ExactEffectOrder`), and zero-copy page encoding.
- **Reusable `0x07` CAS blocks banked:** crash-consistent disk layouts, MVCC concurrency proofs, and verified B+/LSM compaction invariants.

#### 7. `OlapEngine` (GPU-Accelerated Relational + Vector Query Engine)
- **Core specification:** multi-table relational algebra (`FILTER`, `PROJECT`, `HASH JOIN`, `SORT-MERGE JOIN`, `GROUP BY`, `ORDER BY`, `TOP-K`) plus exact and bounded-error nearest-neighbor (`ANN`) vector search over millions of rows.
- **Adversarial and negative controls:** empty/skewed join keys, integer overflow on sum/count aggregations (`NoSilentWrap`), recall/distance error-bound violations, and `0` intermediate `ReadbackBuf` stalls during multi-stage query execution.
- **Deep algorithms required (Rung 2 to 3):** GPU-resident columnar SoA buffers (`Rep = GpuBuf`), fused filter/projection shaders (`par_map_fuse`), `par_scan` stream compaction, parallel radix sort, `par_scatter_reduce` hash aggregation, IVF/HNSW vector indexes, and batched `SubmitComputeBatch`.
- **Reusable `0x07` CAS blocks banked:** general relational and DBSP/Z-set incremental view maintenance (IVM) operators plus zero-ping-pong GPU query pipelines.

#### 8. `GeoRaft` (Multi-Region Linearizable Consensus Cluster)
- **Core specification:** replicated state machine across `2f + 1` nodes over `NetChaos` + `PosixDisk` guaranteeing global linearizability, durability across `f` node crashes (surviving lying SSDs on up to `f` nodes), dynamic joint-consensus membership changes, and log compaction/snapshotting.
- **Adversarial and negative controls:** arbitrary packet drops, duplicates, reorderings, asymmetric network partitions, stale-leader read attempts, crash-before-`fsync(term, votedFor)` fault injection, and split-brain negative controls.
- **Deep algorithms required (Rung 2 to 3):** pipelined batched `AppendEntries`, leader leases, snapshot streaming, and cross-region RTT-calibrated `CostModel` selection across Raft, Flexible Paxos, EPaxos, and explicit `BoundedStaleness` follower reads.
- **Reusable `0x07` CAS blocks banked:** `NetChaos` formal fault model, quorum intersection proofs, replicated log invariants, and linearizability refinement combinators.

#### 9. `CryptoVault` (Constant-Time Cryptography + Noise/TLS 1.3 Record Layer)
- **Core specification:** RFC-conformant **X25519** (`2^255 - 19` scalar multiplication), **Ed25519** signatures, **ChaCha20-Poly1305** AEAD, **SHA-512** and **BLAKE3**, and a zero-copy Noise IK / TLS 1.3 authenticated record-layer state machine enforcing strict nonce uniqueness.
- **Adversarial and negative controls:** official Wycheproof adversarial test vectors (low-order curve points, non-canonical field encodings, malleability, nonce reuse), `ConstantTimeSecrets` leakage-trace verification rejecting any secret-dependent branch or memory address, and `NoSecretLeak` zeroization checks.
- **Deep algorithms required (Rung 2 to 3):** multi-limb Solinas/Montgomery 255-bit modular field arithmetic proved via `0x07` polynomial/ring checkers, Montgomery ladder constant-time scalar multiplication, and zero-allocation authenticated framing.
- **Reusable `0x07` CAS blocks banked:** constant-time multi-limb finite-field arithmetic and verified authenticated transport state machines.

#### 10. `NetStack` (Zero-Copy Multiplexed Protocol Stack)
- **Core specification:** streaming binary framing and state machine for HTTP/2 (HPACK header compression + per-stream flow control) and QUIC-style packet numbering, loss detection, ACK ranges, and congestion control.
- **Adversarial and negative controls:** HTTP request smuggling payloads, HPACK memory-bomb tables (`BoundedState`), slowloris / algorithmic-complexity DoS packets (`BoundedStepCost`), out-of-order/replayed packet floods (`FailClosedExternal`).
- **Deep algorithms required (Rung 2 to 3):** zero-copy ring buffers, incremental finite-state decoders, bounded sliding-window flow control, and provably linear-time packet parsing.
- **Reusable `0x07` CAS blocks banked:** verified zero-copy binary parser combinators and anti-DoS streaming protocol machines.

---

### Group C: Lattice/tensor geometry, simulation, and graphics

#### 11. `LatticeGeo` (Lattice Math, Polyhedral Scheduling & Geometric/Tensor Algebra)
- **Core specification:** `E8` 240-root-shell quantization (`1.0`/`0.375 b/w`, `WHT-8`, Conway-Sloane $D_8 \cup (D_8 + \frac{1}{2})$), 4D Coxeter $W(F_4)$ (`0.6875 b/e`) and $B_4$ (`0.5625 b/e`) operators, 24D Leech lattice ($\Lambda_{24}$) + Golay $G_{24}$ (`[24, 12, 8]`) 3-error syndrome coding, integral octonions (Degen 8-square norm), Number-Theoretic Transforms (**NTT**), LLL/BKZ basis reduction, polyhedral loop-nest transforms, Projective Geometric Algebra (`Cl(3,0,1)` PGA) + exact adaptive geometric predicates (orientation, incircle, Delaunay/Voronoi), and sparse/dense tensor contractions (Einsum, CSR/CSF).
- **Adversarial and negative controls:** degenerate collinear/cocircular geometry inputs (testing exact predicates where naive floating-point breaks), non-unimodular invalid loop transforms, NTT modular-reduction edge cases, and sparse-index out-of-bounds attacks.
- **Deep algorithms required (Rung 2 to 3):** Cooley-Tukey / Gentleman-Sande radix-2/4 NTT butterflies over `DetParVm`, unimodular lattice transformations and tile-size feasibility checks, Clifford multivector algebra, and compressed sparse tensor kernels.
- **Reusable `0x07` CAS blocks banked:** cross-cutting math accelerating post-quantum lattice crypto (`CryptoVault`), polynomial `ChkISA` checkers (`CheckerForge`), loop tiling (`SuperOpt` and `TensorCore`), and 3D geometry (`RigidSim` and `GpuCanvas`).

#### 12. `RigidSim` (Deterministic 3D Physics & Spatial Simulation)
- **Core specification:** thousands of interacting 3D rigid bodies with broadphase collision culling, narrowphase contact manifold generation, impulse/PBD contact resolution, catalog-pinned `Q32.32` linear algebra (`Vec3`, `Mat3`, `Quat`, PGA), explicit energy-drift error bounds (`override ExactArithmetic`), and bit-exact determinism across `x86_64`, `arm64`, `DetWasm`, and WebGPU.
- **Adversarial and negative controls:** high-velocity tunneling cases, stacked resting-contact jitter/divergence, NaN/overflow impulses, and cross-architecture replay desync tests for rollback netcode.
- **Deep algorithms required (Rung 2 to 3):** parallel LBVH / Morton-code radix sort (`par_scan`), spatial hashing, GJK/EPA convex narrowphase, and GPU-resident multi-tick stepping with zero per-tick `ReadbackBuf` stalls.
- **Reusable `0x07` CAS blocks banked:** spatial acceleration structures (BVH, Morton codes), deterministic fixed-point 3D kinematics, and rollback-safe simulation patterns.

#### 13. `GpuCanvas` (Hardware-Accelerated Layout, Typography & Vector Renderer)
- **Core specification:** Flexbox and Grid constraint layout solver, Unicode line breaking, cubic Bezier and Signed-Distance-Field (SDF) glyph/path rasterization, Born-rule `Int16` amplitude HDR + $H_4$ Parseval multiplexing + exact symplectic Helmholtz reciprocity + 8-band `i16x8` spectral transport + Sweldens wavelet gating, tile-based GPU compositor (`PresentTexture`), and incremental dirty-region recomputation.
- **Adversarial and negative controls:** cyclic or unsatisfiable layout constraints, deeply nested UI trees (`BoundedStepCost`), hostile UTF-8/bidi/glyph outlines (`FailClosedExternal`), and 0 `ReadbackBuf` stalls across a 60-frame render trace.
- **Deep algorithms required (Rung 2 to 3):** incremental layout diffing (IVM/Z-sets), `par_scatter_reduce` GPU tile binning, analytical anti-aliased Bezier/SDF coverage shaders in WebGPU, and dirty-rect culling (`override ExactEffectOrder`).
- **Reusable `0x07` CAS blocks banked:** verified GPU rendering and layout primitives powering Wrela's WebGPU `<canvas>` browser target directly.

---

### Group D: Enterprise applications and full `SafeDefaultsV1` audit

#### 14. `LedgerSaaS` (Multi-Tenant Financial Ledger & Offline-First Web App)
- **Core specification:** multi-tenant double-entry multi-currency ledger, role/attribute approval workflows, idempotent external payment webhooks, and offline-first browser client (`specs/targets/web/` `DomPatch` + `EvictableOriginStorage` optimistic sync and server reconciliation).
- **Adversarial and negative controls:** exercises all 14 `SafeDefaultsV1` laws plus monotonic `ProjectDefaults` (`TenantIsolated` anti-IDOR cross-tenant read/write rejection, `ExplicitAuthorization` missing-auth rejection, `NoSecretLeak` PII-in-logs rejection, `ConserveValue` penny-drop/rounding conservation rejection, `<script>` XSS payload rendered strictly as literal text via `SetText`, duplicate webhook replay idempotency, and `EvictableOriginStorage` eviction recovery).
- **Deep algorithms required (Rung 2 to 3):** incremental materialized balance views, conflict-free offline sync/reconciliation, and readable `wrela explain --prose` compliance audits.
- **Reusable `0x07` CAS blocks banked:** multi-tenant RBAC/ABAC verification patterns, double-entry conservation libraries, and offline-first browser/server reconciliation templates.

---

## Cross-domain transfer map

Because all 14 pillars live inside one `0x07` HOL-W universe, wake-sleep `DefConst` compression (`part mine`) lifts concrete theorems into abstract algebraic structures (semirings, lattices, Z-sets, `DetParVm`) that transfer automatically across unrelated pillars:

| Abstract `0x07` building block | Originating pillar(s) | Downstream pillars accelerated automatically |
| --- | --- | --- |
| **Semiring `par_scan` / `GEMM`** | `TensorCore`, `LatticeGeo` | `OlapEngine` (radix sort, compaction), `RigidSim` (LBVH Morton sort), `GpuCanvas` (line breaking), `NetStack` (parallel lexer/parser automata) |
| **Polyhedral lattice tiling** | `LatticeGeo` | `TensorCore` (FlashAttention & GEMM VRAM tiles), `GpuCanvas` (GPU 2D raster tiles), `SuperOpt` (CPU cache blocking & SIMD) |
| **NTT finite-field polynomial mul** | `LatticeGeo` | `CryptoVault` (post-quantum lattice crypto & big-int mul), `WrelaCompiler` / `CheckerForge` (fast polynomial ring checkers) |
| **DBSP / Z-set incremental view maintenance** | `OlapEngine`, `DurableKV` | `GpuCanvas` (incremental UI layout recomputation), `WrelaCompiler` (incremental parsing & checking), `LedgerSaaS` (materialized balances) |
| **Verified `K_lrat` & `K_farkas` oracles** | `VerifiedSolver` | `SuperOpt` (graph-coloring register allocation), `LedgerSaaS` (complex RBAC/ABAC policy isolation), `WrelaCompiler` (`part search` subgoal solving) |
| **GPU-resident `Rep = GpuBuf` + `par_map_fuse`** | `OlapEngine`, `TensorCore` | `RigidSim`, `GpuCanvas`, and in-universe neural search/training inside `WrelaCompiler` |
| **Verified `tANS` / LZ77 compression** | `VerifiedZstd` | Durable CAS release bundles (`wrela-cas-<tag>`), `.holb` proof storage, `DurableKV` SSTable compression, `NetStack` payload compression |
| **Projective Geometric Algebra (`Cl(3,0,1)`)** | `LatticeGeo` | `RigidSim` (unified rigid transforms & contacts), `GpuCanvas` (2D/3D vector transforms & clipping) |

---

## In-universe neural search and offline neural synthesis/training

Both neural search (`part search`) and offline neural synthesis and training (`part mine`) live **inside the `0x07` proof universe** as verified `.wrela` modules over `TensorCore` and `DetParVm`, with zero external Python or PyTorch runtime and zero TCB growth:

```text
+-----------------------------------------------------------------------+
| Durable CAS (Category 3a verified proofs across all 14 pillars)       |
| + Blind-curated catalog (archive/catalog/) + falsification traces     |
+-----------------------------------------------------------------------+
        |                                                       ^
        | verified proof graphs & failed counterexamples        | permanent verified theorems,
        v                                                       | abstractions & promoted weights
+----------------------------------------------------+          |
| part mine (0x07-verified, STRICT NON-AUTHORITY)    |          |
|  - Wake-sleep DefConst abstraction compression     |          |
|  - Offline neural synthesis / cross-domain dreaming|          |
|  - Deterministic TensorCore backprop training on   |          |
|    CPU SIMD / WebGPU -> emits W_search', W_mine'   |          |
|  - Pre-filters via wrela falsify (< 200 ms)        |          |
|  - Allowed effects: Conjecture, CatalogEntry ONLY  |          |
+----------------------------------------------------+          |
        | Conjectures, ProofSketches, candidate weights W'      |
        v                                                       |
+----------------------------------------------------+          |
| part search (0x07-verified, DetParVm)              |          |
|  - In-universe neural policy/value guidance        |          |
|    (TensorCore quantized Transformer / AST-GNN)    |          |
|  - Combines neural leaps with symbolic catalog     |          |
|    match, e-graphs, Levin/MCTS, K_lrat, CheckIR    |          |
|  - Retains diverse paradigms in MAP-Elites niches  |          |
+----------------------------------------------------+          |
        | Candidate binaries, proofs & weight upgrades          |
        v                                                       |
+----------------------------------------------------+          |
| part check + core/seed/ (~800 LOC C99 Layer 0)     | ---------+
| + specs/policy/launcher.c (~100 LOC ActivateAuth)  |
|   - 100% mathematical verification (0 hallucination)
|   - Promotes only on strict held-out Challenge Ladder utility win
+----------------------------------------------------+
```

### Pairing two complementary RSI workflows

1. **Paradigm-seeding coding-agent swarms (wide creative leaps):** dispatch coding agents to introduce radically new computing paradigms across the 14 pillars (congruence closure, LRAT/Farkas, polyhedral tiling, NTT, PGA, FlashAttention, B+/LSM, GeoRaft, constant-time curves) and retain early prototypes in **MAP-Elites niches** so new paradigms can mature before beating incumbents globally.
2. **Continuous in-universe Gödel-machine loop (compounding cross-pollination):** run `part mine` offline to lift recurring patterns across pillars into abstract `DefConst` laws (semirings, lattices, Z-sets), synthesize cross-domain conjectures, and train next-generation `W_search'` / `W_mine'` weights deterministically via `TensorCore`; feed those into `part search` against the frozen held-out Challenge Ladder; promote only winners that prove `ActivateAuthorized` in `core/seed/`; and blind-curate every newly banked theorem into `archive/catalog/curated/`.

## What stays unproven

- How large the verified CAS proof corpus must grow before in-universe neural search (`TensorCore` AST-GNN/Transformer inside `part search`) outperforms pure symbolic `wrela catalog match` + e-graphs + `K_lrat` on wall-clock time per solved benchmark.
- Whether wake-sleep `DefConst` compression automatically discovers clean algebraic abstractions (such as semirings and Z-sets) without occasional human or agent paradigm-seeding guidance.
- Whether training `W_search'` strictly on verified CAS proofs and falsification traces overfits to earlier pillars if the frozen held-out Challenge Ladder seeds are not periodically refreshed with new unseen problem families.
