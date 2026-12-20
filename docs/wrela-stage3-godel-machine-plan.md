# Wrela Stage 3 Gödel machine plan (PR-32 to PR-41)

This standalone plan extends [wrela-archive-evolution-plan.md](wrela-archive-evolution-plan.md) (PR-16 through PR-31) into Stage 3 of [wrela-self-improving-architecture.md](wrela-self-improving-architecture.md). It covers four independent tracks that harden performance measurement, expand proof checking without bloating `core/`, enable scalable self-improving archive checkers, and expose real-world effects plus agent-first diagnostics:

1. **Bounded-error cost model and automated multi-silicon calibration (PR-32 to PR-33).** Turns `CostModel` from a point estimate into a calibrated `+/- alpha` interval with 32 KiB (L1) and 256 KiB (L2) working-set capacity tracking inside the Gödel switch gate, backed by a scheduled GitHub Actions workflow running ephemeral GCP Cloud Batch Spot jobs across modern (`c3`, `c3d`, `c4a`) and commodity-cache (`n1`) machines under Wasmtime and Node/V8 in both warm-cache and cold-cache modes.
2. **Las Vegas fallback and proved-error-bound verification (PR-34 to PR-36).** Ships unproved fast candidates inside `eps = 0` certifying-fallback wrappers, formalizes finite probability and randomized checkers (`eps <= 2^-128`) in the archive, and enforces commit-then-challenge risk budgets with automatic fallback to `eps = 0` incumbents.
3. **Scalable `DetVm`, universal bytecode bridge, and O(1) composite checkers (PR-37 to PR-39).** Replaces the fixed 4 MiB per-call allocation cap with page-metered reusable scratch memory (up to 256 MiB), lands the approved PR-25 `DetVm` bytecode bridge over that final VM semantics, and adds an O(1) tag-dispatched checker table to `core/` so specialized archive checkers (`K_1.wasm`, `K_2.wasm`, ...) accelerate compact proof formats while native Rust `K_0` stays the zero-overhead fallback.
4. **Typed effects, nondeterministic refinement, and agent-first `wrela explain --json` (PR-40 to PR-41).** Extends `.wrela` with pure data-only `effect`, `emit`, and zero-copy `buffer` declarations executed by a thin host shell outside `core/`, supports opt-in nondeterministic and effect-equivalence contracts to avoid overspecification, and ships a strictly diagnostic constraint profiler with proved relaxation patches and distinguishing traces in `wrela check --json` and `wrela explain --json`.

Companion documents:

- Prior execution plan (PR-16 to PR-31): [wrela-archive-evolution-plan.md](wrela-archive-evolution-plan.md)
- Next execution plan (PR-42 to PR-51): [wrela-stage4-trust-architecture-plan.md](wrela-stage4-trust-architecture-plan.md)
- Target system model and Gödel-machine boundary: [wrela-self-improving-architecture.md](wrela-self-improving-architecture.md)
- Trusted computing base specification: [tcb.md](tcb.md)

## PRs in landing order

| Phase | PR | Title | Review-gated |
| --- | --- | --- | --- |
| F. Cost bounds and calibration | PR-32 | Add calibrated `alpha` error-band dominance to `CostModel` and switch gate | Yes |
| F. Cost bounds and calibration | PR-33 | Add scheduled GitHub Actions multi-silicon GCP calibration workflow | Yes |
| G. Fallback and error-bound proofs | PR-34 | Add Las Vegas certifying fallback wrappers in the archive | No |
| G. Fallback and error-bound proofs | PR-35 | Formalize finite probability and proved-error-bound checkers | No |
| G. Fallback and error-bound proofs | PR-36 | Add commit-then-challenge risk ledger and adaptive escalation | Yes |
| H. Scalable `DetVm` and composite checkers | PR-37 | Replace fixed 4 MiB `DetVm` cap with page-metered reusable scratch memory | Yes |
| H. Scalable `DetVm` and composite checkers | PR-38 | Land the approved `DetVm` universal bytecode bridge | Yes |
| H. Scalable `DetVm` and composite checkers | PR-39 | Add an O(1) tag-dispatched composite checker hook to `core/` | Yes |
| I. Effects and agent-first diagnostics | PR-40 | Add typed `effect`, `emit`, and zero-copy `buffer` contracts to `.wrela` | Yes |
| I. Effects and agent-first diagnostics | PR-41 | Add constraint-profiler relaxation synthesis and `wrela check/explain --json` | No |

## Dependency graph

Four tracks run largely in parallel after PR-31. Track 1 (PR-32 to PR-33), Track 2 (PR-34 to PR-36), and Track 4 (PR-40 to PR-41) make zero edits to `core/`. Track 3 (PR-37 to PR-39) contains the only PRs allowed to touch `core/` and `docs/tcb.lock`. PR-37 lands before PR-38 (finalizing page-metered `DetVm` semantics once) and before PR-40 (giving bulk `buffer` machines > 4 MiB linear memory).

```text
PR-16 + PR-21 + PR-30 ──────────────────────────────► PR-32 (CostModel alpha error band) ──► PR-33 (GitHub Actions GCP calibration)
                                                           │
PR-18 + PR-20 + PR-30 ──────────────────────────────► PR-34 (Las Vegas certifying fallback)
                                                           │
PR-29 (Decision procedures) ────────────────────────► PR-35 (Probability & error-bound checkers)
                                                           │
PR-16 + PR-21 + PR-31 ─────────────────────────────────────┴──► PR-36 (Commit-challenge risk ledger & escalation)

PR-23 (TCB lock) ──► PR-37 (Page-metered reusable DetVm scratch memory)
                          ├── PR-25 ──► PR-38 (Universal bytecode bridge) ── PR-31 ──► PR-39 (O(1) composite checker hook)
                          └── PR-16 + PR-20 ──► PR-40 (Typed effects & buffers in .wrela)
                                                     │
PR-26 + PR-28 + PR-32 ───────────────────────────────┴──► PR-41 (Constraint profiler & wrela check/explain --json)
```

### File ownership summary

| PR | Primary directories and files touched |
| --- | --- |
| PR-32 | `archive/policy/src/{cost_model.rs,utility.rs,activate.rs}`, `archive/policy/calibration/`, `tools/wrela_cli/src/` |
| PR-33 | `.github/workflows/cost-calibration.yml`, `scripts/calibrate-gcp-batch.sh`, `archive/policy/calibration/`, `docs/tcb.md` |
| PR-34 | `archive/theories/`, `archive/optimizers/`, `archive/provers/`, `archive/policy/src/{cost_model.rs,utility.rs}` |
| PR-35 | `archive/theories/`, `archive/checkers/`, `archive/provers/` |
| PR-36 | `archive/policy/src/{domain.rs,utility.rs,activate.rs}`, `tools/wrela_cli/src/` |
| PR-37 | `core/src/{wasm.rs,hol.rs,core.rs}`, `core/tests/`, `archive/policy/src/cost_model.rs`, `docs/tcb.md`, `docs/tcb.lock` |
| PR-38 | `archive/theories/`, plus `core/src/*.rs`, `docs/tcb.md`, `docs/tcb.lock` only if PR-25 proved a missing bridge schema is required |
| PR-39 | `core/src/{core.rs,cas.rs}`, `archive/theories/`, `archive/checkers/`, `archive/provers/`, `archive/policy/src/activate.rs`, `docs/tcb.md`, `docs/tcb.lock` |
| PR-40 | `tools/wrela_lower/src/`, `archive/theories/`, `archive/machines/`, `archive/policy/src/domain.rs`, `tools/wrela_cli/src/` |
| PR-41 | `archive/discovery/`, `archive/provers/`, `archive/policy/src/`, `tools/wrela_cli/src/` |

### Trust-boundary placement

| Mechanism | `core/` (Layer 1 TCB) | `archive/policy/` (Layer 2 Gate) | `archive/` (Layer 3 Evolvable) |
| --- | --- | --- | --- |
| Calibrated `alpha` error-band cost model (`PR-32`) | Zero changes | Pinned `alpha` interval bounds, 32 KiB / 256 KiB capacity-miss tracking, `V_D_lower(installNow) > V_D_upper(continue)` check, Goodhart detector | Search candidates scored deterministically under pinned `CostModel` |
| Automated GCP multi-silicon calibration (`PR-33`) | Zero changes | Versioned `(CostModel, alpha)` snapshot updated only via review-gated PR | Pareto frontier corpus evaluated out-of-loop on `c3`, `c3d`, `c4a`, and `n1` in warm and cold cache modes |
| Las Vegas certifying fallback (`PR-34`) | Zero changes | Score expected fuel alongside hard worst-case fuel cap | Wrapper Wasm, runtime validator `D`, verified fallback `P_verified`, soundness proof of `D` |
| Finite probability and error-bound checkers (`PR-35`) | Zero changes | None | Finite probability theory, union bounds, Schwartz-Zippel, Freivalds, randomized checkers |
| Commit-then-challenge and risk escalation (`PR-36`) | Zero changes | `ProbabilisticBound` scope, post-commit host entropy, `(1 - eps) * V_fast - eps * L_bug` switch check, cumulative `sum eps_i` ledger, automatic fallback to `eps = 0` | Background proof escalation jobs from `eps` to `0` |
| Page-metered reusable `DetVm` memory (`PR-37`) | Grow-on-demand scratch buffer, dirty-page zeroing, page fuel metering, configurable cap up to 256 MiB | Enforce deployment-specific memory caps | Larger real apps and proof-DAG `K_1.wasm` checkers |
| Universal `DetVm` bytecode bridge (`PR-38`) | Optional minimal operational bridge only if PR-25 proved it underivable | Match universal byte-level obligations | Lifting lemmas and symbolic bytecode theories |
| O(1) tag-dispatched composite checkers (`PR-39`) | O(1) `checker_id` table lookup and chronological replay, native Rust `K_0` unchanged | Switch authorization and audit logging | `Prov_HOLW` definition, `K_1.wasm`, `K_2.wasm`, compact proof formats, prover-side fallback to `K_0` |
| Typed `effect`, `emit`, and zero-copy `buffer` (`PR-40`) | Zero changes | Match exact or opt-in quotient effect obligations, host shell executes emitted effects outside `core/` | Effect theories, WAL batching and dirty-rect equivalence lemmas, `DurableStore` and `Renderer` machines |
| Constraint profiler and `wrela check/explain --json` (`PR-41`) | Zero changes | Strictly advisory diagnostics, zero mutation of active contracts or `ledger.jsonl` | Counterfactual relaxation probes, `C_strict ==> C_weak` and `C_weak ==> UserInvariants` proofs, minimal distinguishing traces |

---

## PR-32. Add calibrated `alpha` error-band dominance to `CostModel` and switch gate

- [ ] **Depends on.** PR-16, PR-21, PR-30.
- [ ] **Files.** `archive/policy/src/cost_model.rs`, `archive/policy/src/utility.rs`, `archive/policy/src/activate.rs`, `archive/policy/calibration/`, `tools/wrela_cli/src/`.
- [ ] **Change.** Add deterministic 32 KiB (L1) and 256 KiB (L2) working-set capacity-miss tracking to `CostModel` so working-set blowups are penalized during search even when host L2/L3 caches are large. Represent each `CostModel` score as a calibrated error interval `[C_model / (1 + alpha), C_model * (1 + alpha)]` backed by a versioned calibration manifest in `archive/policy/calibration/`. Update the Gödel switch gate in `activate.rs` and `utility.rs` to require strict interval dominance (`V_D_lower(installNow(p)) > V_D_upper(continueCurrentPolicy)`), wiring directly into the existing lower/upper continuation-bound fields. Add a deterministic CLI aggregator `wrela calibrate-band` that ingests JSON reports from multiple `(CPU x JIT x cache_mode)` runs, computes the 99th-percentile distortion `alpha`, rejects noisy runs with IQR > 5% of median, and flags Goodhart violations where a candidate predicted to beat baseline by > 50% regresses on any real cell. Add warm-cache and cold-L2/L3 scratch-flush modes to the Wasmtime + Node/V8 calibration harness, plus an optional promotion-time sanity check that rejects out-of-band Goodhart candidates. Make zero edits to `core/`.
- [ ] **Result you see.** Minor micro-noise improvements below the calibrated `(1 + alpha)^2` margin cannot trigger policy or worker churn, 16 KiB to 1 MiB working-set regressions pay immediate L1/L2 capacity penalties, and `wrela explain` shows both the conservative interval bounds and the pinned `alpha` snapshot hash.
- [ ] **Unit.** Reject a candidate whose point score improves by 15% when `alpha = 0.25` requires > 56%. Accept a candidate whose worst-case lower bound strictly exceeds the incumbent's best-case upper bound. Verify expanding a 16 KiB hot table to 1 MiB strictly increases L1/L2 capacity-miss cost. Verify `wrela calibrate-band` deterministically computes `alpha`, discards pairs with IQR > 5%, and flags a synthetic Goodhart regression.
- [ ] **Live.** Run `wrela calibrate-band` against real local Wasmtime and Node/V8 calibration runs on `Seats`, `Store`, and `Universe`, commit a fixture manifest, and verify an end-to-end switch rejection (within band) and switch acceptance (above band) replay cleanly via `verify_activation_audit_log`.
- [ ] **Perf.** Measure interval-bound evaluation and `Activator::activate` latency on trunk before edits. Fail if interval-bound switching adds more than 2 ms per activation check in release mode.
- [ ] **Review gate.** Operator reviews the pinned `alpha` derivation formula, IQR rejection cutoff, and Goodhart alert threshold before merge.

## PR-33. Add scheduled GitHub Actions multi-silicon GCP calibration workflow

- [ ] **Depends on.** PR-32.
- [ ] **Files.** `.github/workflows/cost-calibration.yml`, `scripts/calibrate-gcp-batch.sh`, `archive/policy/calibration/`, `docs/tcb.md`.
- [ ] **Change.** Add a scheduled GitHub Actions workflow (configurable daily or weekly cron plus `workflow_dispatch`) that authenticates to GCP via keyless Workload Identity Federation (OIDC, zero static keys) and launches ephemeral **GCP Cloud Batch** Spot jobs across four dedicated-core Linux machine families (`c3-standard-4` Intel Sapphire Rapids, `c3d-standard-4` AMD Zen 4, `c4a-standard-4` ARM64 Axion, and `n1-standard-4` Broadwell/Skylake for a 32 KiB L1d / 256 KiB L2 commodity cache profile). Each job pins execution with `taskset`, runs the current archive Pareto frontier and baselines through both Wasmtime and Node/V8 in both warm-cache and cold-L2/L3 scratch-flush modes using interleaved randomized A/B rounds with IQR <= 5% retry filtering, uploads its JSON timing report, and auto-terminates the VM. The GitHub workflow downloads all 8 `(CPU x JIT)` warm/cold reports, runs `wrela calibrate-band`, fails with a loud alert if any Goodhart regression breaks the `+/- alpha` band, and opens a review-gated PR updating the pinned `(CostModel, alpha)` snapshot when calibrated distortion drifts beyond tolerance. Keep `core/`, replay, and `cargo test` 100% offline with zero cloud dependencies.
- [ ] **Result you see.** GitHub Actions automatically validates `CostModel` across modern Intel, AMD, ARM64, and commodity small-cache silicon under both Wasmtime and V8 in warm and cold cache regimes, opening a clean review-gated calibration PR only when weights or `alpha` actually drift.
- [ ] **Unit.** Add offline tests for `scripts/calibrate-gcp-batch.sh` job-spec generation (verifying Spot provisioning, auto-teardown timeouts, `taskset` pinning, warm/cold flags, and all 4 machine families) plus multi-cell aggregation tests covering partial cell failure, noisy IQR rejection, and Goodhart alert exit codes.
- [ ] **Live.** Trigger `workflow_dispatch` once against the operator's GCP project, verify all 4 Spot Cloud Batch jobs complete and auto-terminate with zero orphaned VMs, inspect the 8-cell `(CPU x JIT)` warm/cold report artifact, and confirm `wrela calibrate-band` reproduces the exact same `alpha` locally from the downloaded JSON reports.
- [ ] **Perf.** Measure total end-to-end Cloud Batch wall time and per-run GCP cost. Fail if a full 4-architecture calibration sweep takes longer than 15 minutes wall time or leaves any non-terminated VM or disk behind.
- [ ] **Review gate.** Operator approves GCP OIDC/IAM least-privilege scope, Spot budget caps, cron cadence (daily vs weekly), and auto-PR rules before enabling the schedule.

## PR-34. Add Las Vegas certifying fallback wrappers in the archive

- [ ] **Depends on.** PR-18, PR-20, PR-30.
- [ ] **Files.** `archive/theories/`, `archive/optimizers/`, `archive/provers/`, `archive/policy/src/cost_model.rs`, `archive/policy/src/utility.rs`.
- [ ] **Change.** Add a certifying-fallback composition template in `archive/` that wraps an untrusted fast candidate `P_fast`, a HOL-W-proved runtime validator `D`, and a verified fallback `P_verified` into one deterministic Wasm module (`let y = P_fast(x); if D(x, y) { y } else { P_verified(x) }`). Prove total spec soundness strictly from `D` and `P_verified` without proving `P_fast`. Extend `CostModel` in `archive/policy/` to score expected fuel (`cost(P_fast) + cost(D) + eps_fallback * cost(P_verified)`) alongside the hard worst-case fallback fuel cap. Make zero edits to `core/`.
- [ ] **Result you see.** An unproved fast algorithm ships inside an `eps = 0` verified wrapper and falls back deterministically on bad outputs or traps without violating the deployment contract.
- [ ] **Unit.** Reject an unproved runtime validator `D`, a wrapper whose fallback violates the spec, and a wrapper whose worst-case fallback path exceeds the deployment fuel cap. Confirm a deliberately buggy or trapping `P_fast` still returns the exact spec output via fallback.
- [ ] **Live.** Compile, deploy, and replay a certifying-fallback machine in a fresh CAS store, trigger the fallback path with a crafted adversarial input, and pass `holw-core replay --cas <dir>`.
- [ ] **Perf.** Measure average fuel and worst-case fuel on the target workload against `P_verified` on trunk first. Fail if average fuel does not drop by at least 2x or if worst-case fallback breaches the deployment cap.

## PR-35. Formalize finite probability and proved-error-bound checkers

- [ ] **Depends on.** PR-29.
- [ ] **Files.** `archive/theories/`, `archive/checkers/`, `archive/provers/`.
- [ ] **Change.** Formalize finite uniform probability spaces, union bounds, Schwartz-Zippel (multivariate polynomial identity testing), and Freivalds (matrix or linear transform verification) as ordinary `.holb` theories in `archive/theories/` using only existing HOL-W inference rules and axioms. Pair each theorem with a checked archive checker in `archive/checkers/` whose `.holb` soundness theorem proves `P != Q ==> Pr_r[Check(P, Q, r) = pass] <= eps`. Make zero edits to `core/`.
- [ ] **Result you see.** Two randomized fragment checkers replay from genesis in `holw-core` with machine-checked soundness error bounds `eps <= 2^-128`.
- [ ] **Unit.** Reject an out-of-fragment impostor, an undersized field or trial count claiming `eps <= 2^-128`, and an uncertified Wasm checker returning `1`. Confirm union-bound composition sums `eps_1 + eps_2` cleanly without hiding error.
- [ ] **Live.** Run both checkers on fresh multivariate polynomial and linear-algebra targets in a clean CAS directory and pass `holw-core replay --cas <dir>` with `archive/discovery/` excluded.
- [ ] **Perf.** Measure proof generation time and checking fuel against deterministic enumeration or general tactic search on the same targets first. Fail if generation time or checking fuel does not improve by at least 5x at `eps <= 2^-128`.

## PR-36. Add commit-then-challenge risk ledger and adaptive escalation

- [ ] **Depends on.** PR-16, PR-21, PR-31, PR-35.
- [ ] **Files.** `archive/policy/src/domain.rs`, `archive/policy/src/utility.rs`, `archive/policy/src/activate.rs`, `tools/wrela_cli/src/`.
- [ ] **Change.** Add `ObligationScope::ProbabilisticBound { max_eps_neg_log2: u16 }` to `archive/policy/src/domain.rs`, kept strictly separate from all `eps = 0` scopes and forbidden from entering deductive `RefThm` chains. Enforce commit-then-challenge in `Activator::activate` so host challenge entropy is drawn only after the candidate's CAS content hash is committed, recording both commitment and challenge in the audit log. Evaluate expected continuation utility `(1 - eps) * V_fast - eps * L_bug > V_continue` under pinned `L_bug` and `eps_budget`. Maintain a cumulative union-bound risk ledger (`sum eps_i <= eps_budget`) in `activate.rs`. When a candidate's blast radius or cumulative risk reaches the ceiling, fall back automatically to the `eps = 0` incumbent and queue a background proof job escalating `eps` toward `0`. Make zero edits to `core/`.
- [ ] **Result you see.** `wrela explain` reports each deployed artifact's proved `eps` bound and remaining risk budget, and exhausting the risk ceiling triggers an audited fallback to the `eps = 0` incumbent.
- [ ] **Unit.** Reject pre-committed or predictable challenge seeds, reject `sum eps_i > eps_budget`, reject citing a `ProbabilisticBound` artifact inside a deductive obligation, and confirm automatic fallback to the `eps = 0` incumbent when the risk cap trips.
- [ ] **Live.** Execute a full promotion, cumulative risk-cap fallback to the `eps = 0` incumbent, and re-promotion after discharging a deductive proof in a fresh CAS directory. Pass `verify_activation_audit_log` and `holw-core replay --cas <dir>`.
- [ ] **Perf.** Measure `Activator::activate` and `verify_activation_audit_log` latency on trunk before edits. Fail if risk-ledger verification adds more than 5 ms per activation check in release mode.
- [ ] **Review gate.** Operator approves `L_bug`, `eps_budget`, scope isolation rules, and the post-commit entropy boundary before merge.

## PR-37. Replace fixed 4 MiB `DetVm` cap with page-metered reusable scratch memory

- [ ] **Depends on.** PR-23. *(Can alternatively be pulled into PR-23 before the initial `docs/tcb.lock` freeze.)*
- [ ] **Files.** `core/src/wasm.rs`, `core/src/hol.rs`, `core/src/core.rs`, `core/tests/`, `archive/policy/src/cost_model.rs`, `docs/tcb.md`, `docs/tcb.lock`.
- [ ] **Change.** Charge deterministic fuel per 64 KiB page for upfront `mem_min` allocation and `memory.grow` before allocating, preventing both OOM DoS and `memset` zeroing DoS. Replace per-call `vec![0u8; ...]` allocation in `eval_func` with a reusable grow-on-demand scratch buffer owned by `Core` (configurable up to `MAX_MEM_PAGES = 4096`, 256 MiB, with a 4 MiB default for tests and browser builds). Track written 64 KiB pages with a dirty-page bitmap and zero only dirty pages between `WasmEval` runs. Split an internal `eval_into_scratch` path for `WasmEval` so `core/src/hol.rs` inspects `VmOutcome` without moving or copying the memory buffer. Update `docs/tcb.md` and `docs/tcb.lock`.
- [ ] **Result you see.** `DetVm` scales cleanly up to 256 MiB for real applications and large `K_1.wasm` proof DAGs without per-call allocator churn, while tests and browser builds stay lean.
- [ ] **Unit.** Reject a module whose `mem_min` or `memory.grow` exceeds remaining fuel before any allocation happens. Verify dirty-page isolation across consecutive `WasmEval` calls (writes at offset 0 and high pages never leak into the next call). Verify modules exceeding the configured `max_mem_pages` fail deterministically. Keep all `DetWasm` conformance fixtures green under exact fuel accounting.
- [ ] **Live.** Run a 64 MiB working-set workload and a 10,000-call `WasmEval` replay loop in a fresh CAS directory, verify RSS stays bounded to one reusable buffer, and pass `./scripts/check-core-gate.sh` and `holw-core replay --cas <dir>`.
- [ ] **Perf.** Measure 10,000-call `WasmEval` replay wall time and peak RSS on trunk before edits. Fail if scratch reuse with dirty-page zeroing does not strictly reduce replay wall time on repeated `WasmEval` loops, or if a hostile 1,000-step 256 MiB proof slips past fuel metering.
- [ ] **Review gate.** Operator audits page fuel metering, dirty-page isolation, zero-unsafe invariants, and updated `docs/tcb.lock` before merge.

## PR-38. Land the approved `DetVm` universal bytecode bridge

- [ ] **Depends on.** PR-25, PR-37.
- [ ] **Files.** `archive/theories/`, plus `core/src/*.rs`, `docs/tcb.md`, and `docs/tcb.lock` only if PR-25 proved a missing bridge schema is required.
- [ ] **Change.** Implement the exact outcome approved by the operator in PR-25 over the final PR-37 page-metered `DetVm` semantics so HOL-W can prove universal all-input theorems about executing decoded `.wasm` modules with explicit sufficient-fuel premises. Reject shared `OutOfFuel` traps as productive equivalence. If PR-25 derived the bridge inside existing HOL-W, land it purely in `archive/theories/` with zero `core/` changes. If PR-25 established a missing operational bridge axiom, land the smallest audited bridge in `core/src/` and update `docs/tcb.md` and `docs/tcb.lock`.
- [ ] **Result you see.** A universal all-input theorem over a real decoded `.wasm` module replays cleanly from genesis in `holw-core`.
- [ ] **Unit.** Reject wrong fuel budgets, shared `OutOfFuel` traps, and mutated `.wasm` bytes. Verify `./scripts/check-core-gate.sh` and `docs/tcb.lock` pass.
- [ ] **Live.** Admit and replay a universal `DetVm` bytecode theorem in a fresh CAS directory via `holw-core replay --cas <dir>`.
- [ ] **Perf.** Measure `.holb` `ProofOp` count and replay milliseconds on a small 10-instruction `.wasm` verifier. Record this measurement as the baseline for PR-39.
- [ ] **Review gate.** Operator signs off on any `core/src/` bridge change and updated `docs/tcb.lock` before merge.

## PR-39. Add an O(1) tag-dispatched composite checker hook to `core/`

- [ ] **Depends on.** PR-31, PR-37, PR-38.
- [ ] **Files.** `core/src/core.rs`, `core/src/cas.rs`, `archive/theories/`, `archive/checkers/`, `archive/provers/`, `archive/policy/src/activate.rs`, `docs/tcb.md`, `docs/tcb.lock`.
- [ ] **Change.** Formalize the abstract 10-rule inductive provability relation `Prov_HOLW` in `archive/theories/`. Add an O(1) tag-dispatched checker registry (`checker_id -> Hash`) inside `core/src/core.rs` rather than a linear fallback chain. Every proof header explicitly names its `checker_id` (`0` for built-in native Rust `K_0`, or a registered archive checker `K_i.wasm`). `core/` registers a new `K_i` only once an admitted theorem proves relative soundness (`forall pi phi, DetVm(K_i, pi, phi) = Accept ==> Prov_HOLW(phi)` or simulation of an earlier registered checker) and strict continuation-utility dominance over the deployment horizon. On `Core::admit` and chronological `Core::replay`, `core/` performs one O(1) lookup and runs only the named checker, failing admission cleanly if it does not return `Accept`. Keep fallback (`K_i` returns `Fallback` or rejects, so prover retries with `.holb` for `K_0`) strictly on the untrusted prover side in `archive/provers/`, and compose theorems across checkers in O(1) via `RefThm`. Update `docs/tcb.md` and `docs/tcb.lock`.
- [ ] **Result you see.** Legacy `.holb` proofs stay on native Rust `K_0` with zero overhead, specialized archive checkers (`K_1.wasm`, `K_2.wasm`) admit compact proof formats in O(1) dispatch, `K_0` cites their theorems via `RefThm`, and the entire ledger replays chronologically from genesis.
- [ ] **Unit.** Reject a `K_i` lacking a relative-soundness proof, a mismatched module hash, an `OutOfFuel` acceptance loophole, an unregistered `checker_id`, and a post-registration self-approval cycle. Confirm genesis `Core::replay` rejects a ledger entry citing a `checker_id` registered at a later ledger height.
- [ ] **Live.** Register a specialized `K_1.wasm` that checks compact 34-probe polynomial certificates natively, prove `K_0 -> K_1` relative soundness and switch dominance, admit downstream polynomial theorems under `K_1`, cite them from a `K_0` `.holb` proof via `RefThm`, register `K_2.wasm` via `K_1`, and run `holw-core replay --cas <dir>` from genesis.
- [ ] **Perf.** Measure native Rust `K_0` checking cost on both legacy `.holb` proofs and the polynomial benchmark corpus first. Fail if legacy `.holb` replay regresses by more than 1% (verifying O(1) dispatch overhead) or if `K_1.wasm` on `DetVm` fails to beat native Rust `K_0` by at least 5x on the polynomial proof corpus.
- [ ] **Review gate.** Operator audits the O(1) checker registry in `core/src/core.rs`, chronological registration replay in `core/src/cas.rs`, and updated `docs/tcb.lock` before merge.

## PR-40. Add typed `effect`, `emit`, and zero-copy `buffer` contracts to `.wrela`

- [ ] **Depends on.** PR-16, PR-20, PR-37.
- [ ] **Files.** `tools/wrela_lower/src/`, `archive/theories/`, `archive/machines/durable_store.wrela`, `archive/machines/renderer.wrela`, `archive/policy/src/domain.rs`, `tools/wrela_cli/src/`.
- [ ] **Change.** Extend `.wrela` with typed `effect`, `emit`, and zero-copy linear-memory `buffer` declarations so machines remain pure deterministic functions `(S, E) -> (S', O, EffectOut)` with zero host syscalls inside `DetWasm`. Require exact ordered effect-trace refinement by default so optimizers cannot drop, reorder, or invent effects. Support explicit opt-in nondeterministic and effect-equivalence contracts backed by reusable theorems in `archive/theories/` (for example `durable_before_reply(max_batch_ticks)` enabling WAL group commit while preserving crash recovery, and pixel-tolerance or dirty-rect equivalence on a linear-memory framebuffer). Add two reference machines (`DurableStore` with `WalAppend`, `Fsync`, `Respond`, `fsync_done`, and `crash`; and `Renderer` with a zero-copy `framebuffer` and `PresentFrame`) plus a thin host effect runner outside `core/`. Make zero edits to `core/`.
- [ ] **Result you see.** Real-world `.wrela` machines emit ordered `fsync` protocols and zero-copy framebuffers that replay deterministically in `holw-core`, and opt-in effect contracts unlock group commit and dirty-rect optimizations without weakening safety invariants.
- [ ] **Unit.** Reject an implementation that drops or reorders an `Fsync` under exact effect refinement, reject emitting `Respond(Ok)` before `fsync_done` across crash traces, and reject a dirty-rect optimization that leaves a stale pixel outside declared tolerance. Confirm `core/` remains free of host I/O imports.
- [ ] **Live.** Compile, deploy, and replay both `DurableStore` (exercising write, `fsync_done`, and `crash` recovery via the thin host runner) and `Renderer` (inspecting zero-copy framebuffer bytes) in fresh CAS directories and pass `holw-core replay --cas <dir>`.
- [ ] **Perf.** Measure baseline `DurableStore` and `Renderer` fuel and effect counts under exact trace refinement first. Fail if opt-in group-commit batching does not reduce `Fsync` count by at least 4x on a burst workload, or if dirty-rect rendering does not reduce average frame fuel by at least 2x on sparse-update frames.
- [ ] **Review gate.** Operator reviews the `.wrela` `effect`/`emit`/`buffer` syntax, obligation matching for opt-in effect equivalences, and the thin host effect-runner boundary before merge.

## PR-41. Add constraint-profiler relaxation synthesis and `wrela check/explain --json`

- [ ] **Depends on.** PR-26, PR-28, PR-32, PR-40.
- [ ] **Files.** `archive/discovery/`, `archive/provers/`, `archive/policy/src/`, `tools/wrela_cli/src/`.
- [ ] **Change.** Make `wrela check --json` and `wrela explain --json` first-class deterministic agent interfaces with stable JSON schemas, exact `.wrela` file and line spans, and shortest concrete counterexample event traces on every failed guard or invariant. Add an offline, strictly diagnostic counterfactual constraint profiler in `archive/discovery/` that probes the shadow price of binding `.wrela` invariants and effect-ordering rules without mutating `ledger.jsonl` or activating any relaxed candidate. For high-cost constraints, synthesize strictly weaker replacement clauses `C_weak`, verify both generalization (`C_strict ==> C_weak`) and safety preservation (`C_weak ==> UserInvariants`) in `holw-core`, synthesize the minimal concrete distinguishing event trace showing the exact observable delta between `C_strict` and `C_weak`, and emit a ready-to-apply `.wrela` unified diff inside `wrela explain --json`. Make zero edits to `core/`.
- [ ] **Result you see.** Coding agents get deterministic JSON failure traces from `wrela check --json`, and `wrela explain --json` pinpoints overspecified `.wrela` clauses with proved speedups, preserved `thm_hash` invariants, minimal distinguishing traces, and ready-to-apply `.wrela` diffs.
- [ ] **Unit.** Verify `wrela check --json` returns the shortest failing event trace and exact line span on a missing `require` guard and broken invariant. Reject any candidate relaxation `C_weak` that breaks a declared safety invariant, lacks a `C_strict ==> C_weak` proof, or lacks a concrete distinguishing trace. Confirm running the constraint profiler makes zero writes to `ledger.jsonl` and never triggers `Activator::activate`.
- [ ] **Live.** Run `wrela explain --json` on an overspecified `DurableStore` (per-write `emit Fsync`), verify it outputs a proved batching relaxation preserving crash recovery plus a concrete 2-write distinguishing trace and valid `.wrela` patch, apply the patch in a fresh store, and pass `holw-core replay --cas <dir>`.
- [ ] **Perf.** Measure `wrela check --json` latency on trunk before edits and profiler wall time under a fixed exploration budget. Fail if `wrela check --json` exceeds 100 ms on the reference machines or if the diagnostic profiler exceeds its configured fuel/time cap.

---

## Intentionally deferred scope

- **Archive-hosted learned ML cost models:** Deferred until Wrela deploys to a real target fleet where squeezing the final ~15% to 30% of silicon-specific microarchitecture tuning justifies maintaining continuous hardware-in-the-loop training. Calibrated `+/- alpha` intervals plus scheduled GCP multi-silicon checks harvest the 5x to 1,000x structural wins without overfitting to a single box.
- **Full eviction of Rust `K_0` to `K_0.wasm`:** Does not earn its place yet. PR-39's O(1) composite checker registry already unlocks 100% of Stage 3's self-improving checker surface while keeping native Rust `K_0` at full speed for `.holb`.
- **Deterministic plain-English / ASD-STE100 spec derivation and audited concept labeling:** Deferred for further design on non-coder intent distillation, semantic interface binding, and physics domain visual probes.

## What stays unproven

- Whether `CostModel`'s empirical `alpha` across all 8 GCP `(CPU x JIT)` warm/cold cells (`c3` Intel, `c3d` AMD, `c4a` ARM64, `n1` commodity cache x Wasmtime, V8) stays tight enough (for example `<= 0.35`) to admit medium-sized wins without over-rejecting, or whether one missing hardware term needs to be added first.
- Whether GCP Cloud Batch Spot VMs consistently achieve <= 5% IQR variance on `c3`, `c3d`, `c4a`, and `n1` without requiring sole-tenant nodes.
- Whether PR-25 can derive the universal `DetVm` bytecode bridge inside existing HOL-W without adding one minimal operational bridge schema to `core/`.
- Whether `K_1.wasm` running inside interpreted `DetVm` beats native Rust `K_0` by 5x on realistic mixed proof corpora rather than only on polynomial-heavy workloads.
- Whether production workloads across `Seats`, `Store`, and `Universe` admit cheap enough runtime validators `D` for PR-34 Las Vegas certifying fallback to win on average fuel.
- Whether counterfactual constraint profiling in PR-41 finds useful proved relaxations within interactive CLI budgets on larger `.wrela` machines with many interacting invariants.
