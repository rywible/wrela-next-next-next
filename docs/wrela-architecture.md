# Wrela: describe the machine, let the compiler choose the representation

Design proposal for `v1/holw-mvp` at `a691105`. The Wrela examples are proposed syntax. The illustrative counterexample snippet below was originally written in Lean 4.36.

> **Historical note:** For the active self-improving architecture, trusted computing base specification, and post-PR-24 Lean retirement ledger (including the HOL-W `.holb` ports of `Seats` refinement and `GodelSwitch`), see [wrela-self-improving-architecture.md](wrela-self-improving-architecture.md) and [tcb.md](tcb.md).

**Make the optimizer itself one of the machines Wrela can describe.** An application specifies what a client can observe. A deployment specifies what good means. The compiler finds implementations. A separate, much smaller decision procedure decides whether to replace the compiler's own strategy for finding them.

## What writing a machine should feel like

```wrela
machine Seats {
  type Seat = 0..3
  state taken: Set<Seat> = {}
  view free = Seat.all - taken

  on reserve(s: Seat) {
    require s in free else Busy
    next taken = taken + {s}
    reply Booked
  }

  on release(s: Seat) {
    next taken = taken - {s}
    reply Released
  }
}
```

A `view` is an equation, not a table to keep in sync. Each event reads one snapshot, commits its `next` values together, and leaves other fields unchanged. A failed guard replies without committing. `reserve(2); reserve(2); release(2)` must yield `Booked, Busy, Released` and restore the initially empty state. Nothing requires scanning a set, allocating objects, or storing `free` at all.

The same vocabulary should work at different scales:

```wrela
machine Tasks {
  state tasks: Map<Id, Task> = {}
  view open(owner: User) = { id for (id, t) in tasks if t.owner == owner and not t.done }
  on put(id: Id, task: Task) { next tasks[id] = task }
  on remove(id: Id)         { next tasks = tasks.without(id) }
}

machine Particle {
  state x: Q16 = 0
  state v: Q16 = 0
  view position = x
  on tick(a: Q16, dt: Q16) {
    next x = x + v * dt
    next v = v + a * dt
  }
}
```

`Tasks.open` can scan, use an index, or maintain a view. Changing owners must remove the old index entry. A CRUD adapter maps requests to events; persistence, authorization, retries and crash recovery need explicit contracts before they are covered. A batch of particles can use separate arrays and fuse loops, but the position equation reads **old** velocity. Define fixed-point rounding and overflow in `Q16`. Changing integrator or reordering inexact arithmetic requires permission in the numerical contract. Preserving a discrete step does not prove the physics is accurate.

For a CPU, registers, memory and `pc` are state; `clock` dispatches the fetched instruction; a trap is an observation. Repeated finite steps can express long-running computation. A finite Wasm instance still has resource limits.

Keep deployment choices out of those definitions. Give users a default and let them specialize it when they care:

```wrela
deploy Seats on wasm.narrow {
  require code_size <= 2 KiB
  maximize completed_requests over box_office_trace within 1_000_000 fuel
}
```

The trace selects a plan. It does **not** narrow which inputs must work. An `explain` command should show the chosen representation, the proof's domain, the alternatives ruled out by the byte limit, and which costs are measured versus proved.

## Where the optimization freedom comes from

Two designs are plausible. In a **Wasm-first** design, `Machine = {initBytes, stepModule, ABI}`. It is easy to replay, but the optimizer has to rediscover that some loops represent a set difference or a join. Choose **contract-first** instead. Preserve the equations until the planner has chosen a representation and schedule. Use Wasm for portable execution, sandboxing and deterministic accounting, not as the definition of a database or a simulation.

```text
Machine<S,E,O> = { init: S, step: (S,E) -> (S,O,Effects), views, invariant }
Plan           = { representation, indexes, schedule, target }
Deployment     = { limits, workloadModel, utility, horizon, costModel }

elaborate(source)                      -> Machine
propose(machine, deployment, budget)   -> stream<Plan>
lower(machine, plan)                   -> Artifact + Evidence
validate(machine, artifact, evidence)  -> CheckedImplementation | Diagnostics
```

- **Language** owns one typed, executable definition. Derive a simple reference plan and proof obligations from it, rather than asking for a spec and a second program. Show the normalized contract to the author until elaboration is verified. Treat clocks, randomness and external responses as inputs; return ordered effect requests. No hidden I/O in the transition.
- **Planner** owns the implementation choices. Always have the reference plan for the executable subset. Spend a bounded budget trying domain-specific alternatives. Each rewrite can bring a checked lemma: set membership to bit tests, selections to indexes, adjacent traversals to fused loops. Search may be arbitrary; validate the actual emitted bytes. If proof search fails, keep the checked baseline. An imported implementation can run experimentally without automatically receiving any proof status.
- **Validator** owns correctness. Prove initial states correspond. For each related logical/physical state and legal event, require a successful bounded step with matching reply, views and effects and related successor states. Induction gives corresponding behavior on every finite event trace under the stated assumptions. Two out-of-fuel traps do not count as success. Live replacement also needs a migration preserving the relation at a commit boundary.

For `Seats`, pack the four state bits and three event bits into one `i32`. Return the next mask and reply tag in one `i32`. This fits the existing narrow ABI without linear memory. There are **128** state/event pairs. Checking all of them, plus initialization and the view decoder, supports a trace theorem with no fixed trace length. This is a better first language test than a large CRUD demo.

## The switch that makes this a Gödel-machine project

Replacing a compiled application is different from replacing the strategy that will compile the next thousand applications. The latter changes which future improvements the system will even find. The [Gödel machine](https://arxiv.org/abs/cs/0309048) comparison is against **continuing the current computation**, not keeping today's artifact forever.

```text
s = current snapshot: active code, application state, pending work,
    search/proof cursor, available evidence, remaining budget
D = fixed deployment, environment assumptions and machine semantics

Authorize(D,s,p) := SafeMigrationAndBehavior(D,s,p)
                 ∧ V_D(s, installNow(p)) > V_D(s, continueCurrentPolicy)
```

Start with `V` equal to the number of correctly completed jobs before fuel runs out on a declared finite stream. Later it can be expected utility over a declared environment model. Both arms start at the same decision point. Previously spent fuel is gone for both. Charge future work, including search, certification, checking, storage, migration and installation, on the path that incurs it. Both arms run their **own** future policies, including later switches. Every decision consumes budget so a finite rollout is well founded. A proved lower bound for switching above a proved upper bound for continuing suffices; no need to exhaustively rank all possible programs.

Here is a small counterexample to the wrong comparison. The current worker costs 10 per job. Policy A ends search, pays 10 to install, then costs 6 per job. Continuing spends 16 to finish a pending search, then chooses between the old worker and B, which costs 4 to install and 4 per job. These are illustrative model costs, not measurements.

```lean
import Std

def frozen (h : Nat) := h / 10
def installA (h : Nat) := (h - 10) / 6
def keepSearching (h : Nat) :=
  let left := h - 16
  max (frozen left) ((left - 4) / 4)

example : installA 34 > keepSearching 34 := by decide
example : installA 40 = keepSearching 40 := by decide

theorem wrongBaseline (h : Nat) (hh : 60 ≤ h) :
    frozen h < installA h ∧ installA h < keepSearching h := by
  constructor
  · unfold frozen installA
    omega
  · apply Nat.lt_of_lt_of_le _ (Nat.le_max_right _ _)
    unfold installA
    omega
```

At 100 fuel A completes 15 jobs versus 10 for the frozen worker, but continuing completes 20. **Reject A.** This proves a fact about this scheduler, not about Wrela's Rust executable.

The first formal goal is a theorem about an executable gate: `check D s p cert = accept → Authorize D s p`. Derive the expected proposition from the snapshot, actual patch bytes and deployment, not from a claim supplied by the proposer. Make one `activate` operation the only writer of the active system. It must consume evidence for that exact snapshot, reject stale proofs and log enough to recheck the transition from genesis. A tie, timeout or unknown result continues. Admission to the archive never implies activation.

Start in Lean with a small encoded search policy that can propose and prove a change to its own future enumeration order. Model the actual search and verifier costs. Keep the utility and checker fixed. This is a **bounded, model-relative** milestone. A stronger self-referential machine needs the theory to describe its own running software, proof search, resource clock and environment, and the machine itself to find and check the switch proof in time. Changes to the trust root would need justification under the old root. No theorem promises that search will find a proof, that the environment model is true, or that every program has a best implementation.

## Pareto belongs in search

Keep the known nondominated plans for the same contract, proof scope, target and workload. Correctness and hard limits are filters. Within them, compare fuel, code size, peak memory and setup. Derive the frontier from the archive; don't give it a second copy of the active system.

This already matters. After the narrow lowering experiment below, **16 of the 32 rule masks** (including the baseline) were nondominated on module bytes and training fuel. The lowest-fuel module was 4,131 bytes. With a 2 KiB cap, the lowest-fuel feasible one was 1,938 bytes. `archive/policy/src/search.rs` selects a single training winner, breaking fuel ties by size. Keeping just that winner loses the solution for the smaller deployment. These are observed plans, not proved global optima.

Use a declared utility to authorize a switch. Strict Pareto dominance alone is a possible conservative rule, but it stalls on tradeoffs. Frontier membership alone proves no benefit. A frontier of measured plans guides search; it cannot establish a bound on what continued search might discover. Keep the archive even when the frontier hides a plan that might seed a future optimization. Fuel is not wall-clock latency.

## How to build on `a691105`

1. **Make the proof target explicit.** Keep `core/` and its replayable archive. Give `archive/compilers/mini_rust_to_wasm` a narrow output profile checked against the deterministic `wasm.narrow` semantics. Keep wider Rust execution experimental. For the current audited trusted computing base and the post-PR-24 Lean retirement ledger (superseding the initial Lean metatheory and trust-gap audit), see [tcb.md](tcb.md). Rechecking exact certificates in a verified path or proving correspondence is required before claiming a verified executable.
2. **Fix the question before proving it.** `archive/specs/eq_checker.rs:44` quantifies `lhs` and `rhs` independently of the programs encoded in `inp`. The baseline accepts packed zero, yet unrelated modules can return 0 and 1 on that same word. Instead quantify over two typed `Prog2` values, derive the packed input from them, and require a successful Boolean equal to `∀ x : Fin 16, eval p x = eval q x`. Specify the ABI for any extra witness bits separately. The existing 204 concrete words are not this theorem. A `Refines` entry here means both checkers satisfy the cited instances, not that they agree everywhere. `core/src/hol.rs:937` reflects the outcome, not exact fuel used; prove costs from the metered semantics separately.
3. **Compile `Seats` twice.** Use a reference implementation and a bitset implementation. Validate both and prove the trace lemma. Reject a double-booking implementation and a migration that drops a reservation. Keep domain rules outside `core/`.
4. **Close the loop.** `archive/experiment/src/search.rs` already uses the active policy to enumerate its successors. `archive/policy/src/horizon.rs` and `archive/submit/src/lib.rs` project a switch from training rather than proving a continuation comparison. Combine these ideas in a tiny Lean model. Replace the two independent promotion paths with one state-bound gate. Demonstrate a beneficial self-change, a faster candidate correctly rejected because a better proof is pending, and clean replay rejecting a changed cursor or horizon.

### Checks behind the recommendation

Both Rust demos ran and their ledgers replayed, and the historical `a691105` conformance checks passed (subsequently replaced by offline versioned fixtures in PR-22 and retired in PR-24; see [tcb.md](tcb.md)). Nevertheless the promoted `archive-submit` module `ba7efa91e042e694…` failed narrow decoding at `0x4d` (`i32.le_u`). In an isolated experiment, swapping the four pure variable/constant comparisons from `a <= b` to `b >= a` produced `50ef912eb78215ac…` using supported `i32.ge_u`. The comparison identity checks against `SymbolicAluOp.eval`.

At 4,096 fuel, Rust matched `Prog2` truth-table equality for both modules with identical per-input fuel on every canonical 16-bit pair word (65,536 cases, high bits zero). The rewritten module matched Lean on outcome and fuel for the 24 training and 24 held-out pairs. This tests a lowering choice. It does not prove general compiler correctness or cover arbitrary high bits. No implementation files were changed.
