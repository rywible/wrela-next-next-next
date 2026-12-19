# Wrela: search that changes its own search order

Wrela is a deterministic superoptimizer for a four-bit accumulator. A program can compute an answer **or** decide which instructions the optimizer tries first. The current policy orders the search for its own replacement. Lean checks both the answers and the condition for switching policies.

## Run it

Install [elan](https://github.com/leanprover/elan) and run these from the checkout. `lean-toolchain` pins Lean 4.36.0. There are no library dependencies.

```sh
lake test
lake exe wrela demo discoveries.wrela  # choose a new file, or omit it for a dry run
lake exe wrela check discoveries.wrela
```

The demo starts with the identity policy and no archive. Every policy gets the same 128 candidate positions. It stops when the next 48 proposals contain no strict improvement, or after 12 rounds.

| Policy | Training solved | Sum of solution positions | Held-out solved | Challengers scored |
| --- | ---: | ---: | ---: | ---: |
| `id` | 2/12 | 236 | 3/12 | 1 |
| `inc` | 3/12 | 325 | 4/12 | 3 |
| `not` | 12/12 | 1021 | 9/12 | 6 |
| `xor8` | 12/12 | 784 | 10/12 | 10 |

A policy wins by solving more training tasks, then by a lower sum of 1-based positions **among solved tasks**. That's why `not` beats `inc` but `xor8` beats `not`. The held-out scores never enter selection. These are 24 distinct, hand-written bit-field transformations, not evidence of general speedup. Budget counts candidate programs, including duplicates and the empty program, not elapsed time, policy evaluation or the cost of training.

## Give it a specification

```sh
# Find a cheaper implementation of a reference program: three ops become one.
lake exe wrela solve 'inc not inc' 17

# Specify outputs directly, one lowercase hex digit per input 0..f.
lake exe wrela solve '@2468246824682468' 33 discoveries.wrela

# The newly recorded witness is now available without any enumeration.
lake exe wrela solve 'lo inc dbl' 0 discoveries.wrela
```

`solve` uses the reference only to derive the target table. It returns the shortest checked witness in the given prefix or archive, not necessarily a global minimum. A miss exits nonzero and says nothing about longer searches. Programs run left to right, wrapping modulo 16. `id` is the empty program. See `lake exe wrela --help` for names and [`Wrela/Kernel.lean`](Wrela/Kernel.lean) for exact semantics.

An archive begins with `wrela-v1 POLICY`, then one `TABLE PROGRAM` per line. Every load rechecks opcode coverage and **all** input/output pairs. No proof scripts, costs, scores or hashes are trusted. `solve` updates a supplied archive only for a new or shorter witness. Use one writer per file. The header selects a legal order, not a claim that it won the experiment.

Exact hits are only half the story. Archived programs also join the breadth-first queue as prefixes. After the root's 16 children, `xor8` tries `dbl` first on the first archived prefix, `lo inc`. This synthesizes `@2468246824682468` at position 18. The same policy without prefixes misses at 33. The demo runs both probes before saving, so the new task isn't already in the file. Prefixes can also displace useful candidates under a tight budget.

## What Lean checks

- [`Kernel.lean`](Wrela/Kernel.lean): `Checked spec` carries `∀ x, eval code x = spec.get x`. `Policy` must map the 16 slots onto all 16 opcodes. This is why the word and opcode domains have the same size. `xor8` swaps the two halves of the opcode order; it doesn't change the meaning of any instruction.
- [`Search.lean`](Wrela/Search.lean): `Search` is replaceable. The same enumerator proposes answers and policies. Output tables are hints; even a forged matching hint cannot produce a `Hit goal` without a proof. `Upgrade b current` requires strict improvement on the *same* cold benchmark. `Upgrade.no_regression` proves an upgrade cannot reduce its solved count.
- [`Experiment.lean`](Wrela/Experiment.lean): the first strict improvement restarts the next round under the winning policy. Edit the two task lists to try a different distribution. [`Archive.lean`](Wrela/Archive.lean) handles rechecking and retention. [`Tests.lean`](Tests.lean) checks the trace, budget, held-out separation, archive reuse, and rejection of bad claims.

This is bounded self-improvement, **not a Gödel machine**. The policy evolves; the enumerator, instruction set, scoring rule and checker stay fixed. The proof concerns a finite benchmark, not future utility, wall-clock speed, or whether switching now beats continued search. Lean checks the definitions and proofs at build time. Running the executable also relies on Lean's compiler and runtime; the archive stores data to recheck, not standalone proof objects.
