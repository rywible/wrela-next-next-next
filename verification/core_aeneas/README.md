# Manual production-source audit (partial)

This directory is not a Cargo package. No runtime, Cargo command, test, gate or CI job uses it. It is not a second admission path. The proofs are about Aeneas translations of Rust functions, **not** about all of `holw-core` or the machine code produced by rustc.

## Reproduce offline

Use the local, prebuilt Aeneas checkout (`AENEAS_ROOT`, default `$HOME/.local/src/aeneas`) at `6aaefc2be07fd1dc53a4074c383c29b33ff369fb`, its Charon checkout at `bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9`, the Rust toolchain required by Charon, Lean 4.36.0, and the populated `backends/lean/.lake/packages` cache at the revisions in `lake-manifest.json`. Git, Bash, Python 3, and Lake are needed. From this directory:

```sh
./check.sh              # re-extract, diff, build and audit
./check.sh regenerate   # update the committed generated file after a source change
```

`check.sh` checks the revisions, links local dependencies, disables network Git and Cargo access and Lake build-cache downloads, and invokes Charon on `../../core/src/lib.rs` as a library. There is no separately maintained Rust mirror or verification feature. The script uses the entry points `crate::decisions`, `crate::wasm::charge_bulk_fuel`, and `crate::wasm::mark_page_dirty`. Charon pulls in both production ALU evaluators. Aeneas emits `Holw.lean` from LLBC without patching. The checked-in file must compare byte-for-byte. Temporary LLBC, regenerated Lean, build products and audit output live under `.work/` and `.lake/`.

`Proofs.lean` uses the Aeneas total-correctness predicate (`spec`): it excludes both failure and divergence in the translated computation. A Rust `Err` is a value, not a translation failure. `Audit.lean` prints axiom dependencies. The script requires all seven reports and rejects anything other than `propext`, `Classical.choice` and `Quot.sound`.

## Exact coverage

| Root | Proven property |
| --- | --- |
| `CoreAudit.inferenceDecisions` | Exact hypothesis filter, transitivity side conditions, axiom union and forbidden mask. |
| `CoreAudit.vmDecisions` | Totality of 17 block and 14 symbolic ALU operations, agreement on their shared operations, exact widened load/store bounds, clearing a page to zero, and overflow-safe fuel addition. |
| `CoreAudit.chargeBulk` | Production bulk fuel charging returns the exact count and debit or reports out-of-fuel with the budget exhausted. |
| `CoreAudit.dirtyTotal` | Production page marking sets precisely the designated bitmap bit with an optional indexed update. |
| `CoreAudit.registrationDecisions` | Exact Boolean evidence and bridge checks and exact widened strict-dominance inequalities. The inputs include the caller's pin and hash verdicts. |
| `CoreAudit.appendEnvelope` | Given space in the Rust vector length domain, appending the digest, two LE lengths, claim and certificate produces exactly that sequence. |
| `CoreAudit.envelopeInjective` | Equal packed lists imply equal claim and certificate bytes when claim lengths fit U32. No hash-injectivity hypothesis. |

Aeneas, Charon, their Rust/Lean library semantics and the Lean checker are part of the assurance argument for these results. `#print axioms` checks proof dependencies, not the correctness of translation. Actual allocator exhaustion, OS behavior, hashing, and compiler correctness are outside these theorems.

## Unresolved coverage

`./check.sh whole` is a diagnostic, not a passing audit. Charon produces LLBC, but this Aeneas version rejects early returns inside loops (`core.rs::verify_switch_thm`), nested-loop returns (`hol.rs::build_detvm_block_concl`), outer-loop breaks and other constructs. Translation eventually stops with an internal error. No opaque replacements are substituted for these bodies. The diagnostic fails closed even if a newer translation succeeds without corresponding proofs.

There is **no** whole-kernel soundness or conservativity theorem, full VM/bytecode-lifter correspondence proof, proof of correct dirty-range tracking and reset across all execution paths, proof of the entire WCHK caller and its validation, or end-to-end theorem for the registration recognizers, replay, rollback or panic freedom. The partial roots above cannot stand in for those results.
