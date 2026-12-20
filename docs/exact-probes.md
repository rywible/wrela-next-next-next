# Exact probes: when testing is a proof

For a one-input wrapping `i32` polynomial, the outputs at **0 through 33** determine the entire function. This holds even if the program squares its input repeatedly and the degree exceeds a billion. No set of 33 inputs works for the whole class.

The experiment adds one inference rule to the **Lean** HOL-W calculus, not a trusted axiom or a Rust opcode. Its conclusion is an equality at a **free** byte input, so a later proof can substitute an input that wasn't one of the probes. The extended `hol_core_sound` and `no_false_derivable` still check.

## Try it

From the repository root, with `wat2wasm` and the pinned Lean toolchain:

```sh
./scripts/demo-poly-wasm.sh
```

The script assembles two binaries. One computes `x^32 * x^(2^30)` by repeated squaring; the other stops at `x^32`. Lean verifies that for **every** four-byte input they return the same word using exactly **95 and 17 fuel** respectively. For intuition: even inputs already have `x^32 = 0` modulo `2^32`, while for odd inputs the extra factor is 1. The checker doesn't know either shortcut. It rejects both an out-of-fragment impostor and an in-fragment polynomial that first differs from zero at 33.

To check your own pair:

```sh
cd metatheory
lake build Metatheory.HolCore
lake env lean --run PolyCheck.lean left.wasm right.wasm > Certificate.lean &&
  lake env lean Certificate.lean
```

The first command after the build is an **untrusted proposal**. The output embeds the exact byte arrays, not filenames or a caller-supplied symbolic expression. The second invocation recomputes `Certificate.checked` in the kernel (`decide +kernel`) and checks `Certificate.equivalent`. Check that the embedded bytes match your intended artifacts. For large modules kernel reduction can be expensive; a timeout or failed proposal gives no theorem. Do not interpret rejection as proof of inequivalence.

## Why 34, and why not 33?

Work in the ring of words modulo `2^32`. Let `Fₖ(x) = x(x−1)…(x−k+1)`. Every `Fₖ(x)` is a multiple of `k!`; [WordPolynomial.lean](../metatheory/Metatheory/WordPolynomial.lean) proves it using the identity `Fₖ₊₁(x+1) − Fₖ₊₁(x) = (k+1)Fₖ(x)`.

Suppose the difference of two programs is `Fₖ(x)g(x)` and vanishes at `k`. Then `k! g(k) = 0`. **Do not cancel `k!`**: even words are zero divisors. Instead, write `g(x) = g(k) + (x−k)q(x)`. Because `k!` divides `Fₖ(x)`, the entire constant contribution `Fₖ(x)g(k)` vanishes everywhere. That leaves `Fₖ₊₁(x)q(x)`. After 34 probes the difference is a multiple of `34!`, which has `17 + 8 + 4 + 2 + 1 = 32` factors of two.

The bound is sharp. `F₃₃` vanishes at 0 through 32 but returns `0x80000000` at 33. More generally, for **any** list of fewer than 34 probes, multiply the terms `x − probe`. This monic polynomial vanishes on the list but cannot be zero everywhere: peeling all `n` factors would force `n! = 0`. See `eq_of_agree34`, `prefix33_insufficient`, and `fewer_than_34_insufficient`. This is a lower bound for distinguishing arbitrary polynomial functions by point evaluations, not for a solver that also inspects syntax.

## What the rule actually trusts

- [PolyWasm.lean](../metatheory/Metatheory/PolyWasm.lean) uses `decodeNarrowWasm` and the VM's entry selection. It requires one i32 parameter, one i32 result, no additional locals, and a well-shaped stack. The body may use `local.get/set/tee 0`, `i32.const`, `i32.add/sub/mul`, and the final `end`. `scan_sound` proves the polynomial invariant against `stepOne` and `runSteps`. All other instructions fail closed. For example `x == 34` and constant zero agree on **all 34** probes.
- `check_sound` gives one common polynomial for the two `evalWasmBytesOracle` results, with **separate** sufficient budgets and exact costs. Inputs of length other than four produce `TypeMismatch` at zero cost in this ABI. A shorter budget is not covered: at 17 fuel the slow program cannot finish.
- [HolCore.lean](../metatheory/Metatheory/HolCore.lean)'s `Derivable.wasmPolyEq` binds both byte arrays to their registry entries and checks the two budgets before concluding equality. No equality of fuel costs, native timings, or hashes is asserted. This does not validate the Rust implementation, create a `.holb` proof, or authorize archive activation. See [the trust gap](trust-gap.md).

## What this opens up

Use the **full 34-word vector** as an exact semantic key inside an optimizer for this fragment. Search can throw away the source syntax, enumerate strange circuits, and retain the cheapest implementations of each function without finding a rewrite path between them. A digest can index the vectors, but compare the vectors themselves and recheck the chosen bytes.

A next experiment is to let the optimizer propose *its own* probe sets for other fragments. Require a proof that the probes separate that fragment and a proof that the decoded program belongs to it. An affine bit-vector map over XOR, for example, is determined by zero and the 32 one-hot inputs; letting ordinary addition into that fragment without proving away carries would invalidate the argument. The long-term gain is a library of proved decision procedures, not a larger list of trusted identities.
