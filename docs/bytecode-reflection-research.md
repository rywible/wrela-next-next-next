# PR-25 Research Memo: Universal Bytecode Reflection in HOL-W

- **Status:** Research spike complete — awaiting operator GO / NO-GO review gate
- **Base revision:** `1756141` (`feat/archive-self-improvement`, post-PR-23 TCB lock)
- **Prototype module:** `archive/theories/src/bytecode_reflection.rs`
- **Core TCB impact:** Zero changes to `core/src/*`, `core/Cargo.toml`, or `docs/tcb.lock` (`./scripts/check-core-gate.sh` PASS: 12 locked files untouched)

## Executive Decision: NO-GO on Trust-Root Extension for PR-16..PR-31

1. **Formal verdict (Impossibility):** A compositional link equating a decoded, registry-bound straight-line `.wasm` module (`EVAL_WASM` / `WASM_DECODE_OK`) with its symbolic `WASM_STEP` denotation for all `2^32` inputs (`∀x: U32, EVAL_WASM(h_m, encode_u32(x), F) = ok_i32(denote(x))`) is **not derivable** inside the existing 5-axiom HOL-W foundation (`HOL_ETA`, `HOL_CHOICE`, `HOL_INFINITY`, `WASM_EVAL_REFL`, `WASM_SMALL_STEP`) and conservative definitions (`DefConst`, `DefType`) alone.
2. **Recommendation — NO-GO on adding a new axiom in PR-16..PR-31:** Keep Layer 1 (`core/src/` and `docs/tcb.lock`) frozen. Do **not** expand `ALLOWED_FOUNDATIONAL_AXIOMS`, `ProofOp`, or primitive constants before PR-24 retires Lean or during PR-26..PR-31.
3. **Path forward for PR-29:** Keep PR-29 certified decision procedures focused on (a) **universal** algebraic/bit-vector/polynomial fragments over symbolic `WASM_STEP` terms, and (b) **finite-domain** byte-level obligations (`Seats`, small-domain checkers) discharged via `WasmEval` + `Relationship::ResourceBound` / `Relationship::Equivalent`.
4. **Path forward for Stage 3 (post-PR-31):** Defer universal bytecode reflection to a dedicated, operator-approved Stage-3 trust-root RFC introducing an explicit new axiom bit (never folded under `WASM_SMALL_STEP`). Section 4 specifies the exact minimal missing bridge premise.

---

## 1. Exact Audit of the Existing 5-Axiom HOL-W Foundation

Inspecting `core/src/hol.rs`, `core/src/wasm_axioms.rs`, `core/src/relation.rs`, and `core/src/core.rs` establishes the complete deductive surface of `holw-core`:

- **8 built-in type constructors (`core/src/hol.rs:12-19`):** `TY_BOOL` (0), `TY_FUN` (2), `TY_BYTES` (0), `TY_HASH` (0), `TY_U64` (0), `TY_OUTCOME` (0), `TY_U32` (0), `CONST_IND_TYPE_ID` (0).
- **6 built-in constants (`core/src/hol.rs:21-26, 299-306`):**
  - `CONST_EQ : ∀α. α → α → Bool`
  - `CONST_CHOICE : ∀α. (α → Bool) → α`
  - `CONST_EVAL_WASM : Hash → Bytes → U64 → Outcome`
  - `CONST_WASM_DECODE_OK : Hash → Bool`
  - `CONST_WASM_STEP : U32 → U32 → U32 → U32`
  - `CONST_WASM_IS_OK : Outcome → Bool`
- **15 `ProofOp` variants (`core/src/hol.rs:118-134`):** 10 HOL-Light rules (`Refl`, `Trans`, `MkComb`, `Abs`, `Beta`, `Assume`, `EqMp`, `DeductAntisym`, `InstType`, `InstTerm`), 2 conservative definition rules (`DefConst`, `DefType`), theorem citation (`RefThm`), `FoundationalAxiom`, and `WasmEval`.
- **5 foundational axiom bits (`ALLOWED_FOUNDATIONAL_AXIOMS = 0x1f`, `core/src/relation.rs:4`):**
  - `HOL_ETA` (`1 << 0`), `HOL_CHOICE` (`1 << 1`), `HOL_INFINITY` (`1 << 2`): standard higher-order logic axioms over `TY_FUN`, `CONST_CHOICE`, and `CONST_IND_TYPE_ID`.
  - `WASM_EVAL_REFL` (`1 << 3`, via `ProofOp::WasmEval { wasm_hash, input_bytes, fuel }`): for one registered module hash `m`, one concrete `BytesLit(input_bytes)`, and one concrete `U64Lit(fuel)`, emits the single ground equation `EVAL_WASM (HashLit m) (BytesLit input_bytes) (U64Lit fuel) = OutcomeLit(eval_module_bytes(parse_det_wasm(bytes(m)), input_bytes, fuel).outcome)`.
  - `WASM_SMALL_STEP` (`1 << 4`, 5 schemas in `core/src/wasm_axioms.rs:66-149`):
    1. `DecodeDeterminism`: `(h1 = h2) ⇒ (WASM_DECODE_OK h1 = WASM_DECODE_OK h2)` (a pure congruence tautology; never asserts `WASM_DECODE_OK (HashLit m)`).
    2. `FuelMonotonicity`: `(¬(EVAL_WASM h inp f1 = OOF) ∧ ¬(EVAL_WASM h inp f2 = OOF)) ⇒ (EVAL_WASM h inp f1 = EVAL_WASM h inp f2)`.
    3. `OutOfFuelZero`: `WASM_IS_OK (EVAL_WASM h inp f) ⇒ (EVAL_WASM h inp 0 = OOF)`.
    4. `AluIdentity(op)`: 14 universal equalities over `WASM_STEP` and `U32`.
    5. `AluStepEval { op, a, b }`: ground equations `WASM_STEP op (U32Lit a) (U32Lit b) = U32Lit(op.eval(a, b))`.

**Structural observation:** No foundational axiom mentions both `CONST_EVAL_WASM` and `CONST_WASM_STEP`. `WASM_SMALL_STEP` splits into two syntactically disjoint clusters (`{EVAL_WASM, WASM_DECODE_OK, WASM_IS_OK, OOF}` vs `{WASM_STEP, U32}`). Furthermore, `HolArena` provides no primitive encoding functions `U32 → Bytes` or `U32 → Outcome`, no exhaustion axiom on `TY_U32`, and no constructor-disjointness axioms on `TY_OUTCOME` or `TY_U32`.

---

## 2. Model-Theoretic Proof of Non-Derivability

Because `DefConst`, `DefType`, and `RefThm` are conservative over HOL-W, any theorem derivable using definitions and theorem citations is true in every standard HOL model satisfying the foundational axioms and the concrete `WasmEval` instances appearing in the derivation. Three explicit countermodels establish exact semantic boundaries.

### Theorem 1: Non-Derivability from Finite `WasmEval` Probes (Standard Domains, Model $\mathcal{M}^*_{S, x^*}$)

Let $m$ be any registered straight-line `DetModule` with hash $h_m = \mathrm{sha256}(\mathrm{bytes}(m))$ whose exported function has signature `(param i32) (result i32)` and computes a total function $d : \mathbb{Z}/2^{32}\mathbb{Z} \to \mathbb{Z}/2^{32}\mathbb{Z}$ within fuel $F \ge F_{\min}(m) > 0$.

Even if we extend the signature for free with ideal constants $\mathrm{enc} : \mathrm{U32} \to \mathrm{Bytes}$ and $\mathrm{ok\_i32} : \mathrm{U32} \to \mathrm{Outcome}$ interpreted standardly as $\llbracket \mathrm{enc} \rrbracket(x) = x.\mathrm{to\_le\_bytes}()$ and $\llbracket \mathrm{ok\_i32} \rrbracket(y) = \mathrm{Ok}(\mathrm{Some}(\mathrm{I32}(y)))$, let $\Pi$ be any finite HOL-W proof (including transitive `RefThm` dependencies) whose finite set of `WasmEval` inputs observed on $h_m$,

$$S_\Pi(h_m) = \{ b \in \{0,\dots,255\}^* \mid \mathrm{WasmEval}\{\mathrm{wasm\_hash}: h_m, \mathrm{input\_bytes}: b, \dots\} \in \Pi \},$$

omits at least one 4-byte word $b^* = (x^*).\mathrm{to\_le\_bytes}()$ for some $x^* \in \{0,\dots,2^{32}-1\}$ (automatic whenever $|S_\Pi(h_m)| < 2^{32}$, and in particular for every `.holb` file since `MAX_HOLB_OPS = 262,144` in `core/src/holb.rs:14`).

**Claim:** $\Pi$ cannot derive either:
1. the denotational link $\Phi_{m,F,d} \equiv \forall x:\mathrm{U32},\; \mathrm{EVAL\_WASM}(h_m, \mathrm{enc}(x), F) = \mathrm{ok\_i32}(d(x))$, or
2. universal binary equivalence $\Psi_{m_1,m_2,F} \equiv \forall x:\mathrm{U32},\; \mathrm{EVAL\_WASM}(h_{m_1}, \mathrm{enc}(x), F) = \mathrm{EVAL\_WASM}(h_{m_2}, \mathrm{enc}(x), F)$ for distinct registered modules $h_{m_1} \neq h_{m_2}$.

**Proof.** Start from the standard full set-theoretic HOL frame $\mathcal{M}_{\mathrm{std}}$ with domains $D_{\mathrm{Bool}} = \{\bot,\top\}$, $D_{\mathrm{U32}} = \{0,\dots,2^{32}-1\}$, $D_{\mathrm{U64}} = \{0,\dots,2^{64}-1\}$, $D_{\mathrm{Bytes}} = \{0,\dots,255\}^*$, $D_{\mathrm{Hash}} = \{0,\dots,255\}^{32}$, $D_{\mathrm{Outcome}} = \mathrm{VmOutcome}$, $D_{\mathrm{Ind}} = \mathbb{N}$, full function spaces $D_{A\to B} = D_B^{D_A}$, true equality for `CONST_EQ`, a global choice function for `CONST_CHOICE`, $\llbracket \mathrm{WASM\_DECODE\_OK}\rrbracket(h) = \top$ iff $h$ is a valid registered `DetModule`, $\llbracket \mathrm{WASM\_IS\_OK}\rrbracket(o) = \top$ iff $o = \mathrm{Ok}(\_)$, $\llbracket \mathrm{WASM\_STEP}\rrbracket$ equal to `SymbolicAluOp::eval`, and $\llbracket \mathrm{EVAL\_WASM}\rrbracket_{\mathrm{std}}$ equal to `eval_module_bytes` (or `Trap(BadFunc)` for unregistered hashes).

Construct $\mathcal{M}^*_{S,x^*}$ identically to $\mathcal{M}_{\mathrm{std}}$ on every type and constant except `CONST_EVAL_WASM` at the single pair $(h_m, b^*)$:

$$\llbracket \mathrm{EVAL\_WASM} \rrbracket^*(h, b, f) = \begin{cases} \mathrm{Ok}(\mathrm{Some}(\mathrm{I32}(d(x^*) \oplus 1))) & \text{if } (h, b) = (h_m, b^*) \text{ and } f > 0, \\ \mathrm{Trap}(\mathrm{OutOfFuel}) & \text{if } (h, b) = (h_m, b^*) \text{ and } f = 0, \\ \llbracket \mathrm{EVAL\_WASM} \rrbracket_{\mathrm{std}}(h, b, f) & \text{otherwise.} \end{cases}$$

Every rule and axiom used by $\Pi$ holds in $\mathcal{M}^*_{S,x^*}$:
- **10 HOL rules, `DefConst`, `DefType`, `RefThm`, `HOL_ETA`, `HOL_CHOICE`, `HOL_INFINITY`:** valid in every nonempty-domain full HOL frame; conservative definitions extend $\mathcal{M}^*_{S,x^*}$ uniquely.
- **Every `ProofOp::WasmEval` in $\Pi$ (`WASM_EVAL_REFL`):** since $b^* \notin S_\Pi(h_m)$, every probed triple satisfies $(h, b) \neq (h_m, b^*)$, so $\llbracket \mathrm{EVAL\_WASM}\rrbracket^*(h, b, f) = \llbracket \mathrm{EVAL\_WASM}\rrbracket_{\mathrm{std}}(h, b, f)$.
- **`DecodeDeterminism`, `AluIdentity(op)`, `AluStepEval`:** unchanged from $\mathcal{M}_{\mathrm{std}}$.
- **`FuelMonotonicity`:** for $(h,b) \neq (h_m, b^*)$, `run_vm` (`core/src/wasm.rs:1248`) is deterministic and only reads `fuel` to trap `OutOfFuel`, hence fuel-monotonic. For $(h,b) = (h_m, b^*)$, $\llbracket \mathrm{EVAL\_WASM}\rrbracket^*(h_m, b^*, f) \neq \mathrm{Trap}(\mathrm{OutOfFuel})$ iff $f > 0$, in which case all such $f$ yield the identical outcome $\mathrm{Ok}(\mathrm{Some}(\mathrm{I32}(d(x^*) \oplus 1)))$.
- **`OutOfFuelZero`:** for $(h,b) \neq (h_m, b^*)$, returning `Ok(_)` implies all pre-loop checks succeeded, so `fuel = 0` hits `ensure_trap(0 < 0, Trap::OutOfFuel)` on iteration 0 (`core/src/wasm.rs:1249`). For $(h,b) = (h_m, b^*)$, $\llbracket \mathrm{EVAL\_WASM}\rrbracket^*(h_m, b^*, 0) = \mathrm{Trap}(\mathrm{OutOfFuel})$ unconditionally.

Yet at $x = x^*$ and $F > 0$, since $d(x^*) \oplus 1 \neq d(x^*)$:

$$\llbracket \mathrm{EVAL\_WASM}(h_m, \mathrm{enc}(x^*), F) \rrbracket^* = \mathrm{Ok}(\mathrm{Some}(\mathrm{I32}(d(x^*) \oplus 1))) \neq \mathrm{Ok}(\mathrm{Some}(\mathrm{I32}(d(x^*)))) = \llbracket \mathrm{ok\_i32}(d(x^*)) \rrbracket^*.$$

Thus $\mathcal{M}^*_{S,x^*} \not\models \Phi_{m,F,d}$, and setting $m = m_1$ leaves $h_{m_2}$ unchanged so $\mathcal{M}^*_{S,x^*} \not\models \Psi_{m_1,m_2,F}$. $\blacksquare$

### Theorem 2: Non-Derivability Even with Exhaustive $2^{32}$ `WasmEval` Probes (Model $\mathcal{M}_\omega$)

Because `TY_U32` has no finite-exhaustion axiom ($\forall x:\mathrm{U32},\, x = 0 \lor \dots \lor x = 2^{32}-1$), even a hypothetical proof enumerating all $2^{32}$ `WasmEval` calls cannot close $\forall x:\mathrm{U32}$.

**Proof.** Extend $\mathcal{M}_{\mathrm{std}}$ by one non-standard word $D_{\mathrm{U32}}^\omega = \{0,\dots,2^{32}-1\} \cup \{\omega\}$ and one non-literal byte value $D_{\mathrm{Bytes}}^\omega = \{0,\dots,255\}^* \cup \{\beta_\omega\}$. Extend $\llbracket \mathrm{WASM\_STEP}\rrbracket^\omega$ to $\omega$ by:

- `I32Add(ω, 0) = I32Shl(ω, 0) = I32ShrU(ω, 0) = I32Mul(ω, 1) = I32And(ω, ω) = I32Or(ω, ω) = ω`
- `I32Sub(ω, ω) = I32Xor(ω, ω) = I32Ne(ω, ω) = I32LtU(ω, ω) = 0`
- `I32Eq(ω, ω) = I32LeS(ω, ω) = I32GeU(ω, ω) = 1`
- `I32Eqz(ω, 0) = I32Eq(ω, 0) = 0`
- All remaining triples involving $\omega$ evaluate to `0`.

All 14 `(op, a, b)` clauses are pairwise disjoint ($\omega \neq 0$ separates `(0x46, ω, ω)` from `(0x46, ω, 0)`), so every `AluIdentity` and every ground `AluStepEval` holds in $\mathcal{M}_\omega$. Setting $\llbracket \mathrm{enc}\rrbracket^\omega(\omega) = \beta_\omega$, $\llbracket \mathrm{ok\_i32}\rrbracket^\omega(\omega) = \mathrm{Ok}(\mathrm{Some}(\mathrm{I32}(0)))$, and $\llbracket \mathrm{EVAL\_WASM}\rrbracket^\omega(h_m, \beta_\omega, f) = \mathrm{Ok}(\mathrm{Some}(\mathrm{I32}(1)))$ for $f > 0$ (and `Trap(OutOfFuel)` for $f = 0$) satisfies **every** concrete `WasmEval` on all finite byte strings as well as all 5 foundational axioms, yet falsifies $\Phi_{m,F,d}$ at $x = \omega$. $\blacksquare$

### Theorem 3: Ungroundedness of `WASM_IS_OK`, `WASM_DECODE_OK`, and `OutcomeLit`

Three additional countermodels (verified executably in `bytecode_reflection::tests::model_theoretic_countermodels_satisfy_all_five_axioms_and_refute_universal_claim`) explain why productive-equivalence guards currently require `Core::check_rel_binding` (`core/src/core.rs:146-162`):

1. **1-point `Outcome` collapse ($\mathcal{M}_{\text{1-out}}$):** Setting $D_{\mathrm{Outcome}} = \{\star\}$ and $\llbracket \mathrm{WASM\_IS\_OK}\rrbracket(\star) = \top$ satisfies all 5 axioms and every `WasmEval` equation trivially ($\star = \star$). Hence `OutcomeLit(Ok(Some(I32(0)))) ≠ OutcomeLit(Trap(OutOfFuel))` is not derivable in HOL-W.
2. **`WASM_IS_OK` ungroundedness ($\mathcal{M}_\bot$ and $\mathcal{M}_{\mathrm{oof}}$):** In $\mathcal{M}_{\mathrm{std}}$, setting $\llbracket \mathrm{WASM\_IS\_OK}\rrbracket \equiv \bot$ satisfies `OutOfFuelZero` vacuously (so `WASM_IS_OK(Ok(Some(I32(y))))` is unprovable). Conversely, setting $\llbracket \mathrm{WASM\_IS\_OK}\rrbracket(o) \iff o = \mathrm{Ok}(\_) \lor o = \mathrm{Trap}(\mathrm{OutOfFuel})$ also satisfies `OutOfFuelZero` (because any module that traps `OutOfFuel` inside `run_vm` passed all pre-loop checks and therefore traps `OutOfFuel` at `fuel = 0`), so `¬WASM_IS_OK(Trap(OutOfFuel))` is unprovable.
3. **`WASM_DECODE_OK` ungroundedness ($\mathcal{M}_{\mathrm{dec}\bot}$):** Setting $\llbracket \mathrm{WASM\_DECODE\_OK}\rrbracket \equiv \bot$ satisfies `DecodeDeterminism` ($\bot = \bot$), so `WASM_DECODE_OK(HashLit h_m)` is unprovable for every module `m`.

---

## 3. What Is Derivable Today (Prototype `.holb` Suite)

`archive/theories/src/bytecode_reflection.rs` implements and replays three clean layers inside the existing 5-axiom foundation for three straight-line DetWasm benchmark pairs:

| Benchmark Pair | LHS Wasm Body (bytes, min fuel) | RHS Wasm Body (bytes, min fuel) | Symbolic Identity |
| --- | --- | --- | --- |
| **Smallest 2-body-op** (`eqz` vs `eq0`) | `local.get 0; i32.eqz` (40 B, fuel 3) | `local.get 0; i32.const 0; i32.eq` (42 B, fuel 4) | `WASM_STEP 0x45 x 0 = WASM_STEP 0x46 x 0` |
| **Identity elimination** (`add0` vs `id`) | `local.get 0; i32.const 0; i32.add` (42 B, fuel 4) | `local.get 0` (39 B, fuel 2) | `WASM_STEP 0x6a x 0 = x` |
| **2-ALU-op composed** (`add0_eqz` vs `eq0`) | `local.get 0; i32.const 0; i32.add; i32.eqz` (43 B, fuel 5) | `local.get 0; i32.const 0; i32.eq` (42 B, fuel 4) | `WASM_STEP 0x45 (WASM_STEP 0x6a x 0) 0 = WASM_STEP 0x46 x 0` |

*Fuel counts include the mandatory trailing function `end` instruction (`run_vm` charges 1 fuel per executed `Op`, including `Op::End`).*

1. **Layer 1 — Unconditional Symbolic Universal `WASM_STEP` Theorems:**
   - Bare lambda equalities (`sym_eqz_eq0_lam`, `sym_add0_id_lam` at **2 `ProofOp`s / 18 bytes**; `sym_add0_eqz_lam` at **8 `ProofOp`s / 44 bytes**) and `C_FORALL`-quantified forms (`sym_*_forall`).
   - Use only `AxiomSet::WASM_SMALL_STEP` (`0x10`), zero Wasm modules, and hold over all `U32`.
2. **Layer 2 — Concrete Reflected `WasmEval` with Explicit Success & Fuel Checks:**
   - Admits `Relationship::ResourceBound` for both modules and `Relationship::Equivalent` on concrete probes (`[0]` and 8-element `BOUNDARY_PROBES`), where `Core::admit` cryptographically rejects `fuel = 0`, `OutOfFuel` traps, and insufficient fuel budgets.
   - Emits closed companion HOL-W theorems combining `WasmEval` with `WASM_IS_OK` + `OutOfFuelZero` (`concrete_explicit_success_ok_oof`) and universally lifting concrete outcomes across all non-OOF fuel budgets via `FuelMonotonicity` (`concrete_fuel_monotonicity_lift`).
3. **Layer 3 — Byte-Bound Conditional Universal Theorems (Missing Bridge Isolated):**
   - Conservatively defines `C_DECODE_BRIDGE` (`0x3005_0001`), `C_BYTE_EQUIV_PRODUCTIVE` (`0x3005_0002`), and `C_BYTE_EQUIV_SHARED_FUEL` (`0x3005_0003`).
   - Proves generic `cond_bridge_lifts_symbolic_equiv` (via `OutOfFuelZero`) and `cond_bridge_shared_fuel_lift` (via `FuelMonotonicity`) using **only `WASM_SMALL_STEP` (`0x10`)** and zero `WasmEval` calls.
   - Instantiates them for all three pairs (`cond_eqz_eq0_*`, `cond_add0_id_*`, `cond_add0_eqz_productive`), discharging the symbolic equivalence premise via `RefThm(sym_*_lam)` so the **only** remaining assumptions are `DECODE_BRIDGE` for the two concrete module hashes.

### Negative Controls Verified

- **Negative Control 1 (`negative_control_1_rejects_shared_out_of_fuel_traps_as_productive_equivalence`):** At `fuel = 0, 1` for `(add0, id)` and `fuel = 0, 1, 2` for `(eqz, eq0)`, both modules trap `OutOfFuel`. While raw `EVAL_WASM h1 b f = EVAL_WASM h2 b f` verifies as a tautological `Relationship::Theorem`, `Core::admit` rejects it under `Relationship::Equivalent` (`CoreError::UnboundRelationship`) and `Relationship::ResourceBound` (`CoreError::UnboundRelationship`), and `admit_concrete_productive_equiv` rejects it with `ZeroFuel` / `SharedOutOfFuel`.
- **Negative Control 2 (`negative_control_2_rejects_insufficient_or_wrong_fuel_budgets`):** At `fuel = 2, 3` for `(add0, id)` and `fuel = 3` for `(eqz, eq0)`, one module succeeds while the other traps `OutOfFuel`. The equality proof fails inside `Kernel::verify_holb` (`HolError::TermMismatch`), `ResourceBound` fails `Core::admit` (`CoreError::UnboundRelationship`), and `admit_concrete_productive_equiv` returns `InsufficientFuel`.

---

## 4. Exact Missing Bridge Specification (Future Stage-3 Proposal Only)

If a post-PR-31 Stage-3 RFC proposes universal bytecode reflection, the exact minimal bridge required to discharge `DECODE_BRIDGE` without `2^32` probes consists of:

1. **Two primitive value constructors (no new inference rules):**
   - `CONST_ENCODE_I32_LE : U32 → Bytes` (`U32Lit(x) ↦ BytesLit(x.to_le_bytes())`)
   - `CONST_OUTCOME_OK_I32 : U32 → Outcome` (`U32Lit(y) ↦ OutcomeLit(Ok(Some(I32(y))))`)
2. **Outcome classification & distinctness grounding:**
   - `∀y: U32, WASM_IS_OK (CONST_OUTCOME_OK_I32 y)`
   - `∀y: U32, ¬(CONST_OUTCOME_OK_I32 y = OutcomeLit(Trap(OutOfFuel)))`
3. **Bytecode-to-logic reflection primitive (two architectural candidates):**
   - **Option A — Narrow straight-line reflection (`ProofOp::WasmReflectStraightLine { wasm_hash }`):** The kernel parses `modules[wasm_hash]`, verifies no memory/globals/calls/control-flow, single `(param i32) (result i32)` export with 0 extra locals, and body restricted to `{LocalGet(0), I32Const(c), Alu(op) for op ∈ SymbolicAluOp}`. Symbolically executing the body produces exact fuel $F_{\min} = |\text{body}| + 1$ and emits `WASM_DECODE_OK h_m ∧ ∀x: U32, EVAL_WASM h_m (ENCODE_I32_LE x) F_min = OUTCOME_OK_I32(t_sym[x])`. *Limitation:* ~80–120 lines in `core/src/`, but cannot cover loops, memory, SIMD, or a Stage-3 self-hosted checker `K_0.wasm`.
   - **Option B — General bytecode exposure (`ProofOp::WasmBytes { wasm_hash }`) + archive-formalized `DetVm`:** Expose `WASM_BYTES(HashLit h_m) = BytesLit(bytes_m)` plus one bridge linking `EVAL_WASM` to a HOL definition of `parse_det_wasm`/`eval_module_bytes` in `archive/theories/`. *Advantage:* Uniformly covers the entire DetWasm ISA and Stage-3 self-hosting (`K_0.wasm`), keeping all symbolic execution inside the untrusted archive.

**Non-negotiable trust-root governance rules:**
- **NEVER** hide any new reflection schema inside `AxiomSet::WASM_SMALL_STEP` (`1 << 4`).
- Any future extension **must** allocate a fresh axiom bit (e.g., `1 << 5`), bump `KERNEL_ABI_VERSION`, pass a full Layer 1 adversarial audit, update `docs/tcb.md`, `docs/tcb.lock`, and `scripts/check-core-gate.sh`, and receive explicit operator sign-off.

---

## 5. Measured 2-Instruction Baseline Metrics for PR-29 (Release Mode)

Measured in `--release` on this host (`rustc` release profile, 9 clean-slate disk CAS rounds per scenario, plus 9 CLI runs of `./target/release/holw-core replay --cas <dir>`). Note that `Disk Admit` includes crash-safe `sync_all()` fsync overhead per CAS blob/ledger entry (PR-23), whereas `Pure Gen` measures in-memory `.holb` proof construction alone.

### Table 1: Clean-Slate CAS Baselines (9 Release Runs Each)

| Scenario | Ledger Entries | Total `ProofOp`s | Total `.holb` Bytes | Disk Admit ms — median (min..max) | Clean-Slate `Core::replay` ms — median (min..max) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `l1_sym_eqz_eq0_lam` *(2-body-op symbolic λ-eq)* | 1 | **2** | **18** | 4.056 (`3.701..32.386`) | **0.092** (`0.048..0.124`) |
| `l1_sym_add0_eqz_lam` *(2-ALU-op symbolic λ-eq)* | 1 | **8** | **44** | 3.961 (`3.785..5.106`) | **0.109** (`0.052..0.109`) |
| `l2_concrete_eqz_1probe_rb` *(1-probe `WasmEval` RB, fuel=3)* | 1 | **1** | **47** | 6.385 (`6.239..6.798`) | **0.105** (`0.054..0.112`) |
| `l2_concrete_eqz_eq0_1probe_equiv` *(prelude + RB×2 + Eq, 1 probe)* | 9 | **123** | **1,667** | 40.241 (`36.704..41.694`) | **0.453** (`0.231..0.494`) |
| `l2_concrete_eqz_eq0_8probe_equiv` *(prelude + RB×2 + Eq, 8 probes)* | 9 | **613** | **5,574** | 40.321 (`36.885..56.975`) | **0.696** (`0.518..1.033`) |
| `full_pr25_suite` *(logic + 5 Wasms + L1 + L2 + L3, in-process)* | 123 | **7,100** | **66,346** | 480.181 (`462.031..508.849`) | **6.012** (`5.898..6.443`) |
| `full_pr25_suite` *(CLI `./target/release/holw-core replay --cas`)* | 123 | **7,100** | **66,346** | — | **8.377** (`8.175..8.817`) |

### Table 2: Per-Artifact Breakdown (PR-29 Target Comparison)

| Artifact | Layer | `ProofOp`s | `.holb` Bytes | `used_axioms` | Pure Gen (µs) |
| --- | --- | ---: | ---: | :---: | ---: |
| `sym_eqz_eq0_lam` (`eqz` = `eq0`) | L1 Symbolic | **2** | **18** | `0x10` (`WASM_SMALL_STEP`) | 16.3 |
| `sym_add0_id_lam` (`add0` = `id`) | L1 Symbolic | **2** | **18** | `0x10` (`WASM_SMALL_STEP`) | 16.6 |
| `sym_add0_eqz_lam` (`(x+0)==0`) | L1 Symbolic | **8** | **44** | `0x10` (`WASM_SMALL_STEP`) | 20.9 |
| `sym_eqz_eq0_forall` (`∀x`, via `RefThm`) | L1 Symbolic | **24** | **252** | `0x10` (`WASM_SMALL_STEP`) | 84.4 |
| `sym_add0_id_forall` (`∀x`, via `RefThm`) | L1 Symbolic | **24** | **241** | `0x10` (`WASM_SMALL_STEP`) | 101.6 |
| `sym_add0_eqz_forall` (`∀x`, via `RefThm`) | L1 Symbolic | **24** | **263** | `0x10` (`WASM_SMALL_STEP`) | 87.6 |
| `concrete_resource_bound_{lhs,rhs}` (1 probe, w/ prelude) | L2 Concrete | **3** | **113** | `0x08` (`WASM_EVAL_REFL`) | 21.3–23.4 |
| `concrete_equivalent` (1 probe, w/ prelude) | L2 Concrete | **10** | **228** | `0x08` (`WASM_EVAL_REFL`) | 26.3 |
| `concrete_resource_bound_{lhs,rhs}` (8 probes, w/ prelude) | L2 Concrete | **150** | **1,257–1,287** | `0x08` (`WASM_EVAL_REFL`) | 48.3–108.5 |
| `concrete_equivalent` (8 probes, w/ prelude) | L2 Concrete | **206** | **1,847** | `0x08` (`WASM_EVAL_REFL`) | 52.6–109.0 |
| `concrete_explicit_success_ok_oof` (`WASM_IS_OK` + `OutOfFuelZero`) | L2 Concrete | **74** | **680** | `0x18` (`REFL \| SMALL_STEP`) | 64.4–137.4 |
| `concrete_fuel_monotonicity_lift` (`∀f'`, `FuelMonotonicity`) | L2 Concrete | **53** | **621** | `0x18` (`REFL \| SMALL_STEP`) | 121.9–137.0 |
| `cond_bridge_lifts_symbolic_equiv` *(generic, proved once)* | L3 Cond. | **319** | **3,042** | `0x10` (`WASM_SMALL_STEP`) | 266.4 |
| `cond_bridge_shared_fuel_lift` *(generic, proved once)* | L3 Cond. | **381** | **3,435** | `0x10` (`WASM_SMALL_STEP`) | 489.9 |
| `cond_{eqz_eq0,add0_id,add0_eqz}_productive` *(per pair via `RefThm`)* | L3 Cond. | **211** | **2,235–2,269** | `0x10` (`WASM_SMALL_STEP`) | 219.4–427.4 |
| `cond_{eqz_eq0,add0_id}_shared_fuel` *(per pair via `RefThm`)* | L3 Cond. | **234** | **2,434–2,451** | `0x10` (`WASM_SMALL_STEP`) | 447.1–487.4 |

**Implications for PR-29:**
- Symbolic `WASM_STEP` lambda equality is sub-millisecond (`0.092–0.109 ms` clean-slate replay, `2–8` `ProofOp`s, `18–44` bytes). PR-29 certified decision procedures targeting symbolic fragments (e.g., XOR-affine or wrapping-`i32` polynomial fragments) can reuse admitted soundness theorems via `RefThm` with sub-millisecond replay cost.
- Concrete `WasmEval` conjunctions scale linearly with probe count (`~21` `ProofOp`s per extra probe in `ResourceBound` due to `C_AND` conjunction folding, `~28` `ProofOp`s per extra probe in `Equivalent`). Separating-set decision procedures in PR-29 (e.g., 3-probe `Prog2`, 33-probe XOR-affine, 34-probe wrapping-`i32` polynomial) remain well under `10 ms` replay once certified over symbolic or finite domains.

---

## 6. Verification & Operator Review Gate

- **Core TCB gate:** `./scripts/check-core-gate.sh` — `PASS: Layer 1 TCB gate verified (12 locked files, 5 axioms, 15 ProofOps, 0 panic paths, 0 escape hatches).`
- **Clippy:** `cargo clippy --offline --locked --workspace --all-targets -- -D warnings` — 0 warnings.
- **Unit & negative-control tests:** `cargo test --offline --locked -p archive-theories` — 13 passed, 0 failed (including all 6 `bytecode_reflection` tests: fuel thresholds, full suite genesis replay, negative control 1 shared `OutOfFuel`, negative control 2 insufficient fuel, baseline `ProofOp`/byte verification, and executable model-theoretic countermodel checks).
- **Live genesis replay:** `./target/release/holw-core replay --cas <fresh-temp-dir>` — `OK: replayed 123 entries (5 wasm modules)` (exit code 0, median `8.377 ms`).

**Operator sign-off (PR-25 review gate):**
- [ ] Approve **NO-GO** on adding any new foundational axiom or `ProofOp` during PR-16..PR-31.
- [ ] Keep `core/src/` and `docs/tcb.lock` frozen; route PR-29 to symbolic `WASM_STEP` and finite-domain certified decision procedures.
- [ ] Require a separate Stage-3 RFC + full TCB audit (with a fresh axiom bit, never `WASM_SMALL_STEP`) before any future bytecode-reflection kernel extension.
