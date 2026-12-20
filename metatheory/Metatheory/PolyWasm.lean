import Metatheory.DetWasmRefl
import Metatheory.WordPolynomial

namespace Metatheory.PolyWasm

open DetWasmRefl WordPolynomial

/-- The only mutable local is the i32 parameter. `tee` allows sharing (e.g. repeated squaring). -/
private def checkOp (op : Option NarrowOp) (left height : Nat) (next : Nat → Bool) : Bool :=
  match op with
  | some (.localGet 0) | some (.i32Const _) => next (height + 1)
  | some (.localSet 0) => height > 0 && next (height - 1)
  | some (.localTee 0) => height > 0 && next height
  | some (.alu .i32Add) | some (.alu .i32Sub) | some (.alu .i32Mul) =>
    height ≥ 2 && next (height - 1)
  | some .end_ => left == 0 && height == 1
  | _ => false

/-- Check the whole entry body, not a supplied expression or a trace from one run. -/
private def scan (ops : Array NarrowOp) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | left + 1, pc, height => checkOp ops[pc]? left height (scan ops left (pc + 1))

private def state (ops : Array NarrowOp) (pc : Nat) (arg : UInt32) (stack : List UInt32) : VmState :=
  ⟨pc, stack, #[arg], [Label.mkBlock ops.size 0 true]⟩

private abbrev P := { f : UInt32 → UInt32 // IsPoly f }

/-- Lift an accepted concrete stack machine to a stack of polynomial functions.
The program counter also counts fuel; every accepted instruction costs exactly one. -/
private theorem scan_sound (ops : Array NarrowOp) (n pc : Nat) (arg : P) (stack : List P)
    (h : scan ops n pc stack.length = true) :
    ∃ f : P, ∀ x, runSteps ops true n (state ops pc (arg.val x) (stack.map (·.val x))) pc =
      ⟨.ok (some (f.val x)), pc + n⟩ := by
  induction n generalizing pc arg stack with
  | zero => contradiction
  | succ n ih =>
    rw [show pc + (n + 1) = (pc + 1) + n by omega]
    rw [scan] at h
    cases hop : ops[pc]? with
    | none => rw [hop] at h; contradiction
    | some op =>
      rw [hop] at h
      cases op <;> try contradiction
      case end_ =>
        change (n == 0 && stack.length == 1) = true at h
        simp at h
        obtain ⟨rfl, hs⟩ := h
        obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hs
        refine ⟨v, fun x => ?_⟩
        rw [runSteps, stepOne]
        simp only [state, hop]
        rfl
      case' i32Const c => obtain ⟨f, hf⟩ := ih (pc + 1) arg (⟨_, .const c⟩ :: stack) h
      case' localGet i =>
        cases i <;> try contradiction
        obtain ⟨f, hf⟩ := ih (pc + 1) arg (arg :: stack) h
      case' localSet i =>
        cases i <;> try contradiction
        cases stack <;> try contradiction
        rename_i v st
        obtain ⟨f, hf⟩ := ih (pc + 1) v st h
      case' localTee i =>
        cases i <;> try contradiction
        cases stack <;> try contradiction
        rename_i v st
        obtain ⟨f, hf⟩ := ih (pc + 1) v (v :: st) h
      case' alu op =>
        cases stack
        · cases op <;> contradiction
        rename_i b tail
        cases tail
        · cases op <;> contradiction
        rename_i a st
        cases op <;> try contradiction
        case' i32Add => obtain ⟨f, hf⟩ := ih (pc + 1) arg (⟨_, a.property.add b.property⟩ :: st) h
        case' i32Sub => obtain ⟨f, hf⟩ := ih (pc + 1) arg (⟨_, a.property.sub b.property⟩ :: st) h
        case' i32Mul => obtain ⟨f, hf⟩ := ih (pc + 1) arg (⟨_, a.property.mul b.property⟩ :: st) h
      all_goals
        refine ⟨f, fun x => ?_⟩
        rw [runSteps, stepOne]
        simp only [state, hop]
        exact hf x

/-- Use the VM's actual entry selection. Fail closed on decode, ABI, or fragment mismatch. -/
private def recognize (bytes : ByteArray) : Option (Array NarrowOp) := do
  let .ok m := decodeNarrowWasm bytes | none
  let e ← resolveEntryExport m.exports
  let fn ← m.funcs[e.index]?
  if fn.paramCount == 1 && fn.hasResult && fn.localCount == 0 && scan fn.ops fn.ops.size 0 0
  then some fn.ops else none

private def probe (ops : Array NarrowOp) (x : UInt32) : VmOutcome :=
  (runSteps ops true ops.size (state ops 0 x []) 0).outcome

/-- Return *separate* exact fuel costs. No certificate on rejection: unequal programs,
unsupported instructions and malformed modules all fail closed. -/
def check (lhs rhs : ByteArray) : Option (Nat × Nat) := do
  let l ← recognize lhs
  let r ← recognize rhs
  if (List.range 34).all (fun i => decide (probe l (UInt32.ofNat i) = probe r (UInt32.ofNat i)))
  then some (l.size, r.size) else none

/-- Non-word inputs fail at the ABI boundary, before the first instruction. -/
def expected (f : UInt32 → UInt32) (cost : Nat) (input : ByteArray) : RunResult :=
  match readU32Le input with
  | some x => ⟨.ok (some (f x)), cost⟩
  | none => ⟨.trap .typeMismatch, 0⟩

private theorem recognize_sound {bs ops} (h : recognize bs = some ops) :
    ∃ f : P, (∀ x, probe ops x = .ok (some (f.val x))) ∧
      ∀ input fuel, ops.size ≤ fuel →
        evalWasmBytesOracle bs input fuel = .ok (expected f.val ops.size input) := by
  unfold recognize at h
  cases hd : decodeNarrowWasm bs with
  | error _ => simp [hd] at h
  | ok m =>
    cases he : resolveEntryExport m.exports with
    | none => simp [hd, he] at h
    | some e =>
      cases hf : m.funcs[e.index]? with
      | none => simp [hd, he, hf] at h
      | some fn =>
        simp [hd, he, hf] at h
        obtain ⟨⟨⟨⟨hparam, hres⟩, hloc⟩, hs⟩, rfl⟩ := h
        obtain ⟨f, hrun⟩ := scan_sound fn.ops fn.ops.size 0 ⟨_, .input⟩ [] hs
        have exactRun (x : UInt32) : runSteps fn.ops true fn.ops.size (state fn.ops 0 x []) 0 =
            ⟨.ok (some (f.val x)), fn.ops.size⟩ := by simpa using hrun x
        refine ⟨f, fun x => by rw [probe, exactRun], ?_⟩
        intro input fuel hle
        rw [evalWasmBytesOracle, hd]
        cases hx : readU32Le input with
        | none => simp [evalNarrowBytes, prepareEntry, he, hf, hx, hparam, expected]
        | some x =>
          have hpres := runSteps_fuel_preserve fn.ops true fn.ops.size fuel (state fn.ops 0 x []) 0
            hle (by simp [exactRun])
          rw [exactRun] at hpres
          simp [evalNarrowBytes, prepareEntry, he, hf, hx, hparam, hres, hloc, expected]
          exact hpres

/-- A positive result proves one common function for both raw binaries, including
successful return and exact fuel on every i32, not just outcome agreement on probes. -/
theorem check_sound {lhs rhs lc rc} (h : check lhs rhs = some (lc, rc)) :
    ∃ f, IsPoly f ∧ ∀ input fuel,
      (lc ≤ fuel → evalWasmBytesOracle lhs input fuel = .ok (expected f lc input)) ∧
      (rc ≤ fuel → evalWasmBytesOracle rhs input fuel = .ok (expected f rc input)) := by
  unfold check at h
  cases hl : recognize lhs with
  | none => simp [hl] at h
  | some l =>
    cases hr : recognize rhs with
    | none => simp [hl, hr] at h
    | some r =>
      simp [hl, hr, List.all_eq_true] at h
      obtain ⟨hag, rfl, rfl⟩ := h
      obtain ⟨⟨f, hf⟩, pl, el⟩ := recognize_sound hl
      obtain ⟨⟨g, hg⟩, pr, er⟩ := recognize_sound hr
      have he : f = g := eq_of_agree34 hf hg (fun i hi => by simpa [pl, pr] using hag i hi)
      subst g
      exact ⟨f, hf, fun input fuel => ⟨el input fuel, er input fuel⟩⟩

end Metatheory.PolyWasm
