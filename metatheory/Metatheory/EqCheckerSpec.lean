import Metatheory.DetWasmRefl

namespace Metatheory.EqCheckerSpec

open Metatheory.DetWasmRefl

/-- The 16 4-bit unary operations matching `archive/policy/src/domain.rs::Op4`. -/
inductive Op4 where
  | id
  | inc
  | dec
  | not_
  | neg
  | xor1
  | xor8
  | xor3
  | xor12
  | rol
  | ror
  | swap2
  | dbl
  | shr
  | lo
  | hi
deriving DecidableEq, Repr, BEq

def Op4.toCode : Op4 → UInt32
  | .id    => 0
  | .inc   => 1
  | .dec   => 2
  | .not_  => 3
  | .neg   => 4
  | .xor1  => 5
  | .xor8  => 6
  | .xor3  => 7
  | .xor12 => 8
  | .rol   => 9
  | .ror   => 10
  | .swap2 => 11
  | .dbl   => 12
  | .shr   => 13
  | .lo    => 14
  | .hi    => 15

def Op4.eval (op : Op4) (x : Fin 16) : Fin 16 :=
  let v := x.val
  let raw := match op with
    | .id    => v
    | .inc   => (v + 1) % 16
    | .dec   => (v + 15) % 16
    | .not_  => v ^^^ 15
    | .neg   => ((v ^^^ 15) + 1) % 16
    | .xor1  => v ^^^ 1
    | .xor8  => v ^^^ 8
    | .xor3  => v ^^^ 3
    | .xor12 => v ^^^ 12
    | .rol   => ((v <<< 1) ||| (v >>> 3)) % 16
    | .ror   => ((v >>> 1) ||| (v <<< 3)) % 16
    | .swap2 => ((v <<< 2) ||| (v >>> 2)) % 16
    | .dbl   => (v <<< 1) % 16
    | .shr   => v >>> 1
    | .lo    => v &&& 3
    | .hi    => v &&& 12
  ⟨raw % 16, Nat.mod_lt raw (by decide)⟩

/-- A 2-instruction 4-bit program matching `archive/policy/src/domain.rs::Prog2`. -/
structure Prog2 where
  op0 : Op4
  op1 : Op4
deriving DecidableEq, Repr, BEq

def Prog2.eval (p : Prog2) (x : Fin 16) : Fin 16 :=
  p.op1.eval (p.op0.eval x)

def Prog2.equiv (p q : Prog2) : Prop :=
  ∀ x : Fin 16, p.eval x = q.eval x

def Prog2.equivBool (p q : Prog2) : Bool :=
  (List.finRange 16).all fun x => p.eval x == q.eval x

theorem Prog2.equivBool_eq_true_iff (p q : Prog2) :
    p.equivBool q = true ↔ p.equiv q := by
  simp [Prog2.equivBool, Prog2.equiv, List.all_eq_true]

/-- Pack `(p, q)` into the low 16 bits matching `PairTask::packed16`. -/
def packPair16 (p q : Prog2) : UInt32 :=
  p.op0.toCode ||| (p.op1.toCode <<< 4) ||| (q.op0.toCode <<< 8) ||| (q.op1.toCode <<< 12)

/-- Pack `(p, q, x)` into a 32-bit word matching `PairTask::input_word`. -/
def packPairWord (p q : Prog2) (x : Fin 16) : UInt32 :=
  packPair16 p q ||| (UInt32.ofNat x.val <<< 16)

/-- Encode a 32-bit unsigned word in little-endian bytes. -/
def leBytes32 (w : UInt32) : ByteArray :=
  ByteArray.mk #[
    (w &&& 0xff).toUInt8,
    ((w >>> 8) &&& 0xff).toUInt8,
    ((w >>> 16) &&& 0xff).toUInt8,
    ((w >>> 24) &&& 0xff).toUInt8
  ]

/-- Typed universal soundness contract over all `2^16` `Prog2` pairs and all 16 4-bit inputs (`2^20` packed words). -/
def EqCheckerSoundAll (checkerBytes : ByteArray) (fuel : Nat) : Prop :=
  ∃ mod, decodeNarrowWasm checkerBytes = .ok mod ∧
    ∀ (p q : Prog2) (x : Fin 16),
      (evalNarrowBytes mod (leBytes32 (packPairWord p q x)) fuel).outcome = .ok (some 1) →
      p.eval x = q.eval x

/-- Typed universal total-correctness contract over all `2^16` `Prog2` pairs and all 16 4-bit inputs (`2^20` packed words). -/
def EqCheckerCorrectAll (checkerBytes : ByteArray) (fuel : Nat) : Prop :=
  ∃ mod, decodeNarrowWasm checkerBytes = .ok mod ∧
    ∀ (p q : Prog2) (x : Fin 16),
      (evalNarrowBytes mod (leBytes32 (packPairWord p q x)) fuel).outcome =
        .ok (some (if p.equivBool q then 1 else 0))

theorem eqCheckerCorrectAll_implies_soundAll (checkerBytes : ByteArray) (fuel : Nat) :
    EqCheckerCorrectAll checkerBytes fuel → EqCheckerSoundAll checkerBytes fuel := by
  rintro ⟨mod, hdec, hcorr⟩
  refine ⟨mod, hdec, ?_⟩
  intro p q x hacc
  have h := hcorr p q x
  rw [hacc] at h
  cases hb : p.equivBool q with
  | true =>
    exact ((Prog2.equivBool_eq_true_iff p q).mp hb) x
  | false =>
    rw [hb] at h
    simp at h

/-- Narrow lowering equivalence for `a <= b` lowered as `b >= a` (`i32.ge_u`). -/
theorem narrow_le_u_lowering (a b : UInt32) :
    (if a ≤ b then (1 : UInt32) else 0) = SymbolicAluOp.i32GeU.eval b a := by
  simp [SymbolicAluOp.eval]

/-- Narrow lowering equivalence for `a > b` lowered as `b < a` (`i32.lt_u`). -/
theorem narrow_gt_u_lowering (a b : UInt32) :
    (if a > b then (1 : UInt32) else 0) = SymbolicAluOp.i32LtU.eval b a := by
  simp [SymbolicAluOp.eval]

/-- Decoded narrow DetWasm module for `Prog2(Id, Id)`: `check(w) = (w >> 16) & 15`. -/
def progIdMod : NarrowModule := {
  types := #[{ paramCount := 1, hasResult := true }]
  funcs := #[{
    typeIdx := 0
    paramCount := 1
    hasResult := true
    localCount := 1
    ops := #[
      .localGet 0,
      .i32Const 16,
      .alu .i32ShrU,
      .i32Const 15,
      .alu .i32And,
      .end_
    ]
  }]
  exports := #[{ name := "check", kind := .func, index := 0 }]
}

/-- Decoded narrow DetWasm module for `Prog2(Id, Inc)`: `check(w) = (((w >> 16) & 15) + 1) & 15`. -/
def progIncMod : NarrowModule := {
  types := #[{ paramCount := 1, hasResult := true }]
  funcs := #[{
    typeIdx := 0
    paramCount := 1
    hasResult := true
    localCount := 1
    ops := #[
      .localGet 0,
      .i32Const 16,
      .alu .i32ShrU,
      .i32Const 15,
      .alu .i32And,
      .i32Const 1,
      .alu .i32Add,
      .i32Const 15,
      .alu .i32And,
      .end_
    ]
  }]
  exports := #[{ name := "check", kind := .func, index := 0 }]
}

def packedZeroBytes : ByteArray :=
  leBytes32 (packPairWord ⟨.id, .id⟩ ⟨.id, .id⟩ ⟨0, by decide⟩)

private theorem progIdMod_zero_outcome :
    (evalNarrowBytes progIdMod packedZeroBytes 64).outcome = .ok (some 0) := by
  rfl

private theorem progIncMod_zero_outcome :
    (evalNarrowBytes progIncMod packedZeroBytes 64).outcome = .ok (some 1) := by
  rfl

/--
The previously flawed unbound universal quantification (matching the removed
`eq_checker_sound_all` in `archive/specs/eq_checker.rs`), where `lhs` and `rhs`
are quantified independently of the programs encoded in `inp`.
-/
def UnboundUniversalSpec (checker : NarrowModule) : Prop :=
  ∀ (lhs rhs : NarrowModule) (inp : ByteArray) (fuel : Nat),
    (evalNarrowBytes checker inp fuel).outcome = .ok (some 1) →
    (evalNarrowBytes lhs inp fuel).outcome = (evalNarrowBytes rhs inp fuel).outcome

/--
Any checker that accepts the equivalent pair `(Id, Id) == (Id, Id)` on
`packedZeroBytes` at fuel 64 refutes `UnboundUniversalSpec`, proving that
quantifying `lhs` and `rhs` independently of `inp` is unsatisfiable for any
non-trivial equivalence checker.
-/
theorem unbound_universal_spec_refuted
    (checker : NarrowModule)
    (hAcceptZero : (evalNarrowBytes checker packedZeroBytes 64).outcome = .ok (some 1)) :
    ¬ UnboundUniversalSpec checker := by
  intro huniv
  have heq := huniv progIdMod progIncMod packedZeroBytes 64 hAcceptZero
  rw [progIdMod_zero_outcome, progIncMod_zero_outcome] at heq
  cases heq

end Metatheory.EqCheckerSpec
