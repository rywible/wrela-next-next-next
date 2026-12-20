import Metatheory.DetWasmRefl
import Lean

namespace Metatheory.EqCheckerSpec

open Metatheory.DetWasmRefl

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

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

-- ============================================================================
-- PR-10 Part A: 3-Input Universal Separating Set Theorems
-- ============================================================================

private def recon079 (y0 y1 y2 : Fin 16) : Prog2 :=
  match y0.val with
  | 0 => match y1.val * 16 + y2.val with | 0 => ⟨.lo, .hi⟩ | 4 => ⟨.shr, .hi⟩ | 16 => ⟨.lo, .shr⟩ | 18 => ⟨.swap2, .lo⟩ | 19 => ⟨.neg, .lo⟩ | 34 => ⟨.dbl, .lo⟩ | 35 => ⟨.rol, .lo⟩ | 36 => ⟨.hi, .ror⟩ | 45 => ⟨.rol, .neg⟩ | 46 => ⟨.neg, .dbl⟩ | 48 => ⟨.ror, .lo⟩ | 49 => ⟨.id, .lo⟩ | 52 => ⟨.id, .shr⟩ | 58 => ⟨.swap2, .neg⟩ | 62 => ⟨.neg, .rol⟩ | 67 => ⟨.neg, .shr⟩ | 69 => ⟨.inc, .shr⟩ | 72 => ⟨.id, .hi⟩ | 84 => ⟨.ror, .neg⟩ | 86 => ⟨.ror, .shr⟩ | 87 => ⟨.xor1, .dec⟩ | 98 => ⟨.lo, .rol⟩ | 99 => ⟨.swap2, .shr⟩ | 104 => ⟨.ror, .dbl⟩ | 109 => ⟨.neg, .swap2⟩ | 113 => ⟨.rol, .shr⟩ | 121 => ⟨.id, .id⟩ | 128 => ⟨.hi, .dbl⟩ | 129 => ⟨.hi, .rol⟩ | 132 => ⟨.neg, .hi⟩ | 136 => ⟨.inc, .hi⟩ | 140 => ⟨.ror, .hi⟩ | 146 => ⟨.shr, .ror⟩ | 151 => ⟨.id, .neg⟩ | 152 => ⟨.lo, .ror⟩ | 155 => ⟨.inc, .xor1⟩ | 172 => ⟨.swap2, .dbl⟩ | 184 => ⟨.dbl, .swap2⟩ | 188 => ⟨.id, .ror⟩ | 192 => ⟨.rol, .hi⟩ | 193 => ⟨.shr, .swap2⟩ | 196 => ⟨.swap2, .hi⟩ | 198 => ⟨.rol, .dbl⟩ | 200 => ⟨.hi, .neg⟩ | 203 => ⟨.neg, .ror⟩ | 212 => ⟨.dbl, .rol⟩ | 214 => ⟨.id, .swap2⟩ | 220 => ⟨.shr, .neg⟩ | 223 => ⟨.lo, .neg⟩ | 226 => ⟨.id, .dbl⟩ | 227 => ⟨.id, .rol⟩ | _ => ⟨.id, .id⟩
  | 1 => match y1.val * 16 + y2.val with | 2 => ⟨.inc, .lo⟩ | 32 => ⟨.xor1, .lo⟩ | 37 => ⟨.xor3, .shr⟩ | 66 => ⟨.lo, .inc⟩ | 69 => ⟨.shr, .inc⟩ | 89 => ⟨.hi, .inc⟩ | 104 => ⟨.id, .xor1⟩ | 134 => ⟨.neg, .xor1⟩ | 138 => ⟨.id, .inc⟩ | 168 => ⟨.dec, .neg⟩ | 173 => ⟨.ror, .xor1⟩ | 199 => ⟨.swap2, .xor1⟩ | 205 => ⟨.ror, .inc⟩ | 231 => ⟨.swap2, .inc⟩ | 242 => ⟨.xor8, .rol⟩ | 243 => ⟨.dbl, .inc⟩ | 244 => ⟨.rol, .inc⟩ | _ => ⟨.id, .id⟩
  | 2 => match y1.val * 16 + y2.val with | 4 => ⟨.inc, .dbl⟩ | 21 => ⟨.inc, .rol⟩ | 57 => ⟨.xor3, .dec⟩ | 91 => ⟨.xor1, .xor3⟩ | 121 => ⟨.xor1, .inc⟩ | 155 => ⟨.inc, .inc⟩ | 185 => ⟨.inc, .xor3⟩ | 192 => ⟨.xor1, .dbl⟩ | 193 => ⟨.xor1, .rol⟩ | 244 => ⟨.xor8, .swap2⟩ | _ => ⟨.id, .id⟩
  | 3 => match y1.val * 16 + y2.val with | 2 => ⟨.not_, .lo⟩ | 7 => ⟨.shr, .xor3⟩ | 32 => ⟨.dec, .lo⟩ | 74 => ⟨.id, .xor3⟩ | 123 => ⟨.hi, .xor3⟩ | 143 => ⟨.ror, .xor3⟩ | 164 => ⟨.dec, .xor12⟩ | 208 => ⟨.rol, .xor3⟩ | 209 => ⟨.dbl, .xor3⟩ | 229 => ⟨.xor12, .swap2⟩ | _ => ⟨.id, .id⟩
  | 4 => match y1.val * 16 + y2.val with | 42 => ⟨.inc, .swap2⟩ | 61 => ⟨.xor8, .xor12⟩ | 91 => ⟨.xor3, .inc⟩ | 112 => ⟨.xor8, .shr⟩ | 146 => ⟨.xor1, .swap2⟩ | 248 => ⟨.xor8, .ror⟩ | _ => ⟨.id, .id⟩
  | 6 => match y1.val * 16 + y2.val with | 82 => ⟨.xor12, .shr⟩ | 132 => ⟨.xor3, .dbl⟩ | 133 => ⟨.xor3, .rol⟩ | 218 => ⟨.xor12, .ror⟩ | _ => ⟨.id, .id⟩
  | 7 => match y1.val * 16 + y2.val with | 14 => ⟨.not_, .xor8⟩ | 52 => ⟨.dec, .shr⟩ | 67 => ⟨.not_, .shr⟩ | 224 => ⟨.dec, .xor8⟩ | _ => ⟨.id, .id⟩
  | 8 => match y1.val * 16 + y2.val with | 31 => ⟨.neg, .xor8⟩ | 52 => ⟨.xor1, .ror⟩ | 69 => ⟨.inc, .ror⟩ | 94 => ⟨.swap2, .xor8⟩ | 106 => ⟨.xor12, .dbl⟩ | 107 => ⟨.rol, .xor8⟩ | 185 => ⟨.lo, .xor8⟩ | 188 => ⟨.shr, .xor8⟩ | 192 => ⟨.xor8, .hi⟩ | 241 => ⟨.id, .xor8⟩ | _ => ⟨.id, .id⟩
  | 9 => match y1.val * 16 + y2.val with | 2 => ⟨.inc, .xor8⟩ | 37 => ⟨.xor3, .ror⟩ | 122 => ⟨.xor12, .rol⟩ | 224 => ⟨.xor1, .xor8⟩ | _ => ⟨.id, .id⟩
  | 11 => match y1.val * 16 + y2.val with | 164 => ⟨.xor12, .dec⟩ | 194 => ⟨.xor8, .xor3⟩ | _ => ⟨.id, .id⟩
  | 12 => match y1.val * 16 + y2.val with | 26 => ⟨.xor3, .swap2⟩ | 46 => ⟨.dbl, .xor12⟩ | 47 => ⟨.rol, .xor12⟩ | 72 => ⟨.dec, .hi⟩ | 91 => ⟨.dec, .xor3⟩ | 112 => ⟨.ror, .xor12⟩ | 132 => ⟨.not_, .hi⟩ | 181 => ⟨.id, .xor12⟩ | 248 => ⟨.shr, .xor12⟩ | 253 => ⟨.lo, .xor12⟩ | _ => ⟨.id, .id⟩
  | 13 => match y1.val * 16 + y2.val with | 70 => ⟨.inc, .xor12⟩ | 164 => ⟨.xor1, .xor12⟩ | 198 => ⟨.xor3, .neg⟩ | _ => ⟨.id, .id⟩
  | 14 => match y1.val * 16 + y2.val with | 12 => ⟨.not_, .dbl⟩ | 87 => ⟨.dec, .dec⟩ | 117 => ⟨.inc, .not_⟩ | 121 => ⟨.dec, .xor1⟩ | 151 => ⟨.not_, .xor1⟩ | 192 => ⟨.dec, .dbl⟩ | _ => ⟨.id, .id⟩
  | 15 => match y1.val * 16 + y2.val with | 28 => ⟨.not_, .rol⟩ | 29 => ⟨.dbl, .not_⟩ | 32 => ⟨.lo, .dec⟩ | 35 => ⟨.shr, .dec⟩ | 41 => ⟨.not_, .swap2⟩ | 52 => ⟨.dec, .ror⟩ | 55 => ⟨.hi, .dec⟩ | 67 => ⟨.not_, .ror⟩ | 104 => ⟨.id, .dec⟩ | 134 => ⟨.id, .not_⟩ | 146 => ⟨.dec, .swap2⟩ | 168 => ⟨.xor1, .neg⟩ | 171 => ⟨.ror, .dec⟩ | 183 => ⟨.hi, .not_⟩ | 193 => ⟨.dec, .rol⟩ | 197 => ⟨.swap2, .dec⟩ | 203 => ⟨.shr, .not_⟩ | 206 => ⟨.lo, .not_⟩ | 209 => ⟨.dbl, .dec⟩ | 210 => ⟨.rol, .dec⟩ | _ => ⟨.id, .id⟩
  | _ => ⟨.id, .id⟩

private def recon1712 (y0 y1 y2 : Fin 16) : Prog2 :=
  match y0.val with
  | 0 => match y1.val * 16 + y2.val with | 0 => ⟨.lo, .hi⟩ | 4 => ⟨.shr, .hi⟩ | 16 => ⟨.lo, .shr⟩ | 19 => ⟨.swap2, .lo⟩ | 33 => ⟨.xor1, .lo⟩ | 35 => ⟨.dec, .lo⟩ | 38 => ⟨.hi, .ror⟩ | 47 => ⟨.lo, .dec⟩ | 50 => ⟨.ror, .lo⟩ | 53 => ⟨.dec, .shr⟩ | 54 => ⟨.id, .shr⟩ | 61 => ⟨.dec, .ror⟩ | 62 => ⟨.xor1, .ror⟩ | 72 => ⟨.dec, .hi⟩ | 76 => ⟨.id, .hi⟩ | 107 => ⟨.id, .dec⟩ | 108 => ⟨.ror, .dbl⟩ | 109 => ⟨.id, .xor1⟩ | 136 => ⟨.hi, .dbl⟩ | 137 => ⟨.hi, .rol⟩ | 140 => ⟨.inc, .hi⟩ | 147 => ⟨.shr, .ror⟩ | 151 => ⟨.xor1, .swap2⟩ | 158 => ⟨.dec, .swap2⟩ | 163 => ⟨.xor1, .neg⟩ | 165 => ⟨.dec, .neg⟩ | 196 => ⟨.hi, .neg⟩ | 198 => ⟨.dec, .dbl⟩ | 199 => ⟨.dec, .rol⟩ | 200 => ⟨.rol, .hi⟩ | 201 => ⟨.shr, .swap2⟩ | 202 => ⟨.xor1, .dbl⟩ | 203 => ⟨.xor1, .rol⟩ | 218 => ⟨.shr, .neg⟩ | _ => ⟨.id, .id⟩
  | 1 => match y1.val * 16 + y2.val with | 39 => ⟨.xor3, .shr⟩ | 47 => ⟨.xor3, .ror⟩ | 48 => ⟨.id, .lo⟩ | 62 => ⟨.xor3, .dec⟩ | 70 => ⟨.inc, .shr⟩ | 71 => ⟨.shr, .inc⟩ | 78 => ⟨.inc, .ror⟩ | 93 => ⟨.hi, .inc⟩ | 116 => ⟨.rol, .shr⟩ | 122 => ⟨.dec, .xor1⟩ | 124 => ⟨.id, .id⟩ | 126 => ⟨.xor1, .inc⟩ | 190 => ⟨.inc, .xor3⟩ | 215 => ⟨.dbl, .dec⟩ | 216 => ⟨.rol, .dec⟩ | 218 => ⟨.rol, .xor3⟩ | 219 => ⟨.dbl, .xor3⟩ | _ => ⟨.id, .id⟩
  | 2 => match y1.val * 16 + y2.val with | 1 => ⟨.inc, .lo⟩ | 3 => ⟨.not_, .lo⟩ | 32 => ⟨.dbl, .lo⟩ | 33 => ⟨.rol, .lo⟩ | 65 => ⟨.lo, .inc⟩ | 79 => ⟨.id, .xor3⟩ | 96 => ⟨.lo, .rol⟩ | 97 => ⟨.swap2, .shr⟩ | 141 => ⟨.id, .inc⟩ | 232 => ⟨.id, .dbl⟩ | 233 => ⟨.id, .rol⟩ | _ => ⟨.id, .id⟩
  | 3 => match y1.val * 16 + y2.val with | 5 => ⟨.shr, .xor3⟩ | 16 => ⟨.neg, .lo⟩ | 80 => ⟨.xor3, .inc⟩ | 88 => ⟨.dec, .xor3⟩ | 94 => ⟨.xor1, .xor3⟩ | 127 => ⟨.hi, .xor3⟩ | 156 => ⟨.inc, .xor1⟩ | 158 => ⟨.inc, .inc⟩ | 194 => ⟨.swap2, .dec⟩ | 248 => ⟨.xor8, .rol⟩ | 249 => ⟨.dbl, .inc⟩ | 250 => ⟨.rol, .inc⟩ | _ => ⟨.id, .id⟩
  | 4 => match y1.val * 16 + y2.val with | 10 => ⟨.inc, .dbl⟩ | 27 => ⟨.inc, .rol⟩ | 83 => ⟨.ror, .shr⟩ | 114 => ⟨.xor8, .shr⟩ | 122 => ⟨.ror, .xor12⟩ | 142 => ⟨.xor3, .dbl⟩ | 143 => ⟨.xor3, .rol⟩ | 192 => ⟨.swap2, .hi⟩ | 194 => ⟨.rol, .dbl⟩ | 209 => ⟨.dbl, .rol⟩ | 211 => ⟨.id, .swap2⟩ | _ => ⟨.id, .id⟩
  | 5 => match y1.val * 16 + y2.val with | 56 => ⟨.xor8, .xor12⟩ | 194 => ⟨.swap2, .xor1⟩ | 228 => ⟨.swap2, .inc⟩ | _ => ⟨.id, .id⟩
  | 6 => match y1.val * 16 + y2.val with | 11 => ⟨.not_, .xor8⟩ | 80 => ⟨.xor12, .shr⟩ | 241 => ⟨.xor8, .swap2⟩ | _ => ⟨.id, .id⟩
  | 7 => match y1.val * 16 + y2.val with | 28 => ⟨.neg, .xor8⟩ | 65 => ⟨.not_, .shr⟩ | 66 => ⟨.neg, .shr⟩ | 73 => ⟨.not_, .ror⟩ | 165 => ⟨.ror, .dec⟩ | 224 => ⟨.xor12, .swap2⟩ | _ => ⟨.id, .id⟩
  | 8 => match y1.val * 16 + y2.val with | 31 => ⟨.xor3, .swap2⟩ | 39 => ⟨.inc, .swap2⟩ | 90 => ⟨.ror, .neg⟩ | 132 => ⟨.ror, .hi⟩ | 144 => ⟨.lo, .ror⟩ | 166 => ⟨.swap2, .dbl⟩ | 178 => ⟨.dbl, .swap2⟩ | 182 => ⟨.id, .ror⟩ | 190 => ⟨.shr, .xor8⟩ | 196 => ⟨.xor8, .hi⟩ | 227 => ⟨.dec, .xor8⟩ | 229 => ⟨.xor1, .xor8⟩ | _ => ⟨.id, .id⟩
  | 9 => match y1.val * 16 + y2.val with | 167 => ⟨.ror, .xor1⟩ | 184 => ⟨.lo, .xor8⟩ | 199 => ⟨.ror, .inc⟩ | 244 => ⟨.id, .xor8⟩ | _ => ⟨.id, .id⟩
  | 10 => match y1.val * 16 + y2.val with | 5 => ⟨.inc, .xor8⟩ | 96 => ⟨.xor12, .dbl⟩ | 97 => ⟨.rol, .xor8⟩ | 199 => ⟨.xor8, .xor3⟩ | _ => ⟨.id, .id⟩
  | 11 => match y1.val * 16 + y2.val with | 44 => ⟨.not_, .swap2⟩ | 112 => ⟨.xor12, .rol⟩ | 133 => ⟨.ror, .xor3⟩ | _ => ⟨.id, .id⟩
  | 12 => match y1.val * 16 + y2.val with | 6 => ⟨.not_, .dbl⟩ | 61 => ⟨.swap2, .neg⟩ | 91 => ⟨.swap2, .xor8⟩ | 128 => ⟨.not_, .hi⟩ | 132 => ⟨.neg, .hi⟩ | 161 => ⟨.xor1, .xor12⟩ | 167 => ⟨.dec, .xor12⟩ | 175 => ⟨.xor12, .dec⟩ | 242 => ⟨.xor8, .ror⟩ | 250 => ⟨.shr, .xor12⟩ | _ => ⟨.id, .id⟩
  | 13 => match y1.val * 16 + y2.val with | 22 => ⟨.not_, .rol⟩ | 23 => ⟨.dbl, .not_⟩ | 114 => ⟨.inc, .not_⟩ | 176 => ⟨.id, .xor12⟩ | 252 => ⟨.lo, .xor12⟩ | _ => ⟨.id, .id⟩
  | 14 => match y1.val * 16 + y2.val with | 36 => ⟨.dbl, .xor12⟩ | 37 => ⟨.rol, .xor12⟩ | 39 => ⟨.rol, .neg⟩ | 40 => ⟨.neg, .dbl⟩ | 65 => ⟨.inc, .xor12⟩ | 131 => ⟨.id, .not_⟩ | 133 => ⟨.neg, .xor1⟩ | 193 => ⟨.xor3, .neg⟩ | 207 => ⟨.lo, .not_⟩ | 208 => ⟨.xor12, .ror⟩ | _ => ⟨.id, .id⟩
  | 15 => match y1.val * 16 + y2.val with | 37 => ⟨.shr, .dec⟩ | 56 => ⟨.neg, .rol⟩ | 59 => ⟨.hi, .dec⟩ | 90 => ⟨.dec, .dec⟩ | 92 => ⟨.xor1, .dec⟩ | 97 => ⟨.neg, .swap2⟩ | 146 => ⟨.not_, .xor1⟩ | 148 => ⟨.id, .neg⟩ | 179 => ⟨.hi, .not_⟩ | 194 => ⟨.neg, .ror⟩ | 201 => ⟨.shr, .not_⟩ | 208 => ⟨.lo, .neg⟩ | _ => ⟨.id, .id⟩
  | _ => ⟨.id, .id⟩

private def recon1815 (y0 y1 y2 : Fin 16) : Prog2 :=
  match y0.val with
  | 0 => match y1.val * 16 + y2.val with | 0 => ⟨.lo, .hi⟩ | 1 => ⟨.lo, .shr⟩ | 3 => ⟨.ror, .lo⟩ | 8 => ⟨.hi, .dbl⟩ | 12 => ⟨.rol, .hi⟩ | 18 => ⟨.xor1, .lo⟩ | 25 => ⟨.hi, .rol⟩ | 29 => ⟨.shr, .swap2⟩ | 35 => ⟨.swap2, .lo⟩ | 43 => ⟨.shr, .ror⟩ | 44 => ⟨.xor1, .dbl⟩ | 50 => ⟨.dec, .lo⟩ | 55 => ⟨.dec, .shr⟩ | 61 => ⟨.xor1, .rol⟩ | 68 => ⟨.shr, .hi⟩ | 70 => ⟨.hi, .ror⟩ | 71 => ⟨.id, .shr⟩ | 76 => ⟨.dec, .hi⟩ | 107 => ⟨.xor1, .swap2⟩ | 114 => ⟨.xor1, .neg⟩ | 126 => ⟨.id, .dec⟩ | 128 => ⟨.inc, .hi⟩ | 132 => ⟨.hi, .neg⟩ | 140 => ⟨.id, .hi⟩ | 142 => ⟨.ror, .dbl⟩ | 146 => ⟨.dec, .neg⟩ | 158 => ⟨.id, .xor1⟩ | 183 => ⟨.dec, .ror⟩ | 199 => ⟨.xor1, .ror⟩ | 201 => ⟨.shr, .neg⟩ | 219 => ⟨.dec, .swap2⟩ | 236 => ⟨.dec, .dbl⟩ | 237 => ⟨.dec, .rol⟩ | 242 => ⟨.lo, .dec⟩ | _ => ⟨.id, .id⟩
  | 1 => match y1.val * 16 + y2.val with | 3 => ⟨.id, .lo⟩ | 7 => ⟨.rol, .shr⟩ | 14 => ⟨.rol, .dec⟩ | 44 => ⟨.rol, .xor3⟩ | 61 => ⟨.dbl, .xor3⟩ | 64 => ⟨.inc, .shr⟩ | 86 => ⟨.xor3, .shr⟩ | 88 => ⟨.shr, .inc⟩ | 111 => ⟨.dec, .xor1⟩ | 143 => ⟨.id, .id⟩ | 157 => ⟨.hi, .inc⟩ | 163 => ⟨.inc, .xor3⟩ | 171 => ⟨.xor3, .dec⟩ | 175 => ⟨.xor1, .inc⟩ | 192 => ⟨.inc, .ror⟩ | 214 => ⟨.xor3, .ror⟩ | 253 => ⟨.dbl, .dec⟩ | _ => ⟨.id, .id⟩
  | 2 => match y1.val * 16 + y2.val with | 2 => ⟨.dbl, .lo⟩ | 6 => ⟨.lo, .rol⟩ | 14 => ⟨.id, .dbl⟩ | 16 => ⟨.inc, .lo⟩ | 19 => ⟨.rol, .lo⟩ | 20 => ⟨.lo, .inc⟩ | 23 => ⟨.swap2, .shr⟩ | 31 => ⟨.id, .rol⟩ | 48 => ⟨.not_, .lo⟩ | 144 => ⟨.id, .inc⟩ | 188 => ⟨.id, .xor3⟩ | _ => ⟨.id, .id⟩
  | 3 => match y1.val * 16 + y2.val with | 1 => ⟨.neg, .lo⟩ | 14 => ⟨.xor8, .rol⟩ | 30 => ⟨.swap2, .dec⟩ | 31 => ⟨.dbl, .inc⟩ | 32 => ⟨.rol, .inc⟩ | 77 => ⟨.dec, .xor3⟩ | 116 => ⟨.shr, .xor3⟩ | 129 => ⟨.inc, .xor1⟩ | 161 => ⟨.inc, .inc⟩ | 173 => ⟨.xor1, .xor3⟩ | 191 => ⟨.hi, .xor3⟩ | 205 => ⟨.xor3, .inc⟩ | _ => ⟨.id, .id⟩
  | 4 => match y1.val * 16 + y2.val with | 3 => ⟨.xor8, .shr⟩ | 12 => ⟨.swap2, .hi⟩ | 13 => ⟨.dbl, .rol⟩ | 32 => ⟨.inc, .dbl⟩ | 39 => ⟨.ror, .shr⟩ | 46 => ⟨.rol, .dbl⟩ | 47 => ⟨.id, .swap2⟩ | 48 => ⟨.inc, .rol⟩ | 104 => ⟨.xor3, .dbl⟩ | 121 => ⟨.xor3, .rol⟩ | 131 => ⟨.ror, .xor12⟩ | _ => ⟨.id, .id⟩
  | 5 => match y1.val * 16 + y2.val with | 48 => ⟨.swap2, .inc⟩ | 62 => ⟨.swap2, .xor1⟩ | 203 => ⟨.xor8, .xor12⟩ | _ => ⟨.id, .id⟩
  | 6 => match y1.val * 16 + y2.val with | 13 => ⟨.xor8, .swap2⟩ | 33 => ⟨.xor12, .shr⟩ | 248 => ⟨.not_, .xor8⟩ | _ => ⟨.id, .id⟩
  | 7 => match y1.val * 16 + y2.val with | 9 => ⟨.neg, .xor8⟩ | 28 => ⟨.xor12, .swap2⟩ | 48 => ⟨.not_, .shr⟩ | 62 => ⟨.ror, .dec⟩ | 64 => ⟨.neg, .shr⟩ | 176 => ⟨.not_, .ror⟩ | _ => ⟨.id, .id⟩
  | 8 => match y1.val * 16 + y2.val with | 4 => ⟨.xor8, .hi⟩ | 9 => ⟨.lo, .ror⟩ | 11 => ⟨.dbl, .swap2⟩ | 22 => ⟨.xor1, .xor8⟩ | 76 => ⟨.ror, .hi⟩ | 78 => ⟨.swap2, .dbl⟩ | 79 => ⟨.id, .ror⟩ | 96 => ⟨.inc, .swap2⟩ | 193 => ⟨.ror, .neg⟩ | 207 => ⟨.shr, .xor8⟩ | 227 => ⟨.xor3, .swap2⟩ | 246 => ⟨.dec, .xor8⟩ | _ => ⟨.id, .id⟩
  | 9 => match y1.val * 16 + y2.val with | 7 => ⟨.id, .xor8⟩ | 80 => ⟨.ror, .inc⟩ | 94 => ⟨.ror, .xor1⟩ | 139 => ⟨.lo, .xor8⟩ | _ => ⟨.id, .id⟩
  | 10 => match y1.val * 16 + y2.val with | 24 => ⟨.inc, .xor8⟩ | 52 => ⟨.xor8, .xor3⟩ | 134 => ⟨.xor12, .dbl⟩ | 151 => ⟨.rol, .xor8⟩ | _ => ⟨.id, .id⟩
  | 11 => match y1.val * 16 + y2.val with | 124 => ⟨.ror, .xor3⟩ | 134 => ⟨.xor12, .rol⟩ | 208 => ⟨.not_, .swap2⟩ | _ => ⟨.id, .id⟩
  | 12 => match y1.val * 16 + y2.val with | 11 => ⟨.xor8, .ror⟩ | 50 => ⟨.xor12, .dec⟩ | 64 => ⟨.not_, .hi⟩ | 82 => ⟨.xor1, .xor12⟩ | 128 => ⟨.neg, .hi⟩ | 139 => ⟨.shr, .xor12⟩ | 167 => ⟨.swap2, .xor8⟩ | 178 => ⟨.dec, .xor12⟩ | 224 => ⟨.not_, .dbl⟩ | 225 => ⟨.swap2, .neg⟩ | _ => ⟨.id, .id⟩
  | 13 => match y1.val * 16 + y2.val with | 67 => ⟨.id, .xor12⟩ | 111 => ⟨.inc, .not_⟩ | 207 => ⟨.lo, .xor12⟩ | 224 => ⟨.not_, .rol⟩ | 241 => ⟨.dbl, .not_⟩ | _ => ⟨.id, .id⟩
  | 14 => match y1.val * 16 + y2.val with | 2 => ⟨.neg, .dbl⟩ | 41 => ⟨.xor12, .ror⟩ | 84 => ⟨.xor3, .neg⟩ | 92 => ⟨.inc, .xor12⟩ | 112 => ⟨.id, .not_⟩ | 144 => ⟨.neg, .xor1⟩ | 194 => ⟨.dbl, .xor12⟩ | 211 => ⟨.rol, .xor12⟩ | 241 => ⟨.rol, .neg⟩ | 252 => ⟨.lo, .not_⟩ | _ => ⟨.id, .id⟩
  | 15 => match y1.val * 16 + y2.val with | 13 => ⟨.lo, .neg⟩ | 18 => ⟨.neg, .rol⟩ | 36 => ⟨.neg, .swap2⟩ | 54 => ⟨.shr, .dec⟩ | 72 => ⟨.neg, .ror⟩ | 97 => ⟨.not_, .xor1⟩ | 109 => ⟨.dec, .dec⟩ | 115 => ⟨.hi, .not_⟩ | 123 => ⟨.hi, .dec⟩ | 129 => ⟨.id, .neg⟩ | 141 => ⟨.xor1, .dec⟩ | 184 => ⟨.shr, .not_⟩ | _ => ⟨.id, .id⟩
  | _ => ⟨.id, .id⟩

private def allOp4 : List Op4 :=
  [.id, .inc, .dec, .not_, .neg, .xor1, .xor8, .xor3, .xor12, .rol, .ror, .swap2, .dbl, .shr, .lo, .hi]

private theorem mem_allOp4 (op : Op4) : op ∈ allOp4 := by
  cases op <;> simp [allOp4]

private def checkRecon (a b c : Fin 16) (recon : Fin 16 → Fin 16 → Fin 16 → Prog2) : Bool :=
  allOp4.all fun op0 =>
    allOp4.all fun op1 =>
      let p : Prog2 := ⟨op0, op1⟩
      p.equivBool (recon (p.eval a) (p.eval b) (p.eval c))

private theorem sep_set_of_checkRecon (a b c : Fin 16) (recon : Fin 16 → Fin 16 → Fin 16 → Prog2)
    (hchk : checkRecon a b c recon = true) :
    ∀ p q : Prog2, (p.eval a = q.eval a ∧ p.eval b = q.eval b ∧ p.eval c = q.eval c) ↔ p.equiv q := by
  have hall : ∀ p : Prog2, p.equiv (recon (p.eval a) (p.eval b) (p.eval c)) := by
    intro ⟨op0, op1⟩
    simp only [checkRecon, List.all_eq_true] at hchk
    exact (Prog2.equivBool_eq_true_iff _ _).mp (hchk op0 (mem_allOp4 op0) op1 (mem_allOp4 op1))
  intro p q
  constructor
  · rintro ⟨ha, hb, hc⟩ x
    rw [hall p x, ha, hb, hc, ← hall q x]
  · intro heq
    exact ⟨heq a, heq b, heq c⟩

/-- Universal 3-input separating set `(0, 7, 9)` for all `2^16` `Prog2` pairs. -/
theorem sep_set_0_7_9_correct :
    ∀ p q : Prog2,
      (p.eval ⟨0, by decide⟩ = q.eval ⟨0, by decide⟩ ∧
       p.eval ⟨7, by decide⟩ = q.eval ⟨7, by decide⟩ ∧
       p.eval ⟨9, by decide⟩ = q.eval ⟨9, by decide⟩) ↔ p.equiv q :=
  sep_set_of_checkRecon ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨9, by decide⟩ recon079 rfl

/-- Universal 3-input separating set `(1, 7, 12)` for all `2^16` `Prog2` pairs. -/
theorem sep_set_1_7_12_correct :
    ∀ p q : Prog2,
      (p.eval ⟨1, by decide⟩ = q.eval ⟨1, by decide⟩ ∧
       p.eval ⟨7, by decide⟩ = q.eval ⟨7, by decide⟩ ∧
       p.eval ⟨12, by decide⟩ = q.eval ⟨12, by decide⟩) ↔ p.equiv q :=
  sep_set_of_checkRecon ⟨1, by decide⟩ ⟨7, by decide⟩ ⟨12, by decide⟩ recon1712 rfl

/-- Universal 3-input separating set `(1, 8, 15)` for all `2^16` `Prog2` pairs. -/
theorem sep_set_1_8_15_correct :
    ∀ p q : Prog2,
      (p.eval ⟨1, by decide⟩ = q.eval ⟨1, by decide⟩ ∧
       p.eval ⟨8, by decide⟩ = q.eval ⟨8, by decide⟩ ∧
       p.eval ⟨15, by decide⟩ = q.eval ⟨15, by decide⟩) ↔ p.equiv q :=
  sep_set_of_checkRecon ⟨1, by decide⟩ ⟨8, by decide⟩ ⟨15, by decide⟩ recon1815 rfl

-- ============================================================================
-- PR-10 Part B: SWAR 3-Lane Independence Theorems
-- ============================================================================

/-- Pack three 4-bit lanes into bytes 0, 1, 2 of a 32-bit word (`0x00cc0b0a`). -/
def packSwar3 (a b c : Fin 16) : UInt32 :=
  UInt32.ofNat a.val ||| (UInt32.ofNat b.val <<< 8) ||| (UInt32.ofNat c.val <<< 16)

/-- 3-lane SWAR operation matching `archive/policy/src/miner.rs::emit_swar3_op_dispatch`. -/
def swar3Op (op : Op4) (v : UInt32) : UInt32 :=
  match op with
  | .id    => v
  | .inc   => (v + 0x00010101) &&& 0x000f0f0f
  | .dec   => (v + 0x000f0f0f) &&& 0x000f0f0f
  | .not_  => v ^^^ 0x000f0f0f
  | .neg   => ((v ^^^ 0x000f0f0f) + 0x00010101) &&& 0x000f0f0f
  | .xor1  => v ^^^ 0x00010101
  | .xor8  => v ^^^ 0x00080808
  | .xor3  => v ^^^ 0x00030303
  | .xor12 => v ^^^ 0x000c0c0c
  | .rol   => ((v <<< 1) ||| (v >>> 3)) &&& 0x000f0f0f
  | .ror   => ((v >>> 1) ||| (v <<< 3)) &&& 0x000f0f0f
  | .swap2 => ((v <<< 2) ||| (v >>> 2)) &&& 0x000f0f0f
  | .dbl   => (v <<< 1) &&& 0x000f0f0f
  | .shr   => (v >>> 1) &&& 0x00070707
  | .lo    => v &&& 0x00030303
  | .hi    => v &&& 0x000c0c0c

/-- Packed initial SWAR word for separating basis `(0, 7, 9)`. -/
def swar3Init079 : UInt32 :=
  packSwar3 ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨9, by decide⟩

/-- Evaluate a 2-op program simultaneously across separating basis `(0, 7, 9)`. -/
def swar3Eval079 (p : Prog2) : UInt32 :=
  swar3Op p.op1 (swar3Op p.op0 swar3Init079)

private def pack3Bytes (x y z : Nat) : UInt32 :=
  UInt32.ofNat (x + y * 256 + z * 65536)

private theorem nat_testBit_zero_of_lt {x i : Nat} (h : x < 2 ^ i) : x.testBit i = false := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_eq_of_lt h]
  rfl

private theorem uint32_ofNat_getLsbD (n i : Nat) (hi : i < 32) :
    (UInt32.ofNat n).toBitVec.getLsbD i = n.testBit i := by
  change (BitVec.ofNat 32 n).getLsbD i = n.testBit i
  rw [BitVec.getLsbD_ofNat]
  simp [hi]

private theorem uint32_eq_of_getLsbD (u v : UInt32)
    (h : ∀ i : Nat, i < 32 → u.toBitVec.getLsbD i = v.toBitVec.getLsbD i) : u = v := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h i hi

private theorem uint32_shl_getLsbD (u : UInt32) (k : Nat) (hk : k < 32) (i : Nat) (hi : i < 32) :
    (u <<< UInt32.ofNat k).toBitVec.getLsbD i =
      if i < k then false else u.toBitVec.getLsbD (i - k) := by
  have h1 : (u <<< UInt32.ofNat k).toBitVec = u.toBitVec <<< k := by
    rw [UInt32.toBitVec_shiftLeft]
    have : ((UInt32.ofNat k).toBitVec % 32).toNat = k := by simp; omega
    rw [BitVec.shiftLeft_eq', this]
  rw [h1, BitVec.getLsbD_shiftLeft]
  by_cases hik : i < k <;> simp [hi, hik]

private theorem uint32_shr_getLsbD (u : UInt32) (k : Nat) (hk : k < 32) (i : Nat) (_hi : i < 32) :
    (u >>> UInt32.ofNat k).toBitVec.getLsbD i = u.toBitVec.getLsbD (i + k) := by
  have h1 : (u >>> UInt32.ofNat k).toBitVec = u.toBitVec >>> k := by
    rw [UInt32.toBitVec_shiftRight]
    have : ((UInt32.ofNat k).toBitVec % 32).toNat = k := by simp; omega
    rw [BitVec.ushiftRight_eq', this]
  rw [h1, BitVec.getLsbD_ushiftRight, Nat.add_comm]

private theorem pack3Bytes_testBit {x y z i : Nat} (hx : x < 256) (hy : y < 256) :
    (x + y * 256 + z * 65536).testBit i =
      if i < 8 then x.testBit i
      else if i < 16 then y.testBit (i - 8)
      else z.testBit (i - 16) := by
  have h1 : x + y * 256 + z * 65536 = x + 2 ^ 8 * (y + 2 ^ 8 * z) := by omega
  rw [h1]
  have hpow (a b k j : Nat) (ha : a < 2 ^ k) :
      (a + 2 ^ k * b).testBit j = if j < k then a.testBit j else b.testBit (j - k) := by
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
      have hsplit : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← Nat.pow_add]; congr 1; omega
      have hsplit2 : 2 ^ (k - j) = 2 * 2 ^ (k - j - 1) := by
        rw [← Nat.pow_succ']; congr 1; omega
      rw [hsplit, Nat.mul_assoc, Nat.add_mul_div_left _ _ hpos, hsplit2, Nat.mul_assoc]
      have hmod : (a / 2 ^ j + 2 * (2 ^ (k - j - 1) * b)) % 2 = (a / 2 ^ j) % 2 := by omega
      simp [hmod]
    · simp only [hjk, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hsplit : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hsplit, ← Nat.div_div_eq_div_mul]
      have hdiv : (a + 2 ^ k * b) / 2 ^ k = b := by
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
      rw [hdiv]
  rw [hpow x (y + 2 ^ 8 * z) 8 i (by omega)]
  split
  · rfl
  · rw [hpow y z 8 (i - 8) (by omega)]
    split
    · rename_i h1 h2
      have h16 : i < 16 := by omega
      simp [h16]
    · rename_i h1 h2
      have h16 : ¬(i < 16) := by omega
      simp [h16, Nat.sub_sub]

private theorem pack3Bytes_getLsbD {x y z : Nat} (hx : x < 256) (hy : y < 256)
    (i : Nat) (hi : i < 32) :
    (pack3Bytes x y z).toBitVec.getLsbD i =
      if i < 8 then x.testBit i
      else if i < 16 then y.testBit (i - 8)
      else z.testBit (i - 16) := by
  unfold pack3Bytes
  rw [uint32_ofNat_getLsbD _ i hi]
  exact pack3Bytes_testBit hx hy

private theorem packSwar3_eq_pack3Bytes (a b c : Fin 16) :
    packSwar3 a b c = pack3Bytes a.val b.val c.val := by
  apply uint32_eq_of_getLsbD
  intro i hi
  have ha : a.val < 256 := by omega
  have hb : b.val < 256 := by omega
  rw [pack3Bytes_getLsbD ha hb i hi]
  have h8eq : (8 : UInt32) = UInt32.ofNat 8 := rfl
  have h16eq : (16 : UInt32) = UInt32.ofNat 16 := rfl
  simp only [packSwar3, h8eq, h16eq, UInt32.toBitVec_or, BitVec.getLsbD_or,
    uint32_ofNat_getLsbD a.val i hi,
    uint32_shl_getLsbD (UInt32.ofNat b.val) 8 (by decide) i hi,
    uint32_shl_getLsbD (UInt32.ofNat c.val) 16 (by decide) i hi]
  by_cases h8 : i < 8
  · have h16 : i < 16 := by omega
    simp [h8, h16]
  · by_cases h16 : i < 16
    · have ha0 : a.val.testBit i = false :=
        nat_testBit_zero_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
      rw [uint32_ofNat_getLsbD b.val (i - 8) (by omega)]
      simp [h8, h16, ha0]
    · have ha0 : a.val.testBit i = false :=
        nat_testBit_zero_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
      have hb0 : b.val.testBit (i - 8) = false :=
        nat_testBit_zero_of_lt (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i - 8)))
      rw [uint32_ofNat_getLsbD b.val (i - 8) (by omega), uint32_ofNat_getLsbD c.val (i - 16) (by omega)]
      simp [h8, h16, ha0, hb0]

theorem packSwar3_injective (a₁ b₁ c₁ a₂ b₂ c₂ : Fin 16) :
    packSwar3 a₁ b₁ c₁ = packSwar3 a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    rw [packSwar3_eq_pack3Bytes, packSwar3_eq_pack3Bytes] at h
    have hnat := congrArg UInt32.toNat h
    simp only [pack3Bytes, UInt32.toNat_ofNat'] at hnat
    have := a₁.isLt; have := b₁.isLt; have := c₁.isLt
    have := a₂.isLt; have := b₂.isLt; have := c₂.isLt
    have : a₁.val + b₁.val * 256 + c₁.val * 65536 = a₂.val + b₂.val * 256 + c₂.val * 65536 := by omega
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private theorem pack3Bytes_add {x1 y1 z1 x2 y2 z2 : Nat}
    (_hx : x1 + x2 < 256) (_hy : y1 + y2 < 256) (_hz : z1 + z2 < 256) :
    pack3Bytes x1 y1 z1 + pack3Bytes x2 y2 z2 = pack3Bytes (x1 + x2) (y1 + y2) (z1 + z2) := by
  apply UInt32.toNat_inj.mp
  simp only [pack3Bytes, UInt32.toNat_add, UInt32.toNat_ofNat']
  omega

private theorem pack3Bytes_and {x1 y1 z1 x2 y2 z2 : Nat}
    (hx1 : x1 < 256) (hy1 : y1 < 256) (hx2 : x2 < 256) (hy2 : y2 < 256) :
    pack3Bytes x1 y1 z1 &&& pack3Bytes x2 y2 z2 = pack3Bytes (x1 &&& x2) (y1 &&& y2) (z1 &&& z2) := by
  have hx : x1 &&& x2 < 256 := Nat.and_lt_two_pow x1 (by omega : x2 < 2 ^ 8)
  have hy : y1 &&& y2 < 256 := Nat.and_lt_two_pow y1 (by omega : y2 < 2 ^ 8)
  apply uint32_eq_of_getLsbD; intro i hi
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and,
    pack3Bytes_getLsbD hx1 hy1 i hi, pack3Bytes_getLsbD hx2 hy2 i hi, pack3Bytes_getLsbD hx hy i hi]
  split
  · simp [Nat.testBit_and]
  · split <;> simp [Nat.testBit_and]

private theorem pack3Bytes_or {x1 y1 z1 x2 y2 z2 : Nat}
    (hx1 : x1 < 256) (hy1 : y1 < 256) (hx2 : x2 < 256) (hy2 : y2 < 256) :
    pack3Bytes x1 y1 z1 ||| pack3Bytes x2 y2 z2 = pack3Bytes (x1 ||| x2) (y1 ||| y2) (z1 ||| z2) := by
  have hx : x1 ||| x2 < 256 := Nat.or_lt_two_pow (by omega : x1 < 2 ^ 8) (by omega : x2 < 2 ^ 8)
  have hy : y1 ||| y2 < 256 := Nat.or_lt_two_pow (by omega : y1 < 2 ^ 8) (by omega : y2 < 2 ^ 8)
  apply uint32_eq_of_getLsbD; intro i hi
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or,
    pack3Bytes_getLsbD hx1 hy1 i hi, pack3Bytes_getLsbD hx2 hy2 i hi, pack3Bytes_getLsbD hx hy i hi]
  split
  · simp [Nat.testBit_or]
  · split <;> simp [Nat.testBit_or]

private theorem pack3Bytes_xor {x1 y1 z1 x2 y2 z2 : Nat}
    (hx1 : x1 < 256) (hy1 : y1 < 256) (hx2 : x2 < 256) (hy2 : y2 < 256) :
    pack3Bytes x1 y1 z1 ^^^ pack3Bytes x2 y2 z2 = pack3Bytes (x1 ^^^ x2) (y1 ^^^ y2) (z1 ^^^ z2) := by
  have hx : x1 ^^^ x2 < 256 := Nat.xor_lt_two_pow (by omega : x1 < 2 ^ 8) (by omega : x2 < 2 ^ 8)
  have hy : y1 ^^^ y2 < 256 := Nat.xor_lt_two_pow (by omega : y1 < 2 ^ 8) (by omega : y2 < 2 ^ 8)
  apply uint32_eq_of_getLsbD; intro i hi
  simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor,
    pack3Bytes_getLsbD hx1 hy1 i hi, pack3Bytes_getLsbD hx2 hy2 i hi, pack3Bytes_getLsbD hx hy i hi]
  split
  · simp [Nat.testBit_xor]
  · split <;> simp [Nat.testBit_xor]

private theorem pack3Bytes_shl {x y z k : Nat}
    (hx : x < 16) (hy : y < 16) (hz : z < 16) (hk : k ≤ 3) :
    pack3Bytes x y z <<< UInt32.ofNat k = pack3Bytes (x <<< k) (y <<< k) (z <<< k) := by
  have h2k : 2 ^ k ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hx' : x * 2 ^ k < 256 := by have := Nat.mul_le_mul (Nat.le_of_lt hx) h2k; omega
  have hy' : y * 2 ^ k < 256 := by have := Nat.mul_le_mul (Nat.le_of_lt hy) h2k; omega
  have hz' : z * 2 ^ k < 256 := by have := Nat.mul_le_mul (Nat.le_of_lt hz) h2k; omega
  apply UInt32.toNat_inj.mp
  simp only [pack3Bytes, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat', Nat.shiftLeft_eq]
  have hkm : k % 4294967296 % 32 = k := by omega
  rw [hkm]
  have h1 : (x + y * 256 + z * 65536) % 4294967296 = x + y * 256 + z * 65536 := by omega
  rw [h1]
  have h2 : (x + y * 256 + z * 65536) * 2 ^ k = x * 2 ^ k + y * 2 ^ k * 256 + z * 2 ^ k * 65536 := by
    rw [Nat.add_mul, Nat.add_mul]; simp only [Nat.mul_right_comm]
  rw [h2]

private theorem pack3Bytes_shr_and15 {x y z k : Nat}
    (hx : x < 16) (hy : y < 16) (hz : z < 16) (hk1 : 1 ≤ k) (hk2 : k ≤ 3) :
    (pack3Bytes x y z >>> UInt32.ofNat k) &&& 0x000f0f0f = pack3Bytes (x >>> k) (y >>> k) (z >>> k) := by
  have hx' : x >>> k < 16 := by rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_le_self x (2^k); omega
  have hy' : y >>> k < 16 := by rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_le_self y (2^k); omega
  have hz' : z >>> k < 16 := by rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_le_self z (2^k); omega
  apply uint32_eq_of_getLsbD; intro i hi
  have hmask : (0x000f0f0f : UInt32) = pack3Bytes 15 15 15 := rfl
  rw [hmask]
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and,
    uint32_shr_getLsbD (pack3Bytes x y z) k (by omega) i hi,
    pack3Bytes_getLsbD (by decide : 15 < 256) (by decide : 15 < 256) i hi,
    pack3Bytes_getLsbD (by omega : x >>> k < 256) (by omega : y >>> k < 256) i hi]
  by_cases h4 : i < 4
  · have h8 : i < 8 := by omega
    have hik : k + i < 8 := by omega
    have h15 : (15 : Nat).testBit i = true := by match i, h4 with | 0,_|1,_|2,_|3,_ => rfl
    rw [pack3Bytes_getLsbD (by omega : x < 256) (by omega : y < 256) (i + k) (by omega)]
    simp [h8, hik, h15, Nat.testBit_shiftRight, Nat.add_comm i k]
  · by_cases h8 : i < 8
    · have h15 : (15 : Nat).testBit i = false :=
        nat_testBit_zero_of_lt (Nat.lt_of_lt_of_le (by decide : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ i)))
      have hx0 : (x >>> k).testBit i = false :=
        nat_testBit_zero_of_lt (Nat.lt_of_lt_of_le hx' (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ i)))
      simp [h8, h15, hx0]
    · by_cases h12 : i < 12
      · have h16 : i < 16 := by omega
        have hik8 : ¬(i + k < 8) := by omega
        have hik16 : i + k < 16 := by omega
        have h15 : (15 : Nat).testBit (i - 8) = true := by
          have : i - 8 < 4 := by omega
          match i - 8, this with | 0,_|1,_|2,_|3,_ => rfl
        rw [pack3Bytes_getLsbD (by omega : x < 256) (by omega : y < 256) (i + k) (by omega)]
        have hsub : i + k - 8 = k + (i - 8) := by omega
        simp [h8, h16, hik8, hik16, h15, hsub, Nat.testBit_shiftRight]
      · by_cases h16 : i < 16
        · have h15 : (15 : Nat).testBit (i - 8) = false :=
            nat_testBit_zero_of_lt (Nat.lt_of_lt_of_le (by decide : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ i - 8)))
          have hy0 : (y >>> k).testBit (i - 8) = false :=
            nat_testBit_zero_of_lt (Nat.lt_of_lt_of_le hy' (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ i - 8)))
          simp [h8, h16, h15, hy0]
        · by_cases h20 : i < 20
          · have hik8 : ¬(i + k < 8) := by omega
            have hik16 : ¬(i + k < 16) := by omega
            have h15 : (15 : Nat).testBit (i - 16) = true := by
              have : i - 16 < 4 := by omega
              match i - 16, this with | 0,_|1,_|2,_|3,_ => rfl
            rw [pack3Bytes_getLsbD (by omega : x < 256) (by omega : y < 256) (i + k) (by omega)]
            have hsub : i + k - 16 = k + (i - 16) := by omega
            simp [h8, h16, hik8, hik16, h15, hsub, Nat.testBit_shiftRight]
          · have h15 : (15 : Nat).testBit (i - 16) = false :=
              nat_testBit_zero_of_lt (Nat.lt_of_lt_of_le (by decide : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ i - 16)))
            have hz0 : (z >>> k).testBit (i - 16) = false :=
              nat_testBit_zero_of_lt (Nat.lt_of_lt_of_le hz' (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ i - 16)))
            simp [h8, h16, h15, hz0]

private theorem nat_and_15 (n : Nat) : n &&& 15 = n % 16 := by
  have : (15 : Nat) = 2 ^ 4 - 1 := by decide
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

private theorem uint32_or_and_distrib (u v m : UInt32) :
    (u ||| v) &&& m = (u &&& m) ||| (v &&& m) := by
  apply uint32_eq_of_getLsbD; intro i hi
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases u.toBitVec.getLsbD i <;> cases v.toBitVec.getLsbD i <;> cases m.toBitVec.getLsbD i <;> rfl

private theorem nat_rot_combine (v k1 k2 : Nat) (hv : v < 16) :
    ((v <<< k1) &&& 15) ||| (v >>> k2) = ((v <<< k1 ||| v >>> k2) % 16) % 16 := by
  rw [Nat.mod_mod, ← nat_and_15]
  have hsr : v >>> k2 < 16 := by rw [Nat.shiftRight_eq_div_pow]; have := Nat.div_le_self v (2^k2); omega
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_and]
  by_cases h4 : i < 4
  · have h15 : (15 : Nat).testBit i = true := by match i, h4 with | 0,_|1,_|2,_|3,_ => rfl
    simp [h15]
  · have h15 : (15 : Nat).testBit i = false :=
      nat_testBit_zero_of_lt (Nat.lt_of_lt_of_le (by decide : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ i)))
    have hsr0 : (v >>> k2).testBit i = false :=
      nat_testBit_zero_of_lt (Nat.lt_of_lt_of_le hsr (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ i)))
    simp [h15, hsr0]

/-- SWAR 3-lane independence: `swar3Op` evaluates all three 4-bit lanes independently with zero cross-lane bleed. -/
theorem swar3Op_lane_sound (op : Op4) (a b c : Fin 16) :
    swar3Op op (packSwar3 a b c) = packSwar3 (op.eval a) (op.eval b) (op.eval c) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have h1u : (1 : UInt32) = UInt32.ofNat 1 := rfl
  have h2u : (2 : UInt32) = UInt32.ofNat 2 := rfl
  have h3u : (3 : UInt32) = UInt32.ofNat 3 := rfl
  rw [packSwar3_eq_pack3Bytes, packSwar3_eq_pack3Bytes]
  cases op with
  | id => simp [swar3Op, Op4.eval, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]
  | inc =>
    change (pack3Bytes a.val b.val c.val + pack3Bytes 1 1 1) &&& pack3Bytes 15 15 15 = _
    rw [pack3Bytes_add (by omega) (by omega) (by omega),
        pack3Bytes_and (by omega) (by omega) (by omega) (by omega)]
    simp [Op4.eval, nat_and_15]
  | dec =>
    change (pack3Bytes a.val b.val c.val + pack3Bytes 15 15 15) &&& pack3Bytes 15 15 15 = _
    rw [pack3Bytes_add (by omega) (by omega) (by omega),
        pack3Bytes_and (by omega) (by omega) (by omega) (by omega)]
    simp [Op4.eval, nat_and_15]
  | not_ =>
    change pack3Bytes a.val b.val c.val ^^^ pack3Bytes 15 15 15 = _
    rw [pack3Bytes_xor (by omega) (by omega) (by omega) (by omega)]
    have h1 : ∀ v < 16, (v ^^^ 15) % 16 = v ^^^ 15 := fun v hv =>
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (by omega : v < 2 ^ 4) (by decide : 15 < 2 ^ 4))
    simp [Op4.eval, h1 a.val ha, h1 b.val hb, h1 c.val hc]
  | neg =>
    change ((pack3Bytes a.val b.val c.val ^^^ pack3Bytes 15 15 15) + pack3Bytes 1 1 1) &&& pack3Bytes 15 15 15 = _
    have hlt : ∀ v < 16, v ^^^ 15 < 16 := fun v hv =>
      Nat.xor_lt_two_pow (by omega : v < 2 ^ 4) (by decide : 15 < 2 ^ 4)
    have hxa := hlt a.val ha; have hxb := hlt b.val hb; have hxc := hlt c.val hc
    rw [pack3Bytes_xor (by omega) (by omega) (by omega) (by omega),
        pack3Bytes_add (by omega) (by omega) (by omega),
        pack3Bytes_and (by omega) (by omega) (by omega) (by omega)]
    simp [Op4.eval, nat_and_15]
  | xor1 =>
    change pack3Bytes a.val b.val c.val ^^^ pack3Bytes 1 1 1 = _
    rw [pack3Bytes_xor (by omega) (by omega) (by omega) (by omega)]
    have h1 : ∀ v < 16, (v ^^^ 1) % 16 = v ^^^ 1 := fun v hv =>
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (by omega : v < 2 ^ 4) (by decide : 1 < 2 ^ 4))
    simp [Op4.eval, h1 a.val ha, h1 b.val hb, h1 c.val hc]
  | xor8 =>
    change pack3Bytes a.val b.val c.val ^^^ pack3Bytes 8 8 8 = _
    rw [pack3Bytes_xor (by omega) (by omega) (by omega) (by omega)]
    have h1 : ∀ v < 16, (v ^^^ 8) % 16 = v ^^^ 8 := fun v hv =>
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (by omega : v < 2 ^ 4) (by decide : 8 < 2 ^ 4))
    simp [Op4.eval, h1 a.val ha, h1 b.val hb, h1 c.val hc]
  | xor3 =>
    change pack3Bytes a.val b.val c.val ^^^ pack3Bytes 3 3 3 = _
    rw [pack3Bytes_xor (by omega) (by omega) (by omega) (by omega)]
    have h1 : ∀ v < 16, (v ^^^ 3) % 16 = v ^^^ 3 := fun v hv =>
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (by omega : v < 2 ^ 4) (by decide : 3 < 2 ^ 4))
    simp [Op4.eval, h1 a.val ha, h1 b.val hb, h1 c.val hc]
  | xor12 =>
    change pack3Bytes a.val b.val c.val ^^^ pack3Bytes 12 12 12 = _
    rw [pack3Bytes_xor (by omega) (by omega) (by omega) (by omega)]
    have h1 : ∀ v < 16, (v ^^^ 12) % 16 = v ^^^ 12 := fun v hv =>
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (by omega : v < 2 ^ 4) (by decide : 12 < 2 ^ 4))
    simp [Op4.eval, h1 a.val ha, h1 b.val hb, h1 c.val hc]
  | rol =>
    simp only [swar3Op, uint32_or_and_distrib, h1u, h3u]
    rw [pack3Bytes_shl ha hb hc (by decide : 1 ≤ 3),
        pack3Bytes_shr_and15 ha hb hc (by decide : 1 ≤ 3) (by decide : 3 ≤ 3)]
    change (pack3Bytes (a.val <<< 1) (b.val <<< 1) (c.val <<< 1) &&& pack3Bytes 15 15 15) |||
           pack3Bytes (a.val >>> 3) (b.val >>> 3) (c.val >>> 3) = _
    have hshl : ∀ v < 16, v <<< 1 < 256 := fun v hv => by rw [Nat.shiftLeft_eq]; omega
    have hshr : ∀ v < 16, v >>> 3 < 256 := fun v hv => by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [pack3Bytes_and (hshl _ ha) (hshl _ hb) (by omega) (by omega),
        pack3Bytes_or (by rw [nat_and_15]; omega) (by rw [nat_and_15]; omega) (hshr _ ha) (hshr _ hb)]
    simp [Op4.eval, nat_rot_combine a.val 1 3 ha, nat_rot_combine b.val 1 3 hb, nat_rot_combine c.val 1 3 hc]
  | ror =>
    simp only [swar3Op, uint32_or_and_distrib, h1u, h3u]
    rw [pack3Bytes_shl ha hb hc (by decide : 3 ≤ 3),
        pack3Bytes_shr_and15 ha hb hc (by decide : 1 ≤ 1) (by decide : 1 ≤ 3)]
    change pack3Bytes (a.val >>> 1) (b.val >>> 1) (c.val >>> 1) |||
           (pack3Bytes (a.val <<< 3) (b.val <<< 3) (c.val <<< 3) &&& pack3Bytes 15 15 15) = _
    have hshl : ∀ v < 16, v <<< 3 < 256 := fun v hv => by rw [Nat.shiftLeft_eq]; omega
    have hshr : ∀ v < 16, v >>> 1 < 256 := fun v hv => by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [pack3Bytes_and (hshl _ ha) (hshl _ hb) (by omega) (by omega),
        pack3Bytes_or (hshr _ ha) (hshr _ hb) (by rw [nat_and_15]; omega) (by rw [nat_and_15]; omega)]
    have hcomm : ∀ x y : Nat, x ||| y = y ||| x := fun x y => by
      apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
    simp only [Op4.eval, hcomm (a.val >>> 1), hcomm (b.val >>> 1), hcomm (c.val >>> 1),
      nat_rot_combine a.val 3 1 ha, nat_rot_combine b.val 3 1 hb, nat_rot_combine c.val 3 1 hc]
  | swap2 =>
    simp only [swar3Op, uint32_or_and_distrib, h2u]
    rw [pack3Bytes_shl ha hb hc (by decide : 2 ≤ 3),
        pack3Bytes_shr_and15 ha hb hc (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)]
    change (pack3Bytes (a.val <<< 2) (b.val <<< 2) (c.val <<< 2) &&& pack3Bytes 15 15 15) |||
           pack3Bytes (a.val >>> 2) (b.val >>> 2) (c.val >>> 2) = _
    have hshl : ∀ v < 16, v <<< 2 < 256 := fun v hv => by rw [Nat.shiftLeft_eq]; omega
    have hshr : ∀ v < 16, v >>> 2 < 256 := fun v hv => by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [pack3Bytes_and (hshl _ ha) (hshl _ hb) (by omega) (by omega),
        pack3Bytes_or (by rw [nat_and_15]; omega) (by rw [nat_and_15]; omega) (hshr _ ha) (hshr _ hb)]
    simp [Op4.eval, nat_rot_combine a.val 2 2 ha, nat_rot_combine b.val 2 2 hb, nat_rot_combine c.val 2 2 hc]
  | dbl =>
    simp only [swar3Op, h1u]
    rw [pack3Bytes_shl ha hb hc (by decide : 1 ≤ 3)]
    change pack3Bytes (a.val <<< 1) (b.val <<< 1) (c.val <<< 1) &&& pack3Bytes 15 15 15 = _
    have hshl : ∀ v < 16, v <<< 1 < 256 := fun v hv => by rw [Nat.shiftLeft_eq]; omega
    rw [pack3Bytes_and (hshl _ ha) (hshl _ hb) (by omega) (by omega)]
    simp [Op4.eval, nat_and_15]
  | shr =>
    have hm : (0x00070707 : UInt32) = 0x000f0f0f &&& pack3Bytes 7 7 7 := rfl
    simp only [swar3Op, hm, ← UInt32.and_assoc, h1u]
    rw [pack3Bytes_shr_and15 ha hb hc (by decide : 1 ≤ 1) (by decide : 1 ≤ 3)]
    have hshr : ∀ v < 16, v >>> 1 < 8 := fun v hv => by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [pack3Bytes_and (by have := hshr _ ha; omega) (by have := hshr _ hb; omega) (by omega) (by omega)]
    have h7 : ∀ v < 8, v &&& 7 = v := fun v hv => by
      have : (7 : Nat) = 2 ^ 3 - 1 := by decide
      rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv]
    have h16 : ∀ v < 8, v % 16 = v := fun v hv => Nat.mod_eq_of_lt (by omega)
    simp [Op4.eval, h7 _ (hshr _ ha), h7 _ (hshr _ hb), h7 _ (hshr _ hc),
          h16 _ (hshr _ ha), h16 _ (hshr _ hb), h16 _ (hshr _ hc)]
  | lo =>
    change pack3Bytes a.val b.val c.val &&& pack3Bytes 3 3 3 = _
    rw [pack3Bytes_and (by omega) (by omega) (by omega) (by omega)]
    have h1 : ∀ v < 16, (v &&& 3) % 16 = v &&& 3 := fun v hv =>
      Nat.mod_eq_of_lt (Nat.and_lt_two_pow v (by decide : 3 < 2 ^ 4))
    simp [Op4.eval, h1 a.val ha, h1 b.val hb, h1 c.val hc]
  | hi =>
    change pack3Bytes a.val b.val c.val &&& pack3Bytes 12 12 12 = _
    rw [pack3Bytes_and (by omega) (by omega) (by omega) (by omega)]
    have h1 : ∀ v < 16, (v &&& 12) % 16 = v &&& 12 := fun v hv =>
      Nat.mod_eq_of_lt (Nat.and_lt_two_pow v (by decide : 12 < 2 ^ 4))
    simp [Op4.eval, h1 a.val ha, h1 b.val hb, h1 c.val hc]

/-- 2-op SWAR evaluation on `(0, 7, 9)` packs the exact outputs `(p(0), p(7), p(9))`. -/
theorem swar3Eval_lane_sound (p : Prog2) :
    swar3Eval079 p = packSwar3 (p.eval ⟨0, by decide⟩) (p.eval ⟨7, by decide⟩) (p.eval ⟨9, by decide⟩) := by
  unfold swar3Eval079 swar3Init079 Prog2.eval
  rw [swar3Op_lane_sound, swar3Op_lane_sound]

/-- Universal SWAR `(0, 7, 9)` equivalence: two `Prog2` programs are equivalent iff their 3-lane SWAR words match. -/
theorem swar3Eval_eq_iff_equiv (p q : Prog2) :
    swar3Eval079 p = swar3Eval079 q ↔ p.equiv q := by
  rw [swar3Eval_lane_sound p, swar3Eval_lane_sound q, packSwar3_injective]
  exact sep_set_0_7_9_correct p q

private theorem swar3Eval079_lane0_ne_of_xor_and_15_ne (p q : Prog2)
    (h : ((swar3Eval079 q ^^^ swar3Eval079 p) &&& 15) ≠ 0) :
    p.eval ⟨0, by decide⟩ ≠ q.eval ⟨0, by decide⟩ := by
  intro heq
  apply h
  rw [swar3Eval_lane_sound q, swar3Eval_lane_sound p,
      packSwar3_eq_pack3Bytes, packSwar3_eq_pack3Bytes]
  change (pack3Bytes _ _ _ ^^^ pack3Bytes _ _ _) &&& pack3Bytes 15 0 0 = 0
  rw [pack3Bytes_xor (by omega) (by omega) (by omega) (by omega),
      pack3Bytes_and (Nat.xor_lt_two_pow (by omega : _ < 2^8) (by omega : _ < 2^8))
                     (Nat.xor_lt_two_pow (by omega : _ < 2^8) (by omega : _ < 2^8))
                     (by decide) (by decide)]
  rw [heq]
  simp [pack3Bytes]

-- ============================================================================
-- PR-10 Part C: All 5 Algebraic Rule Soundness Theorems (`archive/policy/src/search.rs`)
-- ============================================================================

private theorem op4_beq_iff (a b : Op4) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem op4_eval_id (x : Fin 16) : Op4.id.eval x = x := by
  apply Fin.ext
  simp [Op4.eval, Nat.mod_eq_of_lt x.isLt]

/-- Rule 1: syntactic equality and `Id` commutativity `(Id, a) == (a, Id)`. -/
def syntacticEqRule (p q : Prog2) : Bool :=
  (p.op0 == q.op0 && p.op1 == q.op1) ||
  (p.op0 == .id && q.op1 == .id && p.op1 == q.op0) ||
  (p.op1 == .id && q.op0 == .id && p.op0 == q.op1)

theorem rule_syntactic_eq_sound (p q : Prog2) :
    syntacticEqRule p q = true → p.equiv q := by
  intro h x
  rcases p with ⟨l0, l1⟩; rcases q with ⟨r0, r1⟩
  simp only [syntacticEqRule, Bool.or_eq_true, Bool.and_eq_true, op4_beq_iff] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩
  · rfl
  · simp [Prog2.eval, op4_eval_id]
  · simp [Prog2.eval, op4_eval_id]

/-- Rule 2: involution and inverse-pair identity recognizer (`is_id_pair`). -/
def isIdPair (p : Prog2) : Bool :=
  if p.op0 == p.op1 then
    match p.op0 with
    | .id | .not_ | .neg | .xor1 | .xor8 | .xor3 | .xor12 | .swap2 => true
    | _ => false
  else
    (p.op0 == .inc && p.op1 == .dec) ||
    (p.op0 == .dec && p.op1 == .inc) ||
    (p.op0 == .rol && p.op1 == .ror) ||
    (p.op0 == .ror && p.op1 == .rol)

private theorem isIdPair_eval (p : Prog2) (h : isIdPair p = true) (x : Fin 16) : p.eval x = x := by
  rcases p with ⟨a, b⟩
  have hid : Prog2.equivBool ⟨a, b⟩ ⟨.id, .id⟩ = true := by
    revert h; cases a <;> cases b <;> decide
  have := (Prog2.equivBool_eq_true_iff ⟨a, b⟩ ⟨.id, .id⟩).mp hid x
  simpa [Prog2.eval, op4_eval_id] using this

theorem rule_involution_cancel_sound (p q : Prog2) :
    isIdPair p = true ∧ isIdPair q = true → p.equiv q := by
  rintro ⟨hp, hq⟩ x
  rw [isIdPair_eval p hp x, isIdPair_eval q hq x]

/-- Rule 3: abelian XOR-family and `Not`-with-rotation commutativity (`commutes`). -/
def isXorFamily : Op4 → Bool
  | .not_ | .xor1 | .xor8 | .xor3 | .xor12 => true
  | _ => false

def commutes (a b : Op4) : Bool :=
  (isXorFamily a && isXorFamily b) ||
  (a == .not_ && (b == .rol || b == .ror || b == .swap2)) ||
  (b == .not_ && (a == .rol || a == .ror || a == .swap2))

theorem rule_commutative_abelian_sound (a b : Op4) :
    commutes a b = true → Prog2.equiv ⟨a, b⟩ ⟨b, a⟩ := by
  intro h
  have hbool : Prog2.equivBool ⟨a, b⟩ ⟨b, a⟩ = true := by
    revert h; cases a <;> cases b <;> decide
  exact (Prog2.equivBool_eq_true_iff _ _).mp hbool

/-- Rule 4: idempotent mask & identity collapsing (`collapse_idem`). -/
def collapseIdem (a b : Op4) : Option Op4 :=
  if a == b && (a == .lo || a == .hi) then some a
  else if a == .id then some b
  else if b == .id then some a
  else none

private theorem collapseIdem_eval (a b c : Op4) (h : collapseIdem a b = some c) (x : Fin 16) :
    (Prog2.mk a b).eval x = c.eval x := by
  unfold collapseIdem at h
  split at h
  · rename_i hcond
    injection h with hc; subst hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, op4_beq_iff] at hcond
    rcases hcond with ⟨rfl, rfl | rfl⟩
    · have := (Prog2.equivBool_eq_true_iff ⟨.lo, .lo⟩ ⟨.id, .lo⟩).mp (by decide) x
      simpa [Prog2.eval, op4_eval_id] using this
    · have := (Prog2.equivBool_eq_true_iff ⟨.hi, .hi⟩ ⟨.id, .hi⟩).mp (by decide) x
      simpa [Prog2.eval, op4_eval_id] using this
  · split at h
    · rename_i _ ha
      have ha' : a = .id := (op4_beq_iff _ _).mp ha
      injection h with hc; subst ha'; subst hc
      simp [Prog2.eval, op4_eval_id]
    · split at h
      · rename_i _ _ hb
        have hb' : b = .id := (op4_beq_iff _ _).mp hb
        injection h with hc; subst hb'; subst hc
        simp [Prog2.eval, op4_eval_id]
      · cases h

theorem rule_idempotent_mask_sound (l0 l1 r0 r1 c : Op4) :
    collapseIdem l0 l1 = some c ∧ collapseIdem r0 r1 = some c →
    Prog2.equiv ⟨l0, l1⟩ ⟨r0, r1⟩ := by
  rintro ⟨hl, hr⟩ x
  rw [collapseIdem_eval l0 l1 c hl x, collapseIdem_eval r0 r1 c hr x]

/-- Rule 5: early-exit counterexample probe soundness (general witness, `(0, 1)`, and separating basis `(0, 7, 9)`). -/
theorem rule_early_exit_probe_sound (p q : Prog2) :
    (∃ x : Fin 16, p.eval x ≠ q.eval x) → ¬ p.equiv q := by
  rintro ⟨x, hne⟩ heq
  exact hne (heq x)

theorem rule_early_exit_probe_0_1_sound (p q : Prog2) :
    (p.eval ⟨0, by decide⟩ ≠ q.eval ⟨0, by decide⟩ ∨
     p.eval ⟨1, by decide⟩ ≠ q.eval ⟨1, by decide⟩) → ¬ p.equiv q := by
  intro h heq
  rcases h with h0 | h1
  · exact h0 (heq ⟨0, by decide⟩)
  · exact h1 (heq ⟨1, by decide⟩)

theorem rule_early_exit_probe_sep079_iff (p q : Prog2) :
    (p.eval ⟨0, by decide⟩ ≠ q.eval ⟨0, by decide⟩ ∨
     p.eval ⟨7, by decide⟩ ≠ q.eval ⟨7, by decide⟩ ∨
     p.eval ⟨9, by decide⟩ ≠ q.eval ⟨9, by decide⟩) ↔ ¬ p.equiv q := by
  rw [← sep_set_0_7_9_correct p q]
  constructor
  · intro h ⟨h0, h7, h9⟩
    rcases h with h0' | h7' | h9'
    · exact h0' h0
    · exact h7' h7
    · exact h9' h9
  · intro hne
    by_cases h0 : p.eval ⟨0, by decide⟩ = q.eval ⟨0, by decide⟩
    · by_cases h7 : p.eval ⟨7, by decide⟩ = q.eval ⟨7, by decide⟩
      · by_cases h9 : p.eval ⟨9, by decide⟩ = q.eval ⟨9, by decide⟩
        · exact absurd ⟨h0, h7, h9⟩ hne
        · exact Or.inr (Or.inr h9)
      · exact Or.inr (Or.inl h7)
    · exact Or.inl h0

-- ============================================================================
-- PR-10 Part D: Exact Narrow-DetWasm Bytecode for Both Verified Checkers
-- ============================================================================

/-- Exact narrow-DetWasm bytecode emitted by `archive_policy::emit_swar3_wasm([0, 7, 9], true, false)` (1096 B, 583 ops). -/
def swar3Fast079Wasm : ByteArray := ByteArray.mk #[
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x06, 0x01, 0x60, 0x01, 0x7f, 0x01, 0x7f,
  0x03, 0x02, 0x01, 0x00, 0x07, 0x09, 0x01, 0x05, 0x63, 0x68, 0x65, 0x63, 0x6b, 0x00, 0x00, 0x0a,
  0xa6, 0x08, 0x01, 0xa3, 0x08, 0x01, 0x07, 0x7f, 0x20, 0x00, 0x41, 0xff, 0x01, 0x71, 0x21, 0x01,
  0x20, 0x00, 0x41, 0x08, 0x76, 0x41, 0xff, 0x01, 0x71, 0x21, 0x02, 0x20, 0x01, 0x20, 0x02, 0x46,
  0x04, 0x40, 0x41, 0x01, 0x0f, 0x0b, 0x20, 0x01, 0x41, 0x0f, 0x71, 0x21, 0x03, 0x20, 0x01, 0x41,
  0x04, 0x76, 0x21, 0x04, 0x20, 0x03, 0x41, 0x08, 0x49, 0x04, 0x7f, 0x20, 0x03, 0x41, 0x04, 0x49,
  0x04, 0x7f, 0x20, 0x03, 0x41, 0x02, 0x49, 0x04, 0x7f, 0x20, 0x03, 0x41, 0x01, 0x49, 0x04, 0x7f,
  0x41, 0x80, 0x8e, 0x24, 0x05, 0x41, 0x81, 0x90, 0x28, 0x0b, 0x05, 0x20, 0x03, 0x41, 0x03, 0x49,
  0x04, 0x7f, 0x41, 0x8f, 0x8c, 0x20, 0x05, 0x41, 0x8f, 0x90, 0x18, 0x0b, 0x0b, 0x05, 0x20, 0x03,
  0x41, 0x06, 0x49, 0x04, 0x7f, 0x20, 0x03, 0x41, 0x05, 0x49, 0x04, 0x7f, 0x41, 0x80, 0x92, 0x1c,
  0x05, 0x41, 0x81, 0x8c, 0x20, 0x0b, 0x05, 0x20, 0x03, 0x41, 0x07, 0x49, 0x04, 0x7f, 0x41, 0x88,
  0x9e, 0x04, 0x05, 0x41, 0x83, 0x88, 0x28, 0x0b, 0x0b, 0x0b, 0x05, 0x20, 0x03, 0x41, 0x0c, 0x49,
  0x04, 0x7f, 0x20, 0x03, 0x41, 0x0a, 0x49, 0x04, 0x7f, 0x20, 0x03, 0x41, 0x09, 0x49, 0x04, 0x7f,
  0x41, 0x8c, 0x96, 0x14, 0x05, 0x41, 0x80, 0x9c, 0x0c, 0x0b, 0x05, 0x20, 0x03, 0x41, 0x0b, 0x49,
  0x04, 0x7f, 0x41, 0x80, 0x96, 0x30, 0x05, 0x41, 0x80, 0x9a, 0x18, 0x0b, 0x0b, 0x05, 0x20, 0x03,
  0x41, 0x0e, 0x49, 0x04, 0x7f, 0x20, 0x03, 0x41, 0x0d, 0x49, 0x04, 0x7f, 0x41, 0x80, 0x9c, 0x08,
  0x05, 0x41, 0x80, 0x86, 0x10, 0x0b, 0x05, 0x20, 0x03, 0x41, 0x0f, 0x49, 0x04, 0x7f, 0x41, 0x80,
  0x86, 0x04, 0x05, 0x41, 0x80, 0x88, 0x20, 0x0b, 0x0b, 0x0b, 0x0b, 0x21, 0x05, 0x20, 0x04, 0x41,
  0x08, 0x49, 0x04, 0x7f, 0x20, 0x04, 0x41, 0x04, 0x49, 0x04, 0x7f, 0x20, 0x04, 0x41, 0x02, 0x49,
  0x04, 0x7f, 0x20, 0x04, 0x41, 0x01, 0x49, 0x04, 0x7f, 0x20, 0x05, 0x05, 0x20, 0x05, 0x41, 0x81,
  0x82, 0x04, 0x6a, 0x41, 0x8f, 0x9e, 0x3c, 0x71, 0x0b, 0x05, 0x20, 0x04, 0x41, 0x03, 0x49, 0x04,
  0x7f, 0x20, 0x05, 0x41, 0x8f, 0x9e, 0x3c, 0x6a, 0x41, 0x8f, 0x9e, 0x3c, 0x71, 0x05, 0x20, 0x05,
  0x41, 0x8f, 0x9e, 0x3c, 0x73, 0x0b, 0x0b, 0x05, 0x20, 0x04, 0x41, 0x06, 0x49, 0x04, 0x7f, 0x20,
  0x04, 0x41, 0x05, 0x49, 0x04, 0x7f, 0x20, 0x05, 0x41, 0x8f, 0x9e, 0x3c, 0x73, 0x41, 0x81, 0x82,
  0x04, 0x6a, 0x41, 0x8f, 0x9e, 0x3c, 0x71, 0x05, 0x20, 0x05, 0x41, 0x81, 0x82, 0x04, 0x73, 0x0b,
  0x05, 0x20, 0x04, 0x41, 0x07, 0x49, 0x04, 0x7f, 0x20, 0x05, 0x41, 0x88, 0x90, 0x20, 0x73, 0x05,
  0x20, 0x05, 0x41, 0x83, 0x86, 0x0c, 0x73, 0x0b, 0x0b, 0x0b, 0x05, 0x20, 0x04, 0x41, 0x0c, 0x49,
  0x04, 0x7f, 0x20, 0x04, 0x41, 0x0a, 0x49, 0x04, 0x7f, 0x20, 0x04, 0x41, 0x09, 0x49, 0x04, 0x7f,
  0x20, 0x05, 0x41, 0x8c, 0x98, 0x30, 0x73, 0x05, 0x20, 0x05, 0x41, 0x01, 0x74, 0x20, 0x05, 0x41,
  0x03, 0x76, 0x72, 0x41, 0x8f, 0x9e, 0x3c, 0x71, 0x0b, 0x05, 0x20, 0x04, 0x41, 0x0b, 0x49, 0x04,
  0x7f, 0x20, 0x05, 0x41, 0x01, 0x76, 0x20, 0x05, 0x41, 0x03, 0x74, 0x72, 0x41, 0x8f, 0x9e, 0x3c,
  0x71, 0x05, 0x20, 0x05, 0x41, 0x02, 0x74, 0x20, 0x05, 0x41, 0x02, 0x76, 0x72, 0x41, 0x8f, 0x9e,
  0x3c, 0x71, 0x0b, 0x0b, 0x05, 0x20, 0x04, 0x41, 0x0e, 0x49, 0x04, 0x7f, 0x20, 0x04, 0x41, 0x0d,
  0x49, 0x04, 0x7f, 0x20, 0x05, 0x41, 0x01, 0x74, 0x41, 0x8f, 0x9e, 0x3c, 0x71, 0x05, 0x20, 0x05,
  0x41, 0x01, 0x76, 0x41, 0x87, 0x8e, 0x1c, 0x71, 0x0b, 0x05, 0x20, 0x04, 0x41, 0x0f, 0x49, 0x04,
  0x7f, 0x20, 0x05, 0x41, 0x83, 0x86, 0x0c, 0x71, 0x05, 0x20, 0x05, 0x41, 0x8c, 0x98, 0x30, 0x71,
  0x0b, 0x0b, 0x0b, 0x0b, 0x21, 0x06, 0x20, 0x02, 0x41, 0x0f, 0x71, 0x21, 0x03, 0x20, 0x02, 0x41,
  0x04, 0x76, 0x21, 0x04, 0x20, 0x03, 0x41, 0x08, 0x49, 0x04, 0x7f, 0x20, 0x03, 0x41, 0x04, 0x49,
  0x04, 0x7f, 0x20, 0x03, 0x41, 0x02, 0x49, 0x04, 0x7f, 0x20, 0x03, 0x41, 0x01, 0x49, 0x04, 0x7f,
  0x41, 0x80, 0x8e, 0x24, 0x05, 0x41, 0x81, 0x90, 0x28, 0x0b, 0x05, 0x20, 0x03, 0x41, 0x03, 0x49,
  0x04, 0x7f, 0x41, 0x8f, 0x8c, 0x20, 0x05, 0x41, 0x8f, 0x90, 0x18, 0x0b, 0x0b, 0x05, 0x20, 0x03,
  0x41, 0x06, 0x49, 0x04, 0x7f, 0x20, 0x03, 0x41, 0x05, 0x49, 0x04, 0x7f, 0x41, 0x80, 0x92, 0x1c,
  0x05, 0x41, 0x81, 0x8c, 0x20, 0x0b, 0x05, 0x20, 0x03, 0x41, 0x07, 0x49, 0x04, 0x7f, 0x41, 0x88,
  0x9e, 0x04, 0x05, 0x41, 0x83, 0x88, 0x28, 0x0b, 0x0b, 0x0b, 0x05, 0x20, 0x03, 0x41, 0x0c, 0x49,
  0x04, 0x7f, 0x20, 0x03, 0x41, 0x0a, 0x49, 0x04, 0x7f, 0x20, 0x03, 0x41, 0x09, 0x49, 0x04, 0x7f,
  0x41, 0x8c, 0x96, 0x14, 0x05, 0x41, 0x80, 0x9c, 0x0c, 0x0b, 0x05, 0x20, 0x03, 0x41, 0x0b, 0x49,
  0x04, 0x7f, 0x41, 0x80, 0x96, 0x30, 0x05, 0x41, 0x80, 0x9a, 0x18, 0x0b, 0x0b, 0x05, 0x20, 0x03,
  0x41, 0x0e, 0x49, 0x04, 0x7f, 0x20, 0x03, 0x41, 0x0d, 0x49, 0x04, 0x7f, 0x41, 0x80, 0x9c, 0x08,
  0x05, 0x41, 0x80, 0x86, 0x10, 0x0b, 0x05, 0x20, 0x03, 0x41, 0x0f, 0x49, 0x04, 0x7f, 0x41, 0x80,
  0x86, 0x04, 0x05, 0x41, 0x80, 0x88, 0x20, 0x0b, 0x0b, 0x0b, 0x0b, 0x21, 0x05, 0x20, 0x04, 0x41,
  0x08, 0x49, 0x04, 0x7f, 0x20, 0x04, 0x41, 0x04, 0x49, 0x04, 0x7f, 0x20, 0x04, 0x41, 0x02, 0x49,
  0x04, 0x7f, 0x20, 0x04, 0x41, 0x01, 0x49, 0x04, 0x7f, 0x20, 0x05, 0x05, 0x20, 0x05, 0x41, 0x81,
  0x82, 0x04, 0x6a, 0x41, 0x8f, 0x9e, 0x3c, 0x71, 0x0b, 0x05, 0x20, 0x04, 0x41, 0x03, 0x49, 0x04,
  0x7f, 0x20, 0x05, 0x41, 0x8f, 0x9e, 0x3c, 0x6a, 0x41, 0x8f, 0x9e, 0x3c, 0x71, 0x05, 0x20, 0x05,
  0x41, 0x8f, 0x9e, 0x3c, 0x73, 0x0b, 0x0b, 0x05, 0x20, 0x04, 0x41, 0x06, 0x49, 0x04, 0x7f, 0x20,
  0x04, 0x41, 0x05, 0x49, 0x04, 0x7f, 0x20, 0x05, 0x41, 0x8f, 0x9e, 0x3c, 0x73, 0x41, 0x81, 0x82,
  0x04, 0x6a, 0x41, 0x8f, 0x9e, 0x3c, 0x71, 0x05, 0x20, 0x05, 0x41, 0x81, 0x82, 0x04, 0x73, 0x0b,
  0x05, 0x20, 0x04, 0x41, 0x07, 0x49, 0x04, 0x7f, 0x20, 0x05, 0x41, 0x88, 0x90, 0x20, 0x73, 0x05,
  0x20, 0x05, 0x41, 0x83, 0x86, 0x0c, 0x73, 0x0b, 0x0b, 0x0b, 0x05, 0x20, 0x04, 0x41, 0x0c, 0x49,
  0x04, 0x7f, 0x20, 0x04, 0x41, 0x0a, 0x49, 0x04, 0x7f, 0x20, 0x04, 0x41, 0x09, 0x49, 0x04, 0x7f,
  0x20, 0x05, 0x41, 0x8c, 0x98, 0x30, 0x73, 0x05, 0x20, 0x05, 0x41, 0x01, 0x74, 0x20, 0x05, 0x41,
  0x03, 0x76, 0x72, 0x41, 0x8f, 0x9e, 0x3c, 0x71, 0x0b, 0x05, 0x20, 0x04, 0x41, 0x0b, 0x49, 0x04,
  0x7f, 0x20, 0x05, 0x41, 0x01, 0x76, 0x20, 0x05, 0x41, 0x03, 0x74, 0x72, 0x41, 0x8f, 0x9e, 0x3c,
  0x71, 0x05, 0x20, 0x05, 0x41, 0x02, 0x74, 0x20, 0x05, 0x41, 0x02, 0x76, 0x72, 0x41, 0x8f, 0x9e,
  0x3c, 0x71, 0x0b, 0x0b, 0x05, 0x20, 0x04, 0x41, 0x0e, 0x49, 0x04, 0x7f, 0x20, 0x04, 0x41, 0x0d,
  0x49, 0x04, 0x7f, 0x20, 0x05, 0x41, 0x01, 0x74, 0x41, 0x8f, 0x9e, 0x3c, 0x71, 0x05, 0x20, 0x05,
  0x41, 0x01, 0x76, 0x41, 0x87, 0x8e, 0x1c, 0x71, 0x0b, 0x05, 0x20, 0x04, 0x41, 0x0f, 0x49, 0x04,
  0x7f, 0x20, 0x05, 0x41, 0x83, 0x86, 0x0c, 0x71, 0x05, 0x20, 0x05, 0x41, 0x8c, 0x98, 0x30, 0x71,
  0x0b, 0x0b, 0x0b, 0x0b, 0x20, 0x06, 0x46, 0x0b
]

/-- Exact narrow-DetWasm bytecode for the 5-rule algebraic fastpath + lane-0 early-exit + 3-lane SWAR `(0, 7, 9)` checker (980 B, 553 ops). -/
def algebraic5RuleWasm : ByteArray := ByteArray.mk #[
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x06, 0x01, 0x60, 0x01, 0x7f, 0x01, 0x7f,
  0x03, 0x02, 0x01, 0x00, 0x07, 0x09, 0x01, 0x05, 0x63, 0x68, 0x65, 0x63, 0x6b, 0x00, 0x00, 0x0a,
  0xb2, 0x07, 0x01, 0xaf, 0x07, 0x01, 0x09, 0x7f, 0x20, 0x00, 0x41, 0xff, 0x01, 0x71, 0x21, 0x01,
  0x20, 0x00, 0x41, 0x08, 0x76, 0x41, 0xff, 0x01, 0x71, 0x21, 0x02, 0x20, 0x01, 0x20, 0x02, 0x46,
  0x04, 0x40, 0x41, 0x01, 0x0f, 0x0b, 0x20, 0x01, 0x41, 0x0f, 0x71, 0x21, 0x03, 0x20, 0x01, 0x41,
  0x04, 0x76, 0x21, 0x04, 0x20, 0x02, 0x41, 0x0f, 0x71, 0x21, 0x05, 0x20, 0x02, 0x41, 0x04, 0x76,
  0x21, 0x06, 0x20, 0x03, 0x45, 0x20, 0x06, 0x45, 0x71, 0x20, 0x04, 0x20, 0x05, 0x46, 0x71, 0x20,
  0x04, 0x45, 0x20, 0x05, 0x45, 0x71, 0x20, 0x03, 0x20, 0x06, 0x46, 0x71, 0x72, 0x04, 0x40, 0x41,
  0x01, 0x0f, 0x0b, 0x20, 0x03, 0x20, 0x04, 0x46, 0x41, 0xf9, 0x13, 0x20, 0x03, 0x76, 0x41, 0x01,
  0x71, 0x71, 0x20, 0x03, 0x41, 0x01, 0x46, 0x20, 0x04, 0x41, 0x02, 0x46, 0x71, 0x72, 0x20, 0x03,
  0x41, 0x02, 0x46, 0x20, 0x04, 0x41, 0x01, 0x46, 0x71, 0x72, 0x20, 0x03, 0x41, 0x09, 0x46, 0x20,
  0x04, 0x41, 0x0a, 0x46, 0x71, 0x72, 0x20, 0x03, 0x41, 0x0a, 0x46, 0x20, 0x04, 0x41, 0x09, 0x46,
  0x71, 0x72, 0x04, 0x40, 0x20, 0x05, 0x20, 0x06, 0x46, 0x41, 0xf9, 0x13, 0x20, 0x05, 0x76, 0x41,
  0x01, 0x71, 0x71, 0x20, 0x05, 0x41, 0x01, 0x46, 0x20, 0x06, 0x41, 0x02, 0x46, 0x71, 0x72, 0x20,
  0x05, 0x41, 0x02, 0x46, 0x20, 0x06, 0x41, 0x01, 0x46, 0x71, 0x72, 0x20, 0x05, 0x41, 0x09, 0x46,
  0x20, 0x06, 0x41, 0x0a, 0x46, 0x71, 0x72, 0x20, 0x05, 0x41, 0x0a, 0x46, 0x20, 0x06, 0x41, 0x09,
  0x46, 0x71, 0x72, 0x04, 0x40, 0x41, 0x01, 0x0f, 0x0b, 0x0b, 0x20, 0x03, 0x20, 0x06, 0x46, 0x20,
  0x04, 0x20, 0x05, 0x46, 0x71, 0x04, 0x40, 0x41, 0xe8, 0x03, 0x20, 0x03, 0x76, 0x41, 0xe8, 0x03,
  0x20, 0x04, 0x76, 0x71, 0x41, 0x01, 0x71, 0x20, 0x03, 0x41, 0x03, 0x46, 0x41, 0x80, 0x1c, 0x20,
  0x04, 0x76, 0x41, 0x01, 0x71, 0x71, 0x72, 0x20, 0x04, 0x41, 0x03, 0x46, 0x41, 0x80, 0x1c, 0x20,
  0x03, 0x76, 0x41, 0x01, 0x71, 0x71, 0x72, 0x04, 0x40, 0x41, 0x01, 0x0f, 0x0b, 0x0b, 0x20, 0x03,
  0x20, 0x04, 0x46, 0x20, 0x03, 0x41, 0x0e, 0x4f, 0x71, 0x04, 0x7f, 0x20, 0x03, 0x05, 0x20, 0x03,
  0x45, 0x04, 0x7f, 0x20, 0x04, 0x05, 0x20, 0x04, 0x45, 0x04, 0x7f, 0x20, 0x03, 0x05, 0x41, 0x10,
  0x0b, 0x0b, 0x0b, 0x22, 0x07, 0x41, 0x10, 0x49, 0x04, 0x40, 0x20, 0x05, 0x20, 0x06, 0x46, 0x20,
  0x05, 0x41, 0x0e, 0x4f, 0x71, 0x04, 0x7f, 0x20, 0x05, 0x05, 0x20, 0x05, 0x45, 0x04, 0x7f, 0x20,
  0x06, 0x05, 0x20, 0x06, 0x45, 0x04, 0x7f, 0x20, 0x05, 0x05, 0x41, 0x10, 0x0b, 0x0b, 0x0b, 0x20,
  0x07, 0x46, 0x04, 0x40, 0x41, 0x01, 0x0f, 0x0b, 0x0b, 0x41, 0x00, 0x21, 0x09, 0x02, 0x40, 0x03,
  0x40, 0x20, 0x03, 0x41, 0x08, 0x49, 0x04, 0x7f, 0x20, 0x03, 0x41, 0x04, 0x49, 0x04, 0x7f, 0x20,
  0x03, 0x41, 0x02, 0x49, 0x04, 0x7f, 0x20, 0x03, 0x41, 0x01, 0x49, 0x04, 0x7f, 0x41, 0x80, 0x8e,
  0x24, 0x05, 0x41, 0x81, 0x90, 0x28, 0x0b, 0x05, 0x20, 0x03, 0x41, 0x03, 0x49, 0x04, 0x7f, 0x41,
  0x8f, 0x8c, 0x20, 0x05, 0x41, 0x8f, 0x90, 0x18, 0x0b, 0x0b, 0x05, 0x20, 0x03, 0x41, 0x06, 0x49,
  0x04, 0x7f, 0x20, 0x03, 0x41, 0x05, 0x49, 0x04, 0x7f, 0x41, 0x80, 0x92, 0x1c, 0x05, 0x41, 0x81,
  0x8c, 0x20, 0x0b, 0x05, 0x20, 0x03, 0x41, 0x07, 0x49, 0x04, 0x7f, 0x41, 0x88, 0x9e, 0x04, 0x05,
  0x41, 0x83, 0x88, 0x28, 0x0b, 0x0b, 0x0b, 0x05, 0x20, 0x03, 0x41, 0x0c, 0x49, 0x04, 0x7f, 0x20,
  0x03, 0x41, 0x0a, 0x49, 0x04, 0x7f, 0x20, 0x03, 0x41, 0x09, 0x49, 0x04, 0x7f, 0x41, 0x8c, 0x96,
  0x14, 0x05, 0x41, 0x80, 0x9c, 0x0c, 0x0b, 0x05, 0x20, 0x03, 0x41, 0x0b, 0x49, 0x04, 0x7f, 0x41,
  0x80, 0x96, 0x30, 0x05, 0x41, 0x80, 0x9a, 0x18, 0x0b, 0x0b, 0x05, 0x20, 0x03, 0x41, 0x0e, 0x49,
  0x04, 0x7f, 0x20, 0x03, 0x41, 0x0d, 0x49, 0x04, 0x7f, 0x41, 0x80, 0x9c, 0x08, 0x05, 0x41, 0x80,
  0x86, 0x10, 0x0b, 0x05, 0x20, 0x03, 0x41, 0x0f, 0x49, 0x04, 0x7f, 0x41, 0x80, 0x86, 0x04, 0x05,
  0x41, 0x80, 0x88, 0x20, 0x0b, 0x0b, 0x0b, 0x0b, 0x21, 0x07, 0x20, 0x04, 0x41, 0x08, 0x49, 0x04,
  0x7f, 0x20, 0x04, 0x41, 0x04, 0x49, 0x04, 0x7f, 0x20, 0x04, 0x41, 0x02, 0x49, 0x04, 0x7f, 0x20,
  0x04, 0x41, 0x01, 0x49, 0x04, 0x7f, 0x20, 0x07, 0x05, 0x20, 0x07, 0x41, 0x81, 0x82, 0x04, 0x6a,
  0x41, 0x8f, 0x9e, 0x3c, 0x71, 0x0b, 0x05, 0x20, 0x04, 0x41, 0x03, 0x49, 0x04, 0x7f, 0x20, 0x07,
  0x41, 0x8f, 0x9e, 0x3c, 0x6a, 0x41, 0x8f, 0x9e, 0x3c, 0x71, 0x05, 0x20, 0x07, 0x41, 0x8f, 0x9e,
  0x3c, 0x73, 0x0b, 0x0b, 0x05, 0x20, 0x04, 0x41, 0x06, 0x49, 0x04, 0x7f, 0x20, 0x04, 0x41, 0x05,
  0x49, 0x04, 0x7f, 0x20, 0x07, 0x41, 0x8f, 0x9e, 0x3c, 0x73, 0x41, 0x81, 0x82, 0x04, 0x6a, 0x41,
  0x8f, 0x9e, 0x3c, 0x71, 0x05, 0x20, 0x07, 0x41, 0x81, 0x82, 0x04, 0x73, 0x0b, 0x05, 0x20, 0x04,
  0x41, 0x07, 0x49, 0x04, 0x7f, 0x20, 0x07, 0x41, 0x88, 0x90, 0x20, 0x73, 0x05, 0x20, 0x07, 0x41,
  0x83, 0x86, 0x0c, 0x73, 0x0b, 0x0b, 0x0b, 0x05, 0x20, 0x04, 0x41, 0x0c, 0x49, 0x04, 0x7f, 0x20,
  0x04, 0x41, 0x0a, 0x49, 0x04, 0x7f, 0x20, 0x04, 0x41, 0x09, 0x49, 0x04, 0x7f, 0x20, 0x07, 0x41,
  0x8c, 0x98, 0x30, 0x73, 0x05, 0x20, 0x07, 0x41, 0x01, 0x74, 0x20, 0x07, 0x41, 0x03, 0x76, 0x72,
  0x41, 0x8f, 0x9e, 0x3c, 0x71, 0x0b, 0x05, 0x20, 0x04, 0x41, 0x0b, 0x49, 0x04, 0x7f, 0x20, 0x07,
  0x41, 0x01, 0x76, 0x20, 0x07, 0x41, 0x03, 0x74, 0x72, 0x41, 0x8f, 0x9e, 0x3c, 0x71, 0x05, 0x20,
  0x07, 0x41, 0x02, 0x74, 0x20, 0x07, 0x41, 0x02, 0x76, 0x72, 0x41, 0x8f, 0x9e, 0x3c, 0x71, 0x0b,
  0x0b, 0x05, 0x20, 0x04, 0x41, 0x0e, 0x49, 0x04, 0x7f, 0x20, 0x04, 0x41, 0x0d, 0x49, 0x04, 0x7f,
  0x20, 0x07, 0x41, 0x01, 0x74, 0x41, 0x8f, 0x9e, 0x3c, 0x71, 0x05, 0x20, 0x07, 0x41, 0x01, 0x76,
  0x41, 0x87, 0x8e, 0x1c, 0x71, 0x0b, 0x05, 0x20, 0x04, 0x41, 0x0f, 0x49, 0x04, 0x7f, 0x20, 0x07,
  0x41, 0x83, 0x86, 0x0c, 0x71, 0x05, 0x20, 0x07, 0x41, 0x8c, 0x98, 0x30, 0x71, 0x0b, 0x0b, 0x0b,
  0x0b, 0x21, 0x07, 0x20, 0x09, 0x04, 0x40, 0x20, 0x07, 0x20, 0x08, 0x73, 0x41, 0x0f, 0x71, 0x04,
  0x40, 0x41, 0x00, 0x0f, 0x0b, 0x20, 0x07, 0x20, 0x08, 0x46, 0x0f, 0x05, 0x20, 0x07, 0x21, 0x08,
  0x20, 0x05, 0x21, 0x03, 0x20, 0x06, 0x21, 0x04, 0x41, 0x01, 0x21, 0x09, 0x0c, 0x01, 0x0b, 0x0b,
  0x0b, 0x41, 0x00, 0x0b
]

-- ============================================================================
-- PR-10 Internal Proof Infrastructure (Kernel-Verified Decode + Symbolic Exec)
-- ============================================================================

namespace Internal

private theorem lt_of_len_eq {α : Type} {l : List α} {i n : Nat} (hlen : l.length = n) (hlt : i < n) :
    i < l.length := hlen ▸ hlt

private theorem list_length_append_eq {α : Type} {l1 l2 : List α} {n1 n2 : Nat}
    (h1 : l1.length = n1) (h2 : l2.length = n2) :
    (l1 ++ l2).length = n1 + n2 := by
  rw [List.length_append, h1, h2]

private theorem list_get_append_left {α : Type} {l1 l2 : List α} {i n1 : Nat} {x : α}
    (hlen : l1.length = n1) (hlt : i < n1)
    (h1 : l1[i]'(hlen ▸ hlt) = x)
    (hlt' : i < (l1 ++ l2).length) :
    (l1 ++ l2)[i]'hlt' = x := by
  rw [List.getElem_append_left (hlen ▸ hlt)]
  exact h1

private theorem list_get_append_right {α : Type} {l1 l2 : List α} {i n1 : Nat} {x : α}
    (hlen : l1.length = n1) (hle : n1 ≤ i)
    (hlt2 : i - n1 < l2.length)
    (h2 : l2[i - n1]'hlt2 = x)
    (hlt' : i < (l1 ++ l2).length) :
    (l1 ++ l2)[i]'hlt' = x := by
  have hge : l1.length ≤ i := hlen ▸ hle
  rw [List.getElem_append_right hge]
  simpa [hlen] using h2

private theorem array_getElem?_mk_eq_some {α : Type} {l : List α} {i n : Nat} {x : α}
    (hlen : l.length = n) (hlt : i < n) (hget : l[i]'(hlen ▸ hlt) = x) :
    (Array.mk l)[i]? = some x := by
  have hlt' : i < (Array.mk l).size := by change i < l.length; rw [hlen]; exact hlt
  rw [Array.getElem?_eq_getElem hlt']
  exact congrArg some hget

private theorem byteArray_extract_eq (bs : ByteArray) (b e : Nat) :
    bs.extract b e = ByteArray.mk (Array.mk (bs.data.toList.extract b (b + (e - b)))) := by
  apply ByteArray.ext
  apply Array.ext_iff.mpr
  simp [ByteArray.extract, ByteArray.copySlice]
  omega

private theorem list_extract_prefix {α : Type} (p q : List α) (b e : Nat) (he : e ≤ p.length) :
    (p ++ q).extract b e = p.extract b e := by
  simp only [List.extract_eq_take_drop, List.drop_append]
  have h2 : e - b ≤ (p.drop b).length := by simp; omega
  rw [List.take_append_of_le_length h2]

private theorem list_extract_suffix {α : Type} (p q : List α) :
    (p ++ q).extract p.length (p.length + q.length) = q := by
  simp

private def singleCheckPrefix (b32 b33 b35 b36 : UInt8) : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
   0x01, 0x06, 0x01, 0x60, 0x01, 0x7f, 0x01, 0x7f,
   0x03, 0x02, 0x01, 0x00,
   0x07, 0x09, 0x01, 0x05, 0x63, 0x68, 0x65, 0x63, 0x6b, 0x00, 0x00,
   0x0a, b32, b33, 0x01, b35, b36]

private theorem singleCheckPrefix_len (b32 b33 b35 b36 : UInt8) :
    (singleCheckPrefix b32 b33 b35 b36).length = 37 := rfl

private theorem byteArray_mk_size (l : List UInt8) : (ByteArray.mk (Array.mk l)).size = l.length := rfl

private theorem byteArray_mk_get (l : List UInt8) (i : Nat) (h : i < (ByteArray.mk (Array.mk l)).size) :
    (ByteArray.mk (Array.mk l))[i]'h = l[i]'h := rfl

private theorem singleCheck_extract_34 (b32 b33 b35 b36 : UInt8) (bodyL : List UInt8) (n : Nat)
    (hn : bodyL.length = n) :
    (ByteArray.mk (Array.mk (singleCheckPrefix b32 b33 b35 b36 ++ bodyL))).extract 34 (34 + (n + 3)) =
    ByteArray.mk (Array.mk ([0x01, b35, b36] ++ bodyL)) := by
  subst hn
  rw [byteArray_extract_eq]
  congr 1; congr 1
  have h1 : singleCheckPrefix b32 b33 b35 b36 ++ bodyL =
      (singleCheckPrefix b32 b33 b35 b36).take 34 ++ ([0x01, b35, b36] ++ bodyL) := rfl
  have hlen : ((singleCheckPrefix b32 b33 b35 b36).take 34).length = 34 := rfl
  have hlen2 : ([0x01, b35, b36] ++ bodyL).length = bodyL.length + 3 := by simp
  rw [h1]
  have he : 34 + (34 + (bodyL.length + 3) - 34) = 34 + (bodyL.length + 3) := by omega
  rw [he, ← hlen, ← hlen2]
  exact list_extract_suffix _ _

private theorem singleCheck_extract_body (b35 b36 : UInt8) (bodyL : List UInt8) (n e : Nat)
    (hn : bodyL.length = n) (he : e = 3 + n) :
    (ByteArray.mk (Array.mk (0x01 :: b35 :: b36 :: bodyL))).extract 3 e =
    ByteArray.mk (Array.mk bodyL) := by
  subst he; subst hn
  rw [byteArray_extract_eq]
  congr 1; congr 1
  change ([0x01, b35, b36] ++ bodyL).extract 3 (3 + (3 + bodyL.length - 3)) = bodyL
  have hlen : ([0x01, b35, b36] : List UInt8).length = 3 := rfl
  have he : 3 + (3 + bodyL.length - 3) = 3 + bodyL.length := by omega
  rw [he, ← hlen]
  exact list_extract_suffix _ _

private theorem singleCheck_extract_hdr (b32 b33 b35 b36 : UInt8) (bodyL : List UInt8) (b e : Nat)
    (hbe : b ≤ e) (he : e ≤ 37) :
    (ByteArray.mk (Array.mk (singleCheckPrefix b32 b33 b35 b36 ++ bodyL))).extract b e =
    ByteArray.mk (Array.mk ((singleCheckPrefix b32 b33 b35 b36).extract b (b + (e - b)))) := by
  rw [byteArray_extract_eq]
  congr 1; congr 1
  apply list_extract_prefix
  simp [singleCheckPrefix_len]; omega

private theorem singleCheck_get_hdr (b32 b33 b35 b36 : UInt8) (bodyL : List UInt8) (i : Nat) (hi : i < 37)
    (hlt : i < (singleCheckPrefix b32 b33 b35 b36 ++ bodyL).length) :
    (singleCheckPrefix b32 b33 b35 b36 ++ bodyL)[i]'hlt =
      (singleCheckPrefix b32 b33 b35 b36)[i]'(by simp [singleCheckPrefix_len]; exact hi) :=
  List.getElem_append_left (by simp [singleCheckPrefix_len]; exact hi)

private theorem singleCheck_ext_sec1 (b32 b33 b35 b36 : UInt8) (bodyL : List UInt8) :
    (ByteArray.mk (Array.mk (singleCheckPrefix b32 b33 b35 b36 ++ bodyL))).extract 10 16 =
    ByteArray.mk #[0x01, 0x60, 0x01, 0x7f, 0x01, 0x7f] := by
  rw [singleCheck_extract_hdr _ _ _ _ _ 10 16 (by decide) (by decide)]; rfl

private theorem singleCheck_ext_sec3 (b32 b33 b35 b36 : UInt8) (bodyL : List UInt8) :
    (ByteArray.mk (Array.mk (singleCheckPrefix b32 b33 b35 b36 ++ bodyL))).extract 18 20 =
    ByteArray.mk #[0x01, 0x00] := by
  rw [singleCheck_extract_hdr _ _ _ _ _ 18 20 (by decide) (by decide)]; rfl

private theorem singleCheck_ext_sec7 (b32 b33 b35 b36 : UInt8) (bodyL : List UInt8) :
    (ByteArray.mk (Array.mk (singleCheckPrefix b32 b33 b35 b36 ++ bodyL))).extract 22 31 =
    ByteArray.mk #[0x01, 0x05, 0x63, 0x68, 0x65, 0x63, 0x6b, 0x00, 0x00] := by
  rw [singleCheck_extract_hdr _ _ _ _ _ 22 31 (by decide) (by decide)]; rfl

private theorem singleCheck_ext_sec10 (b32 b33 b35 b36 : UInt8) (bodyL : List UInt8) (n e : Nat)
    (hn : bodyL.length = n) (he : e = 34 + (n + 3)) :
    (ByteArray.mk (Array.mk (singleCheckPrefix b32 b33 b35 b36 ++ bodyL))).extract 34 e =
    ByteArray.mk (Array.mk ([0x01, b35, b36] ++ bodyL)) := by
  subst he; exact singleCheck_extract_34 b32 b33 b35 b36 bodyL n hn

private theorem check_name_utf8 :
    String.fromUTF8? (({ data := #[1, 5, 99, 104, 101, 99, 107, 0, 0] } : ByteArray).extract 2 7) = some "check" := rfl

-- Entry decoding and bit-unpacking lemmas
private def reconstructLe32 (w : UInt32) : UInt32 :=
  (w &&& 0xff).toUInt8.toUInt32 |||
  (((w >>> 8) &&& 0xff).toUInt8.toUInt32 <<< 8) |||
  (((w >>> 16) &&& 0xff).toUInt8.toUInt32 <<< 16) |||
  (((w >>> 24) &&& 0xff).toUInt8.toUInt32 <<< 24)

private theorem uint32_toUInt8_toUInt32_getLsbD (v : UInt32) (i : Nat) (hi : i < 32) :
    v.toUInt8.toUInt32.toBitVec.getLsbD i = if i < 8 then v.toBitVec.getLsbD i else false := by
  have h1 : v.toUInt8.toUInt32.toBitVec = (v.toBitVec.setWidth 8).setWidth 32 := rfl
  rw [h1]
  by_cases h8 : i < 8 <;> simp [hi, h8]

private theorem uint32_255_getLsbD (i : Nat) (hi : i < 32) :
    (0xff : UInt32).toBitVec.getLsbD i = decide (i < 8) := by
  have : (0xff : UInt32) = UInt32.ofNat 255 := rfl
  rw [this, uint32_ofNat_getLsbD 255 i hi]
  by_cases h8 : i < 8
  · simp [h8]; match i, h8 with | 0,_|1,_|2,_|3,_|4,_|5,_|6,_|7,_ => rfl
  · simp [h8]; exact nat_testBit_zero_of_lt (Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))

private theorem reconstructLe32_eq (w : UInt32) : reconstructLe32 w = w := by
  apply uint32_eq_of_getLsbD; intro i hi
  have h8e : (8 : UInt32) = UInt32.ofNat 8 := rfl
  have h16e : (16 : UInt32) = UInt32.ofNat 16 := rfl
  have h24e : (24 : UInt32) = UInt32.ofNat 24 := rfl
  have h255b : ∀ j, j < 32 → (0xff : UInt32).toBitVec.getLsbD j = decide (j < 8) := uint32_255_getLsbD
  have h255c : ∀ j, j < 32 → (255#32 : BitVec 32).getLsbD j = decide (j < 8) := h255b
  simp only [reconstructLe32, h8e, h16e, h24e, UInt32.toBitVec_or, BitVec.getLsbD_or,
    uint32_shl_getLsbD _ 8 (by decide) i hi,
    uint32_shl_getLsbD _ 16 (by decide) i hi,
    uint32_shl_getLsbD _ 24 (by decide) i hi,
    uint32_toUInt8_toUInt32_getLsbD _ i hi]
  by_cases h8 : i < 8
  · have h16 : i < 16 := by omega
    have h24 : i < 24 := by omega
    simp [h8, h16, h24, UInt32.toBitVec_and, BitVec.getLsbD_and, h255c i hi]
  · by_cases h16 : i < 16
    · have h24 : i < 24 := by omega
      rw [uint32_toUInt8_toUInt32_getLsbD _ (i - 8) (by omega)]
      simp only [h8, h16, h24, ↓reduceIte, show i - 8 < 8 by omega,
        UInt32.toBitVec_and, BitVec.getLsbD_and, h255b (i - 8) (by omega),
        uint32_shr_getLsbD w 8 (by decide) (i - 8) (by omega), show i - 8 + 8 = i by omega]
      simp
    · by_cases h24 : i < 24
      · rw [uint32_toUInt8_toUInt32_getLsbD _ (i - 8) (by omega),
            uint32_toUInt8_toUInt32_getLsbD _ (i - 16) (by omega)]
        simp only [h8, h16, h24, ↓reduceIte, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega,
          UInt32.toBitVec_and, BitVec.getLsbD_and, h255b (i - 16) (by omega),
          uint32_shr_getLsbD w 16 (by decide) (i - 16) (by omega), show i - 16 + 16 = i by omega]
        simp
      · rw [uint32_toUInt8_toUInt32_getLsbD _ (i - 8) (by omega),
            uint32_toUInt8_toUInt32_getLsbD _ (i - 16) (by omega),
            uint32_toUInt8_toUInt32_getLsbD _ (i - 24) (by omega)]
        simp only [h8, h16, h24, ↓reduceIte, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
          show i - 24 < 8 by omega,
          UInt32.toBitVec_and, BitVec.getLsbD_and, h255b (i - 24) (by omega),
          uint32_shr_getLsbD w 24 (by decide) (i - 24) (by omega), show i - 24 + 24 = i by omega]
        simp

private theorem evalNarrowBytes_singleCheck (ops : Array NarrowOp) (localCnt : Nat) (w : UInt32) (fuel : Nat) :
    evalNarrowBytes {
      types := #[{ paramCount := 1, hasResult := true }]
      funcs := #[{ typeIdx := 0, paramCount := 1, hasResult := true, localCount := localCnt, ops := ops }]
      exports := #[{ name := "check", kind := .func, index := 0 }]
    } (leBytes32 w) fuel =
    runSteps ops true fuel
      { pc := 0, stack := [], locals := #[w] ++ Array.replicate localCnt 0,
        labels := [Label.mkBlock ops.size 0 true] } 0 := by
  have h : prepareEntry {
      types := #[{ paramCount := 1, hasResult := true }]
      funcs := #[{ typeIdx := 0, paramCount := 1, hasResult := true, localCount := localCnt, ops := ops }]
      exports := #[{ name := "check", kind := .func, index := 0 }]
    } (leBytes32 w) =
    .ok ({ typeIdx := 0, paramCount := 1, hasResult := true, localCount := localCnt, ops := ops },
         { pc := 0, stack := [], locals := #[reconstructLe32 w] ++ Array.replicate localCnt 0,
           labels := [Label.mkBlock ops.size 0 true] }) := rfl
  simp only [evalNarrowBytes, h, reconstructLe32_eq w]

private def packProg8 (p : Prog2) : UInt32 := p.op0.toCode ||| (p.op1.toCode <<< 4)

private theorem op4_toCode_getLsbD_ge4 (op : Op4) (i : Nat) (h4 : 4 ≤ i) (hi : i < 32) :
    op.toCode.toBitVec.getLsbD i = false := by
  have hlt : op.toCode.toNat < 16 := by cases op <;> decide
  have hnat : op.toCode = UInt32.ofNat op.toCode.toNat := by simp
  rw [hnat, uint32_ofNat_getLsbD _ i hi]
  exact nat_testBit_zero_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) h4))

private theorem packProg8_getLsbD (p : Prog2) (i : Nat) (hi : i < 32) :
    (packProg8 p).toBitVec.getLsbD i =
      if i < 4 then p.op0.toCode.toBitVec.getLsbD i
      else if i < 8 then p.op1.toCode.toBitVec.getLsbD (i - 4)
      else false := by
  have h4e : (4 : UInt32) = UInt32.ofNat 4 := rfl
  simp only [packProg8, h4e, UInt32.toBitVec_or, BitVec.getLsbD_or,
    uint32_shl_getLsbD _ 4 (by decide) i hi]
  by_cases h4 : i < 4
  · simp [h4]
  · by_cases h8 : i < 8
    · rw [op4_toCode_getLsbD_ge4 p.op0 i (by omega) hi]; simp [h4, h8]
    · rw [op4_toCode_getLsbD_ge4 p.op0 i (by omega) hi, op4_toCode_getLsbD_ge4 p.op1 (i - 4) (by omega) (by omega)]
      simp [h4, h8]

private theorem packPairWord_and_255 (p q : Prog2) (x : Fin 16) :
    packPairWord p q x &&& 255 = packProg8 p := by
  apply uint32_eq_of_getLsbD; intro i hi
  have h4e : (4 : UInt32) = UInt32.ofNat 4 := rfl
  have h8e : (8 : UInt32) = UInt32.ofNat 8 := rfl
  have h12e : (12 : UInt32) = UInt32.ofNat 12 := rfl
  have h16e : (16 : UInt32) = UInt32.ofNat 16 := rfl
  simp only [packPairWord, packPair16, h4e, h8e, h12e, h16e,
    UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or,
    uint32_255_getLsbD i hi,
    uint32_shl_getLsbD _ 4 (by decide) i hi,
    uint32_shl_getLsbD _ 8 (by decide) i hi,
    uint32_shl_getLsbD _ 12 (by decide) i hi,
    uint32_shl_getLsbD _ 16 (by decide) i hi,
    packProg8_getLsbD p i hi]
  by_cases h4 : i < 4
  · have h8 : i < 8 := by omega
    have h12 : i < 12 := by omega
    have h16 : i < 16 := by omega
    simp [h4, h8, h12, h16]
  · by_cases h8 : i < 8
    · have h12 : i < 12 := by omega
      have h16 : i < 16 := by omega
      rw [op4_toCode_getLsbD_ge4 p.op0 i (by omega) hi]
      simp [h4, h8, h12, h16]
    · simp [h4, h8]

private theorem packPairWord_shr8_and_255 (p q : Prog2) (x : Fin 16) :
    (packPairWord p q x >>> 8) &&& 255 = packProg8 q := by
  apply uint32_eq_of_getLsbD; intro i hi
  have h4e : (4 : UInt32) = UInt32.ofNat 4 := rfl
  have h8e : (8 : UInt32) = UInt32.ofNat 8 := rfl
  have h12e : (12 : UInt32) = UInt32.ofNat 12 := rfl
  have h16e : (16 : UInt32) = UInt32.ofNat 16 := rfl
  simp only [h8e, UInt32.toBitVec_and, BitVec.getLsbD_and, uint32_255_getLsbD i hi,
    uint32_shr_getLsbD _ 8 (by decide) i hi, packProg8_getLsbD q i hi]
  by_cases h8 : i < 8
  · have hi8 : i + 8 < 32 := by omega
    simp only [packPairWord, packPair16, h4e, h8e, h12e, h16e,
      UInt32.toBitVec_or, BitVec.getLsbD_or,
      uint32_shl_getLsbD _ 4 (by decide) (i + 8) hi8,
      uint32_shl_getLsbD _ 8 (by decide) (i + 8) hi8,
      uint32_shl_getLsbD _ 12 (by decide) (i + 8) hi8,
      uint32_shl_getLsbD _ 16 (by decide) (i + 8) hi8]
    rw [op4_toCode_getLsbD_ge4 p.op0 (i + 8) (by omega) hi8,
        op4_toCode_getLsbD_ge4 p.op1 (i + 8 - 4) (by omega) (by omega)]
    by_cases h4 : i < 4
    · simp [h4, h8, show ¬(i + 8 < 4) by omega, show ¬(i + 8 < 8) by omega,
            show i + 8 < 12 by omega, show i + 8 < 16 by omega, show i + 8 - 8 = i by omega]
    · rw [op4_toCode_getLsbD_ge4 q.op0 (i + 8 - 8) (by omega) (by omega)]
      simp [h4, h8, show ¬(i + 8 < 4) by omega, show ¬(i + 8 < 8) by omega,
            show ¬(i + 8 < 12) by omega, show i + 8 < 16 by omega, show i + 8 - 12 = i - 4 by omega]
  · have h4 : ¬(i < 4) := by omega
    simp [h4, h8]

private theorem packProg8_and_15 (p : Prog2) : packProg8 p &&& 15 = p.op0.toCode := by
  apply uint32_eq_of_getLsbD; intro i hi
  have h15 : (15 : UInt32) = UInt32.ofNat 15 := rfl
  simp only [h15, UInt32.toBitVec_and, BitVec.getLsbD_and,
    uint32_ofNat_getLsbD 15 i hi, packProg8_getLsbD p i hi]
  by_cases h4 : i < 4
  · have ht : (15 : Nat).testBit i = true := by match i, h4 with | 0,_|1,_|2,_|3,_ => rfl
    simp [h4, ht]
  · have hf : (15 : Nat).testBit i = false :=
      nat_testBit_zero_of_lt (Nat.lt_of_lt_of_le (by decide : 15 < 2 ^ 4) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ i)))
    rw [op4_toCode_getLsbD_ge4 p.op0 i (by omega) hi]; simp [h4, hf]

private theorem packProg8_shr4 (p : Prog2) : packProg8 p >>> 4 = p.op1.toCode := by
  apply uint32_eq_of_getLsbD; intro i hi
  have h4e : (4 : UInt32) = UInt32.ofNat 4 := rfl
  rw [h4e, uint32_shr_getLsbD _ 4 (by decide) i hi]
  by_cases h4 : i < 4
  · rw [packProg8_getLsbD p (i + 4) (by omega)]
    simp [show ¬(i + 4 < 4) by omega, show i + 4 < 8 by omega, show i + 4 - 4 = i by omega]
  · rw [op4_toCode_getLsbD_ge4 p.op1 i (by omega) hi]
    by_cases hi4 : i + 4 < 32
    · rw [packProg8_getLsbD p (i + 4) hi4]; simp [show ¬(i + 4 < 4) by omega, show ¬(i + 4 < 8) by omega]
    · simp only [BitVec.getLsbD]
      exact nat_testBit_zero_of_lt
        (Nat.lt_of_lt_of_le (BitVec.isLt (packProg8 p).toBitVec)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i + 4)))

private theorem op4_toCode_inj {a b : Op4} (h : a.toCode = b.toCode) : a = b := by
  revert h; cases a <;> cases b <;> decide

private theorem packProg8_eq_iff (p q : Prog2) : packProg8 p = packProg8 q ↔ p = q := by
  constructor
  · intro h
    have h0 : p.op0.toCode = q.op0.toCode := by rw [← packProg8_and_15 p, ← packProg8_and_15 q, h]
    have h1 : p.op1.toCode = q.op1.toCode := by rw [← packProg8_shr4 p, ← packProg8_shr4 q, h]
    rcases p with ⟨p0, p1⟩; rcases q with ⟨q0, q1⟩
    simp only at h0 h1
    rw [op4_toCode_inj h0, op4_toCode_inj h1]
  · rintro rfl; rfl

-- Small-step symbolic execution relations & O(1) instruction step lemmas
private inductive StepsTo (ops : Array NarrowOp) : Nat → VmState → VmState → Prop where
  | refl (st : VmState) : StepsTo ops 0 st st
  | step {k : Nat} {st st1 st2 : VmState}
      (h : stepOne ops true st = .cont st1) (hrest : StepsTo ops k st1 st2) :
      StepsTo ops (k + 1) st st2

private inductive HaltsWith (ops : Array NarrowOp) : Nat → VmState → VmOutcome → Prop where
  | done {st : VmState} {out : VmOutcome} (h : stepOne ops true st = .done out) :
      HaltsWith ops 1 st out
  | step {k : Nat} {st st1 : VmState} {out : VmOutcome}
      (h : stepOne ops true st = .cont st1) (hrest : HaltsWith ops k st1 out) :
      HaltsWith ops (k + 1) st out

private theorem StepsTo.trans {ops : Array NarrowOp} {k1 k2 : Nat} {s1 s2 s3 : VmState}
    (h1 : StepsTo ops k1 s1 s2) (h2 : StepsTo ops k2 s2 s3) : StepsTo ops (k1 + k2) s1 s3 := by
  induction h1 with
  | refl _ => simpa using h2
  | step h _ ih => rw [Nat.succ_add]; exact .step h (ih h2)

private theorem StepsTo.halts {ops : Array NarrowOp} {k1 k2 : Nat} {s1 s2 : VmState} {out : VmOutcome}
    (h1 : StepsTo ops k1 s1 s2) (h2 : HaltsWith ops k2 s2 out) : HaltsWith ops (k1 + k2) s1 out := by
  induction h1 with
  | refl _ => simpa using h2
  | step h _ ih => rw [Nat.succ_add]; exact .step h (ih h2)

private theorem HaltsWith.runSteps_outcome {ops : Array NarrowOp} {k : Nat} {st : VmState} {out : VmOutcome}
    (h : HaltsWith ops k st out) : ∀ fuel used, k ≤ fuel → (runSteps ops true fuel st used).outcome = out := by
  induction h with
  | done hd =>
    intro fuel used hle
    cases fuel with
    | zero => omega
    | succ f => simp [runSteps, hd]
  | step hs _ ih =>
    intro fuel used hle
    cases fuel with
    | zero => omega
    | succ f => simp [runSteps, hs]; exact ih f (used + 1) (by omega)

private def StepsLe (ops : Array NarrowOp) (bound : Nat) (st st' : VmState) : Prop :=
  ∃ k, k ≤ bound ∧ StepsTo ops k st st'

private def HaltsLe (ops : Array NarrowOp) (bound : Nat) (st : VmState) (out : VmOutcome) : Prop :=
  ∃ k, k ≤ bound ∧ HaltsWith ops k st out

private theorem StepsLe.of_step {ops : Array NarrowOp} {st st' : VmState}
    (h : stepOne ops true st = .cont st') : StepsLe ops 1 st st' :=
  ⟨1, Nat.le_refl 1, .step h (.refl st')⟩

private theorem StepsLe.of_stepsTo {ops : Array NarrowOp} {k bound : Nat} {s1 s2 : VmState}
    (h : StepsTo ops k s1 s2) (hle : k ≤ bound) : StepsLe ops bound s1 s2 := ⟨k, hle, h⟩

private theorem HaltsLe.of_haltsWith {ops : Array NarrowOp} {k bound : Nat} {s : VmState} {out : VmOutcome}
    (h : HaltsWith ops k s out) (hle : k ≤ bound) : HaltsLe ops bound s out := ⟨k, hle, h⟩

private theorem StepsLe.trans {ops : Array NarrowOp} {b1 b2 : Nat} {s1 s2 s3 : VmState}
    (h1 : StepsLe ops b1 s1 s2) (h2 : StepsLe ops b2 s2 s3) : StepsLe ops (b1 + b2) s1 s3 := by
  rcases h1 with ⟨k1, hk1, t1⟩; rcases h2 with ⟨k2, hk2, t2⟩
  exact ⟨k1 + k2, by omega, t1.trans t2⟩

private theorem StepsLe.then_step {ops : Array NarrowOp} {b : Nat} {s1 s2 s3 : VmState}
    (h1 : StepsLe ops b s1 s2) (h2 : stepOne ops true s2 = .cont s3) : StepsLe ops (b + 1) s1 s3 :=
  h1.trans (StepsLe.of_step h2)

private theorem StepsLe.halts {ops : Array NarrowOp} {b1 b2 : Nat} {s1 s2 : VmState} {out : VmOutcome}
    (h1 : StepsLe ops b1 s1 s2) (h2 : HaltsLe ops b2 s2 out) : HaltsLe ops (b1 + b2) s1 out := by
  rcases h1 with ⟨k1, hk1, t1⟩; rcases h2 with ⟨k2, hk2, t2⟩
  exact ⟨k1 + k2, by omega, t1.halts t2⟩

private theorem StepsLe.weaken {ops : Array NarrowOp} {b1 b2 : Nat} {s1 s2 : VmState}
    (h : StepsLe ops b1 s1 s2) (hle : b1 ≤ b2) : StepsLe ops b2 s1 s2 := by
  rcases h with ⟨k, hk, t⟩; exact ⟨k, by omega, t⟩

private theorem HaltsLe.weaken {ops : Array NarrowOp} {b1 b2 : Nat} {s : VmState} {out : VmOutcome}
    (h : HaltsLe ops b1 s out) (hle : b1 ≤ b2) : HaltsLe ops b2 s out := by
  rcases h with ⟨k, hk, t⟩; exact ⟨k, by omega, t⟩

private theorem HaltsLe.runSteps_outcome {ops : Array NarrowOp} {b fuel : Nat} {st : VmState} {out : VmOutcome}
    (h : HaltsLe ops b st out) (hle : b ≤ fuel) : (runSteps ops true fuel st 0).outcome = out := by
  rcases h with ⟨k, hk, hw⟩; exact hw.runSteps_outcome fuel 0 (by omega)

private theorem stepOne_localGet (ops : Array NarrowOp) (pc idx : Nat) (v : UInt32)
    (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.localGet idx)) (hloc : locs[idx]? = some v) :
    stepOne ops true ⟨pc, stk, locs, lbls⟩ = .cont ⟨pc + 1, v :: stk, locs, lbls⟩ := by
  simp [stepOne, hop, hloc]

private theorem stepOne_localSet (ops : Array NarrowOp) (pc idx : Nat) (v : UInt32)
    (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.localSet idx)) (hlt : idx < locs.size) :
    stepOne ops true ⟨pc, v :: stk, locs, lbls⟩ = .cont ⟨pc + 1, stk, locs.set! idx v, lbls⟩ := by
  simp [stepOne, hop, hlt]

private theorem stepOne_localTee (ops : Array NarrowOp) (pc idx : Nat) (v : UInt32)
    (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.localTee idx)) (hlt : idx < locs.size) :
    stepOne ops true ⟨pc, v :: stk, locs, lbls⟩ = .cont ⟨pc + 1, v :: stk, locs.set! idx v, lbls⟩ := by
  simp [stepOne, hop, hlt]

private theorem stepOne_i32Const (ops : Array NarrowOp) (pc : Nat) (v : UInt32)
    (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.i32Const v)) :
    stepOne ops true ⟨pc, stk, locs, lbls⟩ = .cont ⟨pc + 1, v :: stk, locs, lbls⟩ := by
  simp [stepOne, hop]

private theorem stepOne_alu_add (ops : Array NarrowOp) (pc : Nat) (a b : UInt32)
    (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.alu .i32Add)) :
    stepOne ops true ⟨pc, b :: a :: stk, locs, lbls⟩ = .cont ⟨pc + 1, (a + b) :: stk, locs, lbls⟩ := by
  simp [stepOne, hop, SymbolicAluOp.eval]

private theorem stepOne_alu_and (ops : Array NarrowOp) (pc : Nat) (a b : UInt32)
    (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.alu .i32And)) :
    stepOne ops true ⟨pc, b :: a :: stk, locs, lbls⟩ = .cont ⟨pc + 1, (a &&& b) :: stk, locs, lbls⟩ := by
  simp [stepOne, hop, SymbolicAluOp.eval]

private theorem stepOne_alu_or (ops : Array NarrowOp) (pc : Nat) (a b : UInt32)
    (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.alu .i32Or)) :
    stepOne ops true ⟨pc, b :: a :: stk, locs, lbls⟩ = .cont ⟨pc + 1, (a ||| b) :: stk, locs, lbls⟩ := by
  simp [stepOne, hop, SymbolicAluOp.eval]

private theorem stepOne_alu_xor (ops : Array NarrowOp) (pc : Nat) (a b : UInt32)
    (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.alu .i32Xor)) :
    stepOne ops true ⟨pc, b :: a :: stk, locs, lbls⟩ = .cont ⟨pc + 1, (a ^^^ b) :: stk, locs, lbls⟩ := by
  simp [stepOne, hop, SymbolicAluOp.eval]

private theorem stepOne_alu_shl (ops : Array NarrowOp) (pc : Nat) (a b : UInt32)
    (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.alu .i32Shl)) :
    stepOne ops true ⟨pc, b :: a :: stk, locs, lbls⟩ = .cont ⟨pc + 1, (a <<< b) :: stk, locs, lbls⟩ := by
  simp [stepOne, hop, SymbolicAluOp.eval]

private theorem stepOne_alu_shrU (ops : Array NarrowOp) (pc : Nat) (a b : UInt32)
    (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.alu .i32ShrU)) :
    stepOne ops true ⟨pc, b :: a :: stk, locs, lbls⟩ = .cont ⟨pc + 1, (a >>> b) :: stk, locs, lbls⟩ := by
  simp [stepOne, hop, SymbolicAluOp.eval]

private theorem stepOne_alu_eq (ops : Array NarrowOp) (pc : Nat) (a b : UInt32)
    (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.alu .i32Eq)) :
    stepOne ops true ⟨pc, b :: a :: stk, locs, lbls⟩ = .cont ⟨pc + 1, (if a == b then 1 else 0) :: stk, locs, lbls⟩ := by
  simp [stepOne, hop, SymbolicAluOp.eval]

private theorem stepOne_alu_ltU (ops : Array NarrowOp) (pc : Nat) (a b : UInt32)
    (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.alu .i32LtU)) :
    stepOne ops true ⟨pc, b :: a :: stk, locs, lbls⟩ = .cont ⟨pc + 1, (if a < b then 1 else 0) :: stk, locs, lbls⟩ := by
  simp [stepOne, hop, SymbolicAluOp.eval]

private theorem stepOne_alu_geU (ops : Array NarrowOp) (pc : Nat) (a b : UInt32)
    (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.alu .i32GeU)) :
    stepOne ops true ⟨pc, b :: a :: stk, locs, lbls⟩ = .cont ⟨pc + 1, (if b ≤ a then 1 else 0) :: stk, locs, lbls⟩ := by
  simp [stepOne, hop, SymbolicAluOp.eval]

private theorem stepOne_alu_eqz (ops : Array NarrowOp) (pc : Nat) (a : UInt32)
    (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.alu .i32Eqz)) :
    stepOne ops true ⟨pc, a :: stk, locs, lbls⟩ = .cont ⟨pc + 1, (if a == 0 then 1 else 0) :: stk, locs, lbls⟩ := by
  simp [stepOne, hop, SymbolicAluOp.eval]

private theorem stepOne_block (ops : Array NarrowOp) (pc endPc : Nat) (res : Bool)
    (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.block endPc res)) :
    stepOne ops true ⟨pc, stk, locs, lbls⟩ =
      .cont ⟨pc + 1, stk, locs, Label.mkBlock (endPc + 1) stk.length res :: lbls⟩ := by
  simp [stepOne, hop]

private theorem stepOne_loop (ops : Array NarrowOp) (pc : Nat) (res : Bool)
    (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.loop res)) :
    stepOne ops true ⟨pc, stk, locs, lbls⟩ =
      .cont ⟨pc + 1, stk, locs, Label.mkLoop (pc + 1) stk.length res :: lbls⟩ := by
  simp [stepOne, hop]

private theorem stepOne_if_some_then (ops : Array NarrowOp) (pc ep endPc : Nat) (res : Bool)
    (cond : UInt32) (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.if_ (some ep) endPc res)) (hc : (cond == 0) = false) :
    stepOne ops true ⟨pc, cond :: stk, locs, lbls⟩ =
      .cont ⟨pc + 1, stk, locs, Label.mkBlock (endPc + 1) stk.length res :: lbls⟩ := by
  simp [stepOne, hop, hc]

private theorem stepOne_if_some_else (ops : Array NarrowOp) (pc ep endPc : Nat) (res : Bool)
    (cond : UInt32) (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.if_ (some ep) endPc res)) (hc : (cond == 0) = true) :
    stepOne ops true ⟨pc, cond :: stk, locs, lbls⟩ =
      .cont ⟨ep + 1, stk, locs, Label.mkBlock (endPc + 1) stk.length res :: lbls⟩ := by
  simp [stepOne, hop, hc]

private theorem stepOne_if_none_then (ops : Array NarrowOp) (pc endPc : Nat) (res : Bool)
    (cond : UInt32) (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.if_ none endPc res)) (hc : cond ≠ 0) :
    stepOne ops true ⟨pc, cond :: stk, locs, lbls⟩ =
      .cont ⟨pc + 1, stk, locs, Label.mkBlock (endPc + 1) stk.length res :: lbls⟩ := by
  simp [stepOne, hop, hc]

private theorem stepOne_if_none_skip (ops : Array NarrowOp) (pc endPc : Nat) (res : Bool)
    (cond : UInt32) (stk : List UInt32) (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.if_ none endPc res)) (hc : cond = 0) :
    stepOne ops true ⟨pc, cond :: stk, locs, lbls⟩ = .cont ⟨endPc + 1, stk, locs, lbls⟩ := by
  simp [stepOne, hop, hc]

private theorem stepOne_else_val0 (ops : Array NarrowOp) (pc endPc ep : Nat) (v : UInt32)
    (locs : Array UInt32) (lbls : List Label)
    (hop : ops[pc]? = some (.else_ endPc)) :
    stepOne ops true ⟨pc, [v], locs, Label.mkBlock ep 0 true :: lbls⟩ = .cont ⟨endPc + 1, [v], locs, lbls⟩ := by
  rw [stepOne, hop]; rfl

private theorem stepOne_end_cont_val0 (ops : Array NarrowOp) (pc ep : Nat) (v : UInt32)
    (locs : Array UInt32) (l1 : Label) (lbls : List Label)
    (hop : ops[pc]? = some .end_) :
    stepOne ops true ⟨pc, [v], locs, Label.mkBlock ep 0 true :: l1 :: lbls⟩ =
      .cont ⟨pc + 1, [v], locs, l1 :: lbls⟩ := by
  rw [stepOne, hop]; rfl

private theorem stepOne_end_cont_void0 (ops : Array NarrowOp) (pc ep : Nat)
    (locs : Array UInt32) (l1 : Label) (lbls : List Label)
    (hop : ops[pc]? = some .end_) :
    stepOne ops true ⟨pc, [], locs, Label.mkBlock ep 0 false :: l1 :: lbls⟩ =
      .cont ⟨pc + 1, [], locs, l1 :: lbls⟩ := by
  rw [stepOne, hop]; rfl

private theorem stepOne_end_done_val0 (ops : Array NarrowOp) (pc ep : Nat) (v : UInt32)
    (locs : Array UInt32) (hop : ops[pc]? = some .end_) :
    stepOne ops true ⟨pc, [v], locs, [Label.mkBlock ep 0 true]⟩ = .done (.ok (some v)) := by
  rw [stepOne, hop]; rfl

private theorem stepOne_return_1 (ops : Array NarrowOp) (pc ep : Nat) (v : UInt32)
    (locs : Array UInt32) (l0 : Label) (hop : ops[pc]? = some .return_) :
    stepOne ops true ⟨pc, [v], locs, [l0, Label.mkBlock ep 0 true]⟩ = .done (.ok (some v)) := by
  rw [stepOne, hop]; rfl

private theorem stepOne_return_2 (ops : Array NarrowOp) (pc ep : Nat) (v : UInt32)
    (locs : Array UInt32) (l0 l1 : Label) (hop : ops[pc]? = some .return_) :
    stepOne ops true ⟨pc, [v], locs, [l0, l1, Label.mkBlock ep 0 true]⟩ = .done (.ok (some v)) := by
  rw [stepOne, hop]; rfl

private theorem stepOne_return_3 (ops : Array NarrowOp) (pc ep : Nat) (v : UInt32)
    (locs : Array UInt32) (l0 l1 l2 : Label) (hop : ops[pc]? = some .return_) :
    stepOne ops true ⟨pc, [v], locs, [l0, l1, l2, Label.mkBlock ep 0 true]⟩ = .done (.ok (some v)) := by
  rw [stepOne, hop]; rfl

private theorem stepOne_return_4 (ops : Array NarrowOp) (pc ep : Nat) (v : UInt32)
    (locs : Array UInt32) (l0 l1 l2 l3 : Label) (hop : ops[pc]? = some .return_) :
    stepOne ops true ⟨pc, [v], locs, [l0, l1, l2, l3, Label.mkBlock ep 0 true]⟩ = .done (.ok (some v)) := by
  rw [stepOne, hop]; rfl

private theorem stepOne_br_loop1 (ops : Array NarrowOp) (pc targetPc : Nat)
    (locs : Array UInt32) (l0 : Label) (rest : List Label)
    (hop : ops[pc]? = some (.br 1)) :
    stepOne ops true ⟨pc, [], locs, l0 :: Label.mkLoop targetPc 0 false :: rest⟩ =
      .cont ⟨targetPc, [], locs, Label.mkLoop targetPc 0 false :: rest⟩ := by
  rw [stepOne, hop]; rfl

-- MetaM proof-term builders for decode & symbolic traces (produce pure kernel proof terms)
private instance : Inhabited NarrowOp := ⟨.nop⟩
private instance : Inhabited NarrowFunc :=
  ⟨{ typeIdx := 0, paramCount := 0, hasResult := false, localCount := 0, ops := #[] }⟩

private inductive SimCtrlKind where | func | block | loop | if_ deriving DecidableEq
private structure SimCtrlFrame where
  kind : SimCtrlKind
  opIdx : Nat
  elseIdx : Option Nat
  hasResult : Bool

private inductive ArgReadKind where
  | none
  | blockType (hasRes : Bool)
  | u32 (v : UInt32) (numBytes : Nat)
  | s32 (v : UInt64) (numBytes : Nat)

private inductive OpsDelta where
  | push (op : NarrowOp)
  | patchBlockEnd (opIdx endPc : Nat) (hasRes : Bool)
  | patchIfEnd (opIdx : Nat) (elseIdx : Option Nat) (endPc : Nat) (hasRes : Bool)

private instance : Inhabited OpsDelta := ⟨.push .nop⟩
private instance : Inhabited ArgReadKind := ⟨.none⟩

private def simReadU8 (bs : ByteArray) (pos : Nat) : UInt8 × Nat := (bs[pos]!, pos + 1)
private def simReadU32 (bs : ByteArray) (pos : Nat) : UInt32 × Nat := Id.run do
  let mut p := pos; let mut res : UInt32 := 0; let mut shift : UInt32 := 0
  for _ in [:5] do
    let b := bs[p]!; p := p + 1
    res := res ||| ((b &&& 0x7f).toUInt32 <<< shift)
    if (b &&& 0x80) == 0 then break
    shift := shift + 7
  (res, p)
private def simReadSigned64 (bs : ByteArray) (pos : Nat) : UInt64 × Nat := Id.run do
  let mut p := pos; let mut res : UInt64 := 0; let mut shift : Nat := 0
  for _ in [:5] do
    let b := bs[p]!; p := p + 1
    res := res ||| ((b &&& 0x7f).toUInt64 <<< shift.toUInt64)
    shift := shift + 7
    if (b &&& 0x80) == 0 then
      if shift < 64 && (b &&& 0x40) != 0 then
        res := res ||| ((0xffffffffffffffff : UInt64) <<< shift.toUInt64)
      break
  (res, p)

private def simParseStepFull (bs : ByteArray) (ops : Array NarrowOp) (ctrl : List SimCtrlFrame) (pos : Nat) :
    UInt8 × ArgReadKind × OpsDelta × Array NarrowOp × List SimCtrlFrame × Nat :=
  let (byte, pos1) := simReadU8 bs pos
  match byte with
  | 0x00 => (byte, .none, .push .unreachable, ops.push .unreachable, ctrl, pos1)
  | 0x01 => (byte, .none, .push .nop, ops.push .nop, ctrl, pos1)
  | 0x02 =>
    let (bt, pos2) := simReadU8 bs pos1; let hasRes := bt == 0x7f
    (byte, .blockType hasRes, .push (.block 0 hasRes), ops.push (.block 0 hasRes),
     { kind := .block, opIdx := ops.size, elseIdx := none, hasResult := hasRes } :: ctrl, pos2)
  | 0x03 =>
    let (bt, pos2) := simReadU8 bs pos1; let hasRes := bt == 0x7f
    (byte, .blockType hasRes, .push (.loop hasRes), ops.push (.loop hasRes),
     { kind := .loop, opIdx := ops.size, elseIdx := none, hasResult := hasRes } :: ctrl, pos2)
  | 0x04 =>
    let (bt, pos2) := simReadU8 bs pos1; let hasRes := bt == 0x7f
    (byte, .blockType hasRes, .push (.if_ none 0 hasRes), ops.push (.if_ none 0 hasRes),
     { kind := .if_, opIdx := ops.size, elseIdx := none, hasResult := hasRes } :: ctrl, pos2)
  | 0x05 =>
    match ctrl with
    | top :: rest => (byte, .none, .push (.else_ 0), ops.push (.else_ 0), { top with elseIdx := some ops.size } :: rest, pos1)
    | [] => (byte, .none, .push .nop, ops, ctrl, pos1)
  | 0x0b =>
    match ctrl with
    | frame :: rest =>
      let endPc := ops.size
      match frame.kind with
      | .block =>
        (byte, .none, .patchBlockEnd frame.opIdx endPc frame.hasResult,
         (ops.set! frame.opIdx (.block endPc frame.hasResult)).push .end_, rest, pos1)
      | .if_ =>
        let ops1 := ops.set! frame.opIdx (.if_ frame.elseIdx endPc frame.hasResult)
        let ops2 := match frame.elseIdx with | some ep => ops1.set! ep (.else_ endPc) | none => ops1
        (byte, .none, .patchIfEnd frame.opIdx frame.elseIdx endPc frame.hasResult, ops2.push .end_, rest, pos1)
      | .loop | .func => (byte, .none, .push .end_, ops.push .end_, rest, pos1)
    | [] => (byte, .none, .push .end_, ops, ctrl, pos1)
  | 0x0c => let (d, pos2) := simReadU32 bs pos1; (byte, .u32 d (pos2 - pos1), .push (.br d.toNat), ops.push (.br d.toNat), ctrl, pos2)
  | 0x0d => let (d, pos2) := simReadU32 bs pos1; (byte, .u32 d (pos2 - pos1), .push (.brIf d.toNat), ops.push (.brIf d.toNat), ctrl, pos2)
  | 0x0f => (byte, .none, .push .return_, ops.push .return_, ctrl, pos1)
  | 0x1a => (byte, .none, .push .drop, ops.push .drop, ctrl, pos1)
  | 0x1b => (byte, .none, .push .select, ops.push .select, ctrl, pos1)
  | 0x20 => let (i, pos2) := simReadU32 bs pos1; (byte, .u32 i (pos2 - pos1), .push (.localGet i.toNat), ops.push (.localGet i.toNat), ctrl, pos2)
  | 0x21 => let (i, pos2) := simReadU32 bs pos1; (byte, .u32 i (pos2 - pos1), .push (.localSet i.toNat), ops.push (.localSet i.toNat), ctrl, pos2)
  | 0x22 => let (i, pos2) := simReadU32 bs pos1; (byte, .u32 i (pos2 - pos1), .push (.localTee i.toNat), ops.push (.localTee i.toNat), ctrl, pos2)
  | 0x41 => let (v, pos2) := simReadSigned64 bs pos1; (byte, .s32 v (pos2 - pos1), .push (.i32Const v.toUInt32), ops.push (.i32Const v.toUInt32), ctrl, pos2)
  | other =>
    match SymbolicAluOp.ofOpcodeByte other with
    | some symOp => (byte, .none, .push (.alu symOp), ops.push (.alu symOp), ctrl, pos1)
    | none =>
      match DivRemOp.ofOpcodeByte other with
      | some divOp => (byte, .none, .push (.divRem divOp), ops.push (.divRem divOp), ctrl, pos1)
      | none => (byte, .none, .push .nop, ops, ctrl, pos1)

private inductive ByteTree where
  | leaf (off len : Nat) (bs : List UInt8) (listConst : Lean.Name) (lenThm : Lean.Name)
  | node (off len leftLen : Nat) (l r : ByteTree) (listConst : Lean.Name) (lenThm : Lean.Name)

private inductive OpTree where
  | leaf (off len : Nat) (ops : List NarrowOp) (listConst : Lean.Name) (lenThm : Lean.Name)
  | node (off len leftLen : Nat) (l r : OpTree) (listConst : Lean.Name) (lenThm : Lean.Name)

private structure SymSt where
  pc : Nat
  stack : List Lean.Expr
  locals : Array Lean.Expr
  labels : List Lean.Expr
  stackVal : List (Option UInt32)
  localsVal : Array (Option UInt32)

open Lean Meta Elab Command in
private def intName (s : String) : Name :=
  `Metatheory.EqCheckerSpec.Internal ++ Name.mkSimple s

open Lean Meta Elab Command in
private def findPriv (suffix : String) : MetaM Name := do
  let env ← getEnv
  for (n, _) in env.constants.map₁.toList do
    let s := n.toString
    if s.startsWith "_private.Metatheory.DetWasmRefl." && s.endsWith ("." ++ suffix) then
      return n
  throwError "private decl not found: {suffix}"

open Lean Meta Elab Command in
private def mkU8List (bs : List UInt8) : Expr :=
  let u8 := mkConst ``UInt8
  bs.foldr (fun b acc => mkApp3 (mkConst ``List.cons [0]) u8 (toExpr b) acc) (mkApp (mkConst ``List.nil [0]) u8)

open Lean Meta Elab Command in
private def mkNatLe (a b : Nat) : Expr :=
  mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit a) (mkNatLit b)
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))

open Lean Meta Elab Command in
private def mkNatLt (a b : Nat) : Expr := mkNatLe (a + 1) b

open Lean Meta Elab Command in
private def mkLtLenU8 (listConst : Name) (idx len : Nat) (lenThm : Name) : Expr :=
  mkApp6 (mkConst ``lt_of_len_eq) (mkConst ``UInt8) (mkConst listConst) (mkNatLit idx) (mkNatLit len)
    (mkConst lenThm) (mkNatLt idx len)

open Lean Meta Elab Command in
private partial def buildByteTree (pfx : String) (off : Nat) (bs : List UInt8) : MetaM ByteTree := do
  let u8 := mkConst ``UInt8
  let listTy := mkApp (mkConst ``List [0]) u8
  if bs.length ≤ 16 then
    let cName := intName s!"{pfx}_leaf_{off}"
    addDecl (.defnDecl { name := cName, levelParams := [], type := listTy, value := mkU8List bs, hints := .abbrev, safety := .safe })
    let lenName := intName s!"{pfx}_len_{off}"
    addDecl (.thmDecl { name := lenName, levelParams := [], type := ← mkEq (mkApp2 (mkConst ``List.length [0]) u8 (mkConst cName)) (mkNatLit bs.length), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit bs.length) })
    return .leaf off bs.length bs cName lenName
  else
    let mid := bs.length / 2
    let l ← buildByteTree pfx off (bs.take mid)
    let r ← buildByteTree pfx (off + mid) (bs.drop mid)
    let (lC, lLen) := match l with | .leaf _ _ _ c t | .node _ _ _ _ _ c t => (c, t)
    let (rC, rLen) := match r with | .leaf _ _ _ c t | .node _ _ _ _ _ c t => (c, t)
    let cName := intName s!"{pfx}_node_{off}_{bs.length}"
    addDecl (.defnDecl { name := cName, levelParams := [], type := listTy, value := ← mkAppM ``HAppend.hAppend #[mkConst lC, mkConst rC], hints := .abbrev, safety := .safe })
    let lenName := intName s!"{pfx}_len_{off}_{bs.length}"
    addDecl (.thmDecl { name := lenName, levelParams := [], type := ← mkEq (mkApp2 (mkConst ``List.length [0]) u8 (mkConst cName)) (mkNatLit bs.length), value := ← instantiateMVars (← mkAppM ``list_length_append_eq #[mkConst lLen, mkConst rLen]) })
    return .node off bs.length mid l r cName lenName

open Lean Meta Elab Command in
private partial def proveByteAtFast (t : ByteTree) (idx : Nat) : UInt8 × Expr :=
  match t with
  | .leaf _ _ bs _ _ =>
    let b := bs[idx]!
    (b, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``UInt8) (toExpr b))
  | .node _ len mid l r cName lenName =>
    let (lC, lLen) := match l with | .leaf _ _ _ c t | .node _ _ _ _ _ c t => (c, t)
    let (rC, rLen) := match r with | .leaf _ _ _ c t | .node _ _ _ _ _ c t => (c, t)
    let hltRoot := mkLtLenU8 cName idx len lenName
    if idx < mid then
      let (b, h1) := proveByteAtFast l idx
      (b, mkAppN (mkConst ``list_get_append_left) #[mkConst ``UInt8, mkConst lC, mkConst rC, mkNatLit idx, mkNatLit mid, toExpr b, mkConst lLen, mkNatLt idx mid, h1, hltRoot])
    else
      let (b, h2) := proveByteAtFast r (idx - mid)
      let hlt2 := mkLtLenU8 rC (idx - mid) (len - mid) rLen
      (b, mkAppN (mkConst ``list_get_append_right) #[mkConst ``UInt8, mkConst lC, mkConst rC, mkNatLit idx, mkNatLit mid, toExpr b, mkConst lLen, mkNatLe mid idx, hlt2, h2, hltRoot])

open Lean Meta Elab Command in
private def symOpToExpr : SymbolicAluOp → Expr
  | .i32Add => mkConst ``SymbolicAluOp.i32Add | .i32Sub => mkConst ``SymbolicAluOp.i32Sub
  | .i32Mul => mkConst ``SymbolicAluOp.i32Mul | .i32Xor => mkConst ``SymbolicAluOp.i32Xor
  | .i32And => mkConst ``SymbolicAluOp.i32And | .i32Or  => mkConst ``SymbolicAluOp.i32Or
  | .i32Shl => mkConst ``SymbolicAluOp.i32Shl | .i32ShrU => mkConst ``SymbolicAluOp.i32ShrU
  | .i32Eq  => mkConst ``SymbolicAluOp.i32Eq  | .i32Ne  => mkConst ``SymbolicAluOp.i32Ne
  | .i32LtU => mkConst ``SymbolicAluOp.i32LtU | .i32LeS => mkConst ``SymbolicAluOp.i32LeS
  | .i32GeU => mkConst ``SymbolicAluOp.i32GeU | .i32Eqz => mkConst ``SymbolicAluOp.i32Eqz

open Lean Meta Elab Command in
private def divOpToExpr : DivRemOp → Expr
  | .i32DivS => mkConst ``DivRemOp.i32DivS | .i32DivU => mkConst ``DivRemOp.i32DivU
  | .i32RemS => mkConst ``DivRemOp.i32RemS | .i32RemU => mkConst ``DivRemOp.i32RemU

open Lean Meta Elab Command in
private def optNatToExpr : Option Nat → Expr
  | none => mkApp (mkConst ``Option.none [0]) (mkConst ``Nat)
  | some n => mkApp2 (mkConst ``Option.some [0]) (mkConst ``Nat) (mkNatLit n)

open Lean Meta Elab Command in
private def narrowOpToExpr : NarrowOp → Expr
  | .unreachable => mkConst ``NarrowOp.unreachable | .nop => mkConst ``NarrowOp.nop
  | .block ep hr => mkApp2 (mkConst ``NarrowOp.block) (mkNatLit ep) (toExpr hr)
  | .loop hr => mkApp (mkConst ``NarrowOp.loop) (toExpr hr)
  | .if_ el ep hr => mkApp3 (mkConst ``NarrowOp.if_) (optNatToExpr el) (mkNatLit ep) (toExpr hr)
  | .else_ ep => mkApp (mkConst ``NarrowOp.else_) (mkNatLit ep)
  | .end_ => mkConst ``NarrowOp.end_
  | .br d => mkApp (mkConst ``NarrowOp.br) (mkNatLit d)
  | .brIf d => mkApp (mkConst ``NarrowOp.brIf) (mkNatLit d)
  | .return_ => mkConst ``NarrowOp.return_ | .drop => mkConst ``NarrowOp.drop
  | .select => mkConst ``NarrowOp.select
  | .localGet i => mkApp (mkConst ``NarrowOp.localGet) (mkNatLit i)
  | .localSet i => mkApp (mkConst ``NarrowOp.localSet) (mkNatLit i)
  | .localTee i => mkApp (mkConst ``NarrowOp.localTee) (mkNatLit i)
  | .i32Const v => mkApp (mkConst ``NarrowOp.i32Const) (toExpr v)
  | .alu op => mkApp (mkConst ``NarrowOp.alu) (symOpToExpr op)
  | .divRem op => mkApp (mkConst ``NarrowOp.divRem) (divOpToExpr op)

open Lean Meta Elab Command in
private def arrayExprToLean (elemTy : Expr) (xs : Array Expr) : Expr :=
  let l := xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) elemTy x acc) (mkApp (mkConst ``List.nil [0]) elemTy)
  mkApp2 (mkConst ``Array.mk [0]) elemTy l

open Lean Meta Elab Command in
private def mkOpList (ops : List NarrowOp) : Expr :=
  let ty := mkConst ``NarrowOp
  ops.foldr (fun op acc => mkApp3 (mkConst ``List.cons [0]) ty (narrowOpToExpr op) acc) (mkApp (mkConst ``List.nil [0]) ty)

open Lean Meta Elab Command in
private partial def buildOpTree (pfx : String) (off : Nat) (ops : List NarrowOp) : MetaM OpTree := do
  let ty := mkConst ``NarrowOp
  let listTy := mkApp (mkConst ``List [0]) ty
  if ops.length ≤ 16 then
    let cName := intName s!"{pfx}_oleaf_{off}"
    addDecl (.defnDecl { name := cName, levelParams := [], type := listTy, value := mkOpList ops, hints := .abbrev, safety := .safe })
    let lenName := intName s!"{pfx}_olen_{off}"
    addDecl (.thmDecl { name := lenName, levelParams := [], type := ← mkEq (mkApp2 (mkConst ``List.length [0]) ty (mkConst cName)) (mkNatLit ops.length), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit ops.length) })
    return .leaf off ops.length ops cName lenName
  else
    let mid := ops.length / 2
    let l ← buildOpTree pfx off (ops.take mid)
    let r ← buildOpTree pfx (off + mid) (ops.drop mid)
    let (lC, lLen) := match l with | .leaf _ _ _ c t | .node _ _ _ _ _ c t => (c, t)
    let (rC, rLen) := match r with | .leaf _ _ _ c t | .node _ _ _ _ _ c t => (c, t)
    let cName := intName s!"{pfx}_onode_{off}_{ops.length}"
    addDecl (.defnDecl { name := cName, levelParams := [], type := listTy, value := ← mkAppM ``HAppend.hAppend #[mkConst lC, mkConst rC], hints := .abbrev, safety := .safe })
    let lenName := intName s!"{pfx}_olen_{off}_{ops.length}"
    addDecl (.thmDecl { name := lenName, levelParams := [], type := ← mkEq (mkApp2 (mkConst ``List.length [0]) ty (mkConst cName)) (mkNatLit ops.length), value := ← instantiateMVars (← mkAppM ``list_length_append_eq #[mkConst lLen, mkConst rLen]) })
    return .node off ops.length mid l r cName lenName

open Lean Meta Elab Command in
private partial def proveOpAtList (t : OpTree) (idx : Nat) : NarrowOp × Expr :=
  let ty := mkConst ``NarrowOp
  match t with
  | .leaf _ _ ops _ _ =>
    let op := ops[idx]!
    (op, mkApp2 (mkConst ``Eq.refl [1]) ty (narrowOpToExpr op))
  | .node _ len mid l r cName lenName =>
    let (lC, lLen) := match l with | .leaf _ _ _ c t | .node _ _ _ _ _ c t => (c, t)
    let (rC, rLen) := match r with | .leaf _ _ _ c t | .node _ _ _ _ _ c t => (c, t)
    let hltRoot := mkApp6 (mkConst ``lt_of_len_eq) ty (mkConst cName) (mkNatLit idx) (mkNatLit len) (mkConst lenName) (mkNatLt idx len)
    if idx < mid then
      let (op, h1) := proveOpAtList l idx
      (op, mkAppN (mkConst ``list_get_append_left) #[ty, mkConst lC, mkConst rC, mkNatLit idx, mkNatLit mid, narrowOpToExpr op, mkConst lLen, mkNatLt idx mid, h1, hltRoot])
    else
      let (op, h2) := proveOpAtList r (idx - mid)
      let hlt2 := mkApp6 (mkConst ``lt_of_len_eq) ty (mkConst rC) (mkNatLit (idx - mid)) (mkNatLit (len - mid)) (mkConst rLen) (mkNatLt (idx - mid) (len - mid))
      (op, mkAppN (mkConst ``list_get_append_right) #[ty, mkConst lC, mkConst rC, mkNatLit idx, mkNatLit mid, narrowOpToExpr op, mkConst lLen, mkNatLe mid idx, hlt2, h2, hltRoot])

open Lean Meta Elab Command in
private def proveOpAtFast (t : OpTree) (idx : Nat) : NarrowOp × Expr :=
  let (rootC, rootLen, len) := match t with | .leaf _ len _ c l | .node _ len _ _ _ c l => (c, l, len)
  let (op, hget) := proveOpAtList t idx
  (op, mkAppN (mkConst ``array_getElem?_mk_eq_some) #[mkConst ``NarrowOp, mkConst rootC, mkNatLit idx, mkNatLit len, narrowOpToExpr op, mkConst rootLen, mkNatLt idx len, hget])

-- Prove reusable O(1) reader + `parseFuncOps` step lemmas once
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let readU8 ← findPriv "readU8"
  let readU32 ← findPriv "readU32"
  let readSigned ← findPriv "readSigned"
  let readSignedLoop ← findPriv "readSignedLoop"
  let readBlockType ← findPriv "readBlockType"
  let br ← findPriv "ByteReader"
  let brMk ← findPriv "ByteReader.mk"
  let pfo ← findPriv "parseFuncOps"
  let eq3 := ((← getEqnsFor? pfo).get!)[2]!

  let u8 := mkConst ``UInt8
  let listU8 := mkApp (mkConst ``List [0]) u8
  let brTy := mkConst br
  let u8ProdBr := mkApp2 (mkConst ``Prod [0, 0]) u8 brTy
  let u8ResTy := mkApp2 (mkConst ``Except [0, 0]) (mkConst ``DecodeError) u8ProdBr
  let mkOkU8 (b r : Expr) : Expr :=
    mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``DecodeError) u8ProdBr
      (mkApp4 (mkConst ``Prod.mk [0, 0]) u8 brTy b r)

  let (ru8Ty, ru8Val) ←
    withLocalDeclD `l listU8 fun l =>
    withLocalDeclD `pos (mkConst ``Nat) fun pos =>
    withLocalDeclD `n (mkConst ``Nat) fun n =>
    withLocalDeclD `b u8 fun b => do
      let hlenTy ← mkEq (mkApp2 (mkConst ``List.length [0]) u8 l) n
      let hltTy ← mkAppM ``LT.lt #[pos, n]
      withLocalDeclD `hlen hlenTy fun hlen =>
      withLocalDeclD `hlt hltTy fun hlt => do
        let hltL := mkApp6 (mkConst ``lt_of_len_eq) u8 l pos n hlen hlt
        let lGet ← mkAppM ``List.get #[l, mkApp3 (mkConst ``Fin.mk) (mkApp2 (mkConst ``List.length [0]) u8 l) pos hltL]
        let hgetTy ← mkEq lGet b
        withLocalDeclD `hget hgetTy fun hget => do
          let ba := mkApp (mkConst ``ByteArray.mk) (mkApp2 (mkConst ``Array.mk [0]) u8 l)
          let r0 := mkApp2 (mkConst brMk) ba pos
          let r1 := mkApp2 (mkConst brMk) ba (← mkAppM ``HAdd.hAdd #[pos, mkNatLit 1])
          let lhs := mkApp (mkConst readU8) r0
          let rhs := mkOkU8 b r1
          let okBranch ← withLocalDeclD `h (← inferType hltL) fun h => do
            let g ← mkAppM ``List.get #[l, mkApp3 (mkConst ``Fin.mk) (mkApp2 (mkConst ``List.length [0]) u8 l) pos h]
            mkLambdaFVars #[h] (mkOkU8 g r1)
          let errBranch := mkLambda `h .default (mkApp (mkConst ``Not) (← inferType hltL))
            (mkApp3 (mkConst ``Except.error [0, 0]) (mkConst ``DecodeError) u8ProdBr (mkConst ``DecodeError.unexpectedEof))
          let decInst ← synthInstance (mkApp (mkConst ``Decidable) (← inferType hltL))
          let prf1 := mkAppN (mkConst ``dif_pos [1]) #[← inferType hltL, decInst, hltL, u8ResTy, okBranch, errBranch]
          let motive ← withLocalDeclD `x u8 fun x => mkLambdaFVars #[x] (mkOkU8 x r1)
          let prf2 ← mkAppM ``congrArg #[motive, hget]
          let prf ← mkEqTrans prf1 prf2
          let params := #[l, pos, n, b, hlen, hlt, hget]
          pure (← mkForallFVars params (← mkEq lhs rhs), ← mkLambdaFVars params prf)
  addDecl (.thmDecl { name := intName "readU8_at_ok", levelParams := [], type := ← instantiateMVars ru8Ty, value := ← instantiateMVars ru8Val })

  let readU8Const := mkConst readU8
  for (tag, byteVal, boolVal) in [("40", (0x40 : UInt8), false), ("7f", (0x7f : UInt8), true)] do
    let arrFt := mkApp (mkConst ``Array [0]) (mkConst ``FuncType)
    let boolProdBr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Bool) brTy
    let (ty, val) ←
      withLocalDeclD `types arrFt fun types =>
      withLocalDeclD `r brTy fun r =>
      withLocalDeclD `r1 brTy fun r1 => do
        let hTy ← mkEq (mkApp readU8Const r) (mkOkU8 (toExpr byteVal) r1)
        withLocalDeclD `h hTy fun h => do
          let lhs := mkApp2 (mkConst readBlockType) types r
          let rhs := mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``DecodeError) boolProdBr
            (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Bool) brTy (toExpr boolVal) r1)
          let rhsUnfold ← withLocalDeclD `x u8ResTy fun x => do
            let body ← whnf (← deltaExpand lhs (· == readBlockType))
            let bodyAbs := body.replace fun sub => if sub == mkApp readU8Const r then some x else none
            mkLambdaFVars #[x] bodyAbs
          let prf ← mkAppM ``congrArg #[rhsUnfold, h]
          let params := #[types, r, r1, h]
          pure (← mkForallFVars params (← mkEq lhs rhs), ← mkLambdaFVars params prf)
    addDecl (.thmDecl { name := intName s!"readBlockType_{tag}_ok", levelParams := [], type := ← instantiateMVars ty, value := ← instantiateMVars val })

  let u32ProdBr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt32) brTy
  let (ru32Ty, ru32Val) ←
    withLocalDeclD `r brTy fun r =>
    withLocalDeclD `r1 brTy fun r1 =>
    withLocalDeclD `b u8 fun b => do
      let hTy ← mkEq (mkApp readU8Const r) (mkOkU8 b r1)
      let cond ← mkAppM ``BEq.beq #[← mkAppM ``HAnd.hAnd #[b, toExpr (0x80 : UInt8)], toExpr (0 : UInt8)]
      let hcTy ← mkEq cond (mkConst ``Bool.true)
      withLocalDeclD `h hTy fun h =>
      withLocalDeclD `hc hcTy fun hc => do
        let lhs := mkApp (mkConst readU32) r
        let rhs := mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``DecodeError) u32ProdBr
          (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``UInt32) brTy (mkApp (mkConst ``UInt8.toUInt32) b) r1)
        let body ← whnf (← deltaExpand lhs (· == readU32))
        let motive1 ← withLocalDeclD `x u8ResTy fun x =>
          mkLambdaFVars #[x] (body.replace fun sub => if sub == mkApp readU8Const r then some x else none)
        let p1 ← mkAppM ``congrArg #[motive1, h]
        let some (_, _, mid) := (← inferType p1).eq? | throwError "no p1 eq"
        let midW ← whnf mid
        let motive2 ← withLocalDeclD `c (mkConst ``Bool) fun c =>
          mkLambdaFVars #[c] (midW.replace fun sub => if sub == cond then some c else none)
        let p2 ← mkAppM ``congrArg #[motive2, hc]
        let prf ← mkEqTrans p1 p2
        let params := #[r, r1, b, h, hc]
        pure (← mkForallFVars params (← mkEq lhs rhs), ← mkLambdaFVars params prf)
  addDecl (.thmDecl { name := intName "readU32_1b_ok", levelParams := [], type := ← instantiateMVars ru32Ty, value := ← instantiateMVars ru32Val })

  let u64ProdBr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt64) brTy
  let eqSL := ((← getEqnsFor? readSignedLoop).get!)[1]!
  let (rs0Ty, rs0Val) ←
    withLocalDeclD `r0 brTy fun r0 =>
    withLocalDeclD `r1 brTy fun r1 =>
    withLocalDeclD `b0 u8 fun b0 => do
      let h0Ty ← mkEq (mkApp readU8Const r0) (mkOkU8 b0 r1)
      withLocalDeclD `h0 h0Ty fun h0 => do
        let lhs := mkApp2 (mkConst readSigned) (mkNatLit 32) r0
        let body ← whnf (← deltaExpand lhs (· == readSigned))
        let motive ← withLocalDeclD `x u8ResTy fun x =>
          mkLambdaFVars #[x] (body.replace fun sub => if sub == mkApp readU8Const r0 then some x else none)
        let prf ← mkAppM ``congrArg #[motive, h0]
        let some (_, _, rhs0) := (← inferType prf).eq? | throwError "no rs0"
        let rhsW ← whnf rhs0
        let params := #[r0, r1, b0, h0]
        pure (← mkForallFVars params (← mkEq lhs rhsW), ← mkLambdaFVars params prf)
  addDecl (.thmDecl { name := intName "readSigned32_unfold_u8", levelParams := [], type := ← instantiateMVars rs0Ty, value := ← instantiateMVars rs0Val })

  let (rslTy, rslVal) ←
    withLocalDeclD `k (mkConst ``Nat) fun k =>
    withLocalDeclD `idx (mkConst ``Nat) fun idx =>
    withLocalDeclD `res (mkConst ``UInt64) fun res =>
    withLocalDeclD `r brTy fun r =>
    withLocalDeclD `r1 brTy fun r1 =>
    withLocalDeclD `b u8 fun b => do
      let hTy ← mkEq (mkApp readU8Const r) (mkOkU8 b r1)
      withLocalDeclD `h hTy fun h => do
        let lhs := mkAppN (mkConst readSignedLoop) #[mkNatLit 32, mkNatLit 5, ← mkAppM ``Nat.add #[k, mkNatLit 1], idx, res, r]
        let pEq ← mkCongrFun (mkAppN (mkConst eqSL) #[mkNatLit 32, mkNatLit 5, idx, res, k]) r
        let some (_, _, rhs0Raw) := (← inferType pEq).eq? | throwError "no rsl eq"
        let rhs0 ← whnf rhs0Raw
        let motive ← withLocalDeclD `x u8ResTy fun x =>
          mkLambdaFVars #[x] (rhs0.replace fun sub => if sub == mkApp readU8Const r then some x else none)
        let p1 ← mkAppM ``congrArg #[motive, h]
        let prf ← mkEqTrans pEq p1
        let some (_, _, rhs1) := (← inferType prf).eq? | throwError "no rsl rhs1"
        let rhsW ← whnf rhs1
        let params := #[k, idx, res, r, r1, b, h]
        pure (← mkForallFVars params (← mkEq lhs rhsW), ← mkLambdaFVars params prf)
  addDecl (.thmDecl { name := intName "readSignedLoop32_unfold_u8", levelParams := [], type := ← instantiateMVars rslTy, value := ← instantiateMVars rslVal })

  let pfoConst := mkConst pfo
  let pfoType ← inferType pfoConst
  let eq3Ci ← getConstInfo eq3
  forallTelescope eq3Ci.type fun xs body => do
    let some (_, _, rhsFn) := body.eq? | throwError "bad eq3"
    let arrOpTy ← inferType xs[2]!
    let listCfTy ← inferType xs[3]!
    let u8BodyName := intName "pfoStepU8Body"
    let fullBodyName := intName "pfoStepFullBody"
    let (sbDef, sbTy) ←
      withLocalDeclD `f pfoType fun f =>
      withLocalDeclD `r brTy fun r =>
      withLocalDeclD `u8val u8ResTy fun u8v => do
        let rhsAbs := rhsFn.replace fun sub => if sub.isConstOf pfo then some f else none
        let app := rhsAbs.beta #[r]
        let app2 := app.replace fun sub => if sub == mkApp readU8Const r then some u8v else none
        let params := #[f, xs[0]!, xs[1]!, xs[2]!, xs[3]!, xs[4]!, r, u8v]
        let v ← mkLambdaFVars params app2
        pure (v, ← inferType v)
    addDecl (.defnDecl { name := u8BodyName, levelParams := [], type := sbTy, value := sbDef, hints := .regular 0, safety := .safe })

    let boolResTy := mkApp2 (mkConst ``Except [0, 0]) (mkConst ``DecodeError) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Bool) brTy)
    let u32ResTy := mkApp2 (mkConst ``Except [0, 0]) (mkConst ``DecodeError) u32ProdBr
    let u64ResTy := mkApp2 (mkConst ``Except [0, 0]) (mkConst ``DecodeError) u64ProdBr

    let (fullDef, fullTy) ←
      withLocalDeclD `f pfoType fun f =>
      withLocalDeclD `r1 brTy fun r1 =>
      withLocalDeclD `b u8 fun b =>
      withLocalDeclD `btRes boolResTy fun btRes =>
      withLocalDeclD `u32Res u32ResTy fun u32Res =>
      withLocalDeclD `s32Res u64ResTy fun s32Res => do
        let raw := mkAppN (mkConst u8BodyName) #[f, xs[0]!, xs[1]!, xs[2]!, xs[3]!, xs[4]!, r1, mkOkU8 b r1]
        let rawW ← whnf raw
        let sub1 := rawW.replace fun sub =>
          if sub == mkApp2 (mkConst readBlockType) xs[0]! r1 then some btRes
          else if sub == mkApp (mkConst readU32) r1 then some u32Res
          else if sub == mkApp2 (mkConst readSigned) (mkNatLit 32) r1 then some s32Res
          else none
        let params := #[f, xs[0]!, xs[1]!, xs[2]!, xs[3]!, xs[4]!, r1, b, btRes, u32Res, s32Res]
        let v ← mkLambdaFVars params sub1
        pure (v, ← inferType v)
    addDecl (.defnDecl { name := fullBodyName, levelParams := [], type := fullTy, value := fullDef, hints := .regular 0, safety := .safe })

    let fullConst := mkConst fullBodyName
    let (anyTy, anyVal) ←
      withLocalDeclD `r brTy fun r =>
      withLocalDeclD `r1 brTy fun r1 =>
      withLocalDeclD `b u8 fun b =>
      withLocalDeclD `btRes boolResTy fun btRes =>
      withLocalDeclD `u32Res u32ResTy fun u32Res =>
      withLocalDeclD `s32Res u64ResTy fun s32Res => do
        let hu8Ty ← mkEq (mkApp readU8Const r) (mkOkU8 b r1)
        let hbtTy ← mkEq (mkApp2 (mkConst readBlockType) xs[0]! r1) btRes
        let hu32Ty ← mkEq (mkApp (mkConst readU32) r1) u32Res
        let hs32Ty ← mkEq (mkApp2 (mkConst readSigned) (mkNatLit 32) r1) s32Res
        withLocalDeclD `hu8 hu8Ty fun hu8 =>
        withLocalDeclD `hbt hbtTy fun hbt =>
        withLocalDeclD `hu32 hu32Ty fun hu32 =>
        withLocalDeclD `hs32 hs32Ty fun hs32 =>
        withLocalDeclD `ops' arrOpTy fun ops' =>
        withLocalDeclD `ctrl' listCfTy fun ctrl' =>
        withLocalDeclD `r' brTy fun r' => do
          let lhsApp := mkAppN pfoConst #[xs[0]!, xs[1]!, ← mkAppM ``Nat.add #[xs[4]!, mkNatLit 1], xs[2]!, xs[3]!, r]
          let rhsApp := mkAppN pfoConst #[xs[0]!, xs[1]!, xs[4]!, ops', ctrl', r']
          let lamL ← withLocalDeclD `f pfoType fun f =>
            mkLambdaFVars #[f] (mkAppN fullConst #[f, xs[0]!, xs[1]!, xs[2]!, xs[3]!, xs[4]!, r1, b, btRes, u32Res, s32Res])
          let lamR ← withLocalDeclD `f pfoType fun f =>
            mkLambdaFVars #[f] (mkAppN f #[xs[0]!, xs[1]!, xs[4]!, ops', ctrl', r'])
          let hEqTy ← mkEq lamL lamR
          withLocalDeclD `hEq hEqTy fun hEq => do
            let p1 ← mkCongrFun (mkAppN (mkConst eq3) xs) r
            let mU8 ← withLocalDeclD `x u8ResTy fun x =>
              mkLambdaFVars #[x] (mkAppN (mkConst u8BodyName) #[pfoConst, xs[0]!, xs[1]!, xs[2]!, xs[3]!, xs[4]!, r, x])
            let p2 ← mkAppM ``congrArg #[mU8, hu8]
            let mBt ← withLocalDeclD `x boolResTy fun x =>
              mkLambdaFVars #[x] (mkAppN fullConst #[pfoConst, xs[0]!, xs[1]!, xs[2]!, xs[3]!, xs[4]!, r1, b, x, mkApp (mkConst readU32) r1, mkApp2 (mkConst readSigned) (mkNatLit 32) r1])
            let p3 ← mkAppM ``congrArg #[mBt, hbt]
            let mU32 ← withLocalDeclD `x u32ResTy fun x =>
              mkLambdaFVars #[x] (mkAppN fullConst #[pfoConst, xs[0]!, xs[1]!, xs[2]!, xs[3]!, xs[4]!, r1, b, btRes, x, mkApp2 (mkConst readSigned) (mkNatLit 32) r1])
            let p4 ← mkAppM ``congrArg #[mU32, hu32]
            let mS32 ← withLocalDeclD `x u64ResTy fun x =>
              mkLambdaFVars #[x] (mkAppN fullConst #[pfoConst, xs[0]!, xs[1]!, xs[2]!, xs[3]!, xs[4]!, r1, b, btRes, u32Res, x])
            let p5 ← mkAppM ``congrArg #[mS32, hs32]
            let p6 ← mkCongrFun hEq pfoConst
            let prf ← mkEqTrans p1 (← mkEqTrans p2 (← mkEqTrans p3 (← mkEqTrans p4 (← mkEqTrans p5 p6))))
            let allParams := xs ++ #[r, r1, b, btRes, u32Res, s32Res, hu8, hbt, hu32, hs32, ops', ctrl', r', hEq]
            pure (← mkForallFVars allParams (← mkEq lhsApp rhsApp), ← mkLambdaFVars allParams prf)
    addDecl (.thmDecl { name := intName "pfo_step_any", levelParams := [], type := ← instantiateMVars anyTy, value := ← instantiateMVars anyVal })

-- Full single-check module decoder prover + OpTree builder
open Lean Meta Elab Command in
private def proveSingleCheckDecode (pfx : String) (wasmConstName : Name) (wasmBs : ByteArray)
    (modDefName : Name) (opsDefName : Name) (decodeThmName : Name) : TermElabM (Array NarrowOp × OpTree × Expr × Name) := do
  let b32 := wasmBs[32]!; let b33 := wasmBs[33]!
  let b35 := wasmBs[35]!; let b36 := wasmBs[36]!
  let localCnt := wasmBs[38]!.toNat
  let bodyBs := wasmBs.extract 37 wasmBs.size
  let bodyLen := bodyBs.size
  let tailBs := wasmBs.extract 40 wasmBs.size
  let tailLen := tailBs.size

  let tailTree ← buildByteTree s!"{pfx}Tail" 0 tailBs.data.toList
  let (tailRootC, tailRootLen) := match tailTree with | .leaf _ _ _ c t | .node _ _ _ _ _ c t => (c, t)
  let u8 := mkConst ``UInt8
  let listU8 := mkApp (mkConst ``List [0]) u8
  let hdr3C := intName s!"{pfx}Hdr3"
  let hdr3Len := intName s!"{pfx}Hdr3Len"
  addDecl (.defnDecl { name := hdr3C, levelParams := [], type := listU8, value := mkU8List [0x01, localCnt.toUInt8, 0x7f], hints := .abbrev, safety := .safe })
  addDecl (.thmDecl { name := hdr3Len, levelParams := [], type := ← mkEq (mkApp2 (mkConst ``List.length [0]) u8 (mkConst hdr3C)) (mkNatLit 3), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 3) })
  let bodyRootC := intName s!"{pfx}BodyRoot"
  let bodyRootLen := intName s!"{pfx}BodyRootLen"
  addDecl (.defnDecl { name := bodyRootC, levelParams := [], type := listU8, value := ← mkAppM ``HAppend.hAppend #[mkConst hdr3C, mkConst tailRootC], hints := .abbrev, safety := .safe })
  addDecl (.thmDecl { name := bodyRootLen, levelParams := [], type := ← mkEq (mkApp2 (mkConst ``List.length [0]) u8 (mkConst bodyRootC)) (mkNatLit bodyLen), value := ← instantiateMVars (← mkAppM ``list_length_append_eq #[mkConst hdr3Len, mkConst tailRootLen]) })
  let bodyTree : ByteTree := .node 0 bodyLen 3 (.leaf 0 3 [0x01, localCnt.toUInt8, 0x7f] hdr3C hdr3Len) tailTree bodyRootC bodyRootLen
  let bodyBaDef := intName s!"{pfx}BodyBa"
  addDecl (.defnDecl { name := bodyBaDef, levelParams := [], type := mkConst ``ByteArray, value := mkApp (mkConst ``ByteArray.mk) (mkApp2 (mkConst ``Array.mk [0]) u8 (mkConst bodyRootC)), hints := .abbrev, safety := .safe })

  let ps ← findPriv "parseSections"
  let pfo ← findPriv "parseFuncOps"
  let pcb ← findPriv "parseCodeBodies"
  let cf ← findPriv "CtrlFrame"
  let cfMk ← findPriv "CtrlFrame.mk"
  let ckFunc ← findPriv "CtrlKind.func"
  let ckBlock ← findPriv "CtrlKind.block"
  let ckLoop ← findPriv "CtrlKind.loop"
  let ckIf ← findPriv "CtrlKind.if_"
  let br ← findPriv "ByteReader"
  let brMk ← findPriv "ByteReader.mk"
  let readBlockType ← findPriv "readBlockType"
  let readU32 ← findPriv "readU32"
  let readSigned ← findPriv "readSigned"
  let rslName ← findPriv "readSignedLoop"
  let psEq2 := ((← getEqnsFor? ps).get!)[1]!
  let pcbEqs := (← getEqnsFor? pcb).get!
  let eq1 := ((← getEqnsFor? pfo).get!)[0]!

  let arrOp := mkApp (mkConst ``Array [0]) (mkConst ``NarrowOp)
  let types ← Term.elabTerm (← `(#[{ paramCount := 1, hasResult := true : FuncType }])) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let types ← instantiateMVars types
  let rootCtrl := mkApp4 (mkConst cfMk) (mkConst ckFunc) (mkNatLit 0)
    (mkApp (mkConst ``Option.none [0]) (mkConst ``Nat)) (mkConst ``Bool.true)
  let ctrl0 := mkApp3 (mkConst ``List.cons [0]) (mkConst cf) rootCtrl (mkApp (mkConst ``List.nil [0]) (mkConst cf))
  let pfxBytes := singleCheckPrefix b32 b33 b35 b36
  let pfxExpr := mkApp4 (mkConst ``singleCheckPrefix) (toExpr b32) (toExpr b33) (toExpr b35) (toExpr b36)

  let outerThmName := intName s!"{pfx}_outer_decode"
  let (outerTy, outerVal) ←
    withLocalDeclD `bodyTail listU8 fun bodyTail =>
    withLocalDeclD `ops arrOp fun ops => do
      let bodyL := mkApp3 (mkConst ``List.cons [0]) u8 (toExpr (0x01 : UInt8))
        (mkApp3 (mkConst ``List.cons [0]) u8 (toExpr localCnt.toUInt8)
          (mkApp3 (mkConst ``List.cons [0]) u8 (toExpr (0x7f : UInt8)) bodyTail))
      let bodyBa := mkApp (mkConst ``ByteArray.mk) (mkApp2 (mkConst ``Array.mk [0]) u8 bodyL)
      let fullL ← mkAppM ``HAppend.hAppend #[pfxExpr, bodyL]
      let fullBa := mkApp (mkConst ``ByteArray.mk) (mkApp2 (mkConst ``Array.mk [0]) u8 fullL)
      let hLenTy ← mkEq (mkApp2 (mkConst ``List.length [0]) u8 bodyTail) (mkNatLit tailLen)
      let pfoLhs := mkAppN (mkConst pfo) #[types, mkNatLit (1 + localCnt), mkNatLit (bodyLen + 1),
        ← Term.elabTerm (← `((#[] : Array NarrowOp))) none, ctrl0, mkApp2 (mkConst brMk) bodyBa (mkNatLit 3)]
      let prodR ← mkAppM ``Prod.mk #[ops, mkApp2 (mkConst brMk) bodyBa (mkNatLit bodyLen)]
      let pfoRhs := mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``DecodeError) (← inferType prodR) prodR
      let hPfoTy ← mkEq pfoLhs pfoRhs
      withLocalDeclD `hLen hLenTy fun hLen =>
      withLocalDeclD `hPfo hPfoTy fun hPfo => do
        let m ← withLocalDeclD `n (mkConst ``Nat) fun n => do
          let e1 ← mkAppM ``HAdd.hAdd #[n, mkNatLit 1]
          let e2 ← mkAppM ``HAdd.hAdd #[e1, mkNatLit 1]
          let e3 ← mkAppM ``HAdd.hAdd #[e2, mkNatLit 1]
          mkLambdaFVars #[n] e3
        let hBodyLen ← mkAppM ``congrArg #[m, hLen]
        let hExt10 := mkAppN (mkConst ``singleCheck_ext_sec10) #[toExpr b32, toExpr b33, toExpr b35, toExpr b36, bodyL, mkNatLit bodyLen, mkNatLit (37 + bodyLen), hBodyLen, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit (37 + bodyLen))]
        let hExtBody := mkAppN (mkConst ``singleCheck_extract_body) #[toExpr b35, toExpr b36, bodyL, mkNatLit bodyLen, mkNatLit (3 + bodyLen), hBodyLen, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit (3 + bodyLen))]

        let modExpr ← Term.elabTerm (← `({
          types := #[{ paramCount := 1, hasResult := true }]
          funcs := #[{ typeIdx := 0, paramCount := 1, hasResult := true, localCount := $(Syntax.mkNatLit localCnt), ops := $(← Term.exprToSyntax ops) }]
          exports := #[{ name := "check", kind := .func, index := 0 }]
          : NarrowModule })) none
        Term.synthesizeSyntheticMVarsNoPostponing
        let modExpr ← instantiateMVars modExpr
        let lhsFull := mkApp (mkConst ``decodeNarrowWasm) fullBa
        let rhsFull := mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``DecodeError) (mkConst ``NarrowModule) modExpr

        let mut baseThms ← getSimpTheorems
        for d in [``Bind.bind, ``Except.bind, ``Pure.pure, ``Except.pure] do baseThms ← baseThms.addDeclToUnfold d
        for suf in ["hasWasmMagic", "ByteReader.isEof", "readU8", "readU32", "readSlice",
                    "parseTypeEntries", "parseFuncTypeIndices", "parseExports", "readName",
                    "readParamTypes", "readNarrowValType", "validateExports",
                    "parseFuncBody", "parseLocalDecls", "maxLocals"] do
          let n ← findPriv suf
          baseThms ← baseThms.addDeclToUnfold n
        for suf in ["readU32Loop", "parseLocalDecls", "parseTypeEntries",
                    "parseFuncTypeIndices", "parseExports", "readParamTypes"] do
          let n ← findPriv suf
          if let some eqns ← getEqnsFor? n then
            for e in eqns do baseThms ← baseThms.addConst e
        for e in pcbEqs do baseThms ← baseThms.addConst e
        for c in [``singleCheck_ext_sec1, ``singleCheck_ext_sec3, ``singleCheck_ext_sec7,
                  ``singleCheckPrefix_len, ``byteArray_mk_size, ``byteArray_mk_get,
                  ``singleCheck_get_hdr, ``check_name_utf8] do
          baseThms ← baseThms.addConst c
        for i in [:37] do
          let getE ← Term.elabTerm (← `(($(← Term.exprToSyntax pfxExpr))[$(Syntax.mkNatLit i)]'(by decide))) none
          Term.synthesizeSyntheticMVarsNoPostponing
          let getE ← instantiateMVars getE
          let eqPrf := mkApp2 (mkConst ``Eq.refl [1]) u8 (toExpr pfxBytes[i]!)
          let eqTy ← mkEq getE (toExpr pfxBytes[i]!)
          baseThms ← baseThms.add (.other (intName s!"{pfx}_pfxGet_{i}")) #[] (← mkExpectedTypeHint eqPrf eqTy)

        baseThms ← baseThms.add (.fvar hLen.fvarId!) #[] hLen
        baseThms ← baseThms.add (.fvar hPfo.fvarId!) #[] hPfo
        baseThms ← baseThms.add (.other `hExt10) #[] hExt10
        baseThms ← baseThms.add (.other `hExtBody) #[] hExtBody

        let simpWith (extraThms : SimpTheorems) (e : Expr) : MetaM (Expr × Expr) := do
          let ctx ← Simp.mkContext (config := { decide := true, maxSteps := 100000 }) (simpTheorems := #[extraThms])
          let (res, _) ← simp e ctx (simprocs := #[← Simp.getSimprocs])
          return (res.expr, ← res.getProof)

        let mut t0Thms := baseThms
        t0Thms ← t0Thms.addDeclToUnfold ``decodeNarrowWasm
        let (e0, p0) ← simpWith t0Thms lhsFull
        let mut curE := e0
        let mut curP := p0
        for _ in [:5] do
          let some psApp := curE.find? (fun sub => sub.isAppOfArity ps 3) | break
          let a := psApp.getAppArgs
          let limVal ← match (← whnf a[0]!).rawNatLit? with
            | some (k + 1) => pure k
            | _ => throwError "expected succ Nat lit"
          let eqStep := mkApp3 (mkConst psEq2) a[1]! a[2]! (mkNatLit limVal)
          let some (_, _, rhsStep) := (← inferType eqStep).eq? | throwError "bad psEq2"
          let abs ← kabstract curE psApp
          let motive := mkLambda `x .default (← inferType psApp) abs
          let pRewrite ← mkAppM ``congrArg #[motive, eqStep]
          let eMid := abs.instantiate1 rhsStep
          let (eNext, pSimp) ← simpWith baseThms eMid
          curP ← mkEqTrans curP (← mkEqTrans pRewrite pSimp)
          curE := eNext
        let fullPrf ← mkEqTrans curP (mkApp2 (mkConst ``Eq.refl [1]) (← inferType rhsFull) rhsFull)
        let params := #[bodyTail, ops, hLen, hPfo]
        pure (← mkForallFVars params (← mkEq lhsFull rhsFull), ← mkLambdaFVars params fullPrf)
  addDecl (.thmDecl { name := outerThmName, levelParams := [], type := ← instantiateMVars outerTy, value := ← instantiateMVars outerVal })

  let bodyConst := mkConst bodyBaDef
  let pfoConst := mkConst pfo
  let pfoType ← inferType pfoConst
  let opTy := mkConst ``NarrowOp
  let brTy := mkConst br
  let stepAny := mkConst (intName "pfo_step_any")
  let boolResTy := mkApp2 (mkConst ``Except [0, 0]) (mkConst ``DecodeError) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Bool) brTy)
  let u32ProdBr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt32) brTy
  let u32ResTy := mkApp2 (mkConst ``Except [0, 0]) (mkConst ``DecodeError) u32ProdBr
  let u64ProdBr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``UInt64) brTy
  let u64ResTy := mkApp2 (mkConst ``Except [0, 0]) (mkConst ``DecodeError) u64ProdBr
  let totalLocals := 1 + localCnt

  let mkR (pos : Nat) : Expr := mkApp2 (mkConst brMk) bodyConst (mkNatLit pos)
  let mkReadU8Proof (pos : Nat) : UInt8 × Expr :=
    let (b, hget) := proveByteAtFast bodyTree pos
    (b, mkAppN (mkConst (intName "readU8_at_ok")) #[mkConst bodyRootC, mkNatLit pos, mkNatLit bodyLen, toExpr b, mkConst bodyRootLen, mkNatLt pos bodyLen, hget])

  let proveReadSigned (pos numBytes : Nat) (val : UInt64) : Expr :=
    let (b0, h0) := mkReadU8Proof pos
    let r0 := mkR pos; let r1 := mkR (pos + 1)
    let lhs := mkApp2 (mkConst readSigned) (mkNatLit 32) r0
    let okRes := mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``DecodeError) u64ProdBr
      (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``UInt64) brTy (toExpr val) (mkR (pos + numBytes)))
    let p0 := mkAppN (mkConst (intName "readSigned32_unfold_u8")) #[r0, r1, toExpr b0, h0]
    if numBytes == 1 then
      mkApp6 (mkConst ``Eq.trans [1]) u64ResTy lhs okRes okRes p0 (mkApp2 (mkConst ``Eq.refl [1]) u64ResTy okRes)
    else
      Id.run do
        let mut res : UInt64 := (b0 &&& 0x7f).toUInt64
        let mut curMid := mkAppN (mkConst rslName) #[mkNatLit 32, mkNatLit 5, mkNatLit 4, mkNatLit 1, toExpr res, r1]
        let mut prf := mkApp6 (mkConst ``Eq.trans [1]) u64ResTy lhs curMid curMid p0 (mkApp2 (mkConst ``Eq.refl [1]) u64ResTy curMid)
        let mut curK := 3; let mut curIdx := 1; let mut curP := pos + 1
        for j in [1:numBytes] do
          let (bj, hj) := mkReadU8Proof curP
          let rj := mkR curP; let rj1 := mkR (curP + 1)
          let pj := mkAppN (mkConst (intName "readSignedLoop32_unfold_u8")) #[mkNatLit curK, mkNatLit curIdx, toExpr res, rj, rj1, toExpr bj, hj]
          res := res ||| ((bj &&& 0x7f).toUInt64 <<< (7 * curIdx).toUInt64)
          let nextMid :=
            if j + 1 == numBytes then okRes
            else mkAppN (mkConst rslName) #[mkNatLit 32, mkNatLit 5, mkNatLit curK, mkNatLit (curIdx + 1), toExpr res, rj1]
          let pj' := mkApp6 (mkConst ``Eq.trans [1]) u64ResTy curMid nextMid nextMid pj (mkApp2 (mkConst ``Eq.refl [1]) u64ResTy nextMid)
          prf := mkApp6 (mkConst ``Eq.trans [1]) u64ResTy lhs curMid nextMid prf pj'
          curMid := nextMid; curK := curK - 1; curIdx := curIdx + 1; curP := curP + 1
        prf

  let ctrlFrameToExpr (f : SimCtrlFrame) : Expr :=
    let k := match f.kind with
      | .func => mkConst ckFunc | .block => mkConst ckBlock | .loop => mkConst ckLoop | .if_ => mkConst ckIf
    mkApp4 (mkConst cfMk) k (mkNatLit f.opIdx) (optNatToExpr f.elseIdx) (toExpr f.hasResult)
  let ctrlListToExpr (fs : List SimCtrlFrame) : Expr :=
    fs.foldr (fun f acc => mkApp3 (mkConst ``List.cons [0]) (mkConst cf) (ctrlFrameToExpr f) acc) (mkApp (mkConst ``List.nil [0]) (mkConst cf))

  let mut curOps : Array NarrowOp := #[]
  let mut curCtrl : List SimCtrlFrame := [{ kind := .func, opIdx := 0, elseIdx := none, hasResult := true }]
  let mut curPos : Nat := 3
  let mut curLim : Nat := bodyLen + 1
  let mut steps : Array (UInt8 × ArgReadKind × OpsDelta × Array NarrowOp × List SimCtrlFrame × List SimCtrlFrame × Nat × Nat × Nat) := #[]
  while !curCtrl.isEmpty do
    let (byte, argK, delta, nextOps, nextCtrl, nextPos) := simParseStepFull bodyBs curOps curCtrl curPos
    curLim := curLim - 1
    steps := steps.push (byte, argK, delta, nextOps, curCtrl, nextCtrl, curPos, nextPos, curLim)
    curOps := nextOps; curCtrl := nextCtrl; curPos := nextPos

  let opTree ← buildOpTree pfx 0 curOps.toList
  let (opRootC, opRootLen) := match opTree with | .leaf _ _ _ c t | .node _ _ _ _ _ c t => (c, t)
  let opsTreeArrE := mkApp2 (mkConst ``Array.mk [0]) opTy (mkConst opRootC)
  addDecl (.defnDecl { name := opsDefName, levelParams := [], type := arrOp, value := opsTreeArrE, hints := .abbrev, safety := .safe })

  let modVal ← Term.elabTerm (← `({
    types := #[{ paramCount := 1, hasResult := true }]
    funcs := #[{ typeIdx := 0, paramCount := 1, hasResult := true, localCount := $(Syntax.mkNatLit localCnt), ops := $(mkIdent opsDefName) }]
    exports := #[{ name := "check", kind := .func, index := 0 }]
    : NarrowModule })) none
  Term.synthesizeSyntheticMVarsNoPostponing
  addDecl (.defnDecl { name := modDefName, levelParams := [], type := mkConst ``NarrowModule, value := ← instantiateMVars modVal, hints := .abbrev, safety := .safe })

  let emptyOps := arrayExprToLean opTy #[]
  let initCtrlExpr := ctrlListToExpr [{ kind := .func, opIdx := 0, elseIdx := none, hasResult := true }]
  let eStart := mkAppN pfoConst #[types, mkNatLit totalLocals, mkNatLit (bodyLen + 1), emptyOps, initCtrlExpr, mkR 3]
  let resTy ← inferType eStart
  let lamTy := mkForall `f .default pfoType resTy
  let finalReader := mkR curPos
  let prodExpr ← mkAppM ``Prod.mk #[mkConst opsDefName, finalReader]
  let finalRes := mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``DecodeError) (← inferType prodExpr) prodExpr

  let mut ckptIdx : Nat := 0
  let mut startIdx : Nat := 0
  let mut curCkptOpsExpr : Expr := emptyOps
  let mut curCkptPos : Nat := 3
  let mut curCkptLim : Nat := bodyLen + 1
  let mut curCkptCtrl : List SimCtrlFrame := [{ kind := .func, opIdx := 0, elseIdx := none, hasResult := true }]
  let mut chunkThms : Array (Expr × Expr × Expr) := #[]

  while startIdx < steps.size do
    let mut endIdx := startIdx
    while endIdx < steps.size && endIdx - startIdx < 10 do
      let (_, _, delta, _, _, _, _, _, _) := steps[endIdx]!
      endIdx := endIdx + 1
      match delta with
      | OpsDelta.patchBlockEnd .. | OpsDelta.patchIfEnd .. => break
      | OpsDelta.push _ => pure ()
    let (_, _, _, endOps, _, endCtrl, _, endPos, endLim) := steps[endIdx - 1]!
    let endOpsExpr :=
      if endIdx == steps.size then mkConst opsDefName
      else mkConst (intName s!"{pfx}Ops_{ckptIdx}")
    if endIdx < steps.size then
      addDecl (.defnDecl {
        name := intName s!"{pfx}Ops_{ckptIdx}", levelParams := [], type := arrOp,
        value := arrayExprToLean opTy (endOps.map narrowOpToExpr), hints := .abbrev, safety := .safe
      })
    let chunkStartE := mkAppN pfoConst #[types, mkNatLit totalLocals, mkNatLit curCkptLim, curCkptOpsExpr, ctrlListToExpr curCkptCtrl, mkR curCkptPos]
    let chunkEndE := mkAppN pfoConst #[types, mkNatLit totalLocals, mkNatLit endLim, endOpsExpr, ctrlListToExpr endCtrl, mkR endPos]

    let rec buildSub (i : Nat) (curV : Expr) : MetaM Expr := do
      if i < endIdx then
        let (byte, argK, delta, _, cCtrl, nCtrl, cPos, nPos, k) := steps[i]!
        let head :: tail := cCtrl | unreachable!
        let cCtrlE := ctrlListToExpr cCtrl
        let nCtrlE := ctrlListToExpr nCtrl
        let cR := mkR cPos; let r1 := mkR (cPos + 1); let nR := mkR nPos
        let hne := mkApp3 (mkConst ``List.cons_ne_nil [0]) (mkConst cf) (ctrlFrameToExpr head) (ctrlListToExpr tail)
        let (_, hu8) := mkReadU8Proof cPos
        let defBt := mkApp2 (mkConst readBlockType) types r1
        let defU32 := mkApp (mkConst readU32) r1
        let defS32 := mkApp2 (mkConst readSigned) (mkNatLit 32) r1
        let (btRes, hbt, u32Res, hu32, s32Res, hs32) := match argK with
          | .none =>
            (defBt, mkApp2 (mkConst ``Eq.refl [1]) boolResTy defBt,
             defU32, mkApp2 (mkConst ``Eq.refl [1]) u32ResTy defU32,
             defS32, mkApp2 (mkConst ``Eq.refl [1]) u64ResTy defS32)
          | .blockType hasRes =>
            let (_, hu8b) := mkReadU8Proof (cPos + 1)
            let bRes := mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``DecodeError)
              (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Bool) brTy)
              (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Bool) brTy (toExpr hasRes) nR)
            let thmN := intName (if hasRes then "readBlockType_7f_ok" else "readBlockType_40_ok")
            let hb := mkAppN (mkConst thmN) #[types, r1, nR, hu8b]
            (bRes, hb, defU32, mkApp2 (mkConst ``Eq.refl [1]) u32ResTy defU32,
             defS32, mkApp2 (mkConst ``Eq.refl [1]) u64ResTy defS32)
          | .u32 v _ =>
            let (b1, hu8b) := mkReadU8Proof (cPos + 1)
            let uRes := mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``DecodeError) u32ProdBr
              (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``UInt32) brTy (toExpr v) nR)
            let hu := mkAppN (mkConst (intName "readU32_1b_ok")) #[r1, nR, toExpr b1, hu8b, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)]
            (defBt, mkApp2 (mkConst ``Eq.refl [1]) boolResTy defBt, uRes, hu,
             defS32, mkApp2 (mkConst ``Eq.refl [1]) u64ResTy defS32)
          | .s32 v nb =>
            let sRes := mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``DecodeError) u64ProdBr
              (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``UInt64) brTy (toExpr v) nR)
            let hs := proveReadSigned (cPos + 1) nb v
            (defBt, mkApp2 (mkConst ``Eq.refl [1]) boolResTy defBt,
             defU32, mkApp2 (mkConst ``Eq.refl [1]) u32ResTy defU32, sRes, hs)
        let mkStep (nextV : Expr) : Expr :=
          let lamR := mkLambda `f .default pfoType (mkAppN (mkBVar 0) #[types, mkNatLit totalLocals, mkNatLit k, nextV, nCtrlE, nR])
          let lamEq := mkApp2 (mkConst ``Eq.refl [1]) lamTy lamR
          mkAppN stepAny #[types, mkNatLit totalLocals, curV, cCtrlE, mkNatLit k, hne, cR, r1, toExpr byte,
                           btRes, u32Res, s32Res, hu8, hbt, hu32, hs32, nextV, nCtrlE, nR, lamEq]
        if i + 1 == endIdx then
          return mkStep endOpsExpr
        else
          let nextVal := match delta with
            | OpsDelta.push op => mkApp3 (mkConst ``Array.push [0]) opTy curV (narrowOpToExpr op)
            | _ => endOpsExpr
          withLetDecl `o arrOp nextVal fun nextV => do
            let eCur := mkAppN pfoConst #[types, mkNatLit totalLocals, mkNatLit (k + 1), curV, cCtrlE, cR]
            let eNext := mkAppN pfoConst #[types, mkNatLit totalLocals, mkNatLit k, nextV, nCtrlE, nR]
            let sPrf := mkStep nextV
            let rest ← buildSub (i + 1) nextV
            let comb := mkApp6 (mkConst ``Eq.trans [1]) resTy eCur eNext chunkEndE sPrf rest
            mkLetFVars #[nextV] comb
      else
        return mkApp2 (mkConst ``Eq.refl [1]) resTy chunkEndE

    let subPrf ← buildSub startIdx curCkptOpsExpr
    let thmName := intName s!"{pfx}Chunk_{ckptIdx}"
    addDecl (.thmDecl {
      name := thmName, levelParams := [],
      type := ← instantiateMVars (← mkEq chunkStartE chunkEndE),
      value := ← instantiateMVars subPrf
    })
    chunkThms := chunkThms.push (chunkStartE, chunkEndE, mkConst thmName)
    ckptIdx := ckptIdx + 1; startIdx := endIdx; curCkptOpsExpr := endOpsExpr
    curCkptPos := endPos; curCkptLim := endLim; curCkptCtrl := endCtrl

  let mut pfoPrf := mkApp2 (mkConst ``Eq.refl [1]) resTy eStart
  let mut curE := eStart
  for (_, eTo, thmC) in chunkThms do
    pfoPrf := mkApp6 (mkConst ``Eq.trans [1]) resTy eStart curE eTo pfoPrf thmC
    curE := eTo
  let prfEq1 := mkApp4 (mkConst eq1) types (mkNatLit totalLocals) (mkNatLit curCkptLim) curCkptOpsExpr
  let prfEnd ← mkCongrFun prfEq1 finalReader
  pfoPrf := mkApp6 (mkConst ``Eq.trans [1]) resTy eStart curE finalRes pfoPrf prfEnd

  let pfoThmName := intName s!"{pfx}_pfo_ok"
  addDecl (.thmDecl { name := pfoThmName, levelParams := [], type := ← instantiateMVars (← mkEq eStart finalRes), value := ← instantiateMVars pfoPrf })

  let hOuterInst := mkApp4 (mkConst outerThmName) (mkConst tailRootC) (mkConst opsDefName) (mkConst tailRootLen) (mkConst pfoThmName)
  let bodyLTree := mkApp3 (mkConst ``List.cons [0]) u8 (toExpr (0x01 : UInt8))
    (mkApp3 (mkConst ``List.cons [0]) u8 (toExpr localCnt.toUInt8)
      (mkApp3 (mkConst ``List.cons [0]) u8 (toExpr (0x7f : UInt8)) (mkConst tailRootC)))
  let fullBaTree := mkApp (mkConst ``ByteArray.mk) (mkApp2 (mkConst ``Array.mk [0]) u8 (← mkAppM ``HAppend.hAppend #[pfxExpr, bodyLTree]))
  let hEqWasm ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``ByteArray) (mkConst wasmConstName))
    (← mkEq (mkConst wasmConstName) fullBaTree)
  let hCongr ← mkAppM ``congrArg #[mkConst ``decodeNarrowWasm, hEqWasm]
  let hFinal ← mkEqTrans hCongr hOuterInst
  let finalTy ← mkEq (mkApp (mkConst ``decodeNarrowWasm) (mkConst wasmConstName))
    (mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``DecodeError) (mkConst ``NarrowModule) (mkConst modDefName))
  addDecl (.thmDecl { name := decodeThmName, levelParams := [], type := ← instantiateMVars finalTy, value := ← instantiateMVars hFinal })
  return (curOps, opTree, opsTreeArrE, opRootLen)

-- Symbolic straight-line / concrete-branch VM tracer
open Lean Meta Elab Command in
private def mkU32List (xs : List Expr) : Expr :=
  let ty := mkConst ``UInt32
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc) (mkApp (mkConst ``List.nil [0]) ty)

open Lean Meta Elab Command in
private def mkU32Array (xs : Array Expr) : Expr :=
  mkApp2 (mkConst ``Array.mk [0]) (mkConst ``UInt32) (mkU32List xs.toList)

open Lean Meta Elab Command in
private def mkLblList (xs : List Expr) : Expr :=
  let ty := mkConst ``Label
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc) (mkApp (mkConst ``List.nil [0]) ty)

open Lean Meta Elab Command in
private def mkVmState (st : SymSt) : Expr :=
  mkApp4 (mkConst ``VmState.mk) (mkNatLit st.pc) (mkU32List st.stack) (mkU32Array st.locals) (mkLblList st.labels)

open Lean Meta Elab Command in
private def mkBlockLbl (targetPc stkH : Nat) (res : Bool) : Expr :=
  mkApp3 (mkConst ``Label.mkBlock) (mkNatLit targetPc) (mkNatLit stkH) (toExpr res)

open Lean Meta Elab Command in
private def mkLoopLbl (targetPc stkH : Nat) (res : Bool) : Expr :=
  mkApp3 (mkConst ``Label.mkLoop) (mkNatLit targetPc) (mkNatLit stkH) (toExpr res)

open Lean Meta Elab Command in
private def mkU32Ite (c : Expr) : MetaM Expr := do
  let dec ← synthInstance (mkApp (mkConst ``Decidable) c)
  return mkApp5 (mkConst ``ite [1]) (mkConst ``UInt32) c dec (toExpr (1 : UInt32)) (toExpr (0 : UInt32))

open Lean Meta Elab Command in
private def stepSymOne (opsExpr : Expr) (opTree : OpTree) (st : SymSt) :
    MetaM (Sum (SymSt × Expr) (Expr × Expr)) := do
  let (op, hop) := proveOpAtFast opTree st.pc
  let stkE := mkU32List st.stack
  let locsE := mkU32Array st.locals
  let lblsE := mkLblList st.labels
  let u32 := mkConst ``UInt32
  match op with
  | .localGet idx =>
    let v := st.locals[idx]!
    let hloc := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) u32) (mkApp2 (mkConst ``Option.some [0]) u32 v)
    let prf := mkAppN (mkConst ``stepOne_localGet) #[opsExpr, mkNatLit st.pc, mkNatLit idx, v, stkE, locsE, lblsE, hop, hloc]
    return .inl ({ st with pc := st.pc + 1, stack := v :: st.stack, stackVal := st.localsVal[idx]! :: st.stackVal }, prf)
  | .localSet idx =>
    let v :: rest := st.stack | throwError "stack underflow localSet"
    let vv :: restV := st.stackVal | unreachable!
    let prf := mkAppN (mkConst ``stepOne_localSet) #[opsExpr, mkNatLit st.pc, mkNatLit idx, v, mkU32List rest, locsE, lblsE, hop, mkNatLt idx st.locals.size]
    return .inl ({ st with pc := st.pc + 1, stack := rest, stackVal := restV, locals := st.locals.set! idx v, localsVal := st.localsVal.set! idx vv }, prf)
  | .localTee idx =>
    let v :: rest := st.stack | throwError "stack underflow localTee"
    let vv :: _ := st.stackVal | unreachable!
    let prf := mkAppN (mkConst ``stepOne_localTee) #[opsExpr, mkNatLit st.pc, mkNatLit idx, v, mkU32List rest, locsE, lblsE, hop, mkNatLt idx st.locals.size]
    return .inl ({ st with pc := st.pc + 1, locals := st.locals.set! idx v, localsVal := st.localsVal.set! idx vv }, prf)
  | .i32Const v =>
    let ve := toExpr v
    let prf := mkAppN (mkConst ``stepOne_i32Const) #[opsExpr, mkNatLit st.pc, ve, stkE, locsE, lblsE, hop]
    return .inl ({ st with pc := st.pc + 1, stack := ve :: st.stack, stackVal := some v :: st.stackVal }, prf)
  | .alu .i32Eqz =>
    let a :: rest := st.stack | throwError "underflow eqz"
    let av :: restV := st.stackVal | unreachable!
    let resE ← mkU32Ite (← mkEq (← mkAppM ``BEq.beq #[a, toExpr (0 : UInt32)]) (mkConst ``Bool.true))
    let resV := av.map fun x => if x == 0 then (1 : UInt32) else 0
    let prf := mkAppN (mkConst ``stepOne_alu_eqz) #[opsExpr, mkNatLit st.pc, a, mkU32List rest, locsE, lblsE, hop]
    return .inl ({ st with pc := st.pc + 1, stack := resE :: rest, stackVal := resV :: restV }, prf)
  | .alu symOp =>
    let b :: a :: rest := st.stack | throwError "underflow alu"
    let bv :: av :: restV := st.stackVal | unreachable!
    let (thmName, resE, resV) ← match symOp with
      | .i32Add => pure (``stepOne_alu_add, ← mkAppM ``HAdd.hAdd #[a, b], match av, bv with | some x, some y => some (x + y) | _, _ => none)
      | .i32And => pure (``stepOne_alu_and, ← mkAppM ``HAnd.hAnd #[a, b], match av, bv with | some x, some y => some (x &&& y) | _, _ => none)
      | .i32Or  => pure (``stepOne_alu_or,  ← mkAppM ``HOr.hOr   #[a, b], match av, bv with | some x, some y => some (x ||| y) | _, _ => none)
      | .i32Xor => pure (``stepOne_alu_xor, ← mkAppM ``HXor.hXor #[a, b], match av, bv with | some x, some y => some (x ^^^ y) | _, _ => none)
      | .i32Shl => pure (``stepOne_alu_shl, ← mkAppM ``HShiftLeft.hShiftLeft #[a, b], match av, bv with | some x, some y => some (x <<< y) | _, _ => none)
      | .i32ShrU => pure (``stepOne_alu_shrU, ← mkAppM ``HShiftRight.hShiftRight #[a, b], match av, bv with | some x, some y => some (x >>> y) | _, _ => none)
      | .i32Eq => pure (``stepOne_alu_eq, ← mkU32Ite (← mkEq (← mkAppM ``BEq.beq #[a, b]) (mkConst ``Bool.true)), match av, bv with | some x, some y => some (if x == y then 1 else 0) | _, _ => none)
      | .i32LtU => pure (``stepOne_alu_ltU, ← mkU32Ite (← mkAppM ``LT.lt #[a, b]), match av, bv with | some x, some y => some (if x < y then 1 else 0) | _, _ => none)
      | .i32GeU => pure (``stepOne_alu_geU, ← mkU32Ite (← mkAppM ``LE.le #[b, a]), match av, bv with | some x, some y => some (if y ≤ x then 1 else 0) | _, _ => none)
      | other => throwError "unsupported alu {repr other}"
    let prf := mkAppN (mkConst thmName) #[opsExpr, mkNatLit st.pc, a, b, mkU32List rest, locsE, lblsE, hop]
    return .inl ({ st with pc := st.pc + 1, stack := resE :: rest, stackVal := resV :: restV }, prf)
  | .block endPc res =>
    let prf := mkAppN (mkConst ``stepOne_block) #[opsExpr, mkNatLit st.pc, mkNatLit endPc, toExpr res, stkE, locsE, lblsE, hop]
    return .inl ({ st with pc := st.pc + 1, labels := mkBlockLbl (endPc + 1) st.stack.length res :: st.labels }, prf)
  | .loop res =>
    let prf := mkAppN (mkConst ``stepOne_loop) #[opsExpr, mkNatLit st.pc, toExpr res, stkE, locsE, lblsE, hop]
    return .inl ({ st with pc := st.pc + 1, labels := mkLoopLbl (st.pc + 1) st.stack.length res :: st.labels }, prf)
  | .if_ (some ep) endPc res =>
    let cond :: rest := st.stack | throwError "underflow if_some"
    let some cv :: restV := st.stackVal | throwError "symbolic cond at pc {st.pc}"
    let newLbl := mkBlockLbl (endPc + 1) rest.length res
    if cv == 0 then
      let hc := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
      let prf := mkAppN (mkConst ``stepOne_if_some_else) #[opsExpr, mkNatLit st.pc, mkNatLit ep, mkNatLit endPc, toExpr res, cond, mkU32List rest, locsE, lblsE, hop, hc]
      return .inl ({ st with pc := ep + 1, stack := rest, stackVal := restV, labels := newLbl :: st.labels }, prf)
    else
      let hc := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)
      let prf := mkAppN (mkConst ``stepOne_if_some_then) #[opsExpr, mkNatLit st.pc, mkNatLit ep, mkNatLit endPc, toExpr res, cond, mkU32List rest, locsE, lblsE, hop, hc]
      return .inl ({ st with pc := st.pc + 1, stack := rest, stackVal := restV, labels := newLbl :: st.labels }, prf)
  | .else_ endPc =>
    let [v] := st.stack | throwError "else_ expects 1 val on stack at pc {st.pc}"
    let lbl0 :: restLbls := st.labels | throwError "no label at else_"
    let ep := lbl0.getAppArgs[0]!
    let prf := mkAppN (mkConst ``stepOne_else_val0) #[opsExpr, mkNatLit st.pc, mkNatLit endPc, ep, v, locsE, mkLblList restLbls, hop]
    return .inl ({ st with pc := endPc + 1, labels := restLbls }, prf)
  | .end_ =>
    match st.stack, st.labels with
    | [v], [lbl0] =>
      let ep := lbl0.getAppArgs[0]!
      let prf := mkAppN (mkConst ``stepOne_end_done_val0) #[opsExpr, mkNatLit st.pc, ep, v, locsE, hop]
      let outE := mkApp (mkConst ``VmOutcome.ok) (mkApp2 (mkConst ``Option.some [0]) u32 v)
      return .inr (outE, prf)
    | [v], lbl0 :: l1 :: restLbls =>
      let ep := lbl0.getAppArgs[0]!
      let prf := mkAppN (mkConst ``stepOne_end_cont_val0) #[opsExpr, mkNatLit st.pc, ep, v, locsE, l1, mkLblList restLbls, hop]
      return .inl ({ st with pc := st.pc + 1, labels := l1 :: restLbls }, prf)
    | [], lbl0 :: l1 :: restLbls =>
      let ep := lbl0.getAppArgs[0]!
      let prf := mkAppN (mkConst ``stepOne_end_cont_void0) #[opsExpr, mkNatLit st.pc, ep, locsE, l1, mkLblList restLbls, hop]
      return .inl ({ st with pc := st.pc + 1, labels := l1 :: restLbls }, prf)
    | _, _ => throwError "unsupported end_ at pc {st.pc}"
  | .br 1 =>
    let l0 :: l1 :: restLbls := st.labels | throwError "bad labels at br 1"
    let targetPcE := l1.getAppArgs[0]!
    let some targetPc := targetPcE.nat? | throwError "bad loop targetPc"
    let prf := mkAppN (mkConst ``stepOne_br_loop1) #[opsExpr, mkNatLit st.pc, targetPcE, locsE, l0, mkLblList restLbls, hop]
    return .inl ({ st with pc := targetPc, labels := l1 :: restLbls }, prf)
  | .return_ =>
    let [v] := st.stack | throwError "return_ expects 1 val"
    let outE := mkApp (mkConst ``VmOutcome.ok) (mkApp2 (mkConst ``Option.some [0]) u32 v)
    let prf ← match st.labels with
      | [l0, root] => pure (mkAppN (mkConst ``stepOne_return_1) #[opsExpr, mkNatLit st.pc, root.getAppArgs[0]!, v, locsE, l0, hop])
      | [l0, l1, root] => pure (mkAppN (mkConst ``stepOne_return_2) #[opsExpr, mkNatLit st.pc, root.getAppArgs[0]!, v, locsE, l0, l1, hop])
      | [l0, l1, l2, root] => pure (mkAppN (mkConst ``stepOne_return_3) #[opsExpr, mkNatLit st.pc, root.getAppArgs[0]!, v, locsE, l0, l1, l2, hop])
      | [l0, l1, l2, l3, root] => pure (mkAppN (mkConst ``stepOne_return_4) #[opsExpr, mkNatLit st.pc, root.getAppArgs[0]!, v, locsE, l0, l1, l2, l3, hop])
      | _ => throwError "unsupported return_ label depth {st.labels.length}"
    return .inr (outE, prf)
  | other => throwError "stepSymOne unsupported op {repr other} at pc {st.pc}"

open Lean Meta Elab Command in
private partial def traceUntilPc (opsExpr : Expr) (opTree : OpTree) (stopPc : Nat) (st : SymSt) :
    MetaM (Nat × SymSt × Expr) := do
  if st.pc == stopPc then
    return (0, st, mkApp2 (mkConst ``StepsTo.refl) opsExpr (mkVmState st))
  else
    match ← stepSymOne opsExpr opTree st with
    | .inl (st1, hstep) =>
      let (k, stEnd, hrest) ← traceUntilPc opsExpr opTree stopPc st1
      return (k + 1, stEnd, mkAppN (mkConst ``StepsTo.step) #[opsExpr, mkNatLit k, mkVmState st, mkVmState st1, mkVmState stEnd, hstep, hrest])
    | .inr _ => throwError "halted before reaching stopPc {stopPc} (at pc {st.pc})"

open Lean Meta Elab Command in
private partial def traceUntilHalt (opsExpr : Expr) (opTree : OpTree) (st : SymSt) :
    MetaM (Nat × Expr × Expr) := do
  match ← stepSymOne opsExpr opTree st with
  | .inr (outE, hdone) =>
    return (1, outE, mkAppN (mkConst ``HaltsWith.done) #[opsExpr, mkVmState st, outE, hdone])
  | .inl (st1, hstep) =>
    let (k, outE, hrest) ← traceUntilHalt opsExpr opTree st1
    return (k + 1, outE, mkAppN (mkConst ``HaltsWith.step) #[opsExpr, mkNatLit k, mkVmState st, mkVmState st1, outE, hstep, hrest])

open Lean Meta Elab Command in
private def addStepsLeThm (name : Name) (params : Array Expr) (opsExpr : Expr) (bound : Nat)
    (stStart stEnd : SymSt) (k : Nat) (stepsPrf : Expr) : MetaM Unit := do
  let ty ← mkForallFVars params (mkApp4 (mkConst ``StepsLe) opsExpr (mkNatLit bound) (mkVmState stStart) (mkVmState stEnd))
  let body := mkAppN (mkConst ``StepsLe.of_stepsTo) #[opsExpr, mkNatLit k, mkNatLit bound, mkVmState stStart, mkVmState stEnd, stepsPrf, mkNatLe k bound]
  addDecl (.thmDecl { name, levelParams := [], type := ← instantiateMVars ty, value := ← instantiateMVars (← mkLambdaFVars params body) })

open Lean Meta Elab Command in
private def addHaltsLeThm (name : Name) (params : Array Expr) (opsExpr : Expr) (bound : Nat)
    (stStart : SymSt) (outE : Expr) (k : Nat) (haltsPrf : Expr) : MetaM Unit := do
  let ty ← mkForallFVars params (mkApp4 (mkConst ``HaltsLe) opsExpr (mkNatLit bound) (mkVmState stStart) outE)
  let body := mkAppN (mkConst ``HaltsLe.of_haltsWith) #[opsExpr, mkNatLit k, mkNatLit bound, mkVmState stStart, outE, haltsPrf, mkNatLe k bound]
  addDecl (.thmDecl { name, levelParams := [], type := ← instantiateMVars ty, value := ← instantiateMVars (← mkLambdaFVars params body) })

open Lean Meta Elab Command in
private def addOp0TreeThm (thmName : Name) (opsExpr : Expr) (opTree : OpTree)
    (startPc stopPc opIdx : Nat) (nLocals : Nat) (lbls : List Expr) (storeIdx? : Option Nat := none) : MetaM Unit := do
  let u32 := mkConst ``UInt32
  let mut locVars : Array (Name × Expr) := #[]
  for i in [:nLocals] do
    if i != opIdx then locVars := locVars.push (Name.mkSimple s!"l{i}", u32)
  withLocalDeclD `op (mkConst ``Op4) fun opVar =>
  withLocalDeclsD (locVars.map fun (n, t) => (n, fun _ => pure t)) fun lFVars => do
    let mkLocs (opE : Expr) : Array Expr := Id.run do
      let mut arr : Array Expr := #[]
      let mut j := 0
      for i in [:nLocals] do
        if i == opIdx then arr := arr.push opE
        else arr := arr.push lFVars[j]!; j := j + 1
      arr
    let mkStartSt (opE : Expr) (opVal? : Option UInt32) : SymSt :=
      { pc := startPc, stack := [], locals := mkLocs opE, labels := lbls, stackVal := [],
        localsVal := Array.ofFn (n := nLocals) fun i => if i.val == opIdx then opVal? else none }
    let mkEndSt (opE valE : Expr) : SymSt :=
      match storeIdx? with
      | some si => { pc := stopPc, stack := [], locals := (mkLocs opE).set! si valE, labels := lbls, stackVal := [], localsVal := #[] }
      | none => { pc := stopPc, stack := [valE], locals := mkLocs opE, labels := lbls, stackVal := [], localsVal := #[] }
    let motive ← withLocalDeclD `o (mkConst ``Op4) fun o => do
      let s0 := mkStartSt (mkApp (mkConst ``Op4.toCode) o) none
      let s1 := mkEndSt (mkApp (mkConst ``Op4.toCode) o) (mkApp2 (mkConst ``swar3Op) o (mkConst ``swar3Init079))
      mkLambdaFVars #[o] (mkApp4 (mkConst ``StepsLe) opsExpr (mkNatLit 40) (mkVmState s0) (mkVmState s1))
    let mut alts : Array Expr := #[]
    for op in allOp4 do
      let s0 := mkStartSt (toExpr op.toCode) (some op.toCode)
      let (k, sEnd, htr) ← traceUntilPc opsExpr opTree stopPc s0
      alts := alts.push (mkAppN (mkConst ``StepsLe.of_stepsTo) #[opsExpr, mkNatLit k, mkNatLit 40, mkVmState s0, mkVmState sEnd, htr, mkNatLe k 40])
    let recApp := mkAppN (mkConst ``Op4.casesOn [0]) (#[motive, opVar] ++ alts)
    let params := #[opVar] ++ lFVars
    addDecl (.thmDecl { name := thmName, levelParams := [], type := ← instantiateMVars (← mkForallFVars params (motive.beta #[opVar])), value := ← instantiateMVars (← mkLambdaFVars params recApp) })

open Lean Meta Elab Command in
private def addOp1DispatchThm (thmName : Name) (opsExpr : Expr) (opTree : OpTree)
    (startPc stopPc opIdx valIdx : Nat) (nLocals : Nat) (lbls : List Expr) (storeIdx? : Option Nat := none) : MetaM Unit := do
  let u32 := mkConst ``UInt32
  let mut locVars : Array (Name × Expr) := #[]
  for i in [:nLocals] do
    if i != opIdx then locVars := locVars.push (Name.mkSimple s!"l{i}", u32)
  withLocalDeclD `op (mkConst ``Op4) fun opVar =>
  withLocalDeclsD (locVars.map fun (n, t) => (n, fun _ => pure t)) fun lFVars => do
    let valVar := lFVars[if valIdx < opIdx then valIdx else valIdx - 1]!
    let mkLocs (opE : Expr) : Array Expr := Id.run do
      let mut arr : Array Expr := #[]
      let mut j := 0
      for i in [:nLocals] do
        if i == opIdx then arr := arr.push opE
        else arr := arr.push lFVars[j]!; j := j + 1
      arr
    let mkStartSt (opE : Expr) (opVal? : Option UInt32) : SymSt :=
      { pc := startPc, stack := [], locals := mkLocs opE, labels := lbls, stackVal := [],
        localsVal := Array.ofFn (n := nLocals) fun i => if i.val == opIdx then opVal? else none }
    let mkEndSt (opE valE : Expr) : SymSt :=
      match storeIdx? with
      | some si => { pc := stopPc, stack := [], locals := (mkLocs opE).set! si valE, labels := lbls, stackVal := [], localsVal := #[] }
      | none => { pc := stopPc, stack := [valE], locals := mkLocs opE, labels := lbls, stackVal := [], localsVal := #[] }
    let motive ← withLocalDeclD `o (mkConst ``Op4) fun o => do
      let s0 := mkStartSt (mkApp (mkConst ``Op4.toCode) o) none
      let s1 := mkEndSt (mkApp (mkConst ``Op4.toCode) o) (mkApp2 (mkConst ``swar3Op) o valVar)
      mkLambdaFVars #[o] (mkApp4 (mkConst ``StepsLe) opsExpr (mkNatLit 45) (mkVmState s0) (mkVmState s1))
    let mut alts : Array Expr := #[]
    for op in allOp4 do
      let s0 := mkStartSt (toExpr op.toCode) (some op.toCode)
      let (k, sEnd, htr) ← traceUntilPc opsExpr opTree stopPc s0
      alts := alts.push (mkAppN (mkConst ``StepsLe.of_stepsTo) #[opsExpr, mkNatLit k, mkNatLit 45, mkVmState s0, mkVmState sEnd, htr, mkNatLe k 45])
    let recApp := mkAppN (mkConst ``Op4.casesOn [0]) (#[motive, opVar] ++ alts)
    let params := #[opVar] ++ lFVars
    addDecl (.thmDecl { name := thmName, levelParams := [], type := ← instantiateMVars (← mkForallFVars params (motive.beta #[opVar])), value := ← instantiateMVars (← mkLambdaFVars params recApp) })

-- Generate kernel-verified decode proofs AND symbolic execution trace lemmas for BOTH checkers!
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let (_, swarTree, swarOpsE, swarLenThm) ← proveSingleCheckDecode
    "swar3" ``swar3Fast079Wasm swar3Fast079Wasm
    (intName "swar3Fast079Mod") (intName "swar3Fast079Ops") (intName "swar3Fast079_decode")
  let (_, algTree, algOpsE, algLenThm) ← proveSingleCheckDecode
    "alg5" ``algebraic5RuleWasm algebraic5RuleWasm
    (intName "algebraic5RuleMod") (intName "algebraic5RuleOps") (intName "algebraic5Rule_decode")

  let _ := (swarLenThm, algLenThm)
  let u32 := mkConst ``UInt32
  let swarRootLbl := mkBlockLbl 583 0 true

  withLocalDeclD `w u32 fun w => do
    let s0 : SymSt := { pc := 0, stack := [], locals := #[w, toExpr (0:UInt32), toExpr (0:UInt32), toExpr (0:UInt32), toExpr (0:UInt32), toExpr (0:UInt32), toExpr (0:UInt32), toExpr (0:UInt32)], labels := [swarRootLbl], stackVal := [], localsVal := Array.replicate 8 none }
    let (k, s1, prf) ← traceUntilPc swarOpsE swarTree 13 s0
    addStepsLeThm (intName "swar3_trace_0_13") #[w] swarOpsE 15 s0 s1 k prf
  withLocalDeclsD ((Array.range 8).map fun i => (Name.mkSimple s!"l{i}", fun _ => pure u32)) fun ls => do
    let s0 : SymSt := { pc := 14, stack := [], locals := ls, labels := [mkBlockLbl 17 0 false, swarRootLbl], stackVal := [], localsVal := Array.replicate 8 none }
    let (k, outE, prf) ← traceUntilHalt swarOpsE swarTree s0
    addHaltsLeThm (intName "swar3_trace_14_ret") ls swarOpsE 5 s0 outE k prf
  withLocalDeclsD ((Array.range 8).map fun i => (Name.mkSimple s!"l{i}", fun _ => pure u32)) fun ls => do
    let s0 : SymSt := { pc := 17, stack := [], locals := ls, labels := [swarRootLbl], stackVal := [], localsVal := Array.replicate 8 none }
    let (k, s1, prf) ← traceUntilPc swarOpsE swarTree 25 s0
    addStepsLeThm (intName "swar3_trace_17_25") ls swarOpsE 10 s0 s1 k prf
  addOp0TreeThm (intName "swar3_trace_lhs_op0") swarOpsE swarTree 25 132 3 8 [swarRootLbl] (some 5)
  addOp1DispatchThm (intName "swar3_trace_lhs_op1") swarOpsE swarTree 132 299 4 5 8 [swarRootLbl] (some 6)
  withLocalDeclsD ((Array.range 8).map fun i => (Name.mkSimple s!"l{i}", fun _ => pure u32)) fun ls => do
    let s0 : SymSt := { pc := 299, stack := [], locals := ls, labels := [swarRootLbl], stackVal := [], localsVal := Array.replicate 8 none }
    let (k, s1, prf) ← traceUntilPc swarOpsE swarTree 307 s0
    addStepsLeThm (intName "swar3_trace_299_307") ls swarOpsE 10 s0 s1 k prf
  addOp0TreeThm (intName "swar3_trace_rhs_op0") swarOpsE swarTree 307 414 3 8 [swarRootLbl] (some 5)
  addOp1DispatchThm (intName "swar3_trace_rhs_op1") swarOpsE swarTree 414 580 4 5 8 [swarRootLbl] none
  withLocalDeclD `rv u32 fun rv =>
  withLocalDeclsD ((Array.range 8).map fun i => (Name.mkSimple s!"l{i}", fun _ => pure u32)) fun ls => do
    let s0 : SymSt := { pc := 580, stack := [rv], locals := ls, labels := [swarRootLbl], stackVal := [none], localsVal := Array.replicate 8 none }
    let (k, outE, prf) ← traceUntilHalt swarOpsE swarTree s0
    addHaltsLeThm (intName "swar3_trace_580_halt") (#[rv] ++ ls) swarOpsE 5 s0 outE k prf
  let (_, hop13) := proveOpAtFast swarTree 13
  addDecl (.thmDecl {
    name := intName "swar3_op_13", levelParams := [],
    type := ← mkEq (← mkAppM ``GetElem?.getElem? #[swarOpsE, mkNatLit 13]) (mkApp2 (mkConst ``Option.some [0]) (mkConst ``NarrowOp) (narrowOpToExpr (.if_ none 16 false))),
    value := hop13
  })

  let algRootLbl := mkBlockLbl 553 0 true
  let algLoopLbls := [mkLoopLbl 249 0 false, mkBlockLbl 551 0 false, algRootLbl]
  let mkAlgOpAt (pc : Nat) (nm : String) : MetaM Unit := do
    let (op, hop) := proveOpAtFast algTree pc
    addDecl (.thmDecl {
      name := intName nm, levelParams := [],
      type := ← mkEq (← mkAppM ``GetElem?.getElem? #[algOpsE, mkNatLit pc]) (mkApp2 (mkConst ``Option.some [0]) (mkConst ``NarrowOp) (narrowOpToExpr op)),
      value := hop
    })

  withLocalDeclD `w u32 fun w => do
    let s0 : SymSt := { pc := 0, stack := [], locals := #[w, toExpr (0:UInt32), toExpr (0:UInt32), toExpr (0:UInt32), toExpr (0:UInt32), toExpr (0:UInt32), toExpr (0:UInt32), toExpr (0:UInt32), toExpr (0:UInt32), toExpr (0:UInt32)], labels := [algRootLbl], stackVal := [], localsVal := Array.replicate 10 none }
    let (k, s1, prf) ← traceUntilPc algOpsE algTree 13 s0
    addStepsLeThm (intName "alg5_trace_0_13") #[w] algOpsE 15 s0 s1 k prf

  let addAlgSeg (nm : String) (p0 p1 bound : Nat) (lbls : List Expr) : MetaM Unit :=
    withLocalDeclsD ((Array.range 10).map fun i => (Name.mkSimple s!"l{i}", fun _ => pure u32)) fun ls => do
      let s0 : SymSt := { pc := p0, stack := [], locals := ls, labels := lbls, stackVal := [], localsVal := Array.replicate 10 none }
      let (k, s1, prf) ← traceUntilPc algOpsE algTree p1 s0
      addStepsLeThm (intName nm) ls algOpsE bound s0 s1 k prf

  let addAlgHalt (nm : String) (p0 bound : Nat) (lbls : List Expr) : MetaM Unit :=
    withLocalDeclsD ((Array.range 10).map fun i => (Name.mkSimple s!"l{i}", fun _ => pure u32)) fun ls => do
      let s0 : SymSt := { pc := p0, stack := [], locals := ls, labels := lbls, stackVal := [], localsVal := Array.replicate 10 none }
      let (k, outE, prf) ← traceUntilHalt algOpsE algTree s0
      addHaltsLeThm (intName nm) ls algOpsE bound s0 outE k prf

  addAlgHalt "alg5_trace_14_ret" 14 5 [mkBlockLbl 17 0 false, algRootLbl]
  addAlgSeg  "alg5_trace_17_52" 17 52 40 [algRootLbl]
  addAlgHalt "alg5_trace_53_ret" 53 5 [mkBlockLbl 56 0 false, algRootLbl]
  addAlgSeg  "alg5_trace_56_97" 56 97 45 [algRootLbl]
  addAlgSeg  "alg5_trace_98_139" 98 139 45 [mkBlockLbl 144 0 false, algRootLbl]
  addAlgHalt "alg5_trace_140_ret" 140 5 [mkBlockLbl 143 0 false, mkBlockLbl 144 0 false, algRootLbl]
  addAlgSeg  "alg5_trace_143_144" 143 144 2 [mkBlockLbl 144 0 false, algRootLbl]
  addAlgSeg  "alg5_trace_144_151" 144 151 10 [algRootLbl]
  addAlgSeg  "alg5_trace_152_181" 152 181 35 [mkBlockLbl 186 0 false, algRootLbl]
  addAlgHalt "alg5_trace_182_ret" 182 5 [mkBlockLbl 185 0 false, mkBlockLbl 186 0 false, algRootLbl]
  addAlgSeg  "alg5_trace_185_186" 185 186 2 [mkBlockLbl 186 0 false, algRootLbl]

  addAlgSeg  "alg5_trace_186_193" 186 193 10 [algRootLbl]
  addAlgSeg  "alg5_trace_194_210" 194 210 5 [mkBlockLbl 210 0 true, algRootLbl]
  addAlgSeg  "alg5_trace_196_198" 196 198 5 [mkBlockLbl 210 0 true, algRootLbl]
  addAlgSeg  "alg5_trace_199_210" 199 210 5 [mkBlockLbl 209 0 true, mkBlockLbl 210 0 true, algRootLbl]
  addAlgSeg  "alg5_trace_201_203" 201 203 5 [mkBlockLbl 209 0 true, mkBlockLbl 210 0 true, algRootLbl]
  addAlgSeg  "alg5_trace_204_210" 204 210 6 [mkBlockLbl 208 0 true, mkBlockLbl 209 0 true, mkBlockLbl 210 0 true, algRootLbl]
  addAlgSeg  "alg5_trace_206_210" 206 210 6 [mkBlockLbl 208 0 true, mkBlockLbl 209 0 true, mkBlockLbl 210 0 true, algRootLbl]
  withLocalDeclD `cl u32 fun cl =>
  withLocalDeclsD ((Array.range 10).map fun i => (Name.mkSimple s!"l{i}", fun _ => pure u32)) fun ls => do
    let s0 : SymSt := { pc := 210, stack := [cl], locals := ls, labels := [algRootLbl], stackVal := [none], localsVal := Array.replicate 10 none }
    let (k, s1, prf) ← traceUntilPc algOpsE algTree 213 s0
    addStepsLeThm (intName "alg5_trace_210_213") (#[cl] ++ ls) algOpsE 5 s0 s1 k prf

  let r4Lbls := [mkBlockLbl 245 0 false, algRootLbl]
  addAlgSeg  "alg5_trace_214_221" 214 221 10 r4Lbls
  addAlgSeg  "alg5_trace_222_238" 222 238 5 (mkBlockLbl 238 0 true :: r4Lbls)
  addAlgSeg  "alg5_trace_224_226" 224 226 5 (mkBlockLbl 238 0 true :: r4Lbls)
  addAlgSeg  "alg5_trace_227_238" 227 238 5 (mkBlockLbl 237 0 true :: mkBlockLbl 238 0 true :: r4Lbls)
  addAlgSeg  "alg5_trace_229_231" 229 231 5 (mkBlockLbl 237 0 true :: mkBlockLbl 238 0 true :: r4Lbls)
  addAlgSeg  "alg5_trace_232_238" 232 238 6 (mkBlockLbl 236 0 true :: mkBlockLbl 237 0 true :: mkBlockLbl 238 0 true :: r4Lbls)
  addAlgSeg  "alg5_trace_234_238" 234 238 6 (mkBlockLbl 236 0 true :: mkBlockLbl 237 0 true :: mkBlockLbl 238 0 true :: r4Lbls)
  withLocalDeclD `cr u32 fun cr =>
  withLocalDeclsD ((Array.range 10).map fun i => (Name.mkSimple s!"l{i}", fun _ => pure u32)) fun ls => do
    let s0 : SymSt := { pc := 238, stack := [cr], locals := ls, labels := r4Lbls, stackVal := [none], localsVal := Array.replicate 10 none }
    let (k, s1, prf) ← traceUntilPc algOpsE algTree 240 s0
    addStepsLeThm (intName "alg5_trace_238_240") (#[cr] ++ ls) algOpsE 5 s0 s1 k prf
  addAlgHalt "alg5_trace_241_ret" 241 5 (mkBlockLbl 244 0 false :: r4Lbls)
  addAlgSeg  "alg5_trace_244_245" 244 245 2 r4Lbls

  addAlgSeg  "alg5_trace_245_249" 245 249 6 [algRootLbl]
  addOp0TreeThm (intName "alg5_trace_op0") algOpsE algTree 249 356 3 10 algLoopLbls (some 7)
  addOp1DispatchThm (intName "alg5_trace_op1") algOpsE algTree 356 523 4 7 10 algLoopLbls (some 7)
  addAlgSeg  "alg5_trace_523_524" 523 524 2 algLoopLbls
  addAlgSeg  "alg5_trace_539_loop" 539 249 12 (mkBlockLbl 549 0 false :: algLoopLbls)
  let p1Lbls := mkBlockLbl 549 0 false :: algLoopLbls
  addAlgSeg  "alg5_trace_525_530" 525 530 8 p1Lbls
  addAlgHalt "alg5_trace_531_ret" 531 5 (mkBlockLbl 534 0 false :: p1Lbls)
  addAlgHalt "alg5_trace_534_ret" 534 6 p1Lbls

  for (pc, nm) in [(13, "alg5_op_13"), (52, "alg5_op_52"), (97, "alg5_op_97"), (139, "alg5_op_139"),
                   (151, "alg5_op_151"), (181, "alg5_op_181"), (193, "alg5_op_193"), (198, "alg5_op_198"),
                   (203, "alg5_op_203"), (213, "alg5_op_213"), (221, "alg5_op_221"), (226, "alg5_op_226"),
                   (231, "alg5_op_231"), (240, "alg5_op_240"), (524, "alg5_op_524"), (530, "alg5_op_530")] do
    mkAlgOpAt pc nm

private theorem swar3Fast079Ops_size : swar3Fast079Ops.size = 583 := swar3_olen_0_583
private theorem algebraic5RuleOps_size : algebraic5RuleOps.size = 553 := alg5_olen_0_553

private theorem swar3_opsTree_correct (p q : Prog2) (x : Fin 16) :
    (runSteps swar3Fast079Ops true 4096
      { pc := 0, stack := [],
        locals := #[packPairWord p q x, 0, 0, 0, 0, 0, 0, 0],
        labels := [Label.mkBlock 583 0 true] } 0).outcome =
      .ok (some (if p.equivBool q then 1 else 0)) := by
  have hHalts : HaltsLe swar3Fast079Ops 220
      { pc := 0, stack := [],
        locals := #[packPairWord p q x, 0, 0, 0, 0, 0, 0, 0],
        labels := [Label.mkBlock 583 0 true] }
      (.ok (some (if p.equivBool q then 1 else 0))) := by
    have h0 := swar3_trace_0_13 (packPairWord p q x)
    rw [packPairWord_and_255, packPairWord_shr8_and_255] at h0
    by_cases hpq : p = q
    · subst hpq
      have hcond : (if packProg8 p == packProg8 p then (1 : UInt32) else 0) ≠ 0 := by simp
      have h14 := h0.then_step (stepOne_if_none_then _ _ _ _ _ _ _ _ swar3_op_13 hcond)
      have hret := swar3_trace_14_ret (packPairWord p p x) (packProg8 p) (packProg8 p) 0 0 0 0 0
      have heqv : p.equivBool p = true := (Prog2.equivBool_eq_true_iff p p).mpr (fun _ => rfl)
      rw [heqv]; simp only [↓reduceIte]
      exact (h14.halts hret).weaken (by decide)
    · have hneq : packProg8 p ≠ packProg8 q := fun h => hpq ((packProg8_eq_iff p q).mp h)
      have hcond : (if packProg8 p == packProg8 q then (1 : UInt32) else 0) = 0 := by simp [hneq]
      have h17 := h0.then_step (stepOne_if_none_skip _ _ _ _ _ _ _ _ swar3_op_13 hcond)
      have h1 := swar3_trace_17_25 (packPairWord p q x) (packProg8 p) (packProg8 q) 0 0 0 0 0
      rw [packProg8_and_15, packProg8_shr4] at h1
      have h2 := swar3_trace_lhs_op0 p.op0 (packPairWord p q x) (packProg8 p) (packProg8 q) p.op1.toCode 0 0 0
      have h3 := swar3_trace_lhs_op1 p.op1 (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode (swar3Op p.op0 swar3Init079) 0 0
      have h4 := swar3_trace_299_307 (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode p.op1.toCode (swar3Op p.op0 swar3Init079) (swar3Op p.op1 (swar3Op p.op0 swar3Init079)) 0
      rw [packProg8_and_15, packProg8_shr4] at h4
      have h5 := swar3_trace_rhs_op0 q.op0 (packPairWord p q x) (packProg8 p) (packProg8 q) q.op1.toCode (swar3Op p.op0 swar3Init079) (swar3Op p.op1 (swar3Op p.op0 swar3Init079)) 0
      have h6 := swar3_trace_rhs_op1 q.op1 (packPairWord p q x) (packProg8 p) (packProg8 q) q.op0.toCode (swar3Op q.op0 swar3Init079) (swar3Op p.op1 (swar3Op p.op0 swar3Init079)) 0
      have h7 := swar3_trace_580_halt (swar3Op q.op1 (swar3Op q.op0 swar3Init079)) (packPairWord p q x) (packProg8 p) (packProg8 q) q.op0.toCode q.op1.toCode (swar3Op q.op0 swar3Init079) (swar3Op p.op1 (swar3Op p.op0 swar3Init079)) 0
      have hOut : (if swar3Op q.op1 (swar3Op q.op0 swar3Init079) == swar3Op p.op1 (swar3Op p.op0 swar3Init079) then (1 : UInt32) else 0) =
                  (if p.equivBool q then 1 else 0) := by
        change (if swar3Eval079 q == swar3Eval079 p then (1 : UInt32) else 0) = _
        cases hb : p.equivBool q with
        | true =>
          have heq := (swar3Eval_eq_iff_equiv p q).mpr ((Prog2.equivBool_eq_true_iff p q).mp hb)
          simp [heq]
        | false =>
          have hne : swar3Eval079 q ≠ swar3Eval079 p := fun h => by
            have := (Prog2.equivBool_eq_true_iff p q).mpr ((swar3Eval_eq_iff_equiv p q).mp h.symm)
            rw [this] at hb; cases hb
          simp [hne]
      rw [hOut] at h7
      exact (((((((h17.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).halts h7).weaken (by decide)
  exact hHalts.runSteps_outcome (by decide)

private def alg5IdPairExpr (a b : Op4) : UInt32 :=
  let ac := a.toCode; let bc := b.toCode
  ((((((if ac == bc then (1 : UInt32) else 0) &&& (((2553 : UInt32) >>> ac) &&& 1)) |||
      ((if ac == 1 then (1 : UInt32) else 0) &&& (if bc == 2 then (1 : UInt32) else 0))) |||
     ((if ac == 2 then (1 : UInt32) else 0) &&& (if bc == 1 then (1 : UInt32) else 0))) |||
    ((if ac == 9 then (1 : UInt32) else 0) &&& (if bc == 10 then (1 : UInt32) else 0))) |||
   ((if ac == 10 then (1 : UInt32) else 0) &&& (if bc == 9 then (1 : UInt32) else 0)))

private theorem alg5IdPairExpr_eq (a b : Op4) :
    alg5IdPairExpr a b = if isIdPair ⟨a, b⟩ then 1 else 0 := by
  unfold alg5IdPairExpr; cases a <;> cases b <;> rfl

private def alg5CommExpr (a b : Op4) : UInt32 :=
  let ac := a.toCode; let bc := b.toCode
  (((((488 : UInt32) >>> ac) &&& ((488 : UInt32) >>> bc)) &&& 1) |||
   ((if ac == 3 then (1 : UInt32) else 0) &&& (((3584 : UInt32) >>> bc) &&& 1))) |||
  ((if bc == 3 then (1 : UInt32) else 0) &&& (((3584 : UInt32) >>> ac) &&& 1))

private theorem alg5CommExpr_eq (a b : Op4) :
    alg5CommExpr a b = if commutes a b then 1 else 0 := by
  unfold alg5CommExpr; cases a <;> cases b <;> rfl

private def collapseIdemCode (a b : Op4) : UInt32 :=
  match collapseIdem a b with
  | some c => c.toCode
  | none => 16

private theorem alg5_collapse_lhs (l0 l1 : Op4) (v0 v1 v2 v5 v6 v7 v8 v9 : UInt32) :
    StepsLe algebraic5RuleOps 35
      { pc := 186, stack := [], locals := #[v0, v1, v2, l0.toCode, l1.toCode, v5, v6, v7, v8, v9], labels := [Label.mkBlock 553 0 true] }
      { pc := 210, stack := [collapseIdemCode l0 l1], locals := #[v0, v1, v2, l0.toCode, l1.toCode, v5, v6, v7, v8, v9], labels := [Label.mkBlock 553 0 true] } := by
  have h0 := alg5_trace_186_193 v0 v1 v2 l0.toCode l1.toCode v5 v6 v7 v8 v9
  by_cases h1 : l0 = l1 ∧ (l0 = .lo ∨ l0 = .hi)
  · rcases h1 with ⟨rfl, rfl | rfl⟩ <;>
    · have h1a := h0.then_step (stepOne_if_some_then _ _ _ _ _ _ _ _ _ alg5_op_193 rfl)
      exact (h1a.trans (alg5_trace_194_210 v0 v1 v2 _ _ v5 v6 v7 v8 v9)).weaken (by decide)
  · have hc1 : (((if l0.toCode == l1.toCode then (1 : UInt32) else 0) &&& (if (14 : UInt32) ≤ l0.toCode then 1 else 0)) == 0) = true := by
      revert h1; cases l0 <;> cases l1 <;> decide
    have h1b := h0.then_step (stepOne_if_some_else _ _ _ _ _ _ _ _ _ alg5_op_193 hc1)
    have h2 := h1b.trans (alg5_trace_196_198 v0 v1 v2 l0.toCode l1.toCode v5 v6 v7 v8 v9)
    by_cases h2id : l0 = .id
    · subst h2id
      have h2a := h2.then_step (stepOne_if_some_then _ _ _ _ _ _ _ _ _ alg5_op_198 rfl)
      have hcol : collapseIdemCode .id l1 = l1.toCode := by cases l1 <;> rfl
      rw [hcol]
      exact (h2a.trans (alg5_trace_199_210 v0 v1 v2 Op4.id.toCode l1.toCode v5 v6 v7 v8 v9)).weaken (by decide)
    · have hc2 : ((if l0.toCode == 0 then (1 : UInt32) else 0) == 0) = true := by
        have hne : l0.toCode ≠ 0 := fun h => h2id (op4_toCode_inj h)
        simp [hne]
      have h2b := h2.then_step (stepOne_if_some_else _ _ _ _ _ _ _ _ _ alg5_op_198 hc2)
      have h3 := h2b.trans (alg5_trace_201_203 v0 v1 v2 l0.toCode l1.toCode v5 v6 v7 v8 v9)
      by_cases h3id : l1 = .id
      · subst h3id
        have h3a := h3.then_step (stepOne_if_some_then _ _ _ _ _ _ _ _ _ alg5_op_203 rfl)
        have hcol : collapseIdemCode l0 .id = l0.toCode := by revert h2id; cases l0 <;> decide
        rw [hcol]
        exact (h3a.trans (alg5_trace_204_210 v0 v1 v2 l0.toCode Op4.id.toCode v5 v6 v7 v8 v9)).weaken (by decide)
      · have hc3 : ((if l1.toCode == 0 then (1 : UInt32) else 0) == 0) = true := by
          have hne : l1.toCode ≠ 0 := fun h => h3id (op4_toCode_inj h)
          simp [hne]
        have h3b := h3.then_step (stepOne_if_some_else _ _ _ _ _ _ _ _ _ alg5_op_203 hc3)
        have hcol : collapseIdemCode l0 l1 = 16 := by
          have hnone : collapseIdem l0 l1 = none := by
            unfold collapseIdem
            have h1f : (l0 == l1 && (l0 == .lo || l0 == .hi)) = false := by
              revert h1; cases l0 <;> cases l1 <;> decide
            have h2f : (l0 == .id) = false := by revert h2id; cases l0 <;> decide
            have h3f : (l1 == .id) = false := by revert h3id; cases l1 <;> decide
            simp [h1f, h2f, h3f]
          simp [collapseIdemCode, hnone]
        rw [hcol]
        exact (h3b.trans (alg5_trace_206_210 v0 v1 v2 l0.toCode l1.toCode v5 v6 v7 v8 v9)).weaken (by decide)

private theorem alg5_collapse_rhs (r0 r1 : Op4) (v0 v1 v2 v3 v4 v7 v8 v9 : UInt32) :
    StepsLe algebraic5RuleOps 35
      { pc := 214, stack := [], locals := #[v0, v1, v2, v3, v4, r0.toCode, r1.toCode, v7, v8, v9],
        labels := [Label.mkBlock 245 0 false, Label.mkBlock 553 0 true] }
      { pc := 238, stack := [collapseIdemCode r0 r1], locals := #[v0, v1, v2, v3, v4, r0.toCode, r1.toCode, v7, v8, v9],
        labels := [Label.mkBlock 245 0 false, Label.mkBlock 553 0 true] } := by
  have h0 := alg5_trace_214_221 v0 v1 v2 v3 v4 r0.toCode r1.toCode v7 v8 v9
  by_cases h1 : r0 = r1 ∧ (r0 = .lo ∨ r0 = .hi)
  · rcases h1 with ⟨rfl, rfl | rfl⟩ <;>
    · have h1a := h0.then_step (stepOne_if_some_then _ _ _ _ _ _ _ _ _ alg5_op_221 rfl)
      exact (h1a.trans (alg5_trace_222_238 v0 v1 v2 v3 v4 _ _ v7 v8 v9)).weaken (by decide)
  · have hc1 : (((if r0.toCode == r1.toCode then (1 : UInt32) else 0) &&& (if (14 : UInt32) ≤ r0.toCode then 1 else 0)) == 0) = true := by
      revert h1; cases r0 <;> cases r1 <;> decide
    have h1b := h0.then_step (stepOne_if_some_else _ _ _ _ _ _ _ _ _ alg5_op_221 hc1)
    have h2 := h1b.trans (alg5_trace_224_226 v0 v1 v2 v3 v4 r0.toCode r1.toCode v7 v8 v9)
    by_cases h2id : r0 = .id
    · subst h2id
      have h2a := h2.then_step (stepOne_if_some_then _ _ _ _ _ _ _ _ _ alg5_op_226 rfl)
      have hcol : collapseIdemCode .id r1 = r1.toCode := by cases r1 <;> rfl
      rw [hcol]
      exact (h2a.trans (alg5_trace_227_238 v0 v1 v2 v3 v4 Op4.id.toCode r1.toCode v7 v8 v9)).weaken (by decide)
    · have hc2 : ((if r0.toCode == 0 then (1 : UInt32) else 0) == 0) = true := by
        have hne : r0.toCode ≠ 0 := fun h => h2id (op4_toCode_inj h)
        simp [hne]
      have h2b := h2.then_step (stepOne_if_some_else _ _ _ _ _ _ _ _ _ alg5_op_226 hc2)
      have h3 := h2b.trans (alg5_trace_229_231 v0 v1 v2 v3 v4 r0.toCode r1.toCode v7 v8 v9)
      by_cases h3id : r1 = .id
      · subst h3id
        have h3a := h3.then_step (stepOne_if_some_then _ _ _ _ _ _ _ _ _ alg5_op_231 rfl)
        have hcol : collapseIdemCode r0 .id = r0.toCode := by revert h2id; cases r0 <;> decide
        rw [hcol]
        exact (h3a.trans (alg5_trace_232_238 v0 v1 v2 v3 v4 r0.toCode Op4.id.toCode v7 v8 v9)).weaken (by decide)
      · have hc3 : ((if r1.toCode == 0 then (1 : UInt32) else 0) == 0) = true := by
          have hne : r1.toCode ≠ 0 := fun h => h3id (op4_toCode_inj h)
          simp [hne]
        have h3b := h3.then_step (stepOne_if_some_else _ _ _ _ _ _ _ _ _ alg5_op_231 hc3)
        have hcol : collapseIdemCode r0 r1 = 16 := by
          have hnone : collapseIdem r0 r1 = none := by
            unfold collapseIdem
            have h1f : (r0 == r1 && (r0 == .lo || r0 == .hi)) = false := by
              revert h1; cases r0 <;> cases r1 <;> decide
            have h2f : (r0 == .id) = false := by revert h2id; cases r0 <;> decide
            have h3f : (r1 == .id) = false := by revert h3id; cases r1 <;> decide
            simp [h1f, h2f, h3f]
          simp [collapseIdemCode, hnone]
        rw [hcol]
        exact (h3b.trans (alg5_trace_234_238 v0 v1 v2 v3 v4 r0.toCode r1.toCode v7 v8 v9)).weaken (by decide)

private theorem alg5_rule5_swar3_loop (p q : Prog2) (v0 v1 v2 v7 : UInt32) :
    HaltsLe algebraic5RuleOps 220
      { pc := 245, stack := [],
        locals := #[v0, v1, v2, p.op0.toCode, p.op1.toCode, q.op0.toCode, q.op1.toCode, v7, 0, 0],
        labels := [Label.mkBlock 553 0 true] }
      (.ok (some (if p.equivBool q then 1 else 0))) := by
  have hSetup := alg5_trace_245_249 v0 v1 v2 p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode v7 0 0
  have hL0 := alg5_trace_op0 p.op0 v0 v1 v2 p.op1.toCode q.op0.toCode q.op1.toCode v7 0 0
  have hL1 := alg5_trace_op1 p.op1 v0 v1 v2 p.op0.toCode q.op0.toCode q.op1.toCode (swar3Op p.op0 swar3Init079) 0 0
  have hP0a := alg5_trace_523_524 v0 v1 v2 p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode (swar3Op p.op1 (swar3Op p.op0 swar3Init079)) 0 0
  have hToP0 := ((hSetup.trans hL0).trans hL1).trans hP0a
  have hP0b := (hToP0.then_step (stepOne_if_some_else _ _ _ _ _ _ _ _ _ alg5_op_524 rfl)).trans
    (alg5_trace_539_loop v0 v1 v2 p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode (swar3Op p.op1 (swar3Op p.op0 swar3Init079)) 0 0)
  have hR0 := alg5_trace_op0 q.op0 v0 v1 v2 q.op1.toCode q.op0.toCode q.op1.toCode (swar3Op p.op1 (swar3Op p.op0 swar3Init079)) (swar3Op p.op1 (swar3Op p.op0 swar3Init079)) 1
  have hR1 := alg5_trace_op1 q.op1 v0 v1 v2 q.op0.toCode q.op0.toCode q.op1.toCode (swar3Op q.op0 swar3Init079) (swar3Op p.op1 (swar3Op p.op0 swar3Init079)) 1
  have hP1a := alg5_trace_523_524 v0 v1 v2 q.op0.toCode q.op1.toCode q.op0.toCode q.op1.toCode (swar3Op q.op1 (swar3Op q.op0 swar3Init079)) (swar3Op p.op1 (swar3Op p.op0 swar3Init079)) 1
  have hToP1 := ((hP0b.trans hR0).trans hR1).trans hP1a
  have hToProbe := (hToP1.then_step (stepOne_if_some_then _ _ _ _ _ _ _ _ _ alg5_op_524 rfl)).trans
    (alg5_trace_525_530 v0 v1 v2 q.op0.toCode q.op1.toCode q.op0.toCode q.op1.toCode (swar3Op q.op1 (swar3Op q.op0 swar3Init079)) (swar3Op p.op1 (swar3Op p.op0 swar3Init079)) 1)
  by_cases hLane0 : ((swar3Op q.op1 (swar3Op q.op0 swar3Init079) ^^^ swar3Op p.op1 (swar3Op p.op0 swar3Init079)) &&& 15) ≠ 0
  · have h531 := hToProbe.then_step (stepOne_if_none_then _ _ _ _ _ _ _ _ alg5_op_530 hLane0)
    have hret := alg5_trace_531_ret v0 v1 v2 q.op0.toCode q.op1.toCode q.op0.toCode q.op1.toCode (swar3Op q.op1 (swar3Op q.op0 swar3Init079)) (swar3Op p.op1 (swar3Op p.op0 swar3Init079)) 1
    have hne0 := swar3Eval079_lane0_ne_of_xor_and_15_ne p q hLane0
    have hnotEq : ¬ p.equiv q := rule_early_exit_probe_sound p q ⟨⟨0, by decide⟩, hne0⟩
    have hbf : p.equivBool q = false := by
      cases hb : p.equivBool q with
      | false => rfl
      | true => exact absurd ((Prog2.equivBool_eq_true_iff p q).mp hb) hnotEq
    rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact (h531.halts hret).weaken (by decide)
  · have hEq0 : ((swar3Op q.op1 (swar3Op q.op0 swar3Init079) ^^^ swar3Op p.op1 (swar3Op p.op0 swar3Init079)) &&& 15) = 0 :=
      Classical.byContradiction hLane0
    have h534 := hToProbe.then_step (stepOne_if_none_skip _ _ _ _ _ _ _ _ alg5_op_530 hEq0)
    have hret := alg5_trace_534_ret v0 v1 v2 q.op0.toCode q.op1.toCode q.op0.toCode q.op1.toCode (swar3Op q.op1 (swar3Op q.op0 swar3Init079)) (swar3Op p.op1 (swar3Op p.op0 swar3Init079)) 1
    have hOut : (if swar3Op q.op1 (swar3Op q.op0 swar3Init079) == swar3Op p.op1 (swar3Op p.op0 swar3Init079) then (1 : UInt32) else 0) =
                (if p.equivBool q then 1 else 0) := by
      change (if swar3Eval079 q == swar3Eval079 p then (1 : UInt32) else 0) = _
      cases hb : p.equivBool q with
      | true => simp [(swar3Eval_eq_iff_equiv p q).mpr ((Prog2.equivBool_eq_true_iff p q).mp hb)]
      | false =>
        have hne : swar3Eval079 q ≠ swar3Eval079 p := fun h => by
          have := (Prog2.equivBool_eq_true_iff p q).mpr ((swar3Eval_eq_iff_equiv p q).mp h.symm)
          rw [this] at hb; cases hb
        simp [hne]
    rw [hOut] at hret
    exact (h534.halts hret).weaken (by decide)

private theorem alg5_opsTree_correct (p q : Prog2) (x : Fin 16) :
    (runSteps algebraic5RuleOps true 4096
      { pc := 0, stack := [],
        locals := #[packPairWord p q x, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        labels := [Label.mkBlock 553 0 true] } 0).outcome =
      .ok (some (if p.equivBool q then 1 else 0)) := by
  have hHalts : HaltsLe algebraic5RuleOps 550
      { pc := 0, stack := [],
        locals := #[packPairWord p q x, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        labels := [Label.mkBlock 553 0 true] }
      (.ok (some (if p.equivBool q then 1 else 0))) := by
    have h0 := alg5_trace_0_13 (packPairWord p q x)
    rw [packPairWord_and_255, packPairWord_shr8_and_255] at h0
    by_cases hpq : p = q
    · subst hpq
      have hcond : (if packProg8 p == packProg8 p then (1 : UInt32) else 0) ≠ 0 := by simp
      have h14 := h0.then_step (stepOne_if_none_then _ _ _ _ _ _ _ _ alg5_op_13 hcond)
      have hret := alg5_trace_14_ret (packPairWord p p x) (packProg8 p) (packProg8 p) 0 0 0 0 0 0 0
      have heqv : p.equivBool p = true := (Prog2.equivBool_eq_true_iff p p).mpr (fun _ => rfl)
      rw [heqv]; simp only [↓reduceIte]
      exact (h14.halts hret).weaken (by decide)
    · have hneq : packProg8 p ≠ packProg8 q := fun h => hpq ((packProg8_eq_iff p q).mp h)
      have h17 := h0.then_step (stepOne_if_none_skip _ _ _ _ _ _ _ _ alg5_op_13 (by simp [hneq]))
      have h1b := alg5_trace_17_52 (packPairWord p q x) (packProg8 p) (packProg8 q) 0 0 0 0 0 0 0
      rw [packProg8_and_15, packProg8_shr4, packProg8_and_15, packProg8_shr4] at h1b
      have hTo52 := h17.trans h1b
      by_cases hIdC : (p.op0 = .id ∧ q.op1 = .id ∧ p.op1 = q.op0) ∨ (p.op1 = .id ∧ q.op0 = .id ∧ p.op0 = q.op1)
      · have hcond : (((if p.op0.toCode == 0 then (1:UInt32) else 0) &&& (if q.op1.toCode == 0 then 1 else 0)) &&& (if p.op1.toCode == q.op0.toCode then 1 else 0)) |||
                     (((if p.op1.toCode == 0 then (1:UInt32) else 0) &&& (if q.op0.toCode == 0 then 1 else 0)) &&& (if p.op0.toCode == q.op1.toCode then 1 else 0)) ≠ 0 := by
          rcases hIdC with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · rw [h1, h2, h3]; simp [Op4.toCode]
          · rw [h1, h2, h3]; simp [Op4.toCode]
        have h53 := hTo52.then_step (stepOne_if_none_then _ _ _ _ _ _ _ _ alg5_op_52 hcond)
        have hret := alg5_trace_53_ret (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode 0 0 0
        have hsyn : syntacticEqRule p q = true := by
          unfold syntacticEqRule; rcases hIdC with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3, op4_beq_iff]
        have heqv : p.equivBool q = true := (Prog2.equivBool_eq_true_iff p q).mpr (rule_syntactic_eq_sound p q hsyn)
        rw [heqv]; simp only [↓reduceIte]
        exact (h53.halts hret).weaken (by decide)
      · have hcond0 : (((if p.op0.toCode == 0 then (1:UInt32) else 0) &&& (if q.op1.toCode == 0 then 1 else 0)) &&& (if p.op1.toCode == q.op0.toCode then 1 else 0)) |||
                      (((if p.op1.toCode == 0 then (1:UInt32) else 0) &&& (if q.op0.toCode == 0 then 1 else 0)) &&& (if p.op0.toCode == q.op1.toCode then 1 else 0)) = 0 := by
          by_cases h1 : p.op0 = .id ∧ q.op1 = .id ∧ p.op1 = q.op0
          · exact absurd (Or.inl h1) hIdC
          · by_cases h2 : p.op1 = .id ∧ q.op0 = .id ∧ p.op0 = q.op1
            · exact absurd (Or.inr h2) hIdC
            · have ha : ((if p.op0.toCode == 0 then (1:UInt32) else 0) &&& (if q.op1.toCode == 0 then 1 else 0)) &&& (if p.op1.toCode == q.op0.toCode then 1 else 0) = 0 := by
                by_cases hpa : p.op0 = .id
                · by_cases hqb : q.op1 = .id
                  · have hne : p.op1.toCode ≠ q.op0.toCode := fun heq => h1 ⟨hpa, hqb, op4_toCode_inj heq⟩
                    simp [hpa, hqb, hne]
                  · have hne : q.op1.toCode ≠ 0 := fun heq => hqb (op4_toCode_inj heq)
                    simp [hne]
                · have hne : p.op0.toCode ≠ 0 := fun heq => hpa (op4_toCode_inj heq)
                  simp [hne]
              have hb : ((if p.op1.toCode == 0 then (1:UInt32) else 0) &&& (if q.op0.toCode == 0 then 1 else 0)) &&& (if p.op0.toCode == q.op1.toCode then 1 else 0) = 0 := by
                by_cases hpb : p.op1 = .id
                · by_cases hqa : q.op0 = .id
                  · have hne : p.op0.toCode ≠ q.op1.toCode := fun heq => h2 ⟨hpb, hqa, op4_toCode_inj heq⟩
                    simp [hpb, hqa, hne]
                  · have hne : q.op0.toCode ≠ 0 := fun heq => hqa (op4_toCode_inj heq)
                    simp [hne]
                · have hne : p.op1.toCode ≠ 0 := fun heq => hpb (op4_toCode_inj heq)
                  simp [hne]
              rw [ha, hb]; rfl
        have h56 := hTo52.then_step (stepOne_if_none_skip _ _ _ _ _ _ _ _ alg5_op_52 hcond0)
        have h2a := alg5_trace_56_97 (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode 0 0 0
        have hTo97 := h56.trans h2a
        change StepsLe _ _ _ { pc := 97, stack := [alg5IdPairExpr p.op0 p.op1], .. } at hTo97
        rw [alg5IdPairExpr_eq p.op0 p.op1] at hTo97
        have hTo144_or_done : (isIdPair p = true ∧ isIdPair q = true) ∨
            StepsLe algebraic5RuleOps 160
              { pc := 0, stack := [], locals := #[packPairWord p q x, 0, 0, 0, 0, 0, 0, 0, 0, 0], labels := [Label.mkBlock 553 0 true] }
              { pc := 144, stack := [], locals := #[packPairWord p q x, packProg8 p, packProg8 q, p.op0.toCode, p.op1.toCode, q.op0.toCode, q.op1.toCode, 0, 0, 0], labels := [Label.mkBlock 553 0 true] } := by
          cases hLp : isIdPair p with
          | false =>
            right
            rw [hLp] at hTo97; simp only [Bool.false_eq_true, ↓reduceIte] at hTo97
            exact (hTo97.then_step (stepOne_if_none_skip _ _ _ _ _ _ _ _ alg5_op_97 rfl)).weaken (by decide)
          | true =>
            cases hRq : isIdPair q with
            | true => left; exact ⟨rfl, rfl⟩
            | false =>
              right
              rw [hLp] at hTo97; simp only [↓reduceIte] at hTo97
              have h98 := hTo97.then_step (stepOne_if_none_then _ _ _ _ _ _ _ _ alg5_op_97 (by decide))
              have h2b := alg5_trace_98_139 (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode 0 0 0
              change StepsLe _ _ _ { pc := 139, stack := [alg5IdPairExpr q.op0 q.op1], .. } at h2b
              rw [alg5IdPairExpr_eq q.op0 q.op1, hRq] at h2b; simp only [Bool.false_eq_true, ↓reduceIte] at h2b
              have h143 := (h98.trans h2b).then_step (stepOne_if_none_skip _ _ _ _ _ _ _ _ alg5_op_139 rfl)
              have hend := alg5_trace_143_144 (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode 0 0 0
              exact (h143.trans hend).weaken (by decide)
        rcases hTo144_or_done with ⟨hLp, hRq⟩ | hTo144
        · rw [hLp] at hTo97; simp only [↓reduceIte] at hTo97
          have h98 := hTo97.then_step (stepOne_if_none_then _ _ _ _ _ _ _ _ alg5_op_97 (by decide))
          have h2b := alg5_trace_98_139 (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode 0 0 0
          change StepsLe _ _ _ { pc := 139, stack := [alg5IdPairExpr q.op0 q.op1], .. } at h2b
          rw [alg5IdPairExpr_eq q.op0 q.op1, hRq] at h2b; simp only [↓reduceIte] at h2b
          have h140 := (h98.trans h2b).then_step (stepOne_if_none_then _ _ _ _ _ _ _ _ alg5_op_139 (by decide))
          have hret := alg5_trace_140_ret (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode 0 0 0
          have heqv : p.equivBool q = true := (Prog2.equivBool_eq_true_iff p q).mpr (rule_involution_cancel_sound p q ⟨hLp, hRq⟩)
          rw [heqv]; simp only [↓reduceIte]
          exact (h140.halts hret).weaken (by decide)
        · have h3a := alg5_trace_144_151 (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode 0 0 0
          have hTo151 := hTo144.trans h3a
          have hTo186_or_done : (p.op0 = q.op1 ∧ p.op1 = q.op0 ∧ commutes p.op0 p.op1 = true) ∨
              StepsLe algebraic5RuleOps 220
                { pc := 0, stack := [], locals := #[packPairWord p q x, 0, 0, 0, 0, 0, 0, 0, 0, 0], labels := [Label.mkBlock 553 0 true] }
                { pc := 186, stack := [], locals := #[packPairWord p q x, packProg8 p, packProg8 q, p.op0.toCode, p.op1.toCode, q.op0.toCode, q.op1.toCode, 0, 0, 0], labels := [Label.mkBlock 553 0 true] } := by
            by_cases hsw : p.op0 = q.op1 ∧ p.op1 = q.op0
            · rcases hsw with ⟨hsw1, hsw2⟩
              cases hcm : commutes p.op0 p.op1 with
              | true => left; exact ⟨hsw1, hsw2, rfl⟩
              | false =>
                right
                have hc1 : (if p.op0.toCode == q.op1.toCode then (1:UInt32) else 0) &&& (if p.op1.toCode == q.op0.toCode then 1 else 0) ≠ 0 := by
                  rw [hsw1, hsw2]; simp
                have h152 := hTo151.then_step (stepOne_if_none_then _ _ _ _ _ _ _ _ alg5_op_151 hc1)
                have h3b := alg5_trace_152_181 (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode 0 0 0
                change StepsLe _ _ _ { pc := 181, stack := [alg5CommExpr p.op0 p.op1], .. } at h3b
                rw [alg5CommExpr_eq p.op0 p.op1, hcm] at h3b; simp only [Bool.false_eq_true, ↓reduceIte] at h3b
                have h185 := (h152.trans h3b).then_step (stepOne_if_none_skip _ _ _ _ _ _ _ _ alg5_op_181 rfl)
                have hend := alg5_trace_185_186 (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode 0 0 0
                exact (h185.trans hend).weaken (by decide)
            · right
              have hc0 : (if p.op0.toCode == q.op1.toCode then (1:UInt32) else 0) &&& (if p.op1.toCode == q.op0.toCode then 1 else 0) = 0 := by
                by_cases h1 : p.op0 = q.op1
                · have h2 : p.op1 ≠ q.op0 := fun h => hsw ⟨h1, h⟩
                  have h2c : p.op1.toCode ≠ q.op0.toCode := fun hc => h2 (op4_toCode_inj hc)
                  simp [h2c]
                · have h1c : p.op0.toCode ≠ q.op1.toCode := fun hc => h1 (op4_toCode_inj hc)
                  simp [h1c]
              exact (hTo151.then_step (stepOne_if_none_skip _ _ _ _ _ _ _ _ alg5_op_151 hc0)).weaken (by decide)
          rcases hTo186_or_done with ⟨hsw1, hsw2, hcm⟩ | hTo186
          · have hc1 : (if p.op0.toCode == q.op1.toCode then (1:UInt32) else 0) &&& (if p.op1.toCode == q.op0.toCode then 1 else 0) ≠ 0 := by
              rw [hsw1, hsw2]; simp
            have h152 := hTo151.then_step (stepOne_if_none_then _ _ _ _ _ _ _ _ alg5_op_151 hc1)
            have h3b := alg5_trace_152_181 (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode 0 0 0
            change StepsLe _ _ _ { pc := 181, stack := [alg5CommExpr p.op0 p.op1], .. } at h3b
            rw [alg5CommExpr_eq p.op0 p.op1, hcm] at h3b; simp only [↓reduceIte] at h3b
            have h182 := (h152.trans h3b).then_step (stepOne_if_none_then _ _ _ _ _ _ _ _ alg5_op_181 (by decide))
            have hret := alg5_trace_182_ret (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode 0 0 0
            have heqv : p.equivBool q = true := by
              apply (Prog2.equivBool_eq_true_iff p q).mpr
              rcases p with ⟨l0, l1⟩; rcases q with ⟨r0, r1⟩
              simp only at hsw1 hsw2 hcm; subst hsw1; subst hsw2
              exact rule_commutative_abelian_sound l0 l1 hcm
            rw [heqv]; simp only [↓reduceIte]
            exact (h182.halts hret).weaken (by decide)
          · have h4L := alg5_collapse_lhs p.op0 p.op1 (packPairWord p q x) (packProg8 p) (packProg8 q) q.op0.toCode q.op1.toCode 0 0 0
            have h4Tee := alg5_trace_210_213 (collapseIdemCode p.op0 p.op1) (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode 0 0 0
            have hTo213 := (hTo186.trans h4L).trans h4Tee
            cases hCL : collapseIdem p.op0 p.op1 with
            | none =>
              have hcl16 : collapseIdemCode p.op0 p.op1 = 16 := by simp [collapseIdemCode, hCL]
              rw [hcl16] at hTo213
              have h245 := hTo213.then_step (stepOne_if_none_skip _ _ _ _ _ _ _ _ alg5_op_213 (by decide))
              exact (h245.halts (alg5_rule5_swar3_loop p q _ _ _ 16)).weaken (by decide)
            | some c =>
              have hclc : collapseIdemCode p.op0 p.op1 = c.toCode := by simp [collapseIdemCode, hCL]
              have hclLt : (if c.toCode < 16 then (1 : UInt32) else 0) ≠ 0 := by cases c <;> decide
              rw [hclc] at hTo213
              have h214 := hTo213.then_step (stepOne_if_none_then _ _ _ _ _ _ _ _ alg5_op_213 hclLt)
              have h4R := alg5_collapse_rhs q.op0 q.op1 (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode p.op1.toCode c.toCode 0 0
              have h4Eq := alg5_trace_238_240 (collapseIdemCode q.op0 q.op1) (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode c.toCode 0 0
              have hTo240 := (h214.trans h4R).trans h4Eq
              by_cases hCR : collapseIdem q.op0 q.op1 = some c
              · have hcrc : collapseIdemCode q.op0 q.op1 = c.toCode := by simp [collapseIdemCode, hCR]
                rw [hcrc] at hTo240
                have hce : (if c.toCode == c.toCode then (1 : UInt32) else 0) ≠ 0 := by simp
                have h241 := hTo240.then_step (stepOne_if_none_then _ _ _ _ _ _ _ _ alg5_op_240 hce)
                have hret := alg5_trace_241_ret (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode c.toCode 0 0
                have heqv : p.equivBool q = true := by
                  apply (Prog2.equivBool_eq_true_iff p q).mpr
                  rcases p with ⟨l0, l1⟩; rcases q with ⟨r0, r1⟩
                  exact rule_idempotent_mask_sound l0 l1 r0 r1 c ⟨hCL, hCR⟩
                rw [heqv]; simp only [↓reduceIte]
                exact (h241.halts hret).weaken (by decide)
              · have hne : collapseIdemCode q.op0 q.op1 ≠ c.toCode := by
                  unfold collapseIdemCode
                  cases hqr : collapseIdem q.op0 q.op1 with
                  | none => cases c <;> decide
                  | some c' =>
                    intro heq
                    have := op4_toCode_inj heq
                    subst this; exact hCR hqr
                have hce0 : (if collapseIdemCode q.op0 q.op1 == c.toCode then (1 : UInt32) else 0) = 0 := by simp [hne]
                have h244 := hTo240.then_step (stepOne_if_none_skip _ _ _ _ _ _ _ _ alg5_op_240 hce0)
                have hend := alg5_trace_244_245 (packPairWord p q x) (packProg8 p) (packProg8 q) p.op0.toCode p.op1.toCode q.op0.toCode q.op1.toCode c.toCode 0 0
                exact ((h244.trans hend).halts (alg5_rule5_swar3_loop p q _ _ _ c.toCode)).weaken (by decide)
  exact hHalts.runSteps_outcome (by decide)

end Internal

-- ============================================================================
-- PR-10 Part E: Universal `EqCheckerCorrectAll` Theorems on Decoded Wasm Bytes
-- ============================================================================

/--
Universal total correctness of `swar3Fast079Wasm` (exact PR-9 bytes from
`archive_policy::emit_swar3_wasm([0, 7, 9], true, false)`) over all `2^16`
`Prog2` pairs and all `16` 4-bit inputs (`2^20` packed words) at fuel `4096`.
-/
theorem swar3_fast_0_7_9_correct_all : EqCheckerCorrectAll swar3Fast079Wasm 4096 := by
  refine ⟨Internal.swar3Fast079Mod, Internal.swar3Fast079_decode, ?_⟩
  intro p q x
  unfold Internal.swar3Fast079Mod
  rw [Internal.evalNarrowBytes_singleCheck, Internal.swar3Fast079Ops_size]
  exact Internal.swar3_opsTree_correct p q x

/--
Universal total correctness of `algebraic5RuleWasm` (all 5 algebraic rules from
`archive/policy/src/search.rs` combined with lane-0 early-exit probe and compact
3-lane SWAR `(0, 7, 9)` fallback) over all `2^16` `Prog2` pairs and all `16`
4-bit inputs (`2^20` packed words) at fuel `4096`.
-/
theorem algebraic_swar3_correct_all : EqCheckerCorrectAll algebraic5RuleWasm 4096 := by
  refine ⟨Internal.algebraic5RuleMod, Internal.algebraic5Rule_decode, ?_⟩
  intro p q x
  unfold Internal.algebraic5RuleMod
  rw [Internal.evalNarrowBytes_singleCheck, Internal.algebraic5RuleOps_size]
  exact Internal.alg5_opsTree_correct p q x

end Metatheory.EqCheckerSpec
