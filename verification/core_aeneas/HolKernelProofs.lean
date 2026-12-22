import Decisions

open Aeneas Aeneas.Std Result holw Aeneas.Std.WP
set_option maxHeartbeats 1500000
namespace CoreAudit

-- Both DefConst and DefType check this condition before installing names.
theorem definitionGuard (free : Bool) (tm ty : I32) (n : U16) :
    hol.check_definition free tm ty n ⦃ r => r = .Ok () ↔
      free = false ∧ tm.val < (n.val : Int) ∧ ty.val < (n.val : Int) ⦄ := by
  unfold hol.check_definition
  cases free <;> simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
  · apply spec_bind (UScalar.hcast_inBounds_spec .I32 n (by scalar_tac))
    intro i hi
    split
    · simp; scalar_tac
    apply spec_bind (UScalar.hcast_inBounds_spec .I32 n (by scalar_tac))
    intro j hj
    split <;> simp <;> scalar_tac
  · simp

-- Semantic construction for the witnessed subtype equations. It does not
-- assume that the range predicate is decidable by the object language.
theorem witnessedSubtype {R : Type} (p : R → Prop) (w : R) (hw : p w) :
    ∃ abs : R → {r : R // p r},
      (∀ a : {r : R // p r}, abs a.val = a) ∧
      (∀ r : R, p r ↔ (abs r).val = r) := by
  classical
  let abs := fun r : R => if h : p r then (⟨r, h⟩ : Subtype p) else ⟨w, hw⟩
  refine ⟨abs, ?_, ?_⟩
  · intro a
    simp [abs, a.property]
  · intro r
    constructor
    · intro hr; simp [abs, hr]
    · intro e; exact e ▸ (abs r).property

theorem boundVariable (idx : U32) (ty : hol.TypeId) (ctx : Slice hol.TypeId) :
    hol.HolArena.check_bvar idx ty ctx ⦃ r =>
      r = .Ok ty ↔ idx.val < ctx.length ∧ ctx.val[ctx.length - 1 - idx.val]? = some ty ⦄ := by
  unfold hol.HolArena.check_bvar
  apply spec_bind (UScalar.cast_inBounds_spec .Usize idx (by scalar_tac))
  intro i hi
  simp only
  split
  · simp only [spec_ok, reduceCtorEq, false_iff]; scalar_tac
  step
  step
  step
  have hidx : idx.val < ctx.val.length := by scalar_tac
  have e : i4.val = ctx.val.length - 1 - idx.val := by scalar_tac
  have ht : ctx.val[ctx.val.length - 1 - idx.val]? = some ti := by
    rw [← e, List.getElem?_eq_getElem (by scalar_tac)]
    exact congrArg some ti_post.symm
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    hol.TypeId.Insts.CoreCmpPartialEqTypeId.eq, ht, hidx]
  split <;> simp_all
  exact UScalar.eq_of_val_eq (by assumption)

end CoreAudit
