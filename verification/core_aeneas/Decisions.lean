import Holw

open Aeneas Aeneas.Std Result holw
open Aeneas.Std.WP
set_option maxHeartbeats 1500000
namespace CoreAudit

theorem discharge (p q : U32) :
    decisions.keep_hypothesis p q ⦃ b => (b = true ↔ p ≠ q) ⦄ := by
  simp [decisions.keep_hypothesis]

theorem transitivity (p q t u : U32) :
    decisions.trans_matches p q t u ⦃ b => (b = true ↔ p = q ∧ t = u) ⦄ := by
  unfold decisions.trans_matches
  split <;> simp_all

theorem axiomUnion (a b : U32) :
    decisions.merge_axioms a b ⦃ r => r = a ||| b ⦄ := by
  simp [decisions.merge_axioms]

theorem axiomFilter (a b : U32) :
    decisions.forbidden_axioms a b ⦃ r => r = a &&& ~~~b ⦄ := by
  simp [decisions.forbidden_axioms, lift]

theorem directEvidence (p d s a o : Bool) :
    decisions.direct_evidence p d s a o
      ⦃ r => (r = true ↔ p ∧ (d ∨ s) ∧ a ∧ o) ⦄ := by
  cases a <;> cases o <;> cases p <;> cases d <;> simp [decisions.direct_evidence]

theorem bridgeApproval (a r : Bool) :
    decisions.bridge_allowed a r ⦃ b => (b = true ↔ a ∧ r) ⦄ := by
  cases a <;> simp [decisions.bridge_allowed]

theorem dominance (p h : Bool) (i : U128) (l u : U64) (c : U128) :
    decisions.dominates p h i l u c
      ⦃ b => (b = true ↔ p ∧ h ∧ c.val ≤ u.val ∧ u.val < l.val ∧ l.val ≤ i.val) ⦄ := by
  unfold decisions.dominates
  split <;> simp_all
  split <;> simp_all
  apply spec_bind (UScalar.cast_inBounds_spec .U128 u (by scalar_tac))
  intro x hx
  split
  · split
    · apply spec_bind (UScalar.cast_inBounds_spec .U128 l (by scalar_tac))
      intro y hy
      simp only [spec_ok, decide_eq_true_eq]
      scalar_tac
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    scalar_tac

theorem clearPage (s : Slice U8) :
    decisions.clear_page s ⦃ r => r.length = s.length ∧ r.val = List.replicate s.length 0#u8 ⦄ := by
  exact core.slice.Slice.fill.spec _ _ _ (by change ok 0#u8 ⦃ v => v = 0#u8 ⦄; simp)

theorem charge (u n f : U64) :
    decisions.charge u n f ⦃ r => match r with
      | none => f.val < u.val + n.val
      | some v => v.val = u.val + n.val ∧ v.val ≤ f.val ⦄ := by
  unfold decisions.charge
  split
  · step
    split
    · step
      scalar_tac
    · simp only [spec_ok]
      scalar_tac
  · simp only [spec_ok]
    scalar_tac

theorem chargeBulk (used fuel : U64) (n : U32) :
    wasm.charge_bulk_fuel used fuel n ⦃ (result, final) =>
      match result with
      | .Err e => e = .OutOfFuel ∧ final = fuel ∧ fuel.val < used.val + n.val
      | .Ok amount => amount.val = n.val ∧ final.val = used.val + n.val ∧ final.val ≤ fuel.val ⦄ := by
  unfold wasm.charge_bulk_fuel
  simp only [lift, bind_ok]
  apply spec_bind (charge _ _ _)
  intro r h
  cases r <;> simp_all
  omega

theorem dirtyTotal (bitmap : Std.Array U64 64#usize) (page : Usize) :
    wasm.mark_page_dirty bitmap page ⦃ result =>
      let i := page.val >>> 6
      let mask : U64 := ⟨(1#u64).bv <<< (page.val &&& 63)⟩
      result.val = bitmap.val.set_opt i (bitmap.val[i]?.map (· ||| mask)) ⦄ := by
  unfold wasm.mark_page_dirty
  step
  apply spec_bind (Usize.ShiftRight_IScalar_spec page 6#i32 (by decide)
    (by cases System.Platform.numBits_eq <;> simp [*]))
  intro i hi
  simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, bind_ok, lift]
  have idx : i.val = page.val >>> 6 := hi.1
  simp only [← s_post, ← idx, ← Slice.getElem?_Usize_eq, to_slice_mut_back_post]
  cases s[i]?
  · simp [Slice.set_opt, s_post]
  · have bound : (page &&& 63#usize).val < 64 := by
      rw [UScalar.val_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by scalar_tac)
    apply spec_bind (U64.ShiftLeft_spec _ _ bound)
    intro shifted hs
    have shift : shifted = (⟨(1#u64).bv <<< (page.val &&& 63)⟩ : U64) := by
      exact congrArg (fun bits => (⟨bits⟩ : U64)) hs.2
    simp [Slice.set_opt, shift, s_post]

theorem memoryBounds (a o w : U32) (n : U64) :
    decisions.access_ok a o w n ⦃ r => (r = true ↔ a.val + o.val + w.val ≤ n.val) ⦄ := by
  unfold decisions.access_ok
  apply spec_bind (UScalar.cast_inBounds_spec .U64 a (by scalar_tac))
  intro a' ha
  apply spec_bind (UScalar.cast_inBounds_spec .U64 o (by scalar_tac))
  intro o' ho
  step
  apply spec_bind (UScalar.cast_inBounds_spec .U64 w (by scalar_tac))
  intro w' hw
  step
  simp only [decide_eq_true_eq]
  scalar_tac

open wasm_axioms

def blockFor : SymbolicAluOp → BlockAluOp
  | .I32Add => .I32Add | .I32Sub => .I32Sub | .I32Mul => .I32Mul
  | .I32Xor => .I32Xor | .I32And => .I32And | .I32Or => .I32Or
  | .I32Shl => .I32Shl | .I32ShrU => .I32ShrU | .I32Eq => .I32Eq
  | .I32Ne => .I32Ne | .I32LtU => .I32LtU | .I32LeS => .I32LeS
  | .I32GeU => .I32GeU | .I32Eqz => .I32Eqz

theorem aluAgreement (op : SymbolicAluOp) (a b : U32) :
    decisions.symbolic_eval op a b = decisions.block_eval (blockFor op) a b := by
  cases op <;> rfl

theorem blockTotal (op : BlockAluOp) (a b : U32) :
    decisions.block_eval op a b ⦃ _ => True ⦄ := by
  cases op <;> simp [decisions.block_eval, BlockAluOp.eval, lift]

theorem symbolicTotal (op : SymbolicAluOp) (a b : U32) :
    decisions.symbolic_eval op a b ⦃ _ => True ⦄ := by
  rw [aluAgreement]
  exact blockTotal _ _ _

theorem extend (out : alloc.vec.Vec U8) (s : Slice U8)
    (h : out.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ⦃ r => r.val = out.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left h]
  apply spec_bind (List.clone_spec (by intros; rfl))
  intro l hl
  simp [hl.1]

abbrev lenBytes (s : Slice U8) :=
  (core.num.U32.to_le_bytes (UScalar.cast .U32 (Slice.len s))).val

theorem appendEnvelope (out : alloc.vec.Vec U8) (digest : Std.Array U8 32#usize)
    (claim cert : Slice U8) (h : out.length + 40 + claim.length + cert.length ≤ Usize.max) :
    decisions.append_envelope out digest claim cert ⦃ r =>
      r.val = out.val ++ digest.val ++ lenBytes claim ++ lenBytes cert ++ claim.val ++ cert.val ⦄ := by
  unfold decisions.append_envelope
  simp only [lift, bind_ok]
  apply spec_bind (extend _ _ (by simpa using (show out.length + 32 ≤ Usize.max by omega)))
  intro v₁ h₁
  change out.val.length + 40 + claim.val.length + cert.val.length ≤ Usize.max at h
  apply spec_bind (extend _ _ (by simp [alloc.vec.Vec.length, h₁]; omega))
  intro v₂ h₂
  apply spec_bind (extend _ _ (by simp [alloc.vec.Vec.length, h₂, h₁]; omega))
  intro v₃ h₃
  apply spec_bind (extend _ _ (by simp [alloc.vec.Vec.length, h₃, h₂, h₁]; omega))
  intro v₄ h₄
  have hc : v₄.length + cert.length ≤ Usize.max := by
    simp [alloc.vec.Vec.length, h₄, h₃, h₂, h₁]
    omega
  simpa [h₄, h₃, h₂, h₁, lenBytes] using extend v₄ cert hc

-- Decoding does not depend on hash injectivity. The fixed-width header
-- determines both lengths, and therefore the exact two payload slices.
theorem lenBytes_injective (a b : Slice U8) (ha : a.length ≤ UScalar.max .U32) (hb : b.length ≤ UScalar.max .U32)
    (e : lenBytes a = lenBytes b) : a.length = b.length := by
  let x := UScalar.cast .U32 (Slice.len a)
  let y := UScalar.cast .U32 (Slice.len b)
  have hx : x.val = a.length := by
    simpa only [lift, spec_ok, Slice.len_val, x] using UScalar.cast_inBounds_spec .U32 (Slice.len a) (by rw [Slice.len_val]; exact ha)
  have hy : y.val = b.length := by
    simpa only [lift, spec_ok, Slice.len_val, y] using UScalar.cast_inBounds_spec .U32 (Slice.len b) (by rw [Slice.len_val]; exact hb)
  have bytes : x.bv.toLEBytes = y.bv.toLEBytes := by
    have e' := congrArg (List.map (fun t : U8 => t.bv)) e
    simpa [lenBytes, core.num.U32.to_le_bytes, List.map_map, Function.comp_def, x, y] using e'
  have z := congrArg (fun bs => (BitVec.fromLEBytes bs).toNat) bytes
  rw [BitVec.fromLEBytes_toLEBytes (by decide), BitVec.fromLEBytes_toLEBytes (by decide)] at z
  rw [← hx, ← hy]
  simpa only [BitVec.toNat_cast, UScalar.val] using z

theorem envelopeInjective (d e : Std.Array U8 32#usize) (a b c f : Slice U8)
    (ha : a.length ≤ UScalar.max .U32) (hc : c.length ≤ UScalar.max .U32)
    (h : d.val ++ lenBytes a ++ lenBytes b ++ a.val ++ b.val =
         e.val ++ lenBytes c ++ lenBytes f ++ c.val ++ f.val) : a.val = c.val ∧ b.val = f.val := by
  have lengths := congrArg (fun xs : List U8 => (xs.drop 32).take 4) h
  have l : lenBytes a = lenBytes c := by simpa [lenBytes] using lengths
  have sizes := lenBytes_injective a c ha hc l
  have payload := congrArg (fun xs : List U8 => ((xs.drop 32).drop 4).drop 4) h
  have p : a.val ++ b.val = c.val ++ f.val := by simpa [lenBytes] using payload
  exact List.append_inj p sizes

/-- Closed decision procedures only. No statement about HOL validity or
    the caller's construction of the Boolean evidence is assumed here. -/
theorem registrationDecisions :
    (∀ p d s a o, decisions.direct_evidence p d s a o
      ⦃ r => (r = true ↔ p ∧ (d ∨ s) ∧ a ∧ o) ⦄) ∧
    (∀ a r, decisions.bridge_allowed a r ⦃ b => (b = true ↔ a ∧ r) ⦄) ∧
    (∀ p h i l u c, decisions.dominates p h i l u c
      ⦃ b => (b = true ↔ p ∧ h ∧ c.val ≤ u.val ∧ u.val < l.val ∧ l.val ≤ i.val) ⦄) :=
  ⟨directEvidence, bridgeApproval, dominance⟩

theorem inferenceDecisions :
    (∀ p q, decisions.keep_hypothesis p q ⦃ b => (b = true ↔ p ≠ q) ⦄) ∧
    (∀ p q t u, decisions.trans_matches p q t u ⦃ b => (b = true ↔ p = q ∧ t = u) ⦄) ∧
    (∀ a b, decisions.merge_axioms a b ⦃ r => r = a ||| b ⦄) ∧
    (∀ a b, decisions.forbidden_axioms a b ⦃ r => r = a &&& ~~~b ⦄) :=
  ⟨discharge, transitivity, axiomUnion, axiomFilter⟩

theorem vmDecisions :
    (∀ op a b, decisions.block_eval op a b ⦃ _ => True ⦄) ∧
    (∀ op a b, decisions.symbolic_eval op a b ⦃ _ => True ⦄) ∧
    (∀ op a b, decisions.symbolic_eval op a b = decisions.block_eval (blockFor op) a b) ∧
    (∀ a o w n, decisions.access_ok a o w n ⦃ r => (r = true ↔ a.val + o.val + w.val ≤ n.val) ⦄) ∧
    (∀ s, decisions.clear_page s ⦃ r => r.length = s.length ∧ r.val = List.replicate s.length 0#u8 ⦄) ∧
    (∀ u n f, decisions.charge u n f ⦃ r => match r with
      | none => f.val < u.val + n.val
      | some v => v.val = u.val + n.val ∧ v.val ≤ f.val ⦄) :=
  ⟨blockTotal, symbolicTotal, aluAgreement, memoryBounds, clearPage, charge⟩

end CoreAudit
