import Decisions

open Aeneas Aeneas.Std Result holw Aeneas.Std.WP
set_option maxHeartbeats 2000000
namespace CoreAudit

theorem wchkExactAcceptance (id : U32) (outcome : wasm.VmOutcome) :
    hol.check_wchk_outcome id outcome ⦃ r =>
      r = .Ok () ↔ outcome = .Ok (some (.I32 1#u32)) ⦄ := by
  unfold hol.check_wchk_outcome
  cases outcome with
  | Trap => simp
  | Ok v =>
    cases v with
    | none => simp
    | some w =>
      cases w with
      | I32 code => simp only [wasm.VmOutcome.Ok.injEq, Option.some.injEq, wasm.Val.I32.injEq]; split <;> simp_all [lift] <;> first | rfl | decide | assumption
      | _ => simp

theorem rolloutArithmetic (h k a e j c r : U64) :
    holw.core.eval_rollout h k a e j c r ⦃ result =>
      ∀ v, result = some v → k.val > 0 ∧ j.val > 0 ∧ c.val > 0 ∧ r.val > 0 ∧
        k.val + a.val + e.val ≤ h.val ∧
        v.val = (h.val - k.val - a.val - e.val) * j.val / c.val * r.val ⦄ := by
  unfold holw.core.eval_rollout
  split
  · simp
  split
  · simp
  split
  · simp
  split
  · simp
  have sub1 := U64.checked_sub_bv_spec h k
  simp only [lift, bind_ok]
  cases e1 : U64.checked_sub h k with
  | none => simp
  | some x =>
    rw [e1] at sub1
    simp only at sub1 ⊢
    have sub2 := U64.checked_sub_bv_spec x a
    cases e2 : U64.checked_sub x a with
    | none => simp
    | some y =>
      rw [e2] at sub2
      simp only at sub2 ⊢
      have sub3 := U64.checked_sub_bv_spec y e
      cases e3 : U64.checked_sub y e with
      | none => simp
      | some z =>
        rw [e3] at sub3
        simp only at sub3 ⊢
        step
        step
        intro v hv
        have mul := U128.checked_mul_bv_spec sweeps (UScalar.cast .U128 r)
        rw [hv] at mul
        simp only at mul
        refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, ?_⟩
        have widen (w : U64) : (UScalar.cast .U128 w).val = w.val := by
          simpa only [lift, spec_ok] using UScalar.cast_inBounds_spec .U128 w (by scalar_tac)
        rw [mul.2.1, sweeps_post, i2_post, widen, widen, widen, widen, sub3.2.1, sub2.2.1, sub1.2.1]

-- The success case intentionally quantifies over the digest. Parsing the
-- unambiguous length fields does not depend on its cryptographic properties.
theorem packChecked (a b : Slice U8) (out : alloc.vec.Vec U8)
    (hash : holb.hash_canonical_term_bytes a ⦃ _ => True ⦄) :
    hol.pack_wchk_input_into a b out ⦃ (r, dst) => match r with
      | .Err _ => 16777216 < 40 + a.length + b.length ∧ dst = out
      | .Ok d => 40 + a.length + b.length ≤ 16777216 ∧
        dst.val = d.val ++ lenBytes a ++ lenBytes b ++ a.val ++ b.val ⦄ := by
  simp only [hol.pack_wchk_input_into, holb.MAX_HOLB_BYTES]
  step
  step
  step
  split
  · simp only [spec_ok_pair]; scalar_tac
  step
  step
  split
  · simp only [spec_ok_pair]; scalar_tac
  apply spec_bind hash
  intro d _
  apply spec_bind (alloc.vec.Vec.resize_spec _ _ _ _ rfl)
  intro v hv
  have empty : v.val = [] := by simpa [List.resize] using hv
  apply spec_bind (appendEnvelope _ _ _ _ (by simp [alloc.vec.Vec.length, empty]; scalar_tac))
  intro dst hd
  simp [hd, empty]
  scalar_tac

private theorem loadWordsTotal (block : Slice U8) (w : Std.Array U32 64#usize) (i : Usize)
    (h : block.length = 64) (hi : i.val ≤ 16) :
    sha256.compress_loop0 block w i ⦃ (_, j) => j.val = 16 ⦄ := by
  rw [sha256.compress_loop0]
  split
  · repeat' step
    assumption
  · simp only [spec_ok_pair]; scalar_tac
termination_by 16 - i.val
decreasing_by scalar_tac

private theorem scheduleTotal (w : Std.Array U32 64#usize) (i : Usize) (hi : 16 ≤ i.val) :
    sha256.compress_loop1 w i ⦃ _ => True ⦄ := by
  rw [sha256.compress_loop1]
  split
  · simp only [lift, bind_ok]
    repeat' step
  · simp
termination_by 64 - i.val
decreasing_by scalar_tac

private theorem roundsTotal (w : Std.Array U32 64#usize) (i : Usize) (a b c d e f g h : U32) :
    sha256.compress_loop2 w i a b c d e f g h ⦃ _ => True ⦄ := by
  rw [sha256.compress_loop2]
  split
  · simp only [lift, bind_ok]
    step
    step
    step
    exact roundsTotal _ _ _ _ _ _ _ _ _ _
  · simp
termination_by 64 - i.val
decreasing_by scalar_tac

@[step] theorem compressTotal (state : Std.Array U32 8#usize) (block : Slice U8) (h : block.length = 64) :
    sha256.compress state block ⦃ _ => True ⦄ := by
  simp only [sha256.compress, lift, bind_ok]
  apply spec_bind (loadWordsTotal _ _ _ h (by scalar_tac))
  rintro ⟨w, i⟩ hi
  simp only [uncurry] at hi
  apply spec_bind (scheduleTotal _ _ (by scalar_tac))
  intro schedule _
  repeat' step
  apply spec_bind (roundsTotal _ _ _ _ _ _ _ _ _ _)
  rintro ⟨a, b, c, d, e, f, g, h'⟩ _
  repeat' step

@[step] private theorem formatTotal (state : Std.Array U32 8#usize) (out : Std.Array U8 32#usize) (i : Usize) :
    sha256.Sha256.finalize_loop state out i ⦃ _ => True ⦄ := by
  rw [sha256.Sha256.finalize_loop]
  split
  · simp only [lift, bind_ok]
    repeat' step
  · simp
termination_by 8 - i.val
decreasing_by scalar_tac

@[step] theorem finalizeTotal (ctx : sha256.Sha256) (h : ctx.buf_len.val < 64) :
    sha256.Sha256.finalize ctx ⦃ _ => True ⦄ := by
  simp only [sha256.Sha256.finalize, lift, bind_ok]
  repeat' step
  split <;> simp only [bind_ok] <;> repeat' step
  all_goals simp [show (64#usize : Usize) ≠ 128#usize by scalar_tac]; repeat' step

@[step] private theorem chunksTotal (state : Std.Array U32 8#usize) (data : Slice U8) :
    sha256.Sha256.update_loop state data ⦃ (_, tail) => tail.length < 64 ⦄ := by
  rw [sha256.Sha256.update_loop]
  split
  · repeat' step
    assumption
  · simp only [spec_ok_pair]; scalar_tac
termination_by data.length
decreasing_by scalar_tac

@[step] theorem updateTotal (ctx : sha256.Sha256) (data : Slice U8) (h : ctx.buf_len.val < 64) :
    sha256.Sha256.update ctx data ⦃ next => next.buf_len.val < 64 ⦄ := by
  simp only [sha256.Sha256.update, lift, bind_ok]
  split <;> simp [bind_ok] <;> repeat' step
  · rcases x with ⟨s, write⟩
    simp at *
    repeat' step
  · split
    · simp; scalar_tac
    repeat' step
    scalar_tac

end CoreAudit
