import Decisions

open Aeneas Aeneas.Std Result holw Aeneas.Std.WP
set_option maxHeartbeats 2000000
namespace CoreAudit

private theorem wp_cast {α : Type _} {x y : Result α} {P : α → Prop}
    (h : x = y) (hy : y ⦃ P ⦄) : x ⦃ P ⦄ :=
  h ▸ hy

private theorem wp_if_true {α : Type _} {c : Bool} {t e : Result α} {P : α → Prop}
    (hc : c = true) (ht : t ⦃ P ⦄) : (if c = true then t else e) ⦃ P ⦄ := by
  subst hc; exact ht

private theorem wp_if_false {α : Type _} {c : Bool} {t e : Result α} {P : α → Prop}
    (hc : ¬c = true) (he : e ⦃ P ⦄) : (if c = true then t else e) ⦃ P ⦄ := by
  cases c
  · exact he
  · exact absurd rfl hc

private theorem wp_let2 {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) {P : γ → Prop}
    (hf : f a b ⦃ P ⦄) : (let (x, y) := (a, b); f x y) ⦃ P ⦄ := hf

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
private theorem packChecked_of_hash (a b : Slice U8) (out : alloc.vec.Vec U8)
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
  unfold sha256.Sha256.update
  simp only [lift, bind_ok]
  refine spec_bind (Pₘ := fun p => p.2.2.1.val < 64) ?_ ?_
  · split
    · step
      have hmin : (core.cmp.impls.OrdUsize.min i4 data.len).val = min i4.val data.length := by
        unfold core.cmp.impls.OrdUsize.min
        split <;> scalar_tac
      step
      step
      step
      step
      · simp only [Slice.length, hmin] at *; scalar_tac
      step
      split
      · step
        simp
      · simp; scalar_tac
    · simp; exact h
  · rintro ⟨a, a1, i3, data1⟩ hi3
    apply spec_bind (chunksTotal a data1)
    rintro ⟨a2, data2⟩ hrem
    step
    split
    · simp; exact hi3
    · have hrem' : data2.length < 64 := hrem
      clear hrem
      repeat' step
      scalar_tac

theorem sha256Total (data : Slice U8) : sha256.sha256 data ⦃ _ => True ⦄ := by
  unfold sha256.sha256 sha256.Sha256.new
  simp only [bind_ok]
  apply spec_bind (updateTotal _ data (by scalar_tac))
  intro h1 hh1
  exact finalizeTotal h1 hh1

theorem hashCanonicalTotal (claim : Slice U8) :
    holb.hash_canonical_term_bytes claim ⦃ _ => True ⦄ := by
  unfold holb.hash_canonical_term_bytes sha256.Sha256.new
  simp only [lift, bind_ok]
  apply spec_bind (updateTotal _ _ (by scalar_tac))
  intro h1 hh1
  apply spec_bind (updateTotal h1 claim hh1)
  intro h2 hh2
  exact finalizeTotal h2 hh2

/-- Unconditional WCHK input-envelope framing and 16 MiB cap enforcement. -/
theorem packChecked (a b : Slice U8) (out : alloc.vec.Vec U8) :
    hol.pack_wchk_input_into a b out ⦃ (r, dst) => match r with
      | .Err _ => 16777216 < 40 + a.length + b.length ∧ dst = out
      | .Ok d => 40 + a.length + b.length ≤ 16777216 ∧
        dst.val = d.val ++ lenBytes a ++ lenBytes b ++ a.val ++ b.val ⦄ :=
  packChecked_of_hash a b out (hashCanonicalTotal a)

-- Pure FIPS 180-4 SHA-256 specification (word-level, modular 32-bit arithmetic)
def fipsS0 (x : U32) : U32 :=
  (core.num.U32.rotate_right x 7#u32 ^^^ core.num.U32.rotate_right x 18#u32) ^^^
    ⟨x.bv >>> 3⟩

def fipsS1 (x : U32) : U32 :=
  (core.num.U32.rotate_right x 17#u32 ^^^ core.num.U32.rotate_right x 19#u32) ^^^
    ⟨x.bv >>> 10⟩

def fipsSigma0 (x : U32) : U32 :=
  (core.num.U32.rotate_right x 2#u32 ^^^ core.num.U32.rotate_right x 13#u32) ^^^
    core.num.U32.rotate_right x 22#u32

def fipsSigma1 (x : U32) : U32 :=
  (core.num.U32.rotate_right x 6#u32 ^^^ core.num.U32.rotate_right x 11#u32) ^^^
    core.num.U32.rotate_right x 25#u32

def fipsCh (e f g : U32) : U32 := (e &&& f) ^^^ ((~~~ e) &&& g)
def fipsMaj (a b c : U32) : U32 := ((a &&& b) ^^^ (a &&& c)) ^^^ (b &&& c)

def fipsLoadWords (block : List U8) (w : List U32) : Nat → List U32
  | 0 => w
  | n + 1 =>
    let w' := fipsLoadWords block w n
    let word := core.num.U32.from_be_bytes (Array.make 4#usize
      [block.getD (4 * n) 0#u8, block.getD (4 * n + 1) 0#u8,
       block.getD (4 * n + 2) 0#u8, block.getD (4 * n + 3) 0#u8])
    w'.set n word

def fipsExpand (w : List U32) : Nat → List U32
  | 0 => w
  | n + 1 =>
    let w' := fipsExpand w n
    let i := 16 + n
    let v := core.num.U32.wrapping_add
      (core.num.U32.wrapping_add
        (core.num.U32.wrapping_add (w'.getD (i - 16) 0#u32) (fipsS0 (w'.getD (i - 15) 0#u32)))
        (w'.getD (i - 7) 0#u32))
      (fipsS1 (w'.getD (i - 2) 0#u32))
    w'.set i v

def fipsRounds (w : List U32) (k : List U32) :
    Nat → U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 →
      U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32
  | 0, st => st
  | n + 1, st =>
    let (a, b, c, d, e, f, g, h) := fipsRounds w k n st
    let t1 := core.num.U32.wrapping_add
      (core.num.U32.wrapping_add
        (core.num.U32.wrapping_add
          (core.num.U32.wrapping_add h (fipsSigma1 e)) (fipsCh e f g))
        (k.getD n 0#u32))
      (w.getD n 0#u32)
    let t2 := core.num.U32.wrapping_add (fipsSigma0 a) (fipsMaj a b c)
    (core.num.U32.wrapping_add t1 t2, a, b, c, core.num.U32.wrapping_add d t1, e, f, g)

def fipsCompress (state : List U32) (block : List U8) : List U32 :=
  let w0 := fipsLoadWords block (List.replicate 64 0#u32) 16
  let w := fipsExpand w0 48
  let s0 := state.getD 0 0#u32
  let s1 := state.getD 1 0#u32
  let s2 := state.getD 2 0#u32
  let s3 := state.getD 3 0#u32
  let s4 := state.getD 4 0#u32
  let s5 := state.getD 5 0#u32
  let s6 := state.getD 6 0#u32
  let s7 := state.getD 7 0#u32
  let (a, b, c, d, e, f, g, h) := fipsRounds w sha256.K.val 64 (s0, s1, s2, s3, s4, s5, s6, s7)
  [core.num.U32.wrapping_add s0 a, core.num.U32.wrapping_add s1 b,
   core.num.U32.wrapping_add s2 c, core.num.U32.wrapping_add s3 d,
   core.num.U32.wrapping_add s4 e, core.num.U32.wrapping_add s5 f,
   core.num.U32.wrapping_add s6 g, core.num.U32.wrapping_add s7 h]

private theorem loadWordsFips (block : Slice U8) (w : Std.Array U32 64#usize) (i : Usize)
    (h : block.length = 64) (hi : i.val ≤ 16) :
    sha256.compress_loop0 block w i ⦃ (w', j) =>
      j.val = 16 ∧ w'.val =
        (List.range (16 - i.val)).foldl (fun acc k =>
          let idx := i.val + k
          acc.set idx (core.num.U32.from_be_bytes (Array.make 4#usize
            [block.val.getD (4 * idx) 0#u8, block.val.getD (4 * idx + 1) 0#u8,
             block.val.getD (4 * idx + 2) 0#u8, block.val.getD (4 * idx + 3) 0#u8]))) w.val ⦄ := by
  rw [sha256.compress_loop0]
  split
  · simp only [lift, bind_ok]
    step; step; step; step; step; step; step; step; step; step
    have hstep := loadWordsFips block a i9 h (by scalar_tac)
    apply spec_mono hstep
    rintro ⟨w', j⟩ ⟨hj, hw'⟩
    refine ⟨hj, ?_⟩
    have hrange : 16 - i.val = 1 + (16 - i9.val) := by scalar_tac
    rw [hrange, List.range_add, List.foldl_append, List.foldl_map]
    simp only [List.range_one, List.foldl_cons, List.foldl_nil, Nat.add_zero]
    rw [hw']
    have hidx0 : i1 = block.val.getD (4 * i.val) 0#u8 := by
      simp only [List.getD, List.getElem?_eq_getElem (by scalar_tac : 4 * i.val < block.val.length), Option.getD_some, i1_post, j_post]
    have hidx1 : i3 = block.val.getD (4 * i.val + 1) 0#u8 := by
      simp only [List.getD, List.getElem?_eq_getElem (by scalar_tac : 4 * i.val + 1 < block.val.length), Option.getD_some, i3_post, i2_post, j_post]
    have hidx2 : i5 = block.val.getD (4 * i.val + 2) 0#u8 := by
      simp only [List.getD, List.getElem?_eq_getElem (by scalar_tac : 4 * i.val + 2 < block.val.length), Option.getD_some, i5_post, i4_post, j_post]
    have hidx3 : i7 = block.val.getD (4 * i.val + 3) 0#u8 := by
      simp only [List.getD, List.getElem?_eq_getElem (by scalar_tac : 4 * i.val + 3 < block.val.length), Option.getD_some, i7_post, i6_post, j_post]
    have ha : a.val = w.val.set i.val (core.num.U32.from_be_bytes (Array.make 4#usize [i1, i3, i5, i7])) := by
      simp [a_post]
    rw [ha, hidx0, hidx1, hidx2, hidx3]
    congr 1
    funext acc k
    simp only [show i.val + (1 + k) = i9.val + k by scalar_tac]
  · simp only [spec_ok_pair]
    have hi16 : i.val = 16 := by scalar_tac
    simp [hi16]
termination_by 16 - i.val
decreasing_by scalar_tac

private theorem scheduleFips (w : Std.Array U32 64#usize) (i : Usize) (hi : 16 ≤ i.val) (hi64 : i.val ≤ 64) :
    sha256.compress_loop1 w i ⦃ w' =>
      w'.val = (List.range (64 - i.val)).foldl (fun acc k =>
        let idx := i.val + k
        acc.set idx (core.num.U32.wrapping_add
          (core.num.U32.wrapping_add
            (core.num.U32.wrapping_add (acc.getD (idx - 16) 0#u32) (fipsS0 (acc.getD (idx - 15) 0#u32)))
            (acc.getD (idx - 7) 0#u32))
          (fipsS1 (acc.getD (idx - 2) 0#u32)))) w.val ⦄ := by
  rw [sha256.compress_loop1]
  split
  · simp only [lift, bind_ok]
    step; step; step; step; step; step; step; step
    step; step; step; step; step; step; step; step
    have hnext := scheduleFips a i24 (by scalar_tac) (by scalar_tac)
    apply spec_mono hnext
    intro w' hw'
    have hrange : 64 - i.val = 1 + (64 - i24.val) := by scalar_tac
    rw [hrange, List.range_add, List.foldl_append, List.foldl_map]
    simp only [List.range_one, List.foldl_cons, List.foldl_nil, Nat.add_zero]
    rw [hw']
    have hlen : w.val.length = 64 := w.property
    have h15 : i2 = w.val.getD (i.val - 15) 0#u32 := by
      simp only [List.getD, List.getElem?_eq_getElem (by scalar_tac : i.val - 15 < w.val.length), Option.getD_some, i2_post, i1_post]
    have h15b : i4 = w.val.getD (i.val - 15) 0#u32 := by
      simp only [List.getD, List.getElem?_eq_getElem (by scalar_tac : i.val - 15 < w.val.length), Option.getD_some, i4_post, i1_post]
    have h15c : i7 = w.val.getD (i.val - 15) 0#u32 := by
      simp only [List.getD, List.getElem?_eq_getElem (by scalar_tac : i.val - 15 < w.val.length), Option.getD_some, i7_post, i1_post]
    have h2a : i10 = w.val.getD (i.val - 2) 0#u32 := by
      simp only [List.getD, List.getElem?_eq_getElem (by scalar_tac : i.val - 2 < w.val.length), Option.getD_some, i10_post, i9_post]
    have h2b : i12 = w.val.getD (i.val - 2) 0#u32 := by
      simp only [List.getD, List.getElem?_eq_getElem (by scalar_tac : i.val - 2 < w.val.length), Option.getD_some, i12_post, i9_post]
    have h2c : i15 = w.val.getD (i.val - 2) 0#u32 := by
      simp only [List.getD, List.getElem?_eq_getElem (by scalar_tac : i.val - 2 < w.val.length), Option.getD_some, i15_post, i9_post]
    have h16 : i18 = w.val.getD (i.val - 16) 0#u32 := by
      simp only [List.getD, List.getElem?_eq_getElem (by scalar_tac : i.val - 16 < w.val.length), Option.getD_some, i18_post, i17_post]
    have h7 : i21 = w.val.getD (i.val - 7) 0#u32 := by
      simp only [List.getD, List.getElem?_eq_getElem (by scalar_tac : i.val - 7 < w.val.length), Option.getD_some, i21_post, i20_post]
    have hs8 : i8 = ⟨i7.bv >>> 3⟩ := congrArg (fun bv => (⟨bv⟩ : U32)) i8_post1
    have hs16 : i16 = ⟨i15.bv >>> 10⟩ := congrArg (fun bv => (⟨bv⟩ : U32)) i16_post1
    have ha : a.val = w.val.set i.val (core.num.U32.wrapping_add
        (core.num.U32.wrapping_add
          (core.num.U32.wrapping_add (w.val.getD (i.val - 16) 0#u32) (fipsS0 (w.val.getD (i.val - 15) 0#u32)))
          (w.val.getD (i.val - 7) 0#u32))
        (fipsS1 (w.val.getD (i.val - 2) 0#u32))) := by
      simp [a_post, fipsS0, fipsS1, hs8, hs16, h15, h15b, h15c, h2a, h2b, h2c, h16, h7]
    rw [ha]
    congr 1
    funext acc k
    simp only [show i.val + (1 + k) = i24.val + k by scalar_tac]
  · simp only [spec_ok]
    have hi64' : i.val = 64 := by scalar_tac
    simp [hi64']
termination_by 64 - i.val
decreasing_by scalar_tac

private theorem roundsFips (w : Std.Array U32 64#usize) (i : Usize) (hi : i.val ≤ 64)
    (a b c d e f g h : U32) :
    sha256.compress_loop2 w i a b c d e f g h ⦃ res =>
      res = (List.range (64 - i.val)).foldl (fun (a, b, c, d, e, f, g, h) k =>
        let idx := i.val + k
        let t1 := core.num.U32.wrapping_add
          (core.num.U32.wrapping_add
            (core.num.U32.wrapping_add
              (core.num.U32.wrapping_add h (fipsSigma1 e)) (fipsCh e f g))
            (sha256.K.val.getD idx 0#u32))
          (w.val.getD idx 0#u32)
        let t2 := core.num.U32.wrapping_add (fipsSigma0 a) (fipsMaj a b c)
        (core.num.U32.wrapping_add t1 t2, a, b, c, core.num.U32.wrapping_add d t1, e, f, g))
        (a, b, c, d, e, f, g, h) ⦄ := by
  rw [sha256.compress_loop2]
  split
  · simp only [lift, bind_ok]
    step
    step
    step
    apply spec_mono (roundsFips w i21 (by scalar_tac) _ a b c _ e f g)
    intro res hres
    have hrange : 64 - i.val = 1 + (64 - i21.val) := by scalar_tac
    rw [hrange, List.range_add, List.foldl_append, List.foldl_map]
    simp only [List.range_one, List.foldl_cons, List.foldl_nil, Nat.add_zero]
    rw [hres]
    have hk : i10 = sha256.K.val.getD i.val 0#u32 := by
      simp only [List.getD, List.getElem?_eq_getElem (by scalar_tac : i.val < sha256.K.val.length), Option.getD_some]
      exact i10_post
    have hw : i12 = w.val.getD i.val 0#u32 := by
      simp only [List.getD, List.getElem?_eq_getElem (by scalar_tac : i.val < w.val.length), Option.getD_some]
      exact i12_post
    simp only [fipsSigma1, fipsCh, fipsSigma0, fipsMaj, hk, hw]
    congr 1
    funext acc k
    simp only [show i.val + (1 + k) = i21.val + k by scalar_tac]
  · simp only [spec_ok]
    have hi64' : i.val = 64 := by scalar_tac
    simp [hi64']
termination_by 64 - i.val
decreasing_by scalar_tac

private theorem fipsLoad_eq_foldl (block : List U8) (w : List U32) :
    ∀ n, (List.range n).foldl (fun acc k =>
        acc.set k (core.num.U32.from_be_bytes (Array.make 4#usize
          [block.getD (4 * k) 0#u8, block.getD (4 * k + 1) 0#u8,
           block.getD (4 * k + 2) 0#u8, block.getD (4 * k + 3) 0#u8]))) w =
      fipsLoadWords block w n := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih]
    rfl

private theorem fipsExpand_eq_foldl (w : List U32) :
    ∀ n, (List.range n).foldl (fun acc k =>
        let idx := 16 + k
        acc.set idx (core.num.U32.wrapping_add
          (core.num.U32.wrapping_add
            (core.num.U32.wrapping_add (acc.getD (idx - 16) 0#u32) (fipsS0 (acc.getD (idx - 15) 0#u32)))
            (acc.getD (idx - 7) 0#u32))
          (fipsS1 (acc.getD (idx - 2) 0#u32)))) w =
      fipsExpand w n := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih]
    rfl

private theorem fipsRounds_eq_foldl (w : List U32) (st : U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32) :
    ∀ n, (List.range n).foldl (fun (a, b, c, d, e, f, g, h) k =>
        let t1 := core.num.U32.wrapping_add
          (core.num.U32.wrapping_add
            (core.num.U32.wrapping_add
              (core.num.U32.wrapping_add h (fipsSigma1 e)) (fipsCh e f g))
            (sha256.K.val.getD k 0#u32))
          (w.getD k 0#u32)
        let t2 := core.num.U32.wrapping_add (fipsSigma0 a) (fipsMaj a b c)
        (core.num.U32.wrapping_add t1 t2, a, b, c, core.num.U32.wrapping_add d t1, e, f, g)) st =
      fipsRounds w sha256.K.val n st := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih]
    rfl

/-- Production `sha256.compress` equals the pure mathematical FIPS 180-4 compression function. -/
theorem sha256CompressFips180_4 (state : Std.Array U32 8#usize) (block : Slice U8) (h : block.length = 64) :
    sha256.compress state block ⦃ out => out.val = fipsCompress state.val block.val ⦄ := by
  have hidx : ∀ (k : Usize) (n : Nat) (hkn : k.val = n) (hk : n < 8),
      Array.index_usize state k ⦃ v => v = state.val.getD n 0#u32 ⦄ := by
    intro k n hkn hk
    apply spec_mono (Array.index_usize_spec state k (by simp [state.property]; omega))
    intro v hv
    rw [hv, List.getD, List.getElem?_eq_getElem (by have := state.property; scalar_tac), Option.getD_some]
    congr 1
  unfold sha256.compress
  apply spec_bind (loadWordsFips block (Array.repeat 64#usize 0#u32) 0#usize h (by decide))
  rintro ⟨w1, j⟩ ⟨hj, hw1⟩
  apply spec_bind (scheduleFips w1 j (by omega) (by omega))
  intro w2 hw2
  apply spec_bind (hidx 0#usize 0 rfl (by decide)); intro a ha
  apply spec_bind (hidx 1#usize 1 rfl (by decide)); intro b hb
  apply spec_bind (hidx 2#usize 2 rfl (by decide)); intro c hc
  apply spec_bind (hidx 3#usize 3 rfl (by decide)); intro d hd
  apply spec_bind (hidx 4#usize 4 rfl (by decide)); intro e he
  apply spec_bind (hidx 5#usize 5 rfl (by decide)); intro f hf
  apply spec_bind (hidx 6#usize 6 rfl (by decide)); intro g hg
  apply spec_bind (hidx 7#usize 7 rfl (by decide)); intro h' hh'
  apply spec_bind (roundsFips w2 0#usize (by decide) a b c d e f g h')
  rintro ⟨a1, b1, c1, d1, e1, f1, g1, h1⟩ hrounds
  apply spec_bind (hidx 0#usize 0 rfl (by decide)); intro i1 hi1
  rw [lift, bind_ok]
  apply spec_bind (hidx 1#usize 1 rfl (by decide)); intro i3 hi3
  rw [lift, bind_ok]
  apply spec_bind (hidx 2#usize 2 rfl (by decide)); intro i5 hi5
  rw [lift, bind_ok]
  apply spec_bind (hidx 3#usize 3 rfl (by decide)); intro i7 hi7
  rw [lift, bind_ok]
  apply spec_bind (hidx 4#usize 4 rfl (by decide)); intro i9 hi9
  rw [lift, bind_ok]
  apply spec_bind (hidx 5#usize 5 rfl (by decide)); intro i11 hi11
  rw [lift, bind_ok]
  apply spec_bind (hidx 6#usize 6 rfl (by decide)); intro i13 hi13
  rw [lift, bind_ok]
  apply spec_bind (hidx 7#usize 7 rfl (by decide)); intro i15 hi15
  rw [lift, bind_ok, spec_ok]
  have hw1' : w1.val = fipsLoadWords block.val (List.replicate 64 0#u32) 16 := by
    have hrep : (Array.repeat 64#usize 0#u32).val = List.replicate 64 0#u32 := by simp [Array.repeat]
    have h0 : (0#usize : Usize).val = 0 := rfl
    simp only [h0, Nat.sub_zero, Nat.zero_add, hrep] at hw1
    exact hw1.trans (fipsLoad_eq_foldl block.val (List.replicate 64 0#u32) 16)
  have hw2' : w2.val = fipsExpand (fipsLoadWords block.val (List.replicate 64 0#u32) 16) 48 := by
    have hj16 : 64 - j.val = 48 := by omega
    rw [hw2, hj16, hj, hw1']
    exact fipsExpand_eq_foldl _ 48
  have hr : (a1, b1, c1, d1, e1, f1, g1, h1) =
      fipsRounds w2.val sha256.K.val 64 (a, b, c, d, e, f, g, h') := by
    have h0 : (0#usize : Usize).val = 0 := rfl
    simp only [h0, Nat.sub_zero, Nat.zero_add] at hrounds
    exact hrounds.trans (fipsRounds_eq_foldl w2.val (a, b, c, d, e, f, g, h') 64)
  subst ha hb hc hd he hf hg hh' hi1 hi3 hi5 hi7 hi9 hi11 hi13 hi15
  unfold fipsCompress
  dsimp only
  rw [← hw2', ← hr]
  rfl

-- Hex decoding specification (`sha256::from_hex_bytes`)
def specHexNibble (b : U8) : Option U8 :=
  if h1 : 48 ≤ b.val ∧ b.val ≤ 57 then
    some (UScalar.ofNat (b.val - 48) (Nat.le_trans (by omega : b.val - 48 ≤ 9) (by decide)))
  else if h2 : 97 ≤ b.val ∧ b.val ≤ 102 then
    some (UScalar.ofNat (b.val - 97 + 10) (Nat.le_trans (by omega : b.val - 97 + 10 ≤ 15) (by decide)))
  else if h3 : 65 ≤ b.val ∧ b.val ≤ 70 then
    some (UScalar.ofNat (b.val - 65 + 10) (Nat.le_trans (by omega : b.val - 65 + 10 ≤ 15) (by decide)))
  else none

theorem hexNibbleSpec (b : U8) :
    sha256.hex_nibble b ⦃ r => r = specHexNibble b ∧ ∀ n, r = some n → n.val < 16 ⦄ := by
  unfold sha256.hex_nibble
  by_cases h1 : 48 ≤ b.val ∧ b.val ≤ 57
  · have c1 : 48#u8 ≤ b := by scalar_tac
    have c2 : b ≤ 57#u8 := by scalar_tac
    simp only [c1, c2, ↓reduceIte]
    step
    constructor
    · unfold specHexNibble; split_ifs
      congr 1; apply UScalar.eq_of_val_eq; scalar_tac
    · intro n hn; cases hn; scalar_tac
  · by_cases h2 : 97 ≤ b.val ∧ b.val ≤ 102
    · have c1 : 48#u8 ≤ b := by scalar_tac
      have c2 : ¬(b ≤ 57#u8) := by scalar_tac
      have c3 : 97#u8 ≤ b := by scalar_tac
      have c4 : b ≤ 102#u8 := by scalar_tac
      simp only [c1, c2, c3, c4, ↓reduceIte]
      step; step
      constructor
      · unfold specHexNibble; split_ifs
        congr 1; apply UScalar.eq_of_val_eq; scalar_tac
      · intro n hn; cases hn; scalar_tac
    · by_cases h3 : 65 ≤ b.val ∧ b.val ≤ 70
      · have c1 : 48#u8 ≤ b := by scalar_tac
        have c2 : ¬(b ≤ 57#u8) := by scalar_tac
        have c3 : ¬(97#u8 ≤ b) := by scalar_tac
        have c4 : 65#u8 ≤ b := by scalar_tac
        have c5 : b ≤ 70#u8 := by scalar_tac
        simp only [c1, c2, c3, c4, c5, ↓reduceIte]
        step; step
        constructor
        · unfold specHexNibble; split_ifs
          congr 1; apply UScalar.eq_of_val_eq; scalar_tac
        · intro n hn; cases hn; scalar_tac
      · have hspec : specHexNibble b = none := by unfold specHexNibble; split_ifs; rfl
        rw [hspec]
        by_cases c1 : 48#u8 ≤ b
        · simp only [c1, ↓reduceIte]
          have c2 : ¬(b ≤ 57#u8) := by scalar_tac
          simp only [c2, ↓reduceIte]
          by_cases c3 : 97#u8 ≤ b
          · simp only [c3, ↓reduceIte]
            have c4 : ¬(b ≤ 102#u8) := by scalar_tac
            have c5 : ¬(b ≤ 70#u8) := by scalar_tac
            simp only [c4, c5, ↓reduceIte]
            by_cases c6 : 65#u8 ≤ b <;> simp [c6]
          · simp only [c3, ↓reduceIte]
            by_cases c6 : 65#u8 ≤ b
            · have c7 : ¬(b ≤ 70#u8) := by scalar_tac
              simp [c6, c7]
            · simp [c6]
        · simp only [c1, ↓reduceIte]
          have c3 : ¬(97#u8 ≤ b) := by scalar_tac
          have c6 : ¬(65#u8 ≤ b) := by scalar_tac
          simp [c3, c6]

private theorem fromHexLoopSpec (bytes : Slice U8) (out : Std.Array U8 32#usize) (i : Usize) (valid : Bool)
    (hlen : bytes.length = 64) (hi : i.val ≤ 32)
    (hprev : valid = true → ∀ k < i.val, ∃ hi_n lo_n,
      specHexNibble (bytes.val.getD (2 * k) 0#u8) = some hi_n ∧
      specHexNibble (bytes.val.getD (2 * k + 1) 0#u8) = some lo_n ∧
      (out.val.getD k 0#u8).val = hi_n.val * 16 + lo_n.val) :
    sha256.from_hex_bytes_loop bytes out i valid ⦃ (res, okFlag) =>
      (okFlag = true ↔ valid = true ∧
        ∀ k, i.val ≤ k → k < 32 →
          (specHexNibble (bytes.val.getD (2 * k) 0#u8)).isSome ∧
          (specHexNibble (bytes.val.getD (2 * k + 1) 0#u8)).isSome) ∧
      (okFlag = true → ∀ k < 32, ∃ hi_n lo_n,
        specHexNibble (bytes.val.getD (2 * k) 0#u8) = some hi_n ∧
        specHexNibble (bytes.val.getD (2 * k + 1) 0#u8) = some lo_n ∧
        (res.val.getD k 0#u8).val = hi_n.val * 16 + lo_n.val) ⦄ := by
  rw [sha256.from_hex_bytes_loop]
  cases valid with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    split
    · repeat' step
      apply spec_bind (hexNibbleSpec i2)
      rintro o ⟨ho, ho_lt⟩
      repeat' step
      apply spec_bind (hexNibbleSpec i4)
      rintro o1 ⟨ho1, ho1_lt⟩
      have hb0 : i2 = bytes.val.getD (2 * i.val) 0#u8 := by
        rw [List.getD, List.getElem?_eq_getElem (by scalar_tac : 2 * i.val < bytes.val.length), Option.getD_some, i2_post]
        congr 1; omega
      have hb1 : i4 = bytes.val.getD (2 * i.val + 1) 0#u8 := by
        rw [List.getD, List.getElem?_eq_getElem (by scalar_tac : 2 * i.val + 1 < bytes.val.length), Option.getD_some, i4_post]
        congr 1; omega
      cases o with
      | none =>
        step as ⟨i5, i5_post⟩
        have hlt : 32 - i5.val < 32 - i.val := by scalar_tac
        apply spec_mono (fromHexLoopSpec bytes out i5 false hlen (by scalar_tac) (by simp))
        rintro ⟨res, okFlag⟩ ⟨hflag, _⟩
        refine ⟨?_, by simp [hflag]⟩
        simp only [hflag, Bool.false_eq_true, false_and, false_iff, not_forall]
        refine ⟨i.val, le_rfl, by scalar_tac, ?_⟩
        rw [← hb0, ← ho]; simp
      | some hi_n =>
        cases o1 with
        | none =>
          step as ⟨i5, i5_post⟩
          have hlt : 32 - i5.val < 32 - i.val := by scalar_tac
          apply spec_mono (fromHexLoopSpec bytes out i5 false hlen (by scalar_tac) (by simp))
          rintro ⟨res, okFlag⟩ ⟨hflag, _⟩
          refine ⟨?_, by simp [hflag]⟩
          simp only [hflag, Bool.false_eq_true, false_and, false_iff, not_forall]
          refine ⟨i.val, le_rfl, by scalar_tac, ?_⟩
          rw [← hb1, ← ho1]; simp
        | some lo_n =>
          have hhi_lt : hi_n.val < 16 := ho_lt hi_n rfl
          have hlo_lt : lo_n.val < 16 := ho1_lt lo_n rfl
          step as ⟨s_hi, _, hs_hi_bv⟩
          simp only [lift, bind_ok]
          step as ⟨a, a_post⟩
          step as ⟨i5, i5_post⟩
          have hlt : 32 - i5.val < 32 - i.val := by scalar_tac
          have hpack : (s_hi ||| lo_n).val = hi_n.val * 16 + lo_n.val := by
            let sh_bv : BitVec 8 := s_hi.bv
            let lo_bv : BitVec 8 := lo_n.bv
            have hsh_bv : sh_bv = hi_n.bv <<< 4 := hs_hi_bv
            have hdisj : (sh_bv &&& lo_bv) = 0#8 := by
              rw [hsh_bv]
              apply BitVec.eq_of_getLsbD_eq; intro k hk
              simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
              by_cases hlt : k < 4
              · simp [hlt]
              · have hb_zero : lo_bv.getLsbD k = false := by
                  rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
                  have h2 : 16 ≤ 2 ^ k := by
                    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
                    simpa using this
                  have hdiv : lo_bv.toNat / 2 ^ k = 0 := Nat.div_eq_of_lt (by change lo_n.val < 2 ^ k; omega)
                  simp [hdiv]
                simp [hb_zero]
            have hadd := BitVec.toNat_add_of_and_eq_zero hdisj
            rw [BitVec.add_eq_or_of_and_eq_zero sh_bv lo_bv hdisj] at hadd
            have hsh : s_hi.val = hi_n.val * 16 := by
              change sh_bv.toNat = hi_n.val * 16
              rw [hsh_bv, BitVec.toNat_shiftLeft]
              simp only [Nat.shiftLeft_eq]
              change (hi_n.val * 16) % 256 = hi_n.val * 16; omega
            change (sh_bv ||| lo_bv).toNat = hi_n.val * 16 + lo_n.val
            rw [hadd]
            change s_hi.val + lo_n.val = hi_n.val * 16 + lo_n.val
            omega
          have hprev' : true = true → ∀ k < i5.val, ∃ hn ln,
              specHexNibble (bytes.val.getD (2 * k) 0#u8) = some hn ∧
              specHexNibble (bytes.val.getD (2 * k + 1) 0#u8) = some ln ∧
              (a.val.getD k 0#u8).val = hn.val * 16 + ln.val := by
            intro _ k hk
            by_cases hki : k = i.val
            · subst hki
              refine ⟨hi_n, lo_n, by rw [← hb0, ← ho], by rw [← hb1, ← ho1], ?_⟩
              have ha' : a.val.getD i.val 0#u8 = s_hi ||| lo_n := by
                rw [a_post, Array.set_val_eq, List.getD, List.getElem?_set_self (by have := out.property; scalar_tac), Option.getD_some]
              rw [ha', hpack]
            · obtain ⟨hn, ln, h1, h2, h3⟩ := hprev rfl k (by scalar_tac)
              refine ⟨hn, ln, h1, h2, ?_⟩
              have ha' : a.val.getD k 0#u8 = out.val.getD k 0#u8 := by
                rw [a_post]
                simp [List.getD, List.getElem?_set_ne (Ne.symm hki)]
              rw [ha', h3]
          apply spec_mono (fromHexLoopSpec bytes a i5 true hlen (by scalar_tac) hprev')
          rintro ⟨res, okFlag⟩ ⟨hflag, hvals⟩
          refine ⟨?_, hvals⟩
          rw [hflag]
          simp only [true_and]
          constructor
          · intro hall k hki hk32
            by_cases heq : k = i.val
            · subst heq; rw [← hb0, ← ho, ← hb1, ← ho1]; simp
            · exact hall k (by scalar_tac) hk32
          · intro hall k hki hk32
            exact hall k (by scalar_tac) hk32
    · simp only [spec_ok_pair]
      have hi32 : i.val = 32 := by scalar_tac
      refine ⟨by simp [hi32]; omega, fun _ k hk => hprev rfl k (by omega)⟩
termination_by 32 - i.val
decreasing_by all_goals assumption

/-- Production `sha256::from_hex_bytes` is total and decodes exact 64-byte ASCII hex digests. -/
theorem fromHexBytesSpec (bytes : Slice U8) :
    sha256.from_hex_bytes bytes ⦃ res =>
      (res.isSome ↔ bytes.length = 64 ∧ ∀ k < 64, (specHexNibble (bytes.val.getD k 0#u8)).isSome) ∧
      ∀ out, res = some out → ∀ k < 32, ∃ hi_n lo_n,
        specHexNibble (bytes.val.getD (2 * k) 0#u8) = some hi_n ∧
        specHexNibble (bytes.val.getD (2 * k + 1) 0#u8) = some lo_n ∧
        (out.val.getD k 0#u8).val = hi_n.val * 16 + lo_n.val ⦄ := by
  unfold sha256.from_hex_bytes
  by_cases hlen : bytes.length = 64
  · have hne : ¬(bytes.len != 64#usize) = true := by
      intro h
      rw [bne_iff_ne] at h
      exact h (UScalar.eq_of_val_eq (by scalar_tac))
    apply wp_if_false hne
    apply spec_bind (fromHexLoopSpec bytes (Array.repeat 32#usize 0#u8) 0#usize true hlen (by decide) (by simp))
    rintro ⟨out1, valid⟩ ⟨hflag, hvals⟩
    cases valid with
    | false =>
      apply wp_let2 out1 false (fun o v => if v = true then ok (some o) else ok none)
      apply wp_if_false (by decide)
      rw [spec_ok]
      refine ⟨?_, fun out hout => by cases hout⟩
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      intro _ hall
      have hcontra := hflag.mpr ⟨rfl, fun k _ hk => ⟨hall (2 * k) (by omega), hall (2 * k + 1) (by omega)⟩⟩
      cases hcontra
    | true =>
      apply wp_let2 out1 true (fun o v => if v = true then ok (some o) else ok none)
      apply wp_if_true rfl
      rw [spec_ok]
      have h32 := (hflag.mp rfl).2
      refine ⟨?_, fun out hout => by cases hout; exact hvals rfl⟩
      simp only [Option.isSome_some, true_iff]
      refine ⟨hlen, fun k hk => ?_⟩
      have hq : k / 2 < 32 := by omega
      have hp := h32 (k / 2) (Nat.zero_le _) hq
      by_cases heven : k % 2 = 0
      · have : 2 * (k / 2) = k := by omega
        rw [← this]; exact hp.1
      · have : 2 * (k / 2) + 1 = k := by omega
        rw [← this]; exact hp.2
  · have hne : (bytes.len != 64#usize) = true := by
      rw [bne_iff_ne]; intro heq; apply hlen; have := congrArg UScalar.val heq; scalar_tac
    apply wp_if_true hne
    rw [spec_ok]
    refine ⟨?_, fun out hout => by cases hout⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    intro h64; exact absurd h64 hlen

-- Exact WCHK packer recognizer (`core::is_exact_pack_wchk_input`, closing Exploit #2)
def termAt (nodes : Slice hol.TermEntry) (t : hol.TermId) : Option hol.TermKind :=
  (nodes.val[t.val]?).map (·.kind)

theorem termKindAt (nodes : Slice hol.TermEntry) (t : hol.TermId) :
    hol.term_kind nodes t ⦃ r => match termAt nodes t with
      | none => r = .Err (.InvalidTermId t)
      | some tk => r = .Ok tk ⦄ := by
  unfold hol.term_kind termAt
  apply spec_bind (UScalar.cast_inBounds_spec .Usize t (by scalar_tac))
  intro i hi
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok]
  rw [Slice.getElem?_Usize_eq, hi]
  cases nodes.val[t.val]? <;> simp

private theorem bvarMatchesSpec (nodes : Slice hol.TermEntry) (t : hol.TermId) (idx : U32) (ty : hol.TypeId) :
    holw.core.bvar_matches nodes t idx ty ⦃ b => b = true ↔ termAt nodes t = some (.BVar idx ty) ⦄ := by
  unfold holw.core.bvar_matches
  apply spec_bind (termKindAt nodes t)
  intro r hr
  cases ht : termAt nodes t with
  | none => simp [ht] at hr; simp [hr]
  | some tk =>
    simp [ht] at hr; subst hr
    cases tk with
    | BVar i bt =>
      by_cases hi : i = idx
      · subst hi
        simp only [↓reduceIte, hol.TypeId.Insts.CoreCmpPartialEqTypeId.eq, bind_ok]
        by_cases hty : bt = ty
        · subst hty; simp
        · simp [hty]
      · simp [hi]
    | _ => simp

private theorem app2ConstSpec (nodes : Slice hol.TermEntry) (t : hol.TermId) :
    holw.core.app2_const nodes t ⦃ o =>
      ∀ c p q, o = some (c, p, q) ↔ ∃ ap ac args,
        termAt nodes t = some (.App ap q) ∧
        termAt nodes ap = some (.App ac p) ∧
        termAt nodes ac = some (.Const c args) ∧
        args.val = [] ⦄ := by
  unfold holw.core.app2_const
  apply spec_bind (termKindAt nodes t)
  intro r0 hr0
  cases h0 : termAt nodes t with
  | none => simp [h0] at hr0; simp [hr0]
  | some tk0 =>
    simp [h0] at hr0; subst hr0
    cases tk0 with
    | App ap q =>
      apply spec_bind (termKindAt nodes ap)
      intro r1 hr1
      cases h1 : termAt nodes ap with
      | none => simp [h1] at hr1; simp [hr1, h1]
      | some tk1 =>
        simp [h1] at hr1; subst hr1
        cases tk1 with
        | App ac p =>
          apply spec_bind (termKindAt nodes ac)
          intro r2 hr2
          cases h2 : termAt nodes ac with
          | none => simp [h2] at hr2; simp [hr2, h1, h2]
          | some tk2 =>
            simp [h2] at hr2; subst hr2
            cases tk2 with
            | Const cid args =>
              simp only [alloc.vec.Vec.is_empty, bind_ok]
              cases hargs : args.val with
              | nil => simp [h1, h2, hargs]; tauto
              | cons _ _ => simp [h1, h2, hargs]
            | _ => simp [h1, h2]
        | _ => simp [h1]
    | _ => simp

theorem exactPackWchkInputSpec (nodes : Slice hol.TermEntry) (tb : hol.TypeId)
    (inp : hol.TermId) (pi_idx phi_idx : U32) :
    holw.core.is_exact_pack_wchk_input nodes tb inp pi_idx phi_idx ⦃ b =>
      b = true ↔ ∃ ap ac pi phi args,
        termAt nodes inp = some (.App ap phi) ∧
        termAt nodes ap = some (.App ac pi) ∧
        termAt nodes ac = some (.Const 8#u32 args) ∧
        args.val = [] ∧
        termAt nodes pi = some (.BVar pi_idx tb) ∧
        termAt nodes phi = some (.BVar phi_idx tb) ⦄ := by
  unfold holw.core.is_exact_pack_wchk_input
  apply spec_bind (app2ConstSpec nodes inp)
  intro o ho
  cases o with
  | none =>
    simp only [spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro ap ac pi phi args h1 h2 h3 h4 _ _
    have := (ho 8#u32 pi phi).mpr ⟨ap, ac, args, h1, h2, h3, h4⟩
    cases this
  | some t =>
    rcases t with ⟨cid, pi, phi⟩
    by_cases hcid : cid = 8#u32
    · subst hcid
      dsimp only
      apply spec_bind (bvarMatchesSpec nodes pi pi_idx tb)
      intro bpi hbpi
      cases bpi with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff, not_exists, not_and]
        intro ap ac pi' phi' args h1 h2 h3 h4 hpi' _
        have heq := (ho 8#u32 pi' phi').mpr ⟨ap, ac, args, h1, h2, h3, h4⟩
        cases heq
        exact absurd (hbpi.mpr hpi') (by decide)
      | true =>
        simp only [↓reduceIte]
        apply spec_bind (bvarMatchesSpec nodes phi phi_idx tb)
        intro bphi hbphi
        cases bphi with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff, not_exists, not_and]
          intro ap ac pi' phi' args h1 h2 h3 h4 _ hphi'
          have heq := (ho 8#u32 pi' phi').mpr ⟨ap, ac, args, h1, h2, h3, h4⟩
          cases heq
          exact absurd (hbphi.mpr hphi') (by decide)
        | true =>
          simp only [↓reduceIte, spec_ok, true_iff]
          rcases (ho 8#u32 pi phi).mp rfl with ⟨ap, ac, args, h1, h2, h3, h4⟩
          exact ⟨ap, ac, pi, phi, args, h1, h2, h3, h4, hbpi.mp rfl, hbphi.mp rfl⟩
    · apply wp_cast (y := ok false) (by
        have hstep : ∀ (x : U32) (f : Result Bool), x ≠ 8#u32 →
            (match x with | 8#32#uscalar => f | _ => ok false) = ok false := by
          intro x f hx; split
          · exact absurd rfl hx
          · rfl
        exact hstep cid _ hcid)
      rw [spec_ok]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro ap ac pi' phi' args h1 h2 h3 h4 _ _
      have heq := (ho 8#u32 pi' phi').mpr ⟨ap, ac, args, h1, h2, h3, h4⟩
      cases heq
      exact hcid rfl

-- Canonical binary Nat decoding & switch-gate verification (`core::decode_nat_numeral`, `core::verify_switch_args`)
def isConst0 (nodes : Slice hol.TermEntry) (t : hol.TermId) (id : U32) : Prop :=
  ∃ args, termAt nodes t = some (.Const id args) ∧ args.val = []

theorem const0Spec (nodes : Slice hol.TermEntry) (t : hol.TermId) (id : U32) :
    holw.core.const0 nodes t id ⦃ b => b = true ↔ isConst0 nodes t id ⦄ := by
  unfold holw.core.const0 isConst0
  apply spec_bind (termKindAt nodes t)
  intro r hr
  cases h : termAt nodes t with
  | none => simp [h] at hr; simp [hr]
  | some tk =>
    simp [h] at hr; subst hr
    cases tk with
    | Const c args =>
      simp only [alloc.vec.Vec.is_empty]
      split
      · rename_i hc; subst hc
        cases hargs : args.val <;> simp [hargs]
      · rename_i hc; simp [hc]
    | _ => simp

inductive CanonNat (nodes : Slice hol.TermEntry) : Nat → hol.TermId → Nat → Prop where
  | zero {rem t} : isConst0 nodes t pins.ZERO → CanonNat nodes rem t 0
  | bit0 {rem t f x high} :
      ¬isConst0 nodes t pins.ZERO →
      termAt nodes t = some (.App f x) →
      isConst0 nodes f pins.BIT0 →
      CanonNat nodes rem x high →
      high > 0 →
      2 * high ≤ U64.max →
      CanonNat nodes (rem + 1) t (2 * high)
  | bit1 {rem t f x high} :
      ¬isConst0 nodes t pins.ZERO →
      termAt nodes t = some (.App f x) →
      isConst0 nodes f pins.BIT1 →
      CanonNat nodes rem x high →
      2 * high + 1 ≤ U64.max →
      CanonNat nodes (rem + 1) t (2 * high + 1)

theorem decodeNatNumeralSpec (nodes : Slice hol.TermEntry) (t : hol.TermId) (rem : U32) :
    holw.core.decode_nat_numeral nodes t rem ⦃ o =>
      ∀ n, o = some n → CanonNat nodes rem.val t n.val ⦄ := by
  rw [holw.core.decode_nat_numeral]
  apply spec_bind (const0Spec nodes t pins.ZERO)
  intro bzero hzero
  cases bzero with
  | true =>
    simp only [↓reduceIte, spec_ok, Option.some.injEq]
    rintro n rfl
    exact CanonNat.zero (hzero.mp rfl)
  | false =>
    have hnz : ¬isConst0 nodes t pins.ZERO := by simp [← hzero]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · simp
    · apply spec_bind (termKindAt nodes t)
      intro r hr
      cases ht : termAt nodes t with
      | none => simp [ht] at hr; simp [hr]
      | some tk =>
        simp [ht] at hr; subst hr
        cases tk with
        | App f x =>
          apply spec_bind (const0Spec nodes f pins.BIT1)
          intro bone hone
          cases bone with
          | true =>
            have hbit1 : isConst0 nodes f pins.BIT1 := hone.mp rfl
            simp only [↓reduceIte]
            step
            have hlt : i.val < rem.val := by scalar_tac
            apply spec_bind (decodeNatNumeralSpec nodes x i)
            intro orec hrec
            cases orec with
            | none => simp
            | some high =>
              have hch : CanonNat nodes i.val x high.val := hrec high rfl
              have hrem : rem.val = i.val + 1 := by scalar_tac
              simp only [lift, bind_ok]
              have handle_mul : ∀ (h_mul : Option U64), h_mul = U64.checked_mul high 2#u64 →
                  (match h_mul with
                   | none => ok none
                   | some even => ok (U64.checked_add even (UScalar.cast_fromBool .U64 true)))
                  ⦃ o => ∀ n, o = some n → CanonNat nodes rem.val t n.val ⦄ := by
                intro h_mul hmeq
                have hm := U64.checked_mul_bv_spec high 2#u64
                rw [← hmeq] at hm
                cases h_mul with
                | none => simp
                | some even =>
                  simp only [spec_ok]
                  intro n hn
                  have ha := U64.checked_add_bv_spec even (UScalar.cast_fromBool .U64 true)
                  rw [hn] at ha
                  have heven : even.val = high.val * 2 := hm.2.1
                  have h1 : (UScalar.cast_fromBool .U64 true).val = 1 := rfl
                  have hnval : n.val = 2 * high.val + 1 := by omega
                  have hn_le : 2 * high.val + 1 ≤ U64.max := by
                    have hle : even.val + (UScalar.cast_fromBool .U64 true).val ≤ U64.max := ha.1
                    rw [h1] at hle
                    omega
                  rw [hrem, hnval]
                  exact CanonNat.bit1 hnz ht hbit1 hch hn_le
              exact handle_mul _ rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            apply spec_bind (const0Spec nodes f pins.BIT0)
            intro bzero_f hzero_f
            cases bzero_f with
            | false => simp
            | true =>
              have hbit0 : isConst0 nodes f pins.BIT0 := hzero_f.mp rfl
              simp only [↓reduceIte]
              step
              have hlt : i.val < rem.val := by scalar_tac
              apply spec_bind (decodeNatNumeralSpec nodes x i)
              intro orec hrec
              cases orec with
              | none => simp
              | some high =>
                dsimp only
                have hch : CanonNat nodes i.val x high.val := hrec high rfl
                have hrem : rem.val = i.val + 1 := by scalar_tac
                split
                · simp
                · rename_i hne0
                  have hgt : high.val > 0 := by
                    by_contra h0
                    apply hne0
                    apply UScalar.eq_of_val_eq
                    change high.val = 0
                    omega
                  simp only [lift, bind_ok]
                  have handle_mul0 : ∀ (h_mul : Option U64), h_mul = U64.checked_mul high 2#u64 →
                      (match h_mul with
                       | none => ok none
                       | some even => ok (U64.checked_add even (UScalar.cast_fromBool .U64 false)))
                      ⦃ o => ∀ n, o = some n → CanonNat nodes rem.val t n.val ⦄ := by
                    intro h_mul hmeq
                    have hm := U64.checked_mul_bv_spec high 2#u64
                    rw [← hmeq] at hm
                    cases h_mul with
                    | none => simp
                    | some even =>
                      simp only [spec_ok]
                      intro n hn
                      have ha := U64.checked_add_bv_spec even (UScalar.cast_fromBool .U64 false)
                      rw [hn] at ha
                      have heven : even.val = high.val * 2 := hm.2.1
                      have h0 : (UScalar.cast_fromBool .U64 false).val = 0 := rfl
                      have hnval : n.val = 2 * high.val := by omega
                      have hn_le : 2 * high.val ≤ U64.max := by
                        have hle : even.val + (UScalar.cast_fromBool .U64 false).val ≤ U64.max := ha.1
                        rw [h0] at hle
                        omega
                      rw [hrem, hnval]
                      exact CanonNat.bit0 hnz ht hbit0 hch hgt hn_le
                  exact handle_mul0 _ rfl
        | _ => simp
termination_by rem.val
decreasing_by all_goals assumption

/-- Canonical binary Nat decoding is functional and has no leading-zero ambiguity:
    any two canonical binary trees with the same value have the same root constructor shape. -/
theorem canonNatUniqueVal {nodes : Slice hol.TermEntry} {r1 r2 : Nat} {t : hol.TermId} {n1 n2 : Nat}
    (h1 : CanonNat nodes r1 t n1) (h2 : CanonNat nodes r2 t n2) : n1 = n2 := by
  induction h1 generalizing r2 n2 with
  | zero hz =>
    cases h2 with
    | zero _ => rfl
    | bit0 hnz _ _ _ _ _ => exact absurd hz hnz
    | bit1 hnz _ _ _ _ => exact absurd hz hnz
  | bit0 hnz ht hf _ _ _ ih =>
    cases h2 with
    | zero hz => exact absurd hz hnz
    | bit0 _ ht2 _ hsub2 _ _ =>
      rw [ht] at ht2; injection ht2 with hEq; injection hEq with _ hx
      subst hx; rw [ih hsub2]
    | bit1 _ ht2 hf2 _ _ =>
      rw [ht] at ht2; injection ht2 with hEq; injection hEq with hfEq _
      subst hfEq
      rcases hf with ⟨a1, ha1, _⟩; rcases hf2 with ⟨a2, ha2, _⟩
      rw [ha1] at ha2; injection ha2 with hc; injection hc with hid _
      unfold pins.BIT0 pins.BIT1 at hid
      exact absurd hid (by decide)
  | bit1 hnz ht hf _ _ ih =>
    cases h2 with
    | zero hz => exact absurd hz hnz
    | bit0 _ ht2 hf2 _ _ _ =>
      rw [ht] at ht2; injection ht2 with hEq; injection hEq with hfEq _
      subst hfEq
      rcases hf with ⟨a1, ha1, _⟩; rcases hf2 with ⟨a2, ha2, _⟩
      rw [ha1] at ha2; injection ha2 with hc; injection hc with hid _
      unfold pins.BIT0 pins.BIT1 at hid
      exact absurd hid (by decide)
    | bit1 _ ht2 _ hsub2 _ =>
      rw [ht] at ht2; injection ht2 with hEq; injection hEq with _ hx
      subst hx; rw [ih hsub2]

private theorem partialEqArrayU8NeSpec {N : Usize} (a0 a1 : Std.Array U8 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a0 a1 ⦃ b => b = true ↔ a0 ≠ a1 ⦄ := by
  unfold core.array.equality.PartialEqArray.ne
  have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a0 a1 =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a0.to_slice a1.to_slice := by
    unfold core.array.equality.PartialEqArray.eq core.slice.cmp.PartialEqSlice.eq
    simp [Array.to_slice, Slice.length, Array.length]
  rw [heq]
  apply spec_bind (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a0.to_slice a1.to_slice (by
    intro x y; simp [liftFun2]))
  intro b hb
  simp only [spec_ok, decide_eq_true_eq]
  have hiff : a0.to_slice = a1.to_slice ↔ a0 = a1 := by
    constructor
    · intro h
      rw [Array.eq_iff]
      have hv := congrArg Slice.val h
      simpa [Array.to_slice] using hv
    · intro h; rw [h]
  rw [hiff] at hb
  cases b <;> simp_all

private theorem verifySwitchLoop0Spec (nodes : Slice hol.TermEntry) (args : Slice hol.TermId)
    (checker parent : Std.Array U8 32#usize) (i : Usize) (hlen : args.length = 21) (hi : i.val ≤ 6)
    (hprev : ∀ k < i.val, ∃ h,
      termAt nodes (args.val.getD k 0#u32) = some (.HashLit h) ∧
      (k = 1 → h = parent) ∧ (k = 3 → h = checker)) :
    holw.core.verify_switch_args_loop0 nodes args checker parent i ⦃ j =>
      j = 6#usize → ∀ k < 6, ∃ h,
        termAt nodes (args.val.getD k 0#u32) = some (.HashLit h) ∧
        (k = 1 → h = parent) ∧ (k = 3 → h = checker) ⦄ := by
  rw [holw.core.verify_switch_args_loop0]
  split
  · step
    apply spec_bind (termKindAt nodes ti)
    intro r hr
    cases ht : termAt nodes ti with
    | none => simp [ht] at hr; simp only [hr, spec_ok]; intro heq; exfalso; scalar_tac
    | some tk =>
      simp [ht] at hr; subst hr
      dsimp only
      cases tk with
      | HashLit h =>
        dsimp only
        have harg : ti = args.val.getD i.val 0#u32 := by
          rw [List.getD, List.getElem?_eq_getElem (by scalar_tac : i.val < args.val.length), Option.getD_some, ti_post]
        have continueStep : ∀ (h1 : i.val = 1 → h = parent) (h3 : i.val = 3 → h = checker),
            (do let i1 ← i + 1#usize; holw.core.verify_switch_args_loop0 nodes args checker parent i1)
            ⦃ j => j = 6#usize → ∀ k < 6, ∃ h',
              termAt nodes (args.val.getD k 0#u32) = some (.HashLit h') ∧
              (k = 1 → h' = parent) ∧ (k = 3 → h' = checker) ⦄ := by
          intro h1 h3
          step
          exact verifySwitchLoop0Spec nodes args checker parent i1 hlen (by scalar_tac) (by
            intro k hk
            by_cases hki : k = i.val
            · subst hki; exact ⟨h, by rw [← harg, ht], h1, h3⟩
            · exact hprev k (by scalar_tac))
        split
        · rename_i hi1
          apply spec_bind (partialEqArrayU8NeSpec h parent)
          intro b hb
          split
          · simp only [spec_ok]; intro heq; exfalso; scalar_tac
          · have hne3 : i ≠ 3#usize := by scalar_tac
            simp only [hne3, ↓reduceIte]
            have hp : h = parent := by
              by_contra hne
              have : b = true := hb.mpr hne
              contradiction
            exact continueStep (fun _ => hp) (fun hc => by exfalso; scalar_tac)
        · rename_i hne1
          split
          · rename_i hi3
            apply spec_bind (partialEqArrayU8NeSpec h checker)
            intro b hb
            split
            · simp only [spec_ok]; intro heq; exfalso; scalar_tac
            · have hc : h = checker := by
                by_contra hne
                have : b = true := hb.mpr hne
                contradiction
              exact continueStep (fun hc1 => by exfalso; scalar_tac) (fun _ => hc)
          · rename_i hne3
            exact continueStep (fun hc1 => by exfalso; scalar_tac) (fun hc3 => by exfalso; scalar_tac)
      | _ => simp only [spec_ok]; intro heq; exfalso; scalar_tac
  · simp only [spec_ok]
    intro _ k hk; exact hprev k (by scalar_tac)
termination_by 6 - i.val
decreasing_by scalar_tac

private theorem verifySwitchLoop1Spec (nodes : Slice hol.TermEntry) (args : Slice hol.TermId)
    (i : Usize) (ns : Std.Array U64 13#usize) (hlen : args.length = 21) (hi : i.val ≤ 13)
    (hprev : ∀ k < i.val, CanonNat nodes 64 (args.val.getD (k + 6) 0#u32) (ns.val.getD k 0#u64).val) :
    holw.core.verify_switch_args_loop1 nodes args i ns ⦃ (j, out) =>
      j = 13#usize → ∀ k < 13, CanonNat nodes 64 (args.val.getD (k + 6) 0#u32) (out.val.getD k 0#u64).val ⦄ := by
  rw [holw.core.verify_switch_args_loop1]
  split
  · step
    step
    apply spec_bind (decodeNatNumeralSpec nodes ti 64#u32)
    intro o ho
    cases o with
    | none => simp only [spec_ok_pair]; intro heq; exfalso; scalar_tac
    | some n =>
      step as ⟨a, a_post⟩
      step as ⟨i2, i2_post⟩
      have harg : ti = args.val.getD (i.val + 6) 0#u32 := by
        rw [List.getD, List.getElem?_eq_getElem (by scalar_tac : i.val + 6 < args.val.length), Option.getD_some, ti_post]
        congr 1
      have hprev' : ∀ k < i2.val, CanonNat nodes 64 (args.val.getD (k + 6) 0#u32) (a.val.getD k 0#u64).val := by
        intro k hk
        by_cases hki : k = i.val
        · subst hki
          have ha' : a.val.getD i.val 0#u64 = n := by
            rw [a_post, Array.set_val_eq, List.getD, List.getElem?_set_self (by have := ns.property; scalar_tac), Option.getD_some]
          rw [ha', ← harg]
          exact ho n rfl
        · have ha' : a.val.getD k 0#u64 = ns.val.getD k 0#u64 := by
            rw [a_post]
            simp [List.getD, List.getElem?_set_ne (Ne.symm hki)]
          rw [ha']
          exact hprev k (by scalar_tac)
      exact verifySwitchLoop1Spec nodes args i2 a hlen (by scalar_tac) hprev'
  · simp only [spec_ok_pair]
    intro _ k hk; exact hprev k (by scalar_tac)
termination_by 13 - i.val
decreasing_by scalar_tac

/-- End-to-end switch-gate argument verifier (`core::verify_switch_args`, closing Hole #3). -/
theorem verifySwitchArgsSpec (nodes : Slice hol.TermEntry) (head : hol.TermId) (args : Slice hol.TermId)
    (checker parent : Std.Array U8 32#usize) (pinned : Bool) :
    holw.core.verify_switch_args nodes head args checker parent pinned ⦃ b =>
      b = true →
        pinned = true ∧
        args.length = 21 ∧
        isConst0 nodes head pins.ROLLOUT ∧
        isConst0 nodes (args.val.getD 19 0#u32) 805502977#u32 ∧
        isConst0 nodes (args.val.getD 20 0#u32) 805502981#u32 ∧
        termAt nodes (args.val.getD 1 0#u32) = some (.HashLit parent) ∧
        termAt nodes (args.val.getD 3 0#u32) = some (.HashLit checker) ∧
        ∃ hor chk app extra jobs cost cont old_jobs old_cost reward lower upper : U64,
          CanonNat nodes 64 (args.val.getD 7 0#u32) hor.val ∧
          CanonNat nodes 64 (args.val.getD 8 0#u32) chk.val ∧
          CanonNat nodes 64 (args.val.getD 9 0#u32) app.val ∧
          CanonNat nodes 64 (args.val.getD 10 0#u32) extra.val ∧
          CanonNat nodes 64 (args.val.getD 11 0#u32) jobs.val ∧
          CanonNat nodes 64 (args.val.getD 12 0#u32) cost.val ∧
          CanonNat nodes 64 (args.val.getD 13 0#u32) cont.val ∧
          CanonNat nodes 64 (args.val.getD 14 0#u32) old_jobs.val ∧
          CanonNat nodes 64 (args.val.getD 15 0#u32) old_cost.val ∧
          CanonNat nodes 64 (args.val.getD 16 0#u32) reward.val ∧
          CanonNat nodes 64 (args.val.getD 17 0#u32) lower.val ∧
          CanonNat nodes 64 (args.val.getD 18 0#u32) upper.val ∧
          chk.val > 0 ∧ reward.val > 0 ∧ jobs.val > 0 ∧ cost.val > 0 ∧
          old_jobs.val > 0 ∧ old_cost.val > 0 ∧
          chk.val + app.val + extra.val ≤ hor.val ∧
          chk.val + cont.val ≤ hor.val ∧
          (hor.val - chk.val - cont.val) * old_jobs.val / old_cost.val * reward.val ≤ upper.val ∧
          upper.val < lower.val ∧
          lower.val ≤ (hor.val - chk.val - app.val - extra.val) * jobs.val / cost.val * reward.val ⦄ := by
  unfold holw.core.verify_switch_args
  dsimp only
  split
  · simp
  · have hlen : args.length = 21 := by scalar_tac
    apply spec_bind (const0Spec nodes head pins.ROLLOUT)
    intro b0 hb0
    cases b0 with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      step
      apply spec_bind (const0Spec nodes ti 805502977#u32)
      intro b1 hb1
      cases b1 with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        step
        apply spec_bind (const0Spec nodes ti1 805502981#u32)
        intro b2 hb2
        cases b2 with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          apply spec_bind (verifySwitchLoop0Spec nodes args checker parent 0#usize hlen (by scalar_tac) (by simp))
          intro i1 hi1
          apply spec_bind (verifySwitchLoop1Spec nodes args 0#usize (Array.repeat 13#usize 0#u64) hlen (by scalar_tac) (by simp))
          rintro ⟨i2, ns1⟩ hi2
          apply wp_let2 i2 ns1 (fun j arr =>
            if (j != 13#usize) = true then ok false
            else do
              let hor ← Array.index_usize arr 1#usize
              let chk ← Array.index_usize arr 2#usize
              let app ← Array.index_usize arr 3#usize
              let extra ← Array.index_usize arr 4#usize
              let jobs ← Array.index_usize arr 5#usize
              let cost ← Array.index_usize arr 6#usize
              let cont1 ← Array.index_usize arr 7#usize
              let old_jobs ← Array.index_usize arr 8#usize
              let old_cost ← Array.index_usize arr 9#usize
              let reward ← Array.index_usize arr 10#usize
              let lower ← Array.index_usize arr 11#usize
              let upper ← Array.index_usize arr 12#usize
              let o ← holw.core.eval_rollout hor chk app extra jobs cost reward
              match o with
              | none => ok false
              | some iv => do
                let o1 ← holw.core.eval_rollout hor chk 0#u64 cont1 old_jobs old_cost reward
                match o1 with
                | none => ok false
                | some cv => decisions.dominates pinned (decide (i1 = 6#usize)) iv lower upper cv)
          by_cases hi2_ne : (i2 != 13#usize) = true
          · apply wp_if_true hi2_ne
            rw [spec_ok]; intro hfalse; cases hfalse
          · apply wp_if_false hi2_ne
            have hi2_eq : i2 = 13#usize := by scalar_tac
            have hnats := hi2 hi2_eq
            repeat' step
            apply spec_bind (rolloutArithmetic hor chk app extra jobs cost reward)
            intro oiv hiv
            cases oiv with
            | none => simp
            | some iv =>
              apply spec_bind (rolloutArithmetic hor chk 0#u64 cont1 old_jobs old_cost reward)
              intro ocv hcv
              cases ocv with
              | none => simp
              | some cv =>
                apply spec_mono (dominance pinned (decide (i1 = 6#usize)) iv lower upper cv)
                intro b hb hbt
                rcases hb.mp hbt with ⟨hpinned, hbound, hcv_le, hlt, hle_iv⟩
                have hi1_eq : i1 = 6#usize := of_decide_eq_true hbound
                have hhashes := hi1 hi1_eq
                rcases hhashes 1 (by omega) with ⟨h1, ht1, heq1, _⟩
                rcases hhashes 3 (by omega) with ⟨h3, ht3, _, heq3⟩
                have hal : args.val.length = 21 := hlen
                have hti19 : ti = args.val.getD 19 0#u32 := by
                  rw [List.getD, List.getElem?_eq_getElem (by omega : 19 < args.val.length), Option.getD_some, ti_post]
                have hti20 : ti1 = args.val.getD 20 0#u32 := by
                  rw [List.getD, List.getElem?_eq_getElem (by omega : 20 < args.val.length), Option.getD_some, ti1_post]
                rcases hiv iv rfl with ⟨hchk, hjobs, hcost, hrew, hsub1, hiv_val⟩
                rcases hcv cv rfl with ⟨_, hold_jobs, hold_cost, _, hsub2, hcv_val⟩
                have hget (k : Nat) (hk : k < 13) (v : U64)
                    (hv : v = ns1.val[k]'(by have := ns1.property; scalar_tac)) :
                    CanonNat nodes 64 (args.val.getD (k + 6) 0#u32) v.val := by
                  have hv_get : ns1.val.getD k 0#u64 = v := by
                    rw [List.getD, List.getElem?_eq_getElem (by have := ns1.property; scalar_tac), Option.getD_some, ← hv]
                  have := hnats k hk
                  rw [hv_get] at this
                  exact this
                refine ⟨hpinned, hlen, hb0.mp rfl, hti19 ▸ hb1.mp rfl, hti20 ▸ hb2.mp rfl,
                  heq1 rfl ▸ ht1, heq3 rfl ▸ ht3,
                  hor, chk, app, extra, jobs, cost, cont1, old_jobs, old_cost, reward, lower, upper,
                  hget 1 (by omega) hor hor_post,
                  hget 2 (by omega) chk chk_post,
                  hget 3 (by omega) app app_post,
                  hget 4 (by omega) extra extra_post,
                  hget 5 (by omega) jobs jobs_post,
                  hget 6 (by omega) cost cost_post,
                  hget 7 (by omega) cont1 cont1_post,
                  hget 8 (by omega) old_jobs old_jobs_post,
                  hget 9 (by omega) old_cost old_cost_post,
                  hget 10 (by omega) reward reward_post,
                  hget 11 (by omega) lower lower_post,
                  hget 12 (by omega) upper upper_post,
                  hchk, hrew, hjobs, hcost, hold_jobs, hold_cost, hsub1, by omega,
                  by simpa [hcv_val] using hcv_le, hlt, by simpa [hiv_val] using hle_iv⟩

/-- Combined transitive checker-chain registration & WCHK dispatch invariant over extracted Rust code. -/
theorem checkerChainSoundness :
    (∀ id outcome, hol.check_wchk_outcome id outcome ⦃ r => r = .Ok () ↔ outcome = .Ok (some (.I32 1#u32)) ⦄) ∧
    (∀ a b out, hol.pack_wchk_input_into a b out ⦃ (r, dst) => match r with
      | .Err _ => 16777216 < 40 + a.length + b.length ∧ dst = out
      | .Ok d => 40 + a.length + b.length ≤ 16777216 ∧
        dst.val = d.val ++ lenBytes a ++ lenBytes b ++ a.val ++ b.val ⦄) ∧
    (∀ nodes tb inp pi phi, holw.core.is_exact_pack_wchk_input nodes tb inp pi phi ⦃ b =>
      b = true ↔ ∃ ap ac pi_t phi_t args,
        termAt nodes inp = some (.App ap phi_t) ∧
        termAt nodes ap = some (.App ac pi_t) ∧
        termAt nodes ac = some (.Const 8#u32 args) ∧
        args.val = [] ∧
        termAt nodes pi_t = some (.BVar pi tb) ∧
        termAt nodes phi_t = some (.BVar phi tb) ⦄) ∧
    (∀ a r, decisions.bridge_allowed a r ⦃ b => b = true ↔ a = true ∧ r = true ⦄) ∧
    (∀ m allowed, decisions.forbidden_axioms m allowed ⦃ r => r = m &&& ~~~allowed ⦄) ∧
    (∀ a b, decisions.merge_axioms a b ⦃ r => r = a ||| b ⦄) :=
  ⟨wchkExactAcceptance, packChecked, exactPackWchkInputSpec, bridgeApproval, axiomFilter, axiomUnion⟩

end CoreAudit
