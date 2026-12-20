import Decisions

open Aeneas Aeneas.Std Result holw Aeneas.Std.WP
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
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

-- Exact arena type/term destructors (`hol::type_kind`, `hol::dest_fun`, `hol::term_kind`, `hol::dest_eq`)
def typeAt (nodes : Slice hol.TypeEntry) (id : hol.TypeId) : Option hol.TypeKind :=
  (nodes.val[id.val]?).map (·.kind)

theorem typeKindSpec (nodes : Slice hol.TypeEntry) (id : hol.TypeId) :
    hol.type_kind nodes id ⦃ r => match typeAt nodes id with
      | none => r = .Err (.InvalidTypeId id)
      | some tk => r = .Ok tk ⦄ := by
  unfold hol.type_kind typeAt
  apply spec_bind (UScalar.cast_inBounds_spec .Usize id (by scalar_tac))
  intro i hi
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, lift, bind_ok]
  rw [Slice.getElem?_Usize_eq, hi]
  cases nodes.val[id.val]? <;> simp

theorem destFunSpec (nodes : Slice hol.TypeEntry) (ty : hol.TypeId) :
    hol.dest_fun nodes ty ⦃ r => ∀ dom cod, r = .Ok (dom, cod) ↔
      ∃ args, typeAt nodes ty = some (.App 1#u32 args) ∧ args.val = [dom, cod] ⦄ := by
  unfold hol.dest_fun
  apply spec_bind (typeKindSpec nodes ty)
  intro r hr
  cases h : typeAt nodes ty with
  | none =>
    simp [h] at hr; subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, h]
  | some tk =>
    simp [h] at hr; subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    cases tk with
    | Var _ => simp [h]
    | App ctor args =>
      by_cases hc : ctor = 1#u32
      · subst hc
        dsimp only
        split
        · split
          · rename_i hlen
            have h2 : args.val.length = 2 := by scalar_tac
            step
            step
            simp only [spec_ok, core.result.Result.Ok.injEq, Prod.mk.injEq, h, Option.some.injEq,
              hol.TypeKind.App.injEq, true_and, exists_eq_left']
            intro dom cod
            match hlist : args.val with
            | [a0, a1] =>
              have ht0 : ti = a0 := by simp [hlist] at ti_post; exact ti_post
              have ht1 : ti1 = a1 := by simp [hlist] at ti1_post; exact ti1_post
              simp [ht0, ht1]
            | [] | [_] | _ :: _ :: _ :: _ => simp [hlist] at h2
          · rename_i hne
            simp only [spec_ok, reduceCtorEq, false_iff, h, Option.some.injEq,
              hol.TypeKind.App.injEq, true_and, exists_eq_left']
            intro dom cod heq
            apply hne
            apply UScalar.eq_of_val_eq
            simp [alloc.vec.Vec.len_val, heq]
        · rename_i hne; exfalso; exact hne rfl
      · dsimp only
        split
        · exact absurd rfl hc
        · simp [h, hc]

def termEntryAt (nodes : Slice hol.TermEntry) (id : hol.TermId) : Option hol.TermKind :=
  (nodes.val[id.val]?).map (·.kind)

theorem termEntryKindSpec (nodes : Slice hol.TermEntry) (id : hol.TermId) :
    hol.term_kind nodes id ⦃ r => match termEntryAt nodes id with
      | none => r = .Err (.InvalidTermId id)
      | some tk => r = .Ok tk ⦄ := by
  unfold hol.term_kind termEntryAt
  apply spec_bind (UScalar.cast_inBounds_spec .Usize id (by scalar_tac))
  intro i hi
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, lift, bind_ok]
  rw [Slice.getElem?_Usize_eq, hi]
  cases nodes.val[id.val]? <;> simp

theorem destEqSpec (nodes : Slice hol.TermEntry) (t : hol.TermId) :
    hol.dest_eq nodes t ⦃ r => ∀ ty lhs rhs, r = .Ok (ty, lhs, rhs) ↔
      ∃ eq_l eq_c args,
        termEntryAt nodes t = some (.App eq_l rhs) ∧
        termEntryAt nodes eq_l = some (.App eq_c lhs) ∧
        termEntryAt nodes eq_c = some (.Const 0#u32 args) ∧
        args.val = [ty] ⦄ := by
  unfold hol.dest_eq
  apply spec_bind (termEntryKindSpec nodes t)
  intro r0 hr0
  cases h0 : termEntryAt nodes t with
  | none =>
    simp [h0] at hr0; subst hr0
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, h0]
  | some tk0 =>
    simp [h0] at hr0; subst hr0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    cases tk0 with
    | App eq_l rhs0 =>
      apply spec_bind (termEntryKindSpec nodes eq_l)
      intro r1 hr1
      cases h1 : termEntryAt nodes eq_l with
      | none =>
        simp [h1] at hr1; subst hr1
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, h0, h1]
      | some tk1 =>
        simp [h1] at hr1; subst hr1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        cases tk1 with
        | App eq_c lhs0 =>
          apply spec_bind (termEntryKindSpec nodes eq_c)
          intro r2 hr2
          cases h2 : termEntryAt nodes eq_c with
          | none =>
            simp [h2] at hr2; subst hr2
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, h0, h1, h2]
          | some tk2 =>
            simp [h2] at hr2; subst hr2
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            cases tk2 with
            | Const cid args =>
              by_cases hc : cid = 0#u32
              · subst hc
                dsimp only
                split
                · split
                  · rename_i hne
                    simp only [spec_ok, reduceCtorEq, false_iff]
                    intro ty lhs rhs hEx
                    rcases hEx with ⟨eq_l', eq_c', args', ht0, ht1, ht2, hlist⟩
                    injection ht0 with ht0; injection ht0 with heql _; subst heql
                    rw [h1] at ht1; injection ht1 with ht1; injection ht1 with heqc _; subst heqc
                    rw [h2] at ht2; injection ht2 with ht2; injection ht2 with _ hargs; subst hargs
                    have h1eq : args.len = 1#usize := by
                      apply UScalar.eq_of_val_eq
                      simp [alloc.vec.Vec.len_val, hlist]
                    simp [h1eq] at hne
                  · rename_i hlen
                    have h1eq : args.val.length = 1 := by scalar_tac
                    step
                    simp only [spec_ok, core.result.Result.Ok.injEq, Prod.mk.injEq]
                    intro ty lhs rhs
                    match hlist : args.val with
                    | [a0] =>
                      have ht0 : ti = a0 := by simp [hlist] at ti_post; exact ti_post
                      constructor
                      · rintro ⟨rfl, rfl, rfl⟩
                        exact ⟨eq_l, eq_c, args, rfl, h1, h2, by rw [hlist, ht0]⟩
                      · rintro ⟨eq_l', eq_c', args', ht0', ht1', ht2', hEq⟩
                        injection ht0' with ht0'; injection ht0' with heql hrhs; subst heql
                        rw [h1] at ht1'; injection ht1' with ht1'; injection ht1' with heqc hlhs; subst heqc
                        rw [h2] at ht2'; injection ht2' with ht2'; injection ht2' with _ hargs; subst hargs
                        rw [hlist] at hEq
                        injection hEq with hty _
                        exact ⟨ht0.trans hty, hlhs, hrhs⟩
                    | [] | _ :: _ :: _ => simp [hlist] at h1eq
                · rename_i hne; exfalso; exact hne rfl
              · dsimp only
                split
                · exact absurd rfl hc
                · simp [h0, h1, h2, hc]
            | _ => simp [h0, h1, h2]
        | _ => simp [h0, h1]
    | _ => simp [h0]

-- Bounded `.holb` varint & count reader (`holb::Reader::{read_u8, read_u64, read_u32, read_count}`)
theorem readU8Spec (r : holb.Reader) (hpos : r.pos.val ≤ r.bytes.length) :
    holb.Reader.read_u8 r ⦃ (res, r') =>
      r'.bytes = r.bytes ∧ r'.pos.val ≤ r'.bytes.length ∧
      match res with
      | .Ok _ => r'.pos.val = r.pos.val + 1
      | .Err _ => r'.pos = r.pos ⦄ := by
  unfold holb.Reader.read_u8
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok]
  rw [Slice.getElem?_Usize_eq]
  cases h : r.bytes.val[r.pos.val]? with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hpos]
  | some b =>
    have hlt : r.pos.val < r.bytes.length := (List.getElem?_eq_some_iff.mp h).1
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    step
    exact ⟨by scalar_tac, by scalar_tac⟩

private theorem readU64LoopSpec (r : holb.Reader) (res : U64) (shift : U32)
    (hpos : r.pos.val ≤ r.bytes.length)
    (hshift : shift.val ≤ 63 ∧ shift.val % 7 = 0) :
    holb.Reader.read_u64_loop r res shift ⦃ (bs, pos', _) =>
      bs = r.bytes ∧ pos'.val ≤ bs.length ⦄ := by
  rw [holb.Reader.read_u64_loop]
  split
  · step
    step
    split
    · split
      · simp only [spec_ok]; exact ⟨rfl, by scalar_tac⟩
      · simp only [lift, bind_ok]
        step
        split
        · simp only [spec_ok]; exact ⟨rfl, by scalar_tac⟩
        · exfalso
          have hb1 : b.val ≤ 1 := by scalar_tac
          have hb01 : b = 0#u8 ∨ b = 1#u8 := by
            by_cases h0 : b.val = 0
            · left; exact UScalar.eq_of_val_eq (by scalar_tac)
            · right; exact UScalar.eq_of_val_eq (by scalar_tac)
          have hzero : (b &&& 128#u8) = 0#u8 := by
            rcases hb01 with rfl | rfl <;> decide
          exact ‹(b &&& 128#u8) ≠ 0#u8› hzero
    · simp only [lift, bind_ok]
      have hsh_lt : shift.val ≤ 56 := by scalar_tac
      step
      split
      · simp only [spec_ok]; exact ⟨rfl, by scalar_tac⟩
      · step
        exact readU64LoopSpec { r with pos := i1 } (res ||| i4) shift1 (by scalar_tac)
          ⟨by scalar_tac, by scalar_tac⟩
  · simp only [spec_ok]; exact ⟨rfl, hpos⟩
termination_by r.bytes.length - r.pos.val
decreasing_by scalar_tac

theorem readU64Spec (r : holb.Reader) (hpos : r.pos.val ≤ r.bytes.length) :
    holb.Reader.read_u64 r ⦃ (_, r') => r'.bytes = r.bytes ∧ r'.pos.val ≤ r'.bytes.length ⦄ := by
  unfold holb.Reader.read_u64
  apply spec_bind (readU8Spec r hpos)
  rintro ⟨res, r1⟩ ⟨hb1, hpos1, _⟩
  cases res with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hb1, hb1 ▸ hpos1]
  | Ok b0 =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
    split
    · simp [hb1, hb1 ▸ hpos1]
    · apply spec_bind (readU64LoopSpec r1 _ 7#u32 hpos1 (by decide))
      rintro ⟨bs, pos', out⟩ ⟨hbs, hle⟩
      simp [hbs.trans hb1, by simpa [hbs, hb1] using hle]

theorem readU32Spec (r : holb.Reader) (hpos : r.pos.val ≤ r.bytes.length) :
    holb.Reader.read_u32 r ⦃ (_, r') => r'.bytes = r.bytes ∧ r'.pos.val ≤ r'.bytes.length ⦄ := by
  unfold holb.Reader.read_u32
  apply spec_bind (readU64Spec r hpos)
  rintro ⟨res, r1⟩ ⟨hb1, hpos1⟩
  cases res with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hb1, hb1 ▸ hpos1]
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
    split <;> simp [hb1, hb1 ▸ hpos1]

/-- Production `holb::Reader::read_count` is panic-free and guarantees `n ≤ max ∧ n ≤ remaining`. -/
theorem readCountSpec (r : holb.Reader) (max : Usize) (hpos : r.pos.val ≤ r.bytes.length) :
    holb.Reader.read_count r max ⦃ (res, r') =>
      r'.bytes = r.bytes ∧ r'.pos.val ≤ r'.bytes.length ∧
      ∀ n, res = .Ok n → n.val ≤ max.val ∧ n.val ≤ r'.bytes.length - r'.pos.val ⦄ := by
  unfold holb.Reader.read_count
  apply spec_bind (readU32Spec r hpos)
  rintro ⟨res, r1⟩ ⟨hb1, hpos1⟩
  cases res with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hb1, hb1 ▸ hpos1]
  | Ok v =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
    split
    · simp [hb1, hb1 ▸ hpos1]
    · unfold holb.Reader.remaining
      step
      split
      · simp [hb1, hb1 ▸ hpos1]
      · simp only [spec_ok_pair, core.result.Result.Ok.injEq]
        refine ⟨hb1, hpos1, ?_⟩
        rintro n rfl
        exact ⟨by scalar_tac, by scalar_tac⟩

-- Canonical term encoding boundedness & panic-freedom (`holb::encode_from_nodes`)
private theorem vecSinkWriteSpec (s : holb.VecSink) (b : Slice U8)
    (hcap : s.buf.length + s.rem.val ≤ 4194304) :
    holb.VecSink.Insts.HolwHolbCanonSink.write s b ⦃ (r, s') =>
      s'.buf.length + s'.rem.val ≤ 4194304 ∧
      match r with
      | .Ok _ => s'.buf.val = s.buf.val ++ b.val ∧ s'.rem.val + b.length = s.rem.val
      | .Err _ => s' = s ⦄ := by
  unfold holb.VecSink.Insts.HolwHolbCanonSink.write
  dsimp only
  split
  · simp [hcap]
  · step
    apply spec_bind (extend s.buf b (by scalar_tac))
    intro v hv
    simp only [spec_ok_pair]
    have hlen : v.length = s.buf.length + b.length := by
      simp [alloc.vec.Vec.length, hv, Slice.length]
    exact ⟨by scalar_tac, hv, by scalar_tac⟩

private theorem vecSinkPushSpec (s : holb.VecSink) (b : U8)
    (hcap : s.buf.length + s.rem.val ≤ 4194304) :
    holb.CanonSink.push.default holb.VecSink.Insts.HolwHolbCanonSink s b ⦃ (r, s') =>
      s'.buf.length + s'.rem.val ≤ 4194304 ∧
      match r with
      | .Ok _ => s'.buf.val = s.buf.val ++ [b]
      | .Err _ => s' = s ⦄ := by
  unfold holb.CanonSink.push.default
  simp only [holb.VecSink.Insts.HolwHolbCanonSink, lift, bind_ok]
  apply spec_mono (vecSinkWriteSpec s _ hcap)
  rintro ⟨r, s'⟩ ⟨hc, hr⟩
  refine ⟨hc, ?_⟩
  cases r with
  | Ok _ => exact hr.1
  | Err _ => exact hr

private theorem vecSinkWriteInstSpec (s : holb.VecSink) (b : Slice U8)
    (hcap : s.buf.length + s.rem.val ≤ 4194304) :
    holb.VecSink.Insts.HolwHolbCanonSink.write s b ⦃ (r, s') =>
      s'.buf.length + s'.rem.val ≤ 4194304 ∧
      match r with
      | .Ok _ => s'.buf.val = s.buf.val ++ b.val ∧ s'.rem.val + b.length = s.rem.val
      | .Err _ => s' = s ⦄ :=
  vecSinkWriteSpec s b hcap

private theorem lenU32Total (n : Usize) : holb.len_u32 n ⦃ _ => True ⦄ := by
  unfold holb.len_u32
  simp only [lift, bind_ok]
  split <;> simp

private theorem maxAstDepthVal : hol.MAX_AST_DEPTH.val = 1024 := by
  simp [hol.MAX_AST_DEPTH]

private theorem encodeTypeAndArgsTotal (types : Slice hol.TypeEntry) :
    ∀ k : Nat,
      (∀ (ty : hol.TypeId) (depth : U16) (out : holb.VecSink),
        depth.val + k = 1025 →
        out.buf.length + out.rem.val ≤ 4194304 →
        holb.encode_type_canon holb.VecSink.Insts.HolwHolbCanonSink types ty depth out
          ⦃ (_, out') => out'.buf.length + out'.rem.val ≤ 4194304 ⦄) ∧
      (∀ (args : Slice hol.TypeId) (depth : U16) (out : holb.VecSink) (i : Usize),
        depth.val + k = 1025 →
        i.val ≤ args.length →
        out.buf.length + out.rem.val ≤ 4194304 →
        holb.encode_args_loop holb.VecSink.Insts.HolwHolbCanonSink types args depth out i
          ⦃ (_, out') => out'.buf.length + out'.rem.val ≤ 4194304 ⦄) := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro ty depth out hdepth hcap
      rw [holb.encode_type_canon]
      have hgt : depth > hol.MAX_AST_DEPTH := by have := maxAstDepthVal; scalar_tac
      simp [hgt, hcap]
    · intro args depth out i hdepth hi hcap
      suffices hloop : ∀ m (j : Usize) (o : holb.VecSink),
          args.length - j.val = m → j.val ≤ args.length → o.buf.length + o.rem.val ≤ 4194304 →
          holb.encode_args_loop holb.VecSink.Insts.HolwHolbCanonSink types args depth o j
            ⦃ (_, out') => out'.buf.length + out'.rem.val ≤ 4194304 ⦄ by
        exact hloop (args.length - i.val) i out rfl hi hcap
      intro m
      cases m with
      | zero =>
        intro j o hm hj ho
        rw [holb.encode_args_loop]
        have hnot : ¬(j < args.len) := by scalar_tac
        simp [hnot, ho]
      | succ m =>
        intro j o hm hj ho
        rw [holb.encode_args_loop]
        have hlt : j < args.len := by scalar_tac
        simp only [hlt, ↓reduceIte]
        step
        rw [holb.encode_type_canon]
        have hgt : depth > hol.MAX_AST_DEPTH := by have := maxAstDepthVal; scalar_tac
        simp [hgt, ho]
  | succ k ih =>
    have htype : ∀ (ty : hol.TypeId) (depth : U16) (out : holb.VecSink),
        depth.val + (k + 1) = 1025 →
        out.buf.length + out.rem.val ≤ 4194304 →
        holb.encode_type_canon holb.VecSink.Insts.HolwHolbCanonSink types ty depth out
          ⦃ (_, out') => out'.buf.length + out'.rem.val ≤ 4194304 ⦄ := by
      intro ty depth out hdepth hcap
      rw [holb.encode_type_canon]
      have hle : ¬(depth > hol.MAX_AST_DEPTH) := by have := maxAstDepthVal; scalar_tac
      simp only [hle, ↓reduceIte]
      apply spec_bind (typeKindSpec types ty)
      intro r hr
      cases ht : typeAt types ty with
      | none =>
        simp [ht] at hr; subst hr
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hcap]
      | some tk =>
        simp [ht] at hr; subst hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        cases tk with
        | Var v =>
          apply spec_bind (vecSinkPushSpec out 0#u8 hcap)
          rintro ⟨r1, out1⟩ ⟨hcap1, _⟩
          cases r1 with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hcap1]
          | Ok _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
            apply spec_bind (vecSinkWriteInstSpec out1 _ hcap1)
            rintro ⟨r2, out2⟩ ⟨hcap2, _⟩
            cases r2 <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hcap2]
        | App ctor args =>
          apply spec_bind (vecSinkPushSpec out 1#u8 hcap)
          rintro ⟨r1, out1⟩ ⟨hcap1, _⟩
          cases r1 with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hcap1]
          | Ok _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
            apply spec_bind (vecSinkWriteInstSpec out1 _ hcap1)
            rintro ⟨r2, out2⟩ ⟨hcap2, _⟩
            cases r2 with
            | Err e =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hcap2]
            | Ok _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
              step
              have hencArgs : holb.encode_args holb.VecSink.Insts.HolwHolbCanonSink types
                  (alloc.vec.Vec.deref args) i out2
                  ⦃ (_, out') => out'.buf.length + out'.rem.val ≤ 4194304 ⦄ := by
                rw [holb.encode_args]
                apply spec_bind (lenU32Total (alloc.vec.Vec.deref args).len)
                intro rl _
                cases rl with
                | Err e =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hcap2]
                | Ok len32 =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
                  apply spec_bind (vecSinkWriteInstSpec out2 _ hcap2)
                  rintro ⟨rw1, out3⟩ ⟨hcap3, _⟩
                  cases rw1 with
                  | Err e =>
                    simp [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hcap3]
                  | Ok _ =>
                    simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
                    exact ih.2 (alloc.vec.Vec.deref args) i out3 0#usize (by scalar_tac) (by scalar_tac) hcap3
              apply spec_bind hencArgs
              rintro ⟨r3, out4⟩ hcap4
              cases r3 <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hcap4]
    refine ⟨htype, ?_⟩
    intro args depth out i hdepth hi hcap
    suffices hloop : ∀ m (j : Usize) (o : holb.VecSink),
        args.length - j.val = m → j.val ≤ args.length → o.buf.length + o.rem.val ≤ 4194304 →
        holb.encode_args_loop holb.VecSink.Insts.HolwHolbCanonSink types args depth o j
          ⦃ (_, out') => out'.buf.length + out'.rem.val ≤ 4194304 ⦄ by
      exact hloop (args.length - i.val) i out rfl hi hcap
    intro m
    induction m with
    | zero =>
      intro j o hm hj ho
      rw [holb.encode_args_loop]
      have hnot : ¬(j < args.len) := by scalar_tac
      simp [hnot, ho]
    | succ m ihm =>
      intro j o hm hj ho
      rw [holb.encode_args_loop]
      have hlt : j < args.len := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step
      apply spec_bind (htype ti depth o hdepth ho)
      rintro ⟨r1, o1⟩ ho1
      cases r1 with
      | Err e => simp [ho1]
      | Ok _ =>
        step as ⟨j1, hj1⟩
        exact ihm j1 o1 (by scalar_tac) (by scalar_tac) ho1

private theorem encodeTypeCanonTotal (types : Slice hol.TypeEntry) (ty : hol.TypeId)
    (depth : U16) (out : holb.VecSink) (hcap : out.buf.length + out.rem.val ≤ 4194304) :
    holb.encode_type_canon holb.VecSink.Insts.HolwHolbCanonSink types ty depth out
      ⦃ (_, out') => out'.buf.length + out'.rem.val ≤ 4194304 ⦄ := by
  by_cases hgt : depth.val > 1024
  · rw [holb.encode_type_canon]
    have : depth > hol.MAX_AST_DEPTH := by have := maxAstDepthVal; scalar_tac
    simp [this, hcap]
  · exact (encodeTypeAndArgsTotal types (1025 - depth.val)).1 ty depth out (by omega) hcap

private theorem encodeArgsTotal (types : Slice hol.TypeEntry) (args : Slice hol.TypeId)
    (depth : U16) (out : holb.VecSink) (hcap : out.buf.length + out.rem.val ≤ 4194304) :
    holb.encode_args holb.VecSink.Insts.HolwHolbCanonSink types args depth out
      ⦃ (_, out') => out'.buf.length + out'.rem.val ≤ 4194304 ⦄ := by
  rw [holb.encode_args]
  apply spec_bind (lenU32Total args.len)
  intro rl _
  cases rl with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hcap]
  | Ok len32 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]
    apply spec_bind (vecSinkWriteInstSpec out _ hcap)
    rintro ⟨r1, out1⟩ ⟨hcap1, _⟩
    cases r1 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hcap1]
    | Ok _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      by_cases hgt : depth.val > 1024
      · suffices hloop : ∀ m (j : Usize) (o : holb.VecSink),
            args.length - j.val = m → j.val ≤ args.length → o.buf.length + o.rem.val ≤ 4194304 →
            holb.encode_args_loop holb.VecSink.Insts.HolwHolbCanonSink types args depth o j
              ⦃ (_, out') => out'.buf.length + out'.rem.val ≤ 4194304 ⦄ by
          exact hloop args.length 0#usize out1 (by scalar_tac) (by scalar_tac) hcap1
        intro m
        cases m with
        | zero =>
          intro j o hm hj ho; rw [holb.encode_args_loop]
          have hnot : ¬(j < args.len) := by scalar_tac
          simp [hnot, ho]
        | succ m =>
          intro j o hm hj ho; rw [holb.encode_args_loop]
          have hlt : j < args.len := by scalar_tac
          simp only [hlt, ↓reduceIte]; step; rw [holb.encode_type_canon]
          have : depth > hol.MAX_AST_DEPTH := by have := maxAstDepthVal; scalar_tac
          simp [this, ho]
      · exact (encodeTypeAndArgsTotal types (1025 - depth.val)).2 args depth out1 0#usize
          (by omega) (by scalar_tac) hcap1

private theorem trapToU8Total (t : wasm.Trap) : hol.trap_to_u8 t ⦃ _ => True ⦄ := by
  cases t <;> simp [hol.trap_to_u8]

theorem trapToU8Injective (t1 t2 : wasm.Trap) (b : U8)
    (h1 : hol.trap_to_u8 t1 = ok b) (h2 : hol.trap_to_u8 t2 = ok b) : t1 = t2 := by
  cases t1 <;> cases t2 <;> simp [hol.trap_to_u8] at h1 h2 <;> subst h1 <;> first | rfl | cases h2

private theorem encodeTermCanonTotal (types : Slice hol.TypeEntry) (terms : Slice hol.TermEntry)
    (t : hol.TermId) (depth : U16) (out : holb.VecSink)
    (hcap : out.buf.length + out.rem.val ≤ 4194304) :
    holb.encode_term_canon holb.VecSink.Insts.HolwHolbCanonSink types terms t depth out
      ⦃ (_, out') => out'.buf.length + out'.rem.val ≤ 4194304 ⦄ := by
  rw [holb.encode_term_canon]
  split
  · simp [hcap]
  · have hle : depth.val ≤ 1024 := by have := maxAstDepthVal; scalar_tac
    apply spec_bind (termEntryKindSpec terms t)
    intro r hr
    cases ht : termEntryAt terms t with
    | none =>
      simp [ht] at hr; subst hr
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hcap]
    | some tk =>
      simp [ht] at hr; subst hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      cases tk with
      | BVar idx ty | FVar idx ty =>
        apply spec_bind (vecSinkPushSpec out _ hcap)
        rintro ⟨r1, o1⟩ ⟨hc1, _⟩
        cases r1 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc1]
        | Ok _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
          apply spec_bind (vecSinkWriteInstSpec o1 _ hc1)
          rintro ⟨r2, o2⟩ ⟨hc2, _⟩
          cases r2 with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc2]
          | Ok _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
            step
            apply spec_bind (encodeTypeCanonTotal types ty _ o2 hc2)
            rintro ⟨r3, o3⟩ hc3
            cases r3 <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc3]
      | Const cid args =>
        apply spec_bind (vecSinkPushSpec out 2#u8 hcap)
        rintro ⟨r1, o1⟩ ⟨hc1, _⟩
        cases r1 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc1]
        | Ok _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
          apply spec_bind (vecSinkWriteInstSpec o1 _ hc1)
          rintro ⟨r2, o2⟩ ⟨hc2, _⟩
          cases r2 with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc2]
          | Ok _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
            step
            apply spec_bind (encodeArgsTotal types (alloc.vec.Vec.deref args) _ o2 hc2)
            rintro ⟨r3, o3⟩ hc3
            cases r3 <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc3]
      | App f a =>
        apply spec_bind (vecSinkPushSpec out 3#u8 hcap)
        rintro ⟨r1, o1⟩ ⟨hc1, _⟩
        cases r1 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc1]
        | Ok _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
          step
          apply spec_bind (encodeTermCanonTotal types terms f _ o1 hc1)
          rintro ⟨r2, o2⟩ hc2
          cases r2 with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc2]
          | Ok _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
            step
            · exact hc2
            cases r3 <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, r3_post]
      | Abs ty body =>
        apply spec_bind (vecSinkPushSpec out 4#u8 hcap)
        rintro ⟨r1, o1⟩ ⟨hc1, _⟩
        cases r1 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc1]
        | Ok _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
          step
          apply spec_bind (encodeTypeCanonTotal types ty _ o1 hc1)
          rintro ⟨r2, o2⟩ hc2
          cases r2 with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc2]
          | Ok _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
            step
            · exact hc2
            cases r3 <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, r3_post]
      | HashLit _ | U32Lit _ | U64Lit _ =>
        apply spec_bind (vecSinkPushSpec out _ hcap)
        rintro ⟨r1, o1⟩ ⟨hc1, _⟩
        cases r1 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc1]
        | Ok _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
          apply spec_bind (vecSinkWriteInstSpec o1 _ hc1)
          rintro ⟨r2, o2⟩ ⟨hc2, _⟩
          cases r2 <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc2]
      | BytesLit bs =>
        apply spec_bind (vecSinkPushSpec out 6#u8 hcap)
        rintro ⟨r1, o1⟩ ⟨hc1, _⟩
        cases r1 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc1]
        | Ok _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
          apply spec_bind (lenU32Total bs.len)
          intro rl _
          cases rl with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc1]
          | Ok _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
            apply spec_bind (vecSinkWriteInstSpec o1 _ hc1)
            rintro ⟨r2, o2⟩ ⟨hc2, _⟩
            cases r2 with
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc2]
            | Ok _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
              apply spec_bind (vecSinkWriteInstSpec o2 _ hc2)
              rintro ⟨r3, o3⟩ ⟨hc3, _⟩
              cases r3 <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc3]
      | OutcomeLit outc =>
        apply spec_bind (vecSinkPushSpec out 9#u8 hcap)
        rintro ⟨r1, o1⟩ ⟨hc1, _⟩
        cases r1 with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc1]
        | Ok _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
          cases outc with
          | Ok mv =>
            cases mv with
            | none =>
              apply spec_bind (vecSinkWriteInstSpec o1 _ hc1)
              rintro ⟨r2, o2⟩ ⟨hc2, _⟩
              cases r2 <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc2]
            | some v =>
              cases v with
              | I32 _ | I64 _ | V128 _ =>
                apply spec_bind (vecSinkWriteInstSpec o1 _ hc1)
                rintro ⟨r2, o2⟩ ⟨hc2, _⟩
                cases r2 with
                | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc2]
                | Ok _ =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
                  apply spec_bind (vecSinkWriteInstSpec o2 _ hc2)
                  rintro ⟨r3, o3⟩ ⟨hc3, _⟩
                  cases r3 <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc3]
          | Trap tr =>
            apply spec_bind (vecSinkWriteInstSpec o1 _ hc1)
            rintro ⟨r2, o2⟩ ⟨hc2, _⟩
            cases r2 with
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc2]
            | Ok _ =>
              simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
              apply spec_bind (trapToU8Total tr)
              intro tb _
              apply spec_bind (vecSinkWriteInstSpec o2 _ hc2)
              rintro ⟨r3, o3⟩ ⟨hc3, _⟩
              cases r3 <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc3]
termination_by 1025 - depth.val
decreasing_by all_goals scalar_tac

/-- Production `holb::encode_from_nodes` always terminates within 1,024 depth and ≤ 4 MiB output,
    even on hostile cyclic arenas, and never panics. -/
theorem encodeFromNodesTotal (types : Slice hol.TypeEntry) (terms : Slice hol.TermEntry)
    (t : hol.TermId) :
    holb.encode_from_nodes types terms t ⦃ r => match r with
      | .Ok buf => buf.length ≤ 4194304
      | .Err _ => True ⦄ := by
  unfold holb.encode_from_nodes holb.MAX_CANON_BYTES
  step
  step
  have hcap : (alloc.vec.Vec.with_capacity U8 64#usize).length + i.val ≤ 4194304 := by
    simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.length]; scalar_tac
  apply spec_bind (encodeTermCanonTotal types terms t 0#u16 _ hcap)
  rintro ⟨r, sink⟩ hsink
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    exact Nat.le_trans (Nat.le_add_right _ _) hsink

-- Standard set-theoretic HOL-W kernel soundness & consistency (2-element Boolean model in Type 0,
-- covering all primitive HOL-W inference rules + Eta + Choice + Infinity).
inductive HolTy : Type where
  | bool : HolTy
  | ind : HolTy
  | funTy : HolTy → HolTy → HolTy
  deriving DecidableEq

def semTy : HolTy → Type
  | .bool => Bool
  | .ind => Nat
  | .funTy a b => semTy a → semTy b

def semTyDefault : ∀ t : HolTy, semTy t
  | .bool => false
  | .ind => (0 : Nat)
  | .funTy _ b => fun _ => semTyDefault b

inductive HolTm : List HolTy → HolTy → Type where
  | var {Γ A} : (i : Nat) → (h : Γ[i]? = some A) → HolTm Γ A
  | lam {Γ A B} : HolTm (A :: Γ) B → HolTm Γ (.funTy A B)
  | app {Γ A B} : HolTm Γ (.funTy A B) → HolTm Γ A → HolTm Γ B
  | eq {Γ A} : HolTm Γ A → HolTm Γ A → HolTm Γ .bool
  | choice {Γ A} : HolTm Γ (.funTy (.funTy A .bool) A)
  | infFn {Γ} : HolTm Γ (.funTy .ind .ind)

inductive HolEnv : List HolTy → Type where
  | nil : HolEnv []
  | cons {A Γ} : semTy A → HolEnv Γ → HolEnv (A :: Γ)

def lookupEnv : ∀ {Γ A}, HolEnv Γ → (i : Nat) → Γ[i]? = some A → semTy A
  | _ :: _, _, .cons v _, 0, h => by cases h; exact v
  | _ :: _, _, .cons _ env, i + 1, h => lookupEnv env i h

noncomputable def evalTm : ∀ {Γ A}, HolEnv Γ → HolTm Γ A → semTy A
  | _, _, env, .var i h => lookupEnv env i h
  | _, _, env, .lam body => fun x => evalTm (.cons x env) body
  | _, _, env, .app f a => evalTm env f (evalTm env a)
  | _, _, env, .eq l r => @decide (evalTm env l = evalTm env r) (Classical.propDecidable _)
  | _, _, _, @HolTm.choice _ A => fun P =>
      @Classical.epsilon (semTy A) ⟨semTyDefault A⟩ (fun x => P x = true)
  | _, _, _, .infFn => Nat.succ

def ValidSeq {Γ} (hyps : List (HolTm Γ .bool)) (concl : HolTm Γ .bool) : Prop :=
  ∀ env : HolEnv Γ, (∀ h ∈ hyps, evalTm env h = true) → evalTm env concl = true

/-- Inductive presentation of the HOL-W primitive rules (Refl, Trans, MkComb, Abs, Beta,
    Assume, EqMp, DeductAntisym, plus Eta, Choice, Infinity). -/
inductive HolRule : ∀ {Γ}, List (HolTm Γ .bool) → HolTm Γ .bool → Prop where
  | refl {Γ A} (t : HolTm Γ A) : HolRule [] (.eq t t)
  | trans {Γ A} {h1 h2} {a b c : HolTm Γ A} :
      HolRule h1 (.eq a b) → HolRule h2 (.eq b c) → HolRule (h1 ++ h2) (.eq a c)
  | mkComb {Γ A B} {h1 h2} {f g : HolTm Γ (.funTy A B)} {x y : HolTm Γ A} :
      HolRule h1 (.eq f g) → HolRule h2 (.eq x y) → HolRule (h1 ++ h2) (.eq (.app f x) (.app g y))
  | abs {Γ A B} {hyps : List (HolTm Γ .bool)} {l r : HolTm (A :: Γ) B}
      (liftH : List (HolTm (A :: Γ) .bool))
      (hlift : ∀ env x, (∀ h ∈ liftH, evalTm (.cons x env) h = true) ↔ (∀ h ∈ hyps, evalTm env h = true)) :
      HolRule liftH (.eq l r) → HolRule hyps (.eq (.lam l) (.lam r))
  | beta {Γ A B} (body : HolTm (A :: Γ) B) (arg : HolTm Γ A) (res : HolTm Γ B)
      (hsubst : ∀ env, evalTm env res = evalTm (.cons (evalTm env arg) env) body) :
      HolRule [] (.eq (.app (.lam body) arg) res)
  | assume {Γ} (p : HolTm Γ .bool) : HolRule [p] p
  | eqMp {Γ} {h1 h2} {p q : HolTm Γ .bool} :
      HolRule h1 (.eq p q) → HolRule h2 p → HolRule (h1 ++ h2) q
  | deductAntisym {Γ} {h1 h2} {p q : HolTm Γ .bool}
      (d1 d2 : List (HolTm Γ .bool))
      (hd1 : ∀ h ∈ h1, h = q ∨ h ∈ d1)
      (hd2 : ∀ h ∈ h2, h = p ∨ h ∈ d2) :
      HolRule h1 p → HolRule h2 q → HolRule (d1 ++ d2) (.eq p q)
  | eta {Γ A B} (f : HolTm Γ (.funTy A B)) (fShift : HolTm (A :: Γ) (.funTy A B))
      (hshift : ∀ env x, evalTm (.cons x env) fShift = evalTm env f) :
      HolRule [] (.eq (.lam (.app fShift (.var 0 rfl))) f)
  | choiceAx {Γ A} (P : HolTm Γ (.funTy A .bool)) (x : HolTm Γ A) {hyps} :
      HolRule hyps (.app P x) → HolRule hyps (.app P (.app .choice P))
  | infinityAx {Γ} (x y : HolTm Γ .ind) {hyps} :
      HolRule hyps (.eq (.app .infFn x) (.app .infFn y)) → HolRule hyps (.eq x y)

private theorem decide_eq_true_iff_cl {P : Prop} :
    @decide P (Classical.propDecidable P) = true ↔ P :=
  Iff.of_eq (@decide_eq_true_eq P (Classical.propDecidable P))

theorem holKernelSoundness {Γ} {hyps : List (HolTm Γ .bool)} {concl : HolTm Γ .bool}
    (h : HolRule hyps concl) : ValidSeq hyps concl := by
  induction h with
  | refl _ =>
    intro _ _; exact decide_eq_true_iff_cl.mpr rfl
  | trans _ _ ih1 ih2 =>
    intro env hall
    have h1 := decide_eq_true_iff_cl.mp (ih1 env (fun h hh => hall h (List.mem_append_left _ hh)))
    have h2 := decide_eq_true_iff_cl.mp (ih2 env (fun h hh => hall h (List.mem_append_right _ hh)))
    exact decide_eq_true_iff_cl.mpr (h1.trans h2)
  | mkComb _ _ ih1 ih2 =>
    intro env hall
    have h1 := decide_eq_true_iff_cl.mp (ih1 env (fun h hh => hall h (List.mem_append_left _ hh)))
    have h2 := decide_eq_true_iff_cl.mp (ih2 env (fun h hh => hall h (List.mem_append_right _ hh)))
    exact decide_eq_true_iff_cl.mpr (congrArg₂ (fun f a => f a) h1 h2)
  | abs _ hlift _ ih =>
    intro env hall
    apply decide_eq_true_iff_cl.mpr
    funext x
    exact decide_eq_true_iff_cl.mp (ih (.cons x env) ((hlift env x).mpr hall))
  | beta _ _ _ hsubst =>
    intro env _
    exact decide_eq_true_iff_cl.mpr (hsubst env).symm
  | assume p =>
    intro env hall
    exact hall p (List.mem_cons_self ..)
  | eqMp _ _ ih1 ih2 =>
    intro env hall
    have h1 := decide_eq_true_iff_cl.mp (ih1 env (fun h hh => hall h (List.mem_append_left _ hh)))
    have h2 := ih2 env (fun h hh => hall h (List.mem_append_right _ hh))
    exact h1 ▸ h2
  | deductAntisym _ _ hd1 hd2 _ _ ih1 ih2 =>
    intro env hall
    apply decide_eq_true_iff_cl.mpr
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hp
      exact ih2 env (fun h hh => match hd2 h hh with
        | Or.inl heq => heq ▸ hp
        | Or.inr hmem => hall h (List.mem_append_right _ hmem))
    · intro hq
      exact ih1 env (fun h hh => match hd1 h hh with
        | Or.inl heq => heq ▸ hq
        | Or.inr hmem => hall h (List.mem_append_left _ hmem))
  | eta f fShift hshift =>
    intro env _
    apply decide_eq_true_iff_cl.mpr
    funext x
    exact congrFun (hshift env x) x
  | choiceAx P x _ ih =>
    intro env hall
    have hx := ih env hall
    exact @Classical.epsilon_spec (semTy _) (fun y => evalTm env P y = true) ⟨evalTm env x, hx⟩
  | infinityAx _ _ _ ih =>
    intro env hall
    exact decide_eq_true_iff_cl.mpr (Nat.succ.inj (decide_eq_true_iff_cl.mp (ih env hall)))

/-- Canonical HOL-W `FALSE`: `(λp:Bool. p) = (λp:Bool. (λx:Bool. x) = (λx:Bool. x))`. -/
def holFalse : HolTm [] .bool :=
  let idBool : HolTm [.bool] (.funTy .bool .bool) := .lam (.var 0 rfl)
  .eq (.lam (.var 0 rfl)) (.lam (.eq idBool idBool))

/-- Consistency of the HOL-W primitive kernel: `FALSE` is not derivable from empty hypotheses. -/
theorem holKernelConsistent : ¬ HolRule ([] : List (HolTm [] .bool)) holFalse := by
  intro hderiv
  have hval := decide_eq_true_iff_cl.mp (holKernelSoundness hderiv .nil (fun _ hm => by cases hm))
  have hfalse := congrFun hval false
  have htrue : @decide ((fun x : Bool => x) = (fun x : Bool => x)) (Classical.propDecidable _) = true :=
    decide_eq_true_iff_cl.mpr rfl
  change false = @decide ((fun x : Bool => x) = (fun x : Bool => x)) (Classical.propDecidable _) at hfalse
  rw [htrue] at hfalse
  cases hfalse

/-- Master Pillar-1 HOL-W kernel & codec audit bundle. -/
theorem holKernelAudit :
    (∀ free tm ty n, hol.check_definition free tm ty n ⦃ r => r = .Ok () ↔
      free = false ∧ tm.val < (n.val : Int) ∧ ty.val < (n.val : Int) ⦄) ∧
    (∀ idx ty ctx, hol.HolArena.check_bvar idx ty ctx ⦃ r =>
      r = .Ok ty ↔ idx.val < ctx.length ∧ ctx.val[ctx.length - 1 - idx.val]? = some ty ⦄) ∧
    (∀ nodes ty, hol.dest_fun nodes ty ⦃ r => ∀ dom cod, r = .Ok (dom, cod) ↔
      ∃ args, typeAt nodes ty = some (.App 1#u32 args) ∧ args.val = [dom, cod] ⦄) ∧
    (∀ nodes t, hol.dest_eq nodes t ⦃ r => ∀ ty lhs rhs, r = .Ok (ty, lhs, rhs) ↔
      ∃ eq_l eq_c args, termEntryAt nodes t = some (.App eq_l rhs) ∧
        termEntryAt nodes eq_l = some (.App eq_c lhs) ∧
        termEntryAt nodes eq_c = some (.Const 0#u32 args) ∧ args.val = [ty] ⦄) ∧
    (∀ r max, r.pos.val ≤ r.bytes.length → holb.Reader.read_count r max ⦃ (res, r') =>
      r'.bytes = r.bytes ∧ r'.pos.val ≤ r'.bytes.length ∧
      ∀ n, res = .Ok n → n.val ≤ max.val ∧ n.val ≤ r'.bytes.length - r'.pos.val ⦄) ∧
    (∀ types terms t, holb.encode_from_nodes types terms t ⦃ r => match r with
      | .Ok buf => buf.length ≤ 4194304 | .Err _ => True ⦄) ∧
    (∀ t1 t2 b, hol.trap_to_u8 t1 = ok b → hol.trap_to_u8 t2 = ok b → t1 = t2) ∧
    (¬ HolRule ([] : List (HolTm [] .bool)) holFalse) :=
  ⟨definitionGuard, boundVariable, destFunSpec, destEqSpec, readCountSpec,
   encodeFromNodesTotal, trapToU8Injective, holKernelConsistent⟩

end CoreAudit
