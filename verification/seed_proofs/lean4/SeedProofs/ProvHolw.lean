/-!
# Stage 4 PR-51 Shard 6: Independent Lean 4.37.1 Verification of `Prov_HOLW` Soundness & `encode_pkg` Injectivity

Standalone Lean 4.37.1 formalization (pure Init/Std, zero Mathlib, zero external
dependencies) discharging Lock 1 `.audit/m2_locked_abi_spec.md` §3.2, §3.3, §4.3,
and §5.7 Obligation (c), mirroring `archive/theories/src/prov_holw_v2.rs` and
`core/seed/{hol,ledger}.c`:

1. Flat de Bruijn HOL-W syntax (`HTy`, `HTm`), built-in ext_ids (`TY_BOOL=0`,
   `TY_FUN=1`, `TY_IND=2`, `CONST_EQ=0`, `CONST_CHOICE=1`), derived connectives
   (§1.2), foundational `0x07` axioms (`HOL_ETA`, `HOL_CHOICE`, `HOL_INFINITY`, §1.3),
   signatures (`Sig`, `sig_wf`, `sig_extends`), free-variable identity `(fvar_id, ty)`,
   simultaneous type/term substitutions, and inductive typing (`ty_wf`, `tm_has_ty`).
2. Exact byte-for-byte §4.3 / §3.2 canonical encoders (`encLe16`, `encLe32`,
   `canon_type`, `canon_term`, `encode_pkg`) and **Theorem 2 (`encode_pkg_injective`)**:
   `pkg_wf sig1 ctx1 c1 → pkg_wf sig2 ctx2 c2 → encode_pkg sig1 ctx1 c1 = encode_pkg sig2 ctx2 c2 → sig1 = sig2 ∧ ctx1 = ctx2 ∧ c1 = c2`.
3. Exact **14-clause inductive `HolDerivable`** (10 HOL-W primitive rules + 3
   foundational `0x07` axioms + `REF_CTX`; ZERO `DefConst`/`DefType`), plus `Prov_HOLW`.
4. Standard HOL-W model semantics (`SemTy`, `Model`, `valid_model`, `evalTy`, `evalTm`,
   `satisfies`) using Lean's built-in `{propext, Classical.choice, Quot.sound}` only
   (zero local axioms, zero `sorry`, zero `unsafe`, zero `opaque`, zero `native_decide`).
5. **Theorem 1 (`hol_derivable_sound`)**, conservative model extension (`model_extend`),
   end-to-end reflection soundness (`prov_holw_sound`), consistency
   (`hol_derivable_consistent`), and concrete canonical/reflection sanity checks.
-/

namespace SeedProofs.ProvHolw

/-! ## Section 1: Architectural Constants and Built-in External IDs (§1.1, §3.2, §4.3) -/

def TY_BOOL : Nat := 0
def TY_FUN  : Nat := 1
def TY_IND  : Nat := 2

def CONST_EQ     : Nat := 0
def CONST_CHOICE : Nat := 1

def MAX_TY_ARITY : Nat := 64
def POW2_16      : Nat := 65536
def POW2_32      : Nat := 4294967296

-- Canonical §4.3 tag bytes
def TAG_TY_VAR   : UInt8 := 0x00
def TAG_TY_APP   : UInt8 := 0x01
def TAG_TM_BVAR  : UInt8 := 0x10
def TAG_TM_FVAR  : UInt8 := 0x11
def TAG_TM_CONST : UInt8 := 0x12
def TAG_TM_APP   : UInt8 := 0x13
def TAG_TM_ABS   : UInt8 := 0x14

/-! ## Section 2: List Utilities -/

def listLookup [DecidableEq α] (k : α) : List (α × β) → Option β
  | [] => none
  | (k', v) :: rest => if k' = k then some v else listLookup k rest

def listNodup : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ listNodup xs

def strictAsc (key : α → Nat) : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, key x < key y) ∧ strictAsc key xs

def filterNeq [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | h :: t => if h = x then filterNeq x t else h :: filterNeq x t

def concatMap (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ concatMap f xs

theorem mem_filterNeq [DecidableEq α] {x y : α} {xs : List α} :
    y ∈ filterNeq x xs ↔ y ∈ xs ∧ y ≠ x := by
  induction xs with
  | nil => simp [filterNeq]
  | cons h t ih =>
    simp only [filterNeq]
    split
    · next heq =>
      subst heq
      constructor
      · intro hy
        have ⟨hm, hne⟩ := ih.mp hy
        exact ⟨List.mem_cons_of_mem _ hm, hne⟩
      · rintro ⟨hm, hne⟩
        cases hm with
        | head => exact absurd rfl hne
        | tail _ hmt => exact ih.mpr ⟨hmt, hne⟩
    · next hne =>
      constructor
      · intro hy
        cases hy with
        | head => exact ⟨List.mem_cons_self, hne⟩
        | tail _ hmt =>
          have ⟨hm, hyne⟩ := ih.mp hmt
          exact ⟨List.mem_cons_of_mem _ hm, hyne⟩
      · rintro ⟨hm, hyne⟩
        cases hm with
        | head => exact List.mem_cons_self
        | tail _ hmt => exact List.mem_cons_of_mem _ (ih.mpr ⟨hmt, hyne⟩)

theorem listLookup_mem [DecidableEq α] {k : α} {v : β} {xs : List (α × β)}
    (h : listLookup k xs = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [listLookup] at h
  | cons p rest ih =>
    cases p with
    | mk k' v' =>
      simp only [listLookup] at h
      split at h
      · next hk =>
        cases h
        subst hk
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem listLookup_of_strictAsc {k : Nat} {v : β} {xs : List (Nat × β)}
    (hasc : strictAsc Prod.fst xs) (hmem : (k, v) ∈ xs) :
    listLookup k xs = some v := by
  induction xs with
  | nil => cases hmem
  | cons p rest ih =>
    cases p with
    | mk k' v' =>
      obtain ⟨hlt, hrest⟩ := hasc
      cases hmem with
      | head =>
        simp [listLookup]
      | tail _ hmt =>
        have hklt : k' < k := hlt (k, v) hmt
        have hne : k' ≠ k := Nat.ne_of_lt hklt
        simp [listLookup, hne]
        exact ih hrest hmt

theorem concatMap_prefix_free {α β : Type} {P : α → Prop} {f : α → List β}
    (hpf : ∀ a b r1 r2, P a → P b → f a ++ r1 = f b ++ r2 → a = b ∧ r1 = r2) :
    ∀ {xs ys : List α} {r1 r2 : List β},
      xs.length = ys.length →
      (∀ x ∈ xs, P x) →
      (∀ y ∈ ys, P y) →
      concatMap f xs ++ r1 = concatMap f ys ++ r2 →
      xs = ys ∧ r1 = r2
  | [], [], r1, r2, _, _, _, heq => ⟨rfl, heq⟩
  | [], _ :: _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _ => by simp at hlen
  | x :: xs, y :: ys, r1, r2, hlen, hpx, hpy, heq => by
    simp only [concatMap, List.append_assoc] at heq
    have ⟨hxy, htail⟩ := hpf x y (concatMap f xs ++ r1) (concatMap f ys ++ r2)
      (hpx x List.mem_cons_self) (hpy y List.mem_cons_self) heq
    have hlen' : xs.length = ys.length := by simpa using hlen
    have ⟨hxsys, hr⟩ := concatMap_prefix_free hpf hlen'
      (fun a ha => hpx a (List.mem_cons_of_mem _ ha))
      (fun b hb => hpy b (List.mem_cons_of_mem _ hb))
      htail
    exact ⟨by rw [hxy, hxsys], hr⟩

/-! ## Section 3: Flat de Bruijn HOL-W Syntax (`HTy`, `HTm`) & Signatures (§1.1–§1.3, §3.2) -/

inductive HTy where
  | var (v : Nat) : HTy
  | app (ctor : Nat) (args : List HTy) : HTy
  deriving Repr

def HTy.decEq : (a b : HTy) → Decidable (a = b)
  | .var v1, .var v2 =>
      if h : v1 = v2 then isTrue (by rw [h])
      else isFalse (by intro heq; cases heq; exact h rfl)
  | .var _, .app _ _ => isFalse (by intro h; cases h)
  | .app _ _, .var _ => isFalse (by intro h; cases h)
  | .app c1 a1, .app c2 a2 =>
      if hc : c1 = c2 then
        match decEqList a1 a2 with
        | isTrue ha => isTrue (by rw [hc, ha])
        | isFalse ha => isFalse (by intro heq; cases heq; exact ha rfl)
      else isFalse (by intro heq; cases heq; exact hc rfl)
where
  decEqList : (l1 l2 : List HTy) → Decidable (l1 = l2)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
        match HTy.decEq x y, decEqList xs ys with
        | isTrue hx, isTrue hxs => isTrue (by rw [hx, hxs])
        | isFalse hx, _ => isFalse (by intro h; cases h; exact hx rfl)
        | _, isFalse hxs => isFalse (by intro h; cases h; exact hxs rfl)

instance : DecidableEq HTy := HTy.decEq

/-- Custom structural induction principle over nested-inductive `HTy`. -/
theorem HTy.ind {P : HTy → Prop}
    (hvar : ∀ v, P (.var v))
    (happ : ∀ c args, (∀ a ∈ args, P a) → P (.app c args)) :
    ∀ t, P t
  | .var v => hvar v
  | .app c args => happ c args (goList args)
where
  goList : (l : List HTy) → ∀ a ∈ l, P a
    | [], _, h => nomatch h
    | x :: xs, a, h => by
        cases h with
        | head => exact HTy.ind hvar happ x
        | tail _ hmem => exact goList xs a hmem

def htyBool : HTy := .app TY_BOOL []
def htyFun (dom cod : HTy) : HTy := .app TY_FUN [dom, cod]
def htyInd : HTy := .app TY_IND []

inductive HTm where
  | bvar (idx : Nat) (ty : HTy) : HTm
  | fvar (id : Nat) (ty : HTy) : HTm
  | const (ext : Nat) (tyArgs : List HTy) : HTm
  | app (fn arg : HTm) : HTm
  | abs (dom : HTy) (body : HTm) : HTm
  deriving Repr, DecidableEq

/-- Signature: sorted non-built-in type constructors `(ext, arity)` and
    non-built-in constants `(ext, (arity, sig_ty))` (§3.2). -/
structure Sig where
  tycs : List (Nat × Nat)
  consts : List (Nat × Nat × HTy)
  deriving Repr, DecidableEq

def emptySig : Sig := ⟨[], []⟩

/-- Lookup type constructor arity (built-ins `0, 1, 2` are implicit). -/
def sigCtorArity (sig : Sig) (c : Nat) : Option Nat :=
  if c = TY_BOOL then some 0
  else if c = TY_FUN then some 2
  else if c = TY_IND then some 0
  else listLookup c sig.tycs

/-- Lookup constant signature `(ty_arity, sig_ty)` (built-ins `0, 1` are implicit). -/
def sigConstSig (sig : Sig) (c : Nat) : Option (Nat × HTy) :=
  if c = CONST_EQ then
    some (1, htyFun (.var 0) (htyFun (.var 0) htyBool))
  else if c = CONST_CHOICE then
    some (1, htyFun (htyFun (.var 0) htyBool) (.var 0))
  else listLookup c sig.consts

/-! ## Section 4: Range Predicates, Well-Formedness & Signature Extensions -/

def tyInRange : HTy → Prop
  | .var v => v < POW2_16
  | .app c args => c < POW2_32 ∧ args.length < POW2_16 ∧ tyInRangeList args
where
  tyInRangeList : List HTy → Prop
    | [] => True
    | a :: as => tyInRange a ∧ tyInRangeList as

theorem tyInRangeList_iff (args : List HTy) :
    tyInRange.tyInRangeList args ↔ ∀ a ∈ args, tyInRange a := by
  induction args with
  | nil => simp [tyInRange.tyInRangeList]
  | cons x xs ih =>
    simp only [tyInRange.tyInRangeList, ih]
    constructor
    · rintro ⟨hx, hxs⟩ a ha
      cases ha with
      | head => exact hx
      | tail _ hm => exact hxs a hm
    · intro h
      exact ⟨h x List.mem_cons_self, fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

@[simp] theorem tyInRange_var (v : Nat) : tyInRange (.var v) ↔ v < POW2_16 := Iff.rfl

@[simp] theorem tyInRange_app (c : Nat) (args : List HTy) :
    tyInRange (.app c args) ↔ c < POW2_32 ∧ args.length < POW2_16 ∧ ∀ a ∈ args, tyInRange a := by
  simp only [tyInRange, tyInRangeList_iff]

def tyMaxVarLt (ar : Nat) : HTy → Prop
  | .var v => v < ar
  | .app _ args => tyMaxVarLtList ar args
where
  tyMaxVarLtList (ar : Nat) : List HTy → Prop
    | [] => True
    | a :: as => tyMaxVarLt ar a ∧ tyMaxVarLtList ar as

theorem tyMaxVarLtList_iff (ar : Nat) (args : List HTy) :
    tyMaxVarLt.tyMaxVarLtList ar args ↔ ∀ a ∈ args, tyMaxVarLt ar a := by
  induction args with
  | nil => simp [tyMaxVarLt.tyMaxVarLtList]
  | cons x xs ih =>
    simp only [tyMaxVarLt.tyMaxVarLtList, ih]
    constructor
    · rintro ⟨hx, hxs⟩ a ha
      cases ha with
      | head => exact hx
      | tail _ hm => exact hxs a hm
    · intro h
      exact ⟨h x List.mem_cons_self, fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

@[simp] theorem tyMaxVarLt_var (ar v : Nat) : tyMaxVarLt ar (.var v) ↔ v < ar := Iff.rfl

@[simp] theorem tyMaxVarLt_app (ar c : Nat) (args : List HTy) :
    tyMaxVarLt ar (.app c args) ↔ ∀ a ∈ args, tyMaxVarLt ar a := by
  simp only [tyMaxVarLt, tyMaxVarLtList_iff]

def ty_wf (sig : Sig) : HTy → Prop
  | .var _ => True
  | .app c args =>
      (∃ ar, sigCtorArity sig c = some ar ∧ args.length = ar) ∧ tyWfList sig args
where
  tyWfList (sig : Sig) : List HTy → Prop
    | [] => True
    | a :: as => ty_wf sig a ∧ tyWfList sig as

theorem tyWfList_iff (sig : Sig) (args : List HTy) :
    ty_wf.tyWfList sig args ↔ ∀ a ∈ args, ty_wf sig a := by
  induction args with
  | nil => simp [ty_wf.tyWfList]
  | cons x xs ih =>
    simp only [ty_wf.tyWfList, ih]
    constructor
    · rintro ⟨hx, hxs⟩ a ha
      cases ha with
      | head => exact hx
      | tail _ hm => exact hxs a hm
    · intro h
      exact ⟨h x List.mem_cons_self, fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

@[simp] theorem ty_wf_var (sig : Sig) (v : Nat) : ty_wf sig (.var v) ↔ True := Iff.rfl

@[simp] theorem ty_wf_app (sig : Sig) (c : Nat) (args : List HTy) :
    ty_wf sig (.app c args) ↔
      (∃ ar, sigCtorArity sig c = some ar ∧ args.length = ar) ∧ ∀ a ∈ args, ty_wf sig a := by
  simp only [ty_wf, tyWfList_iff]

theorem ty_wf_bool (sig : Sig) : ty_wf sig htyBool := by
  simp [htyBool, sigCtorArity, TY_BOOL]

theorem ty_wf_ind (sig : Sig) : ty_wf sig htyInd := by
  simp [htyInd, sigCtorArity, TY_BOOL, TY_FUN, TY_IND]

theorem ty_wf_fun (sig : Sig) {a b : HTy} (ha : ty_wf sig a) (hb : ty_wf sig b) :
    ty_wf sig (htyFun a b) := by
  simp only [htyFun, ty_wf_app]
  refine ⟨⟨2, ?_, rfl⟩, ?_⟩
  · simp [sigCtorArity, TY_BOOL, TY_FUN]
  · intro x hx
    cases hx with
    | head => exact ha
    | tail _ h2 =>
      cases h2 with
      | head => exact hb
      | tail _ h3 => cases h3

theorem ty_wf_fun_inv {sig : Sig} {a b : HTy} (h : ty_wf sig (htyFun a b)) :
    ty_wf sig a ∧ ty_wf sig b := by
  simp only [htyFun, ty_wf_app] at h
  exact ⟨h.2 a List.mem_cons_self, h.2 b (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- Computable boolean mirror of `ty_wf` used by `inferTy`. -/
def tyWfBool (sig : Sig) : HTy → Bool
  | .var _ => true
  | .app c args =>
      match sigCtorArity sig c with
      | some ar => decide (args.length = ar) && tyWfBoolList sig args
      | none => false
where
  tyWfBoolList (sig : Sig) : List HTy → Bool
    | [] => true
    | a :: as => tyWfBool sig a && tyWfBoolList sig as

theorem tyWfBool_iff_ty_wf (sig : Sig) : ∀ t, tyWfBool sig t = true ↔ ty_wf sig t := by
  intro t
  induction t using HTy.ind with
  | hvar v => simp [tyWfBool]
  | happ c args ih =>
    have hlist : ∀ l, (∀ a ∈ l, tyWfBool sig a = true ↔ ty_wf sig a) →
        (tyWfBool.tyWfBoolList sig l = true ↔ ∀ a ∈ l, ty_wf sig a) := by
      intro l
      induction l with
      | nil => intro _; simp [tyWfBool.tyWfBoolList]
      | cons x xs ihxs =>
        intro h
        simp only [tyWfBool.tyWfBoolList, Bool.and_eq_true]
        rw [h x List.mem_cons_self, ihxs (fun a ha => h a (List.mem_cons_of_mem _ ha))]
        constructor
        · rintro ⟨hx, hxs⟩ a ha
          cases ha with
          | head => exact hx
          | tail _ hm => exact hxs a hm
        · intro hall
          exact ⟨hall x List.mem_cons_self, fun a ha => hall a (List.mem_cons_of_mem _ ha)⟩
    simp only [tyWfBool, ty_wf_app]
    cases hca : sigCtorArity sig c with
    | none => simp
    | some ar =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, hlist args ih]
      constructor
      · rintro ⟨hlen, hall⟩; exact ⟨⟨ar, rfl, hlen⟩, hall⟩
      · rintro ⟨⟨ar', har, hlen⟩, hall⟩
        cases har
        exact ⟨hlen, hall⟩

def sig_wf (sig : Sig) : Prop :=
  sig.tycs.length < POW2_32 ∧
  sig.consts.length < POW2_32 ∧
  strictAsc Prod.fst sig.tycs ∧
  strictAsc Prod.fst sig.consts ∧
  (∀ e ∈ sig.tycs, 2 < e.1 ∧ e.1 < POW2_32 ∧ e.2 ≤ MAX_TY_ARITY) ∧
  (∀ e ∈ sig.consts,
    1 < e.1 ∧ e.1 < POW2_32 ∧ e.2.1 ≤ MAX_TY_ARITY ∧
    ty_wf sig e.2.2 ∧ tyInRange e.2.2 ∧ tyMaxVarLt e.2.1 e.2.2)

/-- `sig_extends sig sig'` means `sig'` is a well-formed signature extension of `sig`. -/
def sig_extends (sig sig' : Sig) : Prop :=
  sig_wf sig' ∧
  (∀ e ∈ sig.tycs, e ∈ sig'.tycs) ∧
  (∀ e ∈ sig.consts, e ∈ sig'.consts)

def tmInRange : HTm → Prop
  | .bvar idx ty => idx < POW2_32 ∧ tyInRange ty
  | .fvar id ty => id < POW2_32 ∧ tyInRange ty
  | .const ext tys => ext < POW2_32 ∧ tys.length < POW2_16 ∧ ∀ τ ∈ tys, tyInRange τ
  | .app f x => tmInRange f ∧ tmInRange x
  | .abs dom body => tyInRange dom ∧ tmInRange body

def pkg_wf (sig : Sig) (ctx : List HTm) (claim : HTm) : Prop :=
  sig_wf sig ∧
  ctx.length < POW2_32 ∧
  (∀ a ∈ ctx, tmInRange a) ∧
  tmInRange claim

theorem sig_wf_empty : sig_wf emptySig := by
  refine ⟨by decide, by decide, trivial, trivial, ?_, ?_⟩
  · intro _ h; cases h
  · intro _ h; cases h

theorem sig_extends_refl {sig : Sig} (h : sig_wf sig) : sig_extends sig sig :=
  ⟨h, fun _ hm => hm, fun _ hm => hm⟩

theorem sig_extends_ctorArity {sig sig' : Sig} (hext : sig_extends sig sig')
    {c ar : Nat} (h : sigCtorArity sig c = some ar) :
    sigCtorArity sig' c = some ar := by
  unfold sigCtorArity at h ⊢
  by_cases hc0 : c = TY_BOOL
  · simp [hc0] at h ⊢; exact h
  · by_cases hc1 : c = TY_FUN
    · simp [hc1] at h ⊢; exact h
    · by_cases hc2 : c = TY_IND
      · simp [hc2] at h ⊢; exact h
      · simp only [hc0, hc1, hc2, ↓reduceIte] at h ⊢
        have hmem := listLookup_mem h
        have hmem' := hext.2.1 (c, ar) hmem
        exact listLookup_of_strictAsc hext.1.2.2.1 hmem'

theorem sig_extends_constSig {sig sig' : Sig} (hext : sig_extends sig sig')
    {c ar : Nat} {ty : HTy} (h : sigConstSig sig c = some (ar, ty)) :
    sigConstSig sig' c = some (ar, ty) := by
  unfold sigConstSig at h ⊢
  by_cases hc0 : c = CONST_EQ
  · simp [hc0] at h ⊢; exact h
  · by_cases hc1 : c = CONST_CHOICE
    · simp [hc1] at h ⊢; exact h
    · simp only [hc0, hc1, ↓reduceIte] at h ⊢
      have hmem := listLookup_mem h
      have hmem' := hext.2.2 (c, (ar, ty)) hmem
      exact listLookup_of_strictAsc hext.1.2.2.2.1 hmem'

theorem sig_extends_ty_wf {sig sig' : Sig} (hext : sig_extends sig sig') :
    ∀ {t : HTy}, ty_wf sig t → ty_wf sig' t := by
  intro t
  induction t using HTy.ind with
  | hvar _ => intro _; trivial
  | happ c args ih =>
    intro h
    simp only [ty_wf_app] at h ⊢
    obtain ⟨⟨ar, hca, hlen⟩, hall⟩ := h
    exact ⟨⟨ar, sig_extends_ctorArity hext hca, hlen⟩, fun a ha => ih a ha (hall a ha)⟩

theorem sigConstSig_wf {sig : Sig} (hsig : sig_wf sig) {c ar : Nat} {sigTy : HTy}
    (h : sigConstSig sig c = some (ar, sigTy)) :
    ty_wf sig sigTy ∧ tyMaxVarLt ar sigTy := by
  unfold sigConstSig at h
  by_cases hc0 : c = CONST_EQ
  · simp [hc0] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨ty_wf_fun sig trivial (ty_wf_fun sig trivial (ty_wf_bool sig)), ?_⟩
    simp [htyFun, htyBool]
  · by_cases hc1 : c = CONST_CHOICE
    · simp [hc1] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨ty_wf_fun sig (ty_wf_fun sig trivial (ty_wf_bool sig)) trivial, ?_⟩
      simp [htyFun, htyBool]
    · simp only [hc0, hc1, ↓reduceIte] at h
      have hmem := listLookup_mem h
      have hok := hsig.2.2.2.2.2 (c, (ar, sigTy)) hmem
      exact ⟨hok.2.2.2.1, hok.2.2.2.2.2⟩

/-! ## Section 5: Canonical §4.3 & §3.2 Byte Encoding and Theorem 2 (`encode_pkg_injective`) -/

/-- Exact 2-byte little-endian unsigned encoding (`le16`). -/
def encLe16 (n : Nat) : List UInt8 :=
  [UInt8.ofNat n, UInt8.ofNat (n / 256)]

/-- Exact 4-byte little-endian unsigned encoding (`le32`). -/
def encLe32 (n : Nat) : List UInt8 :=
  [ UInt8.ofNat n,
    UInt8.ofNat (n / 256),
    UInt8.ofNat (n / 65536),
    UInt8.ofNat (n / 16777216) ]

/-- Exact §4.3 canonical type encoder (`0x00` TY_VAR, `0x01` TY_APP). -/
def canon_type : HTy → List UInt8
  | .var v => TAG_TY_VAR :: encLe16 v
  | .app c args => TAG_TY_APP :: (encLe32 c ++ encLe16 args.length ++ canonTypeList args)
where
  canonTypeList : List HTy → List UInt8
    | [] => []
    | a :: as => canon_type a ++ canonTypeList as

theorem canonTypeList_eq_concatMap (args : List HTy) :
    canon_type.canonTypeList args = concatMap canon_type args := by
  induction args with
  | nil => rfl
  | cons x xs ih => simp [canon_type.canonTypeList, concatMap, ih]

theorem canon_type_var (v : Nat) :
    canon_type (.var v) = TAG_TY_VAR :: encLe16 v := rfl

theorem canon_type_app (c : Nat) (args : List HTy) :
    canon_type (.app c args) =
      TAG_TY_APP :: (encLe32 c ++ encLe16 args.length ++ concatMap canon_type args) := by
  simp [canon_type, canonTypeList_eq_concatMap]

/-- Exact §4.3 canonical term encoder (`0x10..0x14`). -/
def canon_term : HTm → List UInt8
  | .bvar idx ty => TAG_TM_BVAR :: (encLe32 idx ++ canon_type ty)
  | .fvar id ty => TAG_TM_FVAR :: (encLe32 id ++ canon_type ty)
  | .const ext tys => TAG_TM_CONST :: (encLe32 ext ++ encLe16 tys.length ++ concatMap canon_type tys)
  | .app f x => TAG_TM_APP :: (canon_term f ++ canon_term x)
  | .abs dom body => TAG_TM_ABS :: (canon_type dom ++ canon_term body)

/-- Exact §3.2 type-constructor signature entry encoding: `le32(ext) || le16(arity)`. -/
def encTycEntry (e : Nat × Nat) : List UInt8 :=
  encLe32 e.1 ++ encLe16 e.2

/-- Exact §3.2 constant signature entry encoding: `le32(ext) || le16(arity) || canon_type(ty)`. -/
def encConstEntry (e : Nat × Nat × HTy) : List UInt8 :=
  encLe32 e.1 ++ encLe16 e.2.1 ++ canon_type e.2.2

/-- Exact §3.2 `encode_pkg(sig, ctx, claim)`. -/
def encode_pkg (sig : Sig) (ctx : List HTm) (claim : HTm) : List UInt8 :=
  encLe32 sig.tycs.length ++ concatMap encTycEntry sig.tycs ++
  encLe32 sig.consts.length ++ concatMap encConstEntry sig.consts ++
  encLe32 ctx.length ++ concatMap canon_term ctx ++
  canon_term claim

theorem uint8_ofNat_eq_iff (a b : Nat) :
    UInt8.ofNat a = UInt8.ofNat b ↔ a % 256 = b % 256 := by
  constructor
  · intro h
    have hval := congrArg UInt8.toNat h
    simpa [UInt8.toNat_ofNat] using hval
  · intro h
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simpa [UInt8.toNat_ofNat] using h

theorem encLe16_prefix_free {n1 n2 : Nat} {r1 r2 : List UInt8}
    (h1 : n1 < POW2_16) (h2 : n2 < POW2_16)
    (heq : encLe16 n1 ++ r1 = encLe16 n2 ++ r2) :
    n1 = n2 ∧ r1 = r2 := by
  simp only [encLe16, List.cons_append, List.nil_append] at heq
  injection heq with hb0 hrest1
  injection hrest1 with hb1 hr
  have h0 : n1 % 256 = n2 % 256 := (uint8_ofNat_eq_iff _ _).mp hb0
  have h1' : (n1 / 256) % 256 = (n2 / 256) % 256 := (uint8_ofNat_eq_iff _ _).mp hb1
  unfold POW2_16 at h1 h2
  exact ⟨by omega, hr⟩

theorem encLe32_prefix_free {n1 n2 : Nat} {r1 r2 : List UInt8}
    (h1 : n1 < POW2_32) (h2 : n2 < POW2_32)
    (heq : encLe32 n1 ++ r1 = encLe32 n2 ++ r2) :
    n1 = n2 ∧ r1 = r2 := by
  simp only [encLe32, List.cons_append, List.nil_append] at heq
  injection heq with hb0 hrest1
  injection hrest1 with hb1 hrest2
  injection hrest2 with hb2 hrest3
  injection hrest3 with hb3 hr
  have h0 : n1 % 256 = n2 % 256 := (uint8_ofNat_eq_iff _ _).mp hb0
  have h1' : (n1 / 256) % 256 = (n2 / 256) % 256 := (uint8_ofNat_eq_iff _ _).mp hb1
  have h2' : (n1 / 65536) % 256 = (n2 / 65536) % 256 := (uint8_ofNat_eq_iff _ _).mp hb2
  have h3' : (n1 / 16777216) % 256 = (n2 / 16777216) % 256 := (uint8_ofNat_eq_iff _ _).mp hb3
  unfold POW2_32 at h1 h2
  exact ⟨by omega, hr⟩

theorem canon_type_prefix_free :
    ∀ (t1 t2 : HTy) (r1 r2 : List UInt8),
      tyInRange t1 → tyInRange t2 →
      canon_type t1 ++ r1 = canon_type t2 ++ r2 →
      t1 = t2 ∧ r1 = r2 := by
  intro t1
  induction t1 using HTy.ind with
  | hvar v1 =>
    intro t2 r1 r2 h1 h2 heq
    cases t2 with
    | var v2 =>
      simp only [canon_type_var, List.cons_append] at heq
      injection heq with _ hrest
      have ⟨hv, hr⟩ := encLe16_prefix_free h1 h2 hrest
      exact ⟨by rw [hv], hr⟩
    | app c2 a2 =>
      simp only [canon_type_var, canon_type_app, List.cons_append, TAG_TY_VAR, TAG_TY_APP] at heq
      injection heq with htag _
      exact absurd htag (by decide)
  | happ c1 a1 ih =>
    intro t2 r1 r2 h1 h2 heq
    cases t2 with
    | var v2 =>
      simp only [canon_type_app, canon_type_var, List.cons_append, TAG_TY_VAR, TAG_TY_APP] at heq
      injection heq with htag _
      exact absurd htag (by decide)
    | app c2 a2 =>
      simp only [tyInRange_app] at h1 h2
      obtain ⟨hc1, hlen1, ha1⟩ := h1
      obtain ⟨hc2, hlen2, ha2⟩ := h2
      simp only [canon_type_app, List.cons_append, List.append_assoc] at heq
      injection heq with _ hrest0
      have ⟨hc, hrest1⟩ := encLe32_prefix_free hc1 hc2 hrest0
      have ⟨hlen, hrest2⟩ := encLe16_prefix_free hlen1 hlen2 hrest1
      have hlist : ∀ {xs ys : List HTy} {s1 s2 : List UInt8},
          (∀ x ∈ xs, x ∈ a1) →
          xs.length = ys.length →
          (∀ x ∈ xs, tyInRange x) →
          (∀ y ∈ ys, tyInRange y) →
          concatMap canon_type xs ++ s1 = concatMap canon_type ys ++ s2 →
          xs = ys ∧ s1 = s2 := by
        intro xs
        induction xs with
        | nil =>
          intro ys s1 s2 _ hl _ _ hcat
          cases ys with
          | nil => exact ⟨rfl, hcat⟩
          | cons _ _ => simp at hl
        | cons x xs' ihxs =>
          intro ys s1 s2 hsub hl hrx hry hcat
          cases ys with
          | nil => simp at hl
          | cons y ys' =>
            simp only [concatMap, List.append_assoc] at hcat
            have ⟨hxy, htail⟩ := ih x (hsub x List.mem_cons_self) y
              (concatMap canon_type xs' ++ s1) (concatMap canon_type ys' ++ s2)
              (hrx x List.mem_cons_self) (hry y List.mem_cons_self) hcat
            have ⟨hxsys, hs⟩ := ihxs
              (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
              (by simpa using hl)
              (fun z hz => hrx z (List.mem_cons_of_mem _ hz))
              (fun z hz => hry z (List.mem_cons_of_mem _ hz))
              htail
            exact ⟨by rw [hxy, hxsys], hs⟩
      have ⟨hargs, hr⟩ := hlist (fun _ hm => hm) hlen ha1 ha2 hrest2
      exact ⟨by rw [hc, hargs], hr⟩

theorem canon_term_prefix_free :
    ∀ (t1 t2 : HTm) (r1 r2 : List UInt8),
      tmInRange t1 → tmInRange t2 →
      canon_term t1 ++ r1 = canon_term t2 ++ r2 →
      t1 = t2 ∧ r1 = r2 := by
  intro t1
  induction t1 with
  | bvar i1 ty1 =>
    intro t2 r1 r2 h1 h2 heq
    cases t2 with
    | bvar i2 ty2 =>
      simp only [canon_term, List.cons_append, List.append_assoc] at heq
      injection heq with _ hrest0
      have ⟨hi, hrest1⟩ := encLe32_prefix_free h1.1 h2.1 hrest0
      have ⟨hty, hr⟩ := canon_type_prefix_free ty1 ty2 r1 r2 h1.2 h2.2 hrest1
      exact ⟨by rw [hi, hty], hr⟩
    | fvar _ _ | const _ _ | app _ _ | abs _ _ =>
      simp only [canon_term, List.cons_append, TAG_TM_BVAR, TAG_TM_FVAR, TAG_TM_CONST,
        TAG_TM_APP, TAG_TM_ABS] at heq
      injection heq with htag _
      exact absurd htag (by decide)
  | fvar id1 ty1 =>
    intro t2 r1 r2 h1 h2 heq
    cases t2 with
    | fvar id2 ty2 =>
      simp only [canon_term, List.cons_append, List.append_assoc] at heq
      injection heq with _ hrest0
      have ⟨hid, hrest1⟩ := encLe32_prefix_free h1.1 h2.1 hrest0
      have ⟨hty, hr⟩ := canon_type_prefix_free ty1 ty2 r1 r2 h1.2 h2.2 hrest1
      exact ⟨by rw [hid, hty], hr⟩
    | bvar _ _ | const _ _ | app _ _ | abs _ _ =>
      simp only [canon_term, List.cons_append, TAG_TM_BVAR, TAG_TM_FVAR, TAG_TM_CONST,
        TAG_TM_APP, TAG_TM_ABS] at heq
      injection heq with htag _
      exact absurd htag (by decide)
  | const c1 tys1 =>
    intro t2 r1 r2 h1 h2 heq
    cases t2 with
    | const c2 tys2 =>
      obtain ⟨hc1, hl1, ht1⟩ := h1
      obtain ⟨hc2, hl2, ht2⟩ := h2
      simp only [canon_term, List.cons_append, List.append_assoc] at heq
      injection heq with _ hrest0
      have ⟨hc, hrest1⟩ := encLe32_prefix_free hc1 hc2 hrest0
      have ⟨hl, hrest2⟩ := encLe16_prefix_free hl1 hl2 hrest1
      have ⟨htys, hr⟩ := concatMap_prefix_free canon_type_prefix_free hl ht1 ht2 hrest2
      exact ⟨by rw [hc, htys], hr⟩
    | bvar _ _ | fvar _ _ | app _ _ | abs _ _ =>
      simp only [canon_term, List.cons_append, TAG_TM_BVAR, TAG_TM_FVAR, TAG_TM_CONST,
        TAG_TM_APP, TAG_TM_ABS] at heq
      injection heq with htag _
      exact absurd htag (by decide)
  | app f1 x1 ihf ihx =>
    intro t2 r1 r2 h1 h2 heq
    cases t2 with
    | app f2 x2 =>
      simp only [canon_term, List.cons_append, List.append_assoc] at heq
      injection heq with _ hrest0
      have ⟨hf, hrest1⟩ := ihf f2 (canon_term x1 ++ r1) (canon_term x2 ++ r2) h1.1 h2.1 hrest0
      have ⟨hx, hr⟩ := ihx x2 r1 r2 h1.2 h2.2 hrest1
      exact ⟨by rw [hf, hx], hr⟩
    | bvar _ _ | fvar _ _ | const _ _ | abs _ _ =>
      simp only [canon_term, List.cons_append, TAG_TM_BVAR, TAG_TM_FVAR, TAG_TM_CONST,
        TAG_TM_APP, TAG_TM_ABS] at heq
      injection heq with htag _
      exact absurd htag (by decide)
  | abs d1 b1 ihb =>
    intro t2 r1 r2 h1 h2 heq
    cases t2 with
    | abs d2 b2 =>
      simp only [canon_term, List.cons_append, List.append_assoc] at heq
      injection heq with _ hrest0
      have ⟨hd, hrest1⟩ := canon_type_prefix_free d1 d2 (canon_term b1 ++ r1) (canon_term b2 ++ r2)
        h1.1 h2.1 hrest0
      have ⟨hb, hr⟩ := ihb b2 r1 r2 h1.2 h2.2 hrest1
      exact ⟨by rw [hd, hb], hr⟩
    | bvar _ _ | fvar _ _ | const _ _ | app _ _ =>
      simp only [canon_term, List.cons_append, TAG_TM_BVAR, TAG_TM_FVAR, TAG_TM_CONST,
        TAG_TM_APP, TAG_TM_ABS] at heq
      injection heq with htag _
      exact absurd htag (by decide)

theorem encTycEntry_prefix_free (e1 e2 : Nat × Nat) (r1 r2 : List UInt8)
    (h1 : e1.1 < POW2_32 ∧ e1.2 < POW2_16)
    (h2 : e2.1 < POW2_32 ∧ e2.2 < POW2_16)
    (heq : encTycEntry e1 ++ r1 = encTycEntry e2 ++ r2) :
    e1 = e2 ∧ r1 = r2 := by
  cases e1 with
  | mk ext1 ar1 =>
    cases e2 with
    | mk ext2 ar2 =>
      simp only [encTycEntry, List.append_assoc] at heq
      simp only at h1 h2
      have ⟨hext, hrest⟩ := encLe32_prefix_free h1.1 h2.1 heq
      have ⟨har, hr⟩ := encLe16_prefix_free h1.2 h2.2 hrest
      exact ⟨by rw [hext, har], hr⟩

theorem encConstEntry_prefix_free (e1 e2 : Nat × Nat × HTy) (r1 r2 : List UInt8)
    (h1 : e1.1 < POW2_32 ∧ e1.2.1 < POW2_16 ∧ tyInRange e1.2.2)
    (h2 : e2.1 < POW2_32 ∧ e2.2.1 < POW2_16 ∧ tyInRange e2.2.2)
    (heq : encConstEntry e1 ++ r1 = encConstEntry e2 ++ r2) :
    e1 = e2 ∧ r1 = r2 := by
  cases e1 with
  | mk ext1 p1 =>
    cases p1 with
    | mk ar1 ty1 =>
      cases e2 with
      | mk ext2 p2 =>
        cases p2 with
        | mk ar2 ty2 =>
          simp only [encConstEntry, List.append_assoc] at heq
          simp only at h1 h2
          have ⟨hext, hrest1⟩ := encLe32_prefix_free h1.1 h2.1 heq
          have ⟨har, hrest2⟩ := encLe16_prefix_free h1.2.1 h2.2.1 hrest1
          have ⟨hty, hr⟩ := canon_type_prefix_free ty1 ty2 r1 r2 h1.2.2 h2.2.2 hrest2
          exact ⟨by rw [hext, har, hty], hr⟩

/-- Prefix-freeness of `encode_pkg` over well-formed packages. -/
theorem encode_pkg_prefix_free
    (sig1 sig2 : Sig) (ctx1 ctx2 : List HTm) (c1 c2 : HTm) (r1 r2 : List UInt8)
    (hwf1 : pkg_wf sig1 ctx1 c1) (hwf2 : pkg_wf sig2 ctx2 c2)
    (heq : encode_pkg sig1 ctx1 c1 ++ r1 = encode_pkg sig2 ctx2 c2 ++ r2) :
    sig1 = sig2 ∧ ctx1 = ctx2 ∧ c1 = c2 ∧ r1 = r2 := by
  obtain ⟨hsig1, hclen1, hctx1, hc1⟩ := hwf1
  obtain ⟨hsig2, hclen2, hctx2, hc2⟩ := hwf2
  obtain ⟨htlen1, hclen_s1, _, _, htycs1, hconsts1⟩ := hsig1
  obtain ⟨htlen2, hclen_s2, _, _, htycs2, hconsts2⟩ := hsig2
  simp only [encode_pkg, List.append_assoc] at heq
  have ⟨hntyc, hrest1⟩ := encLe32_prefix_free htlen1 htlen2 heq
  have htyc_rng1 : ∀ e ∈ sig1.tycs, e.1 < POW2_32 ∧ e.2 < POW2_16 := fun e he => by
    have ⟨_, hlt, har⟩ := htycs1 e he
    unfold MAX_TY_ARITY POW2_16 at *; exact ⟨hlt, by omega⟩
  have htyc_rng2 : ∀ e ∈ sig2.tycs, e.1 < POW2_32 ∧ e.2 < POW2_16 := fun e he => by
    have ⟨_, hlt, har⟩ := htycs2 e he
    unfold MAX_TY_ARITY POW2_16 at *; exact ⟨hlt, by omega⟩
  have ⟨htycs_eq, hrest2⟩ := concatMap_prefix_free encTycEntry_prefix_free hntyc htyc_rng1 htyc_rng2 hrest1
  have ⟨hnconst, hrest3⟩ := encLe32_prefix_free hclen_s1 hclen_s2 hrest2
  have hconst_rng1 : ∀ e ∈ sig1.consts, e.1 < POW2_32 ∧ e.2.1 < POW2_16 ∧ tyInRange e.2.2 := fun e he => by
    have ⟨_, hlt, har, _, hrng, _⟩ := hconsts1 e he
    unfold MAX_TY_ARITY POW2_16 at *; exact ⟨hlt, by omega, hrng⟩
  have hconst_rng2 : ∀ e ∈ sig2.consts, e.1 < POW2_32 ∧ e.2.1 < POW2_16 ∧ tyInRange e.2.2 := fun e he => by
    have ⟨_, hlt, har, _, hrng, _⟩ := hconsts2 e he
    unfold MAX_TY_ARITY POW2_16 at *; exact ⟨hlt, by omega, hrng⟩
  have ⟨hconsts_eq, hrest4⟩ := concatMap_prefix_free encConstEntry_prefix_free hnconst hconst_rng1 hconst_rng2 hrest3
  have ⟨hnctx, hrest5⟩ := encLe32_prefix_free hclen1 hclen2 hrest4
  have ⟨hctx_eq, hrest6⟩ := concatMap_prefix_free canon_term_prefix_free hnctx hctx1 hctx2 hrest5
  have ⟨hc_eq, hr_eq⟩ := canon_term_prefix_free c1 c2 r1 r2 hc1 hc2 hrest6
  have hsig_eq : sig1 = sig2 := by
    cases sig1; cases sig2; simp only at htycs_eq hconsts_eq; rw [htycs_eq, hconsts_eq]
  exact ⟨hsig_eq, hctx_eq, hc_eq, hr_eq⟩

/-- **Theorem 2 (`encode_pkg_injective`):** Exact §3.2 & §4.3 package encoding is injective
    on all well-formed packages. -/
theorem encode_pkg_injective
    (sig1 sig2 : Sig) (ctx1 ctx2 : List HTm) (c1 c2 : HTm)
    (hwf1 : pkg_wf sig1 ctx1 c1) (hwf2 : pkg_wf sig2 ctx2 c2)
    (heq : encode_pkg sig1 ctx1 c1 = encode_pkg sig2 ctx2 c2) :
    sig1 = sig2 ∧ ctx1 = ctx2 ∧ c1 = c2 := by
  have ⟨hs, hctx, hc, _⟩ :=
    encode_pkg_prefix_free sig1 sig2 ctx1 ctx2 c1 c2 [] [] hwf1 hwf2 (by simpa using heq)
  exact ⟨hs, hctx, hc⟩

/-! ## Section 6: Simultaneous Substitutions, Free Variables, Connectives & Foundational Axioms -/

def tySubstList (ts : List HTy) : HTy → HTy
  | .var v => match ts[v]? with | some t => t | none => .var v
  | .app c args => .app c (go args)
where
  go : List HTy → List HTy
    | [] => []
    | a :: as => tySubstList ts a :: go as

theorem tySubstList_go_eq_map (ts : List HTy) (args : List HTy) :
    tySubstList.go ts args = args.map (tySubstList ts) := by
  induction args with
  | nil => rfl
  | cons x xs ih => simp [tySubstList.go, ih]

@[simp] theorem tySubstList_var (ts : List HTy) (v : Nat) :
    tySubstList ts (.var v) = match ts[v]? with | some t => t | none => .var v := rfl

@[simp] theorem tySubstList_app (ts : List HTy) (c : Nat) (args : List HTy) :
    tySubstList ts (.app c args) = .app c (args.map (tySubstList ts)) := by
  simp [tySubstList, tySubstList_go_eq_map]

def tySubstMap (sub : List (Nat × HTy)) : HTy → HTy
  | .var v => match listLookup v sub with | some t => t | none => .var v
  | .app c args => .app c (go args)
where
  go : List HTy → List HTy
    | [] => []
    | a :: as => tySubstMap sub a :: go as

theorem tySubstMap_go_eq_map (sub : List (Nat × HTy)) (args : List HTy) :
    tySubstMap.go sub args = args.map (tySubstMap sub) := by
  induction args with
  | nil => rfl
  | cons x xs ih => simp [tySubstMap.go, ih]

@[simp] theorem tySubstMap_var (sub : List (Nat × HTy)) (v : Nat) :
    tySubstMap sub (.var v) = match listLookup v sub with | some t => t | none => .var v := rfl

@[simp] theorem tySubstMap_app (sub : List (Nat × HTy)) (c : Nat) (args : List HTy) :
    tySubstMap sub (.app c args) = .app c (args.map (tySubstMap sub)) := by
  simp [tySubstMap, tySubstMap_go_eq_map]

@[simp] theorem tySubstMap_bool (sub : List (Nat × HTy)) :
    tySubstMap sub htyBool = htyBool := by
  simp [htyBool]

@[simp] theorem tySubstMap_fun (sub : List (Nat × HTy)) (a b : HTy) :
    tySubstMap sub (htyFun a b) = htyFun (tySubstMap sub a) (tySubstMap sub b) := by
  simp [htyFun]

theorem ty_wf_tySubstList {sig : Sig} {ts : List HTy}
    (hts : ∀ τ ∈ ts, ty_wf sig τ) : ∀ {t : HTy}, ty_wf sig t → ty_wf sig (tySubstList ts t) := by
  intro t
  induction t using HTy.ind with
  | hvar v =>
    intro _
    simp only [tySubstList_var]
    cases hget : ts[v]? with
    | none => trivial
    | some τ => exact hts τ (List.mem_of_getElem? hget)
  | happ c args ih =>
    intro h
    simp only [ty_wf_app] at h
    obtain ⟨⟨ar, hca, hlen⟩, hall⟩ := h
    simp only [tySubstList_app, ty_wf_app, List.length_map]
    refine ⟨⟨ar, hca, hlen⟩, ?_⟩
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact ih b hb (hall b hb)

theorem ty_wf_tySubstMap {sig : Sig} {sub : List (Nat × HTy)}
    (hsub : ∀ e ∈ sub, ty_wf sig e.2) : ∀ {t : HTy}, ty_wf sig t → ty_wf sig (tySubstMap sub t) := by
  intro t
  induction t using HTy.ind with
  | hvar v =>
    intro _
    simp only [tySubstMap_var]
    cases hlu : listLookup v sub with
    | none => trivial
    | some τ => exact hsub (v, τ) (listLookup_mem hlu)
  | happ c args ih =>
    intro h
    simp only [ty_wf_app] at h
    obtain ⟨⟨ar, hca, hlen⟩, hall⟩ := h
    simp only [tySubstMap_app, ty_wf_app, List.length_map]
    refine ⟨⟨ar, hca, hlen⟩, ?_⟩
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact ih b hb (hall b hb)

theorem tySubstMap_tySubstList (sub : List (Nat × HTy)) (ts : List HTy) :
    ∀ {t : HTy}, tyMaxVarLt ts.length t →
      tySubstMap sub (tySubstList ts t) = tySubstList (ts.map (tySubstMap sub)) t := by
  intro t
  induction t using HTy.ind with
  | hvar v =>
    intro hv
    simp only [tyMaxVarLt_var] at hv
    simp only [tySubstList_var, List.getElem?_map, List.getElem?_eq_getElem hv, Option.map_some]
  | happ c args ih =>
    intro hmax
    simp only [tyMaxVarLt_app] at hmax
    simp only [tySubstList_app, tySubstMap_app, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact ih a ha (hmax a ha)

/-- Free variable occurrence check using `(fvar_id, ty)` variable identity (§1.5). -/
def tmFreeIn (id : Nat) (ty : HTy) : HTm → Bool
  | .bvar _ _ => false
  | .fvar id' ty' => decide (id' = id ∧ ty' = ty)
  | .const _ _ => false
  | .app f x => tmFreeIn id ty f || tmFreeIn id ty x
  | .abs _ b => tmFreeIn id ty b

/-- Abstract free variable `(id, ty)` to de Bruijn index `d` (§1.2, §1.5, §1.6). -/
def tmAbstract (id : Nat) (ty : HTy) (d : Nat) : HTm → HTm
  | .bvar i t => .bvar i t
  | .fvar id' ty' => if id' = id ∧ ty' = ty then .bvar d ty' else .fvar id' ty'
  | .const c tys => .const c tys
  | .app f x => .app (tmAbstract id ty d f) (tmAbstract id ty d x)
  | .abs dom b => .abs dom (tmAbstract id ty (d + 1) b)

/-- Instantiate bound variable `target` with locally-closed `arg` (§1.6 `BETA`). -/
def tmInstBVar (target : Nat) (arg : HTm) : HTm → HTm
  | .bvar i ty =>
      if i = target then arg
      else if target < i then .bvar (i - 1) ty
      else .bvar i ty
  | .fvar id ty => .fvar id ty
  | .const c tys => .const c tys
  | .app f x => .app (tmInstBVar target arg f) (tmInstBVar target arg x)
  | .abs dom b => .abs dom (tmInstBVar (target + 1) arg b)

/-- Simultaneous type-variable substitution on terms (§1.6 `INST_TYPE`). -/
def tmSubstTy (sub : List (Nat × HTy)) : HTm → HTm
  | .bvar i ty => .bvar i (tySubstMap sub ty)
  | .fvar id ty => .fvar id (tySubstMap sub ty)
  | .const c tys => .const c (tys.map (tySubstMap sub))
  | .app f x => .app (tmSubstTy sub f) (tmSubstTy sub x)
  | .abs dom b => .abs (tySubstMap sub dom) (tmSubstTy sub b)

/-- Simultaneous free-variable substitution keyed by `(fvar_id, ty)` (§1.6 `INST_TERM`). -/
def tmSubstFVar (sub : List ((Nat × HTy) × HTm)) : HTm → HTm
  | .bvar i ty => .bvar i ty
  | .fvar id ty => match listLookup (id, ty) sub with | some t => t | none => .fvar id ty
  | .const c tys => .const c tys
  | .app f x => .app (tmSubstFVar sub f) (tmSubstFVar sub x)
  | .abs dom b => .abs dom (tmSubstFVar sub b)

-- Exact §1.2 primitive connective encodings (built solely from `CONST_EQ = 0`)
def htmEq (ty : HTy) (l r : HTm) : HTm :=
  .app (.app (.const CONST_EQ [ty]) l) r

def htmTrue : HTm :=
  htmEq (htyFun htyBool htyBool)
    (.abs htyBool (.bvar 0 htyBool))
    (.abs htyBool (.bvar 0 htyBool))

def htmFalse : HTm :=
  htmEq (htyFun htyBool htyBool)
    (.abs htyBool (.bvar 0 htyBool))
    (.abs htyBool htmTrue)

def htmAnd (p q : HTm) : HTm :=
  let bbb := htyFun htyBool (htyFun htyBool htyBool)
  let bbb_b := htyFun bbb htyBool
  let f := HTm.bvar 0 bbb
  htmEq bbb_b
    (.abs bbb (.app (.app f p) q))
    (.abs bbb (.app (.app f htmTrue) htmTrue))

def htmImp (p q : HTm) : HTm :=
  htmEq htyBool (htmAnd p q) p

def htmNot (p : HTm) : HTm :=
  htmImp p htmFalse

def htmForall (id : Nat) (ty : HTy) (body : HTm) : HTm :=
  htmEq (htyFun ty htyBool)
    (.abs ty (tmAbstract id ty 0 body))
    (.abs ty htmTrue)

def htmExists (id : Nat) (ty : HTy) (body : HTm) (qid : Nat) : HTm :=
  htmForall qid htyBool
    (htmImp (htmForall id ty (htmImp body (.fvar qid htyBool))) (.fvar qid htyBool))

-- Exact §1.3 foundational `0x07` axioms (`HOL_ETA`, `HOL_CHOICE`, `HOL_INFINITY`)
def htmAxEta : HTm :=
  let t0 := HTy.var 0
  let t1 := HTy.var 1
  let fty := htyFun t0 t1
  let f := HTm.fvar 0 fty
  htmEq fty (.abs t0 (.app f (.bvar 0 t0))) f

def htmAxChoice : HTm :=
  let t0 := HTy.var 0
  let pty := htyFun t0 htyBool
  let P := HTm.fvar 0 pty
  let x := HTm.fvar 1 t0
  htmImp (.app P x) (.app P (.app (.const CONST_CHOICE [t0]) P))

def htmAxInfinity : HTm :=
  let indFn := htyFun htyInd htyInd
  let f := HTm.fvar 0 indFn
  let x := HTm.fvar 1 htyInd
  let y := HTm.fvar 2 htyInd
  let inj := htmForall 1 htyInd (htmForall 2 htyInd
    (htmImp (htmEq htyInd (.app f x) (.app f y)) (htmEq htyInd x y)))
  let surj := htmForall 2 htyInd (htmExists 1 htyInd (htmEq htyInd (.app f x) y) 10)
  htmExists 0 indFn (htmAnd inj (htmNot surj)) 11

/-! ## Section 7: Inductive Typing (`tm_has_ty`) and Substitution Preservation (§1.5, §3.3) -/

inductive tm_has_ty (sig : Sig) : List HTy → HTm → HTy → Prop where
  | bvar {env i ty} :
      ty_wf sig ty →
      env[i]? = some ty →
      tm_has_ty sig env (.bvar i ty) ty
  | fvar {env id ty} :
      ty_wf sig ty →
      tm_has_ty sig env (.fvar id ty) ty
  | const {env c tys ar sigTy} :
      sigConstSig sig c = some (ar, sigTy) →
      tys.length = ar →
      (∀ τ ∈ tys, ty_wf sig τ) →
      tm_has_ty sig env (.const c tys) (tySubstList tys sigTy)
  | app {env f x dom cod} :
      tm_has_ty sig env f (htyFun dom cod) →
      tm_has_ty sig env x dom →
      tm_has_ty sig env (.app f x) cod
  | abs {env dom body cod} :
      ty_wf sig dom →
      tm_has_ty sig (dom :: env) body cod →
      tm_has_ty sig env (.abs dom body) (htyFun dom cod)

/-- Computable deterministic type inference matching `tm_has_ty` 1-to-1. -/
def inferTy (sig : Sig) (env : List HTy) : HTm → Option HTy
  | .bvar i ty =>
      if tyWfBool sig ty && (env[i]? == some ty) then some ty else none
  | .fvar _ ty =>
      if tyWfBool sig ty then some ty else none
  | .const c tys =>
      match sigConstSig sig c with
      | some (ar, sigTy) =>
          if decide (tys.length = ar) && tys.all (tyWfBool sig) then
            some (tySubstList tys sigTy)
          else none
      | none => none
  | .app f x =>
      match inferTy sig env f, inferTy sig env x with
      | some (.app 1 [dom, cod]), some tx =>
          if tx == dom then some cod else none
      | _, _ => none
  | .abs dom body =>
      if tyWfBool sig dom then
        match inferTy sig (dom :: env) body with
        | some cod => some (htyFun dom cod)
        | none => none
      else none

theorem inferTy_of_tm_has_ty {sig : Sig} {env : List HTy} {t : HTm} {ty : HTy}
    (h : tm_has_ty sig env t ty) : inferTy sig env t = some ty := by
  induction h with
  | bvar hwf hget =>
    have hwb := (tyWfBool_iff_ty_wf sig _).mpr hwf
    simp [inferTy, hwb, hget]
  | fvar hwf =>
    have hwb := (tyWfBool_iff_ty_wf sig _).mpr hwf
    simp [inferTy, hwb]
  | @const _ _ tys _ _ hcs hlen hall =>
    have hallb : tys.all (tyWfBool sig) = true := by
      rw [List.all_eq_true]
      intro τ hτ
      exact (tyWfBool_iff_ty_wf sig τ).mpr (hall τ hτ)
    simp [inferTy, hcs, hlen, hallb]
  | app _ _ ihf ihx =>
    simp [inferTy, htyFun, TY_FUN] at ihf ⊢
    rw [ihf, ihx]
    simp
  | abs hwf _ ihb =>
    have hwb := (tyWfBool_iff_ty_wf sig _).mpr hwf
    simp [inferTy, hwb, ihb]

theorem tm_has_ty_of_inferTy {sig : Sig} :
    ∀ {env : List HTy} {t : HTm} {ty : HTy},
      inferTy sig env t = some ty → tm_has_ty sig env t ty := by
  intro env t
  induction t generalizing env with
  | bvar i ty' =>
    intro ty h
    simp only [inferTy] at h
    split at h
    · next hcond =>
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact .bvar ((tyWfBool_iff_ty_wf sig ty').mp hcond.1) hcond.2
    · cases h
  | fvar id ty' =>
    intro ty h
    simp only [inferTy] at h
    split at h
    · next hcond =>
      cases h
      exact .fvar ((tyWfBool_iff_ty_wf sig ty').mp hcond)
    · cases h
  | const c tys =>
    intro ty h
    simp only [inferTy] at h
    cases hcs : sigConstSig sig c with
    | none => simp [hcs] at h
    | some p =>
      cases p with
      | mk ar sigTy =>
        simp only [hcs] at h
        split at h
        · next hcond =>
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
          exact .const hcs hcond.1 (fun τ hτ => (tyWfBool_iff_ty_wf sig τ).mp (hcond.2 τ hτ))
        · cases h
  | app f x ihf ihx =>
    intro ty h
    simp only [inferTy] at h
    cases hf : inferTy sig env f with
    | none => simp [hf] at h
    | some tf =>
      cases hx : inferTy sig env x with
      | none => simp [hf, hx] at h
      | some tx =>
        simp only [hf, hx] at h
        cases tf with
        | var _ => simp at h
        | app ctor args =>
          match ctor, args with
          | 1, [dom, cod] =>
            simp only at h
            split at h
            · next htx =>
              cases h
              simp only [beq_iff_eq] at htx
              subst htx
              exact .app (ihf hf) (ihx hx)
            · cases h
          | 0, _ | _ + 2, _ | 1, [] | 1, [_] | 1, _ :: _ :: _ :: _ => simp at h
  | abs dom body ihb =>
    intro ty h
    simp only [inferTy] at h
    split at h
    · next hdom =>
      cases hb : inferTy sig (dom :: env) body with
      | none => simp [hb] at h
      | some cod =>
        simp only [hb] at h
        cases h
        exact .abs ((tyWfBool_iff_ty_wf sig dom).mp hdom) (ihb hb)
    · cases h

theorem inferTy_iff_tm_has_ty (sig : Sig) (env : List HTy) (t : HTm) (ty : HTy) :
    inferTy sig env t = some ty ↔ tm_has_ty sig env t ty :=
  ⟨tm_has_ty_of_inferTy, inferTy_of_tm_has_ty⟩

theorem tm_has_ty_unique {sig : Sig} {env : List HTy} {t : HTm} {ty1 ty2 : HTy}
    (h1 : tm_has_ty sig env t ty1) (h2 : tm_has_ty sig env t ty2) : ty1 = ty2 := by
  have hi1 := inferTy_of_tm_has_ty h1
  have hi2 := inferTy_of_tm_has_ty h2
  rw [hi1] at hi2
  cases hi2
  rfl

theorem tm_has_ty_ty_wf {sig : Sig} (hsig : sig_wf sig) {env : List HTy} {t : HTm} {ty : HTy}
    (h : tm_has_ty sig env t ty) : ty_wf sig ty := by
  induction h with
  | bvar hwf _ => exact hwf
  | fvar hwf => exact hwf
  | const hcs _ hall =>
    have ⟨hst, _⟩ := sigConstSig_wf hsig hcs
    exact ty_wf_tySubstList hall hst
  | app _ _ ihf _ =>
    exact (ty_wf_fun_inv ihf).2
  | abs hdom _ ihb =>
    exact ty_wf_fun sig hdom ihb

theorem sig_extends_tm_has_ty {sig sig' : Sig} (hext : sig_extends sig sig')
    {env : List HTy} {t : HTm} {ty : HTy}
    (h : tm_has_ty sig env t ty) : tm_has_ty sig' env t ty := by
  induction h with
  | bvar hwf hget => exact .bvar (sig_extends_ty_wf hext hwf) hget
  | fvar hwf => exact .fvar (sig_extends_ty_wf hext hwf)
  | const hcs hlen hall =>
    exact .const (sig_extends_constSig hext hcs) hlen (fun τ hτ => sig_extends_ty_wf hext (hall τ hτ))
  | app _ _ ihf ihx => exact .app ihf ihx
  | abs hdom _ ihb => exact .abs (sig_extends_ty_wf hext hdom) ihb

theorem tm_has_ty_eq_intro {sig : Sig} {env : List HTy} {ty : HTy} {l r : HTm}
    (hwf : ty_wf sig ty) (hl : tm_has_ty sig env l ty) (hr : tm_has_ty sig env r ty) :
    tm_has_ty sig env (htmEq ty l r) htyBool := by
  have hceq : tm_has_ty sig env (.const CONST_EQ [ty]) (htyFun ty (htyFun ty htyBool)) := by
    have hc : sigConstSig sig CONST_EQ = some (1, htyFun (.var 0) (htyFun (.var 0) htyBool)) := by
      simp [sigConstSig, CONST_EQ]
    have h0 := tm_has_ty.const (env := env) (tys := [ty]) hc rfl (fun τ hτ => by
      cases hτ with
      | head => exact hwf
      | tail _ h2 => cases h2)
    simpa [htyFun, htyBool] using h0
  exact .app (.app hceq hl) hr

theorem tm_has_ty_eq_inv {sig : Sig} {env : List HTy} {ty : HTy} {l r : HTm}
    (h : tm_has_ty sig env (htmEq ty l r) htyBool) :
    ty_wf sig ty ∧ tm_has_ty sig env l ty ∧ tm_has_ty sig env r ty := by
  have hi := inferTy_of_tm_has_ty h
  unfold htmEq at hi
  simp only [inferTy, sigConstSig, CONST_EQ, ite_true, List.length_cons, List.length_nil,
    decide_true, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true] at hi
  cases hwb : tyWfBool sig ty with
  | false => simp [hwb] at hi
  | true =>
    simp only [hwb, ite_true, htyFun, htyBool, TY_FUN, TY_BOOL,
      tySubstList_app, tySubstList_var, List.map_cons, List.map_nil,
      List.getElem?_cons_zero] at hi
    cases hl : inferTy sig env l with
    | none => simp [hl] at hi
    | some tl =>
      simp only [hl] at hi
      by_cases htl : tl = ty
      · rw [htl] at hl hi
        simp only [beq_self_eq_true, ite_true] at hi
        cases hr : inferTy sig env r with
        | none => simp [hr] at hi
        | some tr =>
          simp only [hr] at hi
          by_cases htr : tr = ty
          · rw [htr] at hr
            exact ⟨(tyWfBool_iff_ty_wf sig ty).mp hwb,
                   tm_has_ty_of_inferTy hl,
                   tm_has_ty_of_inferTy hr⟩
          · have hbeq : (tr == ty) = false := beq_false_of_ne htr
            simp [hbeq] at hi
      · have hbeq : (tl == ty) = false := beq_false_of_ne htl
        simp [hbeq] at hi

theorem tm_has_ty_weaken {sig : Sig} {env ext : List HTy} {t : HTm} {ty : HTy}
    (h : tm_has_ty sig env t ty) : tm_has_ty sig (env ++ ext) t ty := by
  induction h with
  | @bvar env i ty hwf hget =>
    have hlt : i < env.length := by
      cases Nat.lt_or_ge i env.length with
      | inl h => exact h
      | inr h =>
        rw [List.getElem?_eq_none h] at hget
        cases hget
    exact .bvar hwf (by rw [List.getElem?_append_left hlt]; exact hget)
  | fvar hwf => exact .fvar hwf
  | const hcs hlen hall => exact .const hcs hlen hall
  | app _ _ ihf ihx => exact .app ihf ihx
  | abs hdom _ ihb => exact .abs hdom ihb

theorem tm_has_ty_abstract {sig : Sig} {id : Nat} {τ : HTy} (hτ : ty_wf sig τ)
    {env : List HTy} {t : HTm} {ty : HTy}
    (h : tm_has_ty sig env t ty) :
    tm_has_ty sig (env ++ [τ]) (tmAbstract id τ env.length t) ty := by
  induction h with
  | @bvar env i ty hwf hget =>
    have hlt : i < env.length := by
      cases Nat.lt_or_ge i env.length with
      | inl h => exact h
      | inr h =>
        rw [List.getElem?_eq_none h] at hget
        cases hget
    exact .bvar hwf (by rw [List.getElem?_append_left hlt]; exact hget)
  | @fvar env id' ty' hwf =>
    simp only [tmAbstract]
    split
    · next hcond =>
      obtain ⟨_, hty⟩ := hcond
      subst hty
      refine .bvar hwf ?_
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp
    · exact .fvar hwf
  | const hcs hlen hall => exact .const hcs hlen hall
  | app _ _ ihf ihx => exact .app ihf ihx
  | @abs env dom body cod hdom _ ihb =>
    exact .abs hdom (by simpa [List.cons_append] using ihb)

theorem tm_has_ty_instBVar {sig : Sig} {τ : HTy} {arg : HTm} (harg : tm_has_ty sig [] arg τ)
    {env1 env2 : List HTy} {t : HTm} {ty : HTy}
    (h : tm_has_ty sig (env1 ++ τ :: env2) t ty) :
    tm_has_ty sig (env1 ++ env2) (tmInstBVar env1.length arg t) ty := by
  generalize henv : env1 ++ τ :: env2 = env at h
  induction h generalizing env1 with
  | @bvar env i ty hwf hget =>
    subst henv
    simp only [tmInstBVar]
    split
    · next hi =>
      subst hi
      rw [List.getElem?_append_right (Nat.le_refl _)] at hget
      simp at hget
      subst hget
      simpa using tm_has_ty_weaken (ext := env1 ++ env2) harg
    · next hne =>
      split
      · next hlt =>
        refine .bvar hwf ?_
        have hle1 : env1.length ≤ i - 1 := by omega
        have hle2 : env1.length ≤ i := by omega
        rw [List.getElem?_append_right hle2] at hget
        have hsub : i - env1.length = (i - 1 - env1.length) + 1 := by omega
        rw [hsub] at hget
        simp only [List.getElem?_cons_succ] at hget
        rw [List.getElem?_append_right hle1]
        exact hget
      · next hnlt =>
        have hlt : i < env1.length := by omega
        rw [List.getElem?_append_left hlt] at hget
        exact .bvar hwf (by rw [List.getElem?_append_left hlt]; exact hget)
  | fvar hwf => exact .fvar hwf
  | const hcs hlen hall => exact .const hcs hlen hall
  | app _ _ ihf ihx => exact .app (ihf henv) (ihx henv)
  | @abs env dom body cod hdom _ ihb =>
    subst henv
    exact .abs hdom (by
      have h' := ihb (env1 := dom :: env1) rfl
      simpa [List.cons_append] using h')

theorem tm_has_ty_substTy {sig : Sig} (hsig : sig_wf sig) {sub : List (Nat × HTy)}
    (hsub : ∀ e ∈ sub, ty_wf sig e.2)
    {env : List HTy} {t : HTm} {ty : HTy}
    (h : tm_has_ty sig env t ty) :
    tm_has_ty sig (env.map (tySubstMap sub)) (tmSubstTy sub t) (tySubstMap sub ty) := by
  induction h with
  | @bvar env i ty hwf hget =>
    exact .bvar (ty_wf_tySubstMap hsub hwf) (by rw [List.getElem?_map, hget]; rfl)
  | fvar hwf =>
    exact .fvar (ty_wf_tySubstMap hsub hwf)
  | @const env c tys ar sigTy hcs hlen hall =>
    have ⟨_, hmax⟩ := sigConstSig_wf hsig hcs
    rw [← hlen] at hmax
    rw [tySubstMap_tySubstList sub tys hmax]
    refine .const hcs (by simpa using hlen) ?_
    intro τ hτ
    rw [List.mem_map] at hτ
    obtain ⟨σ, hσ, rfl⟩ := hτ
    exact ty_wf_tySubstMap hsub (hall σ hσ)
  | app _ _ ihf ihx =>
    simp only [tySubstMap_fun] at ihf
    exact .app ihf ihx
  | abs hdom _ ihb =>
    simp only [tySubstMap_fun]
    exact .abs (ty_wf_tySubstMap hsub hdom) (by simpa using ihb)

theorem tm_has_ty_substFVar {sig : Sig} {sub : List ((Nat × HTy) × HTm)}
    (hsub : ∀ e ∈ sub, tm_has_ty sig [] e.2 e.1.2)
    {env : List HTy} {t : HTm} {ty : HTy}
    (h : tm_has_ty sig env t ty) :
    tm_has_ty sig env (tmSubstFVar sub t) ty := by
  induction h with
  | bvar hwf hget => exact .bvar hwf hget
  | @fvar env id ty hwf =>
    simp only [tmSubstFVar]
    cases hlu : listLookup (id, ty) sub with
    | none => exact .fvar hwf
    | some u =>
      have hu := hsub ((id, ty), u) (listLookup_mem hlu)
      simpa using tm_has_ty_weaken (ext := env) hu
  | const hcs hlen hall => exact .const hcs hlen hall
  | app _ _ ihf ihx => exact .app ihf ihx
  | abs hdom _ ihb => exact .abs hdom ihb

-- Typing of derived connectives & the 3 foundational 0x07 axioms
theorem tm_has_ty_true (sig : Sig) (env : List HTy) :
    tm_has_ty sig env htmTrue htyBool := by
  have hb := ty_wf_bool sig
  have hid : tm_has_ty sig env (.abs htyBool (.bvar 0 htyBool)) (htyFun htyBool htyBool) :=
    .abs hb (.bvar hb rfl)
  exact tm_has_ty_eq_intro (ty_wf_fun sig hb hb) hid hid

theorem tm_has_ty_false (sig : Sig) (env : List HTy) :
    tm_has_ty sig env htmFalse htyBool := by
  have hb := ty_wf_bool sig
  exact tm_has_ty_eq_intro (ty_wf_fun sig hb hb)
    (.abs hb (.bvar hb rfl))
    (.abs hb (tm_has_ty_true sig (htyBool :: env)))

theorem tm_has_ty_and {sig : Sig} {p q : HTm}
    (hp : tm_has_ty sig [] p htyBool) (hq : tm_has_ty sig [] q htyBool) :
    tm_has_ty sig [] (htmAnd p q) htyBool := by
  have hb := ty_wf_bool sig
  have hbb := ty_wf_fun sig hb hb
  have hbbb := ty_wf_fun sig hb hbb
  have hbbb_b := ty_wf_fun sig hbbb hb
  let bbb := htyFun htyBool (htyFun htyBool htyBool)
  have hf : tm_has_ty sig [bbb] (.bvar 0 bbb) bbb := .bvar hbbb rfl
  have hp' : tm_has_ty sig [bbb] p htyBool := by simpa using tm_has_ty_weaken (ext := [bbb]) hp
  have hq' : tm_has_ty sig [bbb] q htyBool := by simpa using tm_has_ty_weaken (ext := [bbb]) hq
  have ht' : tm_has_ty sig [bbb] htmTrue htyBool := tm_has_ty_true sig [bbb]
  exact tm_has_ty_eq_intro hbbb_b
    (.abs hbbb (.app (.app hf hp') hq'))
    (.abs hbbb (.app (.app hf ht') ht'))

theorem tm_has_ty_imp {sig : Sig} {p q : HTm}
    (hp : tm_has_ty sig [] p htyBool) (hq : tm_has_ty sig [] q htyBool) :
    tm_has_ty sig [] (htmImp p q) htyBool :=
  tm_has_ty_eq_intro (ty_wf_bool sig) (tm_has_ty_and hp hq) hp

theorem tm_has_ty_not {sig : Sig} {p : HTm}
    (hp : tm_has_ty sig [] p htyBool) :
    tm_has_ty sig [] (htmNot p) htyBool :=
  tm_has_ty_imp hp (tm_has_ty_false sig [])

theorem tm_has_ty_forall {sig : Sig} {id : Nat} {ty : HTy} {body : HTm}
    (hty : ty_wf sig ty) (hbody : tm_has_ty sig [] body htyBool) :
    tm_has_ty sig [] (htmForall id ty body) htyBool := by
  have hb := ty_wf_bool sig
  have habs : tm_has_ty sig [ty] (tmAbstract id ty 0 body) htyBool :=
    tm_has_ty_abstract hty hbody
  exact tm_has_ty_eq_intro (ty_wf_fun sig hty hb)
    (.abs hty habs)
    (.abs hty (tm_has_ty_true sig [ty]))

theorem tm_has_ty_exists {sig : Sig} {id qid : Nat} {ty : HTy} {body : HTm}
    (hty : ty_wf sig ty) (hbody : tm_has_ty sig [] body htyBool) :
    tm_has_ty sig [] (htmExists id ty body qid) htyBool := by
  have hb := ty_wf_bool sig
  have hq : tm_has_ty sig [] (.fvar qid htyBool) htyBool := .fvar hb
  exact tm_has_ty_forall hb (tm_has_ty_imp (tm_has_ty_forall hty (tm_has_ty_imp hbody hq)) hq)

theorem tm_has_ty_ax_eta (sig : Sig) : tm_has_ty sig [] htmAxEta htyBool := by
  have hfty : ty_wf sig (htyFun (.var 0) (.var 1)) := ty_wf_fun sig trivial trivial
  have hf0 : tm_has_ty sig [] (.fvar 0 (htyFun (.var 0) (.var 1))) (htyFun (.var 0) (.var 1)) :=
    .fvar hfty
  have hf1 : tm_has_ty sig [.var 0] (.fvar 0 (htyFun (.var 0) (.var 1))) (htyFun (.var 0) (.var 1)) :=
    .fvar hfty
  have hx : tm_has_ty sig [.var 0] (.bvar 0 (.var 0)) (.var 0) := .bvar trivial rfl
  exact tm_has_ty_eq_intro hfty (.abs trivial (.app hf1 hx)) hf0

theorem tm_has_ty_ax_choice (sig : Sig) : tm_has_ty sig [] htmAxChoice htyBool := by
  have hb := ty_wf_bool sig
  have hpty : ty_wf sig (htyFun (.var 0) htyBool) := ty_wf_fun sig trivial hb
  have hP : tm_has_ty sig [] (.fvar 0 (htyFun (.var 0) htyBool)) (htyFun (.var 0) htyBool) :=
    .fvar hpty
  have hx : tm_has_ty sig [] (.fvar 1 (.var 0)) (.var 0) := .fvar trivial
  have hch : tm_has_ty sig [] (.const CONST_CHOICE [.var 0])
      (htyFun (htyFun (.var 0) htyBool) (.var 0)) := by
    have hc : sigConstSig sig CONST_CHOICE = some (1, htyFun (htyFun (.var 0) htyBool) (.var 0)) := by
      simp [sigConstSig, CONST_EQ, CONST_CHOICE]
    have h0 := tm_has_ty.const (env := []) (tys := [.var 0]) hc rfl (fun τ hτ => by
      cases hτ with
      | head => trivial
      | tail _ h2 => cases h2)
    simpa [htyFun, htyBool] using h0
  exact tm_has_ty_imp (.app hP hx) (.app hP (.app hch hP))

theorem tm_has_ty_ax_infinity (sig : Sig) : tm_has_ty sig [] htmAxInfinity htyBool := by
  have hi := ty_wf_ind sig
  have hfn := ty_wf_fun sig hi hi
  have hf : tm_has_ty sig [] (.fvar 0 (htyFun htyInd htyInd)) (htyFun htyInd htyInd) := .fvar hfn
  have hx : tm_has_ty sig [] (.fvar 1 htyInd) htyInd := .fvar hi
  have hy : tm_has_ty sig [] (.fvar 2 htyInd) htyInd := .fvar hi
  have hinj : tm_has_ty sig [] (htmForall 1 htyInd (htmForall 2 htyInd
      (htmImp (htmEq htyInd (.app (.fvar 0 (htyFun htyInd htyInd)) (.fvar 1 htyInd))
                            (.app (.fvar 0 (htyFun htyInd htyInd)) (.fvar 2 htyInd)))
              (htmEq htyInd (.fvar 1 htyInd) (.fvar 2 htyInd))))) htyBool :=
    tm_has_ty_forall hi (tm_has_ty_forall hi
      (tm_has_ty_imp (tm_has_ty_eq_intro hi (.app hf hx) (.app hf hy))
                     (tm_has_ty_eq_intro hi hx hy)))
  have hsurj : tm_has_ty sig [] (htmForall 2 htyInd
      (htmExists 1 htyInd (htmEq htyInd (.app (.fvar 0 (htyFun htyInd htyInd)) (.fvar 1 htyInd))
                                        (.fvar 2 htyInd)) 10)) htyBool :=
    tm_has_ty_forall hi (tm_has_ty_exists hi (tm_has_ty_eq_intro hi (.app hf hx) hy))
  exact tm_has_ty_exists hfn (tm_has_ty_and hinj (tm_has_ty_not hsurj))

/-! ## Section 8: Exact 14-Clause Inductive `HolDerivable` & `Prov_HOLW` (§3.3) -/

/-- Exact 14-clause inductive HOL-W derivability predicate (§3.3, matching
    `archive/theories/src/prov_holw_v2.rs`):
    10 HOL-W primitive rules (ops 0–9) + 3 foundational `0x07` axioms
    (`HOL_ETA`, `HOL_CHOICE`, `HOL_INFINITY`) + `REF_CTX`.
    Contains ZERO `DefConst` / `DefType` clauses. -/
inductive HolDerivable (sig : Sig) (ctx : List HTm) : List HTm → HTm → Prop where
  /-- Clause 1: REFL -/
  | refl {t ty} :
      tm_has_ty sig [] t ty →
      HolDerivable sig ctx [] (htmEq ty t t)
  /-- Clause 2: TRANS -/
  | trans {g1 g2 ty t1 t2 t3} :
      HolDerivable sig ctx g1 (htmEq ty t1 t2) →
      HolDerivable sig ctx g2 (htmEq ty t2 t3) →
      HolDerivable sig ctx (g1 ++ g2) (htmEq ty t1 t3)
  /-- Clause 3: MK_COMB -/
  | mk_comb {g1 g2 ty1 ty2 f1 f2 x1 x2} :
      HolDerivable sig ctx g1 (htmEq (htyFun ty1 ty2) f1 f2) →
      HolDerivable sig ctx g2 (htmEq ty1 x1 x2) →
      HolDerivable sig ctx (g1 ++ g2) (htmEq ty2 (.app f1 x1) (.app f2 x2))
  /-- Clause 4: ABS -/
  | abs {g1 id ty1 ty2 t1 t2} :
      ty_wf sig ty1 →
      HolDerivable sig ctx g1 (htmEq ty2 t1 t2) →
      (∀ h ∈ g1, tmFreeIn id ty1 h = false) →
      HolDerivable sig ctx g1
        (htmEq (htyFun ty1 ty2)
          (.abs ty1 (tmAbstract id ty1 0 t1))
          (.abs ty1 (tmAbstract id ty1 0 t2)))
  /-- Clause 5: BETA -/
  | beta {ty1 ty2 body arg} :
      tm_has_ty sig [ty1] body ty2 →
      tm_has_ty sig [] arg ty1 →
      HolDerivable sig ctx []
        (htmEq ty2 (.app (.abs ty1 body) arg) (tmInstBVar 0 arg body))
  /-- Clause 6: ASSUME -/
  | assume {p} :
      tm_has_ty sig [] p htyBool →
      HolDerivable sig ctx [p] p
  /-- Clause 7: EQ_MP -/
  | eq_mp {g1 g2 p q} :
      HolDerivable sig ctx g1 (htmEq htyBool p q) →
      HolDerivable sig ctx g2 p →
      HolDerivable sig ctx (g1 ++ g2) q
  /-- Clause 8: DEDUCT_ANTISYM -/
  | deduct_antisym {g1 g2 p q} :
      HolDerivable sig ctx g1 p →
      HolDerivable sig ctx g2 q →
      HolDerivable sig ctx (filterNeq q g1 ++ filterNeq p g2) (htmEq htyBool p q)
  /-- Clause 9: INST_TYPE -/
  | inst_type {g1 t1 tsub} :
      listNodup (tsub.map Prod.fst) →
      (∀ e ∈ tsub, ty_wf sig e.2) →
      HolDerivable sig ctx g1 t1 →
      HolDerivable sig ctx (g1.map (tmSubstTy tsub)) (tmSubstTy tsub t1)
  /-- Clause 10: INST_TERM -/
  | inst_term {g1 t1 fsub} :
      listNodup (fsub.map Prod.fst) →
      (∀ e ∈ fsub, tm_has_ty sig [] e.2 e.1.2) →
      HolDerivable sig ctx g1 t1 →
      HolDerivable sig ctx (g1.map (tmSubstFVar fsub)) (tmSubstFVar fsub t1)
  /-- Clause 11: HOL_ETA (foundational axiom 0x01) -/
  | hol_eta :
      HolDerivable sig ctx [] htmAxEta
  /-- Clause 12: HOL_CHOICE (foundational axiom 0x02) -/
  | hol_choice :
      HolDerivable sig ctx [] htmAxChoice
  /-- Clause 13: HOL_INFINITY (foundational axiom 0x04) -/
  | hol_infinity :
      HolDerivable sig ctx [] htmAxInfinity
  /-- Clause 14: REF_CTX -/
  | ref_ctx {t} :
      t ∈ ctx →
      tm_has_ty sig [] t htyBool →
      HolDerivable sig ctx [] t

/-- Exact §3.3 `Prov_HOLW(pkg)` predicate (mirroring `C_PROV_HOLW_V2` in `prov_holw_v2.rs`). -/
def Prov_HOLW (pkg : List UInt8) : Prop :=
  ∃ sig ctx concl sig',
    encode_pkg sig ctx concl = pkg ∧
    pkg_wf sig ctx concl ∧
    sig_extends sig sig' ∧
    (∀ a ∈ ctx, tm_has_ty sig [] a htyBool) ∧
    tm_has_ty sig [] concl htyBool ∧
    HolDerivable sig' ctx [] concl

/-- Type preservation across all 14 clauses of `HolDerivable`. -/
theorem hol_derivable_wf {sig : Sig} (hsig : sig_wf sig) {ctx hyps : List HTm} {concl : HTm}
    (hd : HolDerivable sig ctx hyps concl) :
    (∀ h ∈ hyps, tm_has_ty sig [] h htyBool) ∧ tm_has_ty sig [] concl htyBool := by
  induction hd with
  | refl ht =>
    exact ⟨(fun _ hm => by cases hm), tm_has_ty_eq_intro (tm_has_ty_ty_wf hsig ht) ht ht⟩
  | trans _ _ ih1 ih2 =>
    have ⟨htywf, ht1, _⟩ := tm_has_ty_eq_inv ih1.2
    have ⟨_, _, ht3⟩ := tm_has_ty_eq_inv ih2.2
    refine ⟨?_, tm_has_ty_eq_intro htywf ht1 ht3⟩
    intro h hm
    rw [List.mem_append] at hm
    cases hm with
    | inl h1 => exact ih1.1 h h1
    | inr h2 => exact ih2.1 h h2
  | mk_comb _ _ ih1 ih2 =>
    have ⟨hfunwf, hf1, hf2⟩ := tm_has_ty_eq_inv ih1.2
    have ⟨_, hx1, hx2⟩ := tm_has_ty_eq_inv ih2.2
    have hcodwf := (ty_wf_fun_inv hfunwf).2
    refine ⟨?_, tm_has_ty_eq_intro hcodwf (.app hf1 hx1) (.app hf2 hx2)⟩
    intro h hm
    rw [List.mem_append] at hm
    cases hm with
    | inl h1 => exact ih1.1 h h1
    | inr h2 => exact ih2.1 h h2
  | abs hty1 _ _ ih =>
    have ⟨hty2, ht1, ht2⟩ := tm_has_ty_eq_inv ih.2
    exact ⟨ih.1, tm_has_ty_eq_intro (ty_wf_fun sig hty1 hty2)
      (.abs hty1 (tm_has_ty_abstract hty1 ht1))
      (.abs hty1 (tm_has_ty_abstract hty1 ht2))⟩
  | beta hbody harg =>
    have hty1 := tm_has_ty_ty_wf hsig harg
    have hty2 := tm_has_ty_ty_wf hsig hbody
    have hlhs : tm_has_ty sig [] (.app (.abs _ _) _) _ := .app (.abs hty1 hbody) harg
    have hrhs : tm_has_ty sig [] (tmInstBVar 0 _ _) _ :=
      tm_has_ty_instBVar (env1 := []) (env2 := []) harg hbody
    exact ⟨(fun _ hm => by cases hm), tm_has_ty_eq_intro hty2 hlhs hrhs⟩
  | assume hp =>
    refine ⟨?_, hp⟩
    intro h hm
    cases hm with
    | head => exact hp
    | tail _ h2 => cases h2
  | eq_mp _ _ ih1 ih2 =>
    have ⟨_, _, hq⟩ := tm_has_ty_eq_inv ih1.2
    refine ⟨?_, hq⟩
    intro h hm
    rw [List.mem_append] at hm
    cases hm with
    | inl h1 => exact ih1.1 h h1
    | inr h2 => exact ih2.1 h h2
  | deduct_antisym _ _ ih1 ih2 =>
    refine ⟨?_, tm_has_ty_eq_intro (ty_wf_bool sig) ih1.2 ih2.2⟩
    intro h hm
    rw [List.mem_append] at hm
    cases hm with
    | inl h1 => exact ih1.1 h (mem_filterNeq.mp h1).1
    | inr h2 => exact ih2.1 h (mem_filterNeq.mp h2).1
  | inst_type _ hwf _ ih =>
    refine ⟨?_, ?_⟩
    · intro h hm
      rw [List.mem_map] at hm
      obtain ⟨h0, hh0, rfl⟩ := hm
      simpa using tm_has_ty_substTy hsig hwf (ih.1 h0 hh0)
    · simpa using tm_has_ty_substTy hsig hwf ih.2
  | inst_term _ hwf _ ih =>
    refine ⟨?_, tm_has_ty_substFVar hwf ih.2⟩
    intro h hm
    rw [List.mem_map] at hm
    obtain ⟨h0, hh0, rfl⟩ := hm
    exact tm_has_ty_substFVar hwf (ih.1 h0 hh0)
  | hol_eta =>
    exact ⟨(fun _ hm => by cases hm), tm_has_ty_ax_eta sig⟩
  | hol_choice =>
    exact ⟨(fun _ hm => by cases hm), tm_has_ty_ax_choice sig⟩
  | hol_infinity =>
    exact ⟨(fun _ hm => by cases hm), tm_has_ty_ax_infinity sig⟩
  | ref_ctx _ ht =>
    exact ⟨(fun _ hm => by cases hm), ht⟩

/-! ## Section 9: Standard HOL-W Model Semantics (`Model`, `valid_model`, `satisfies`) -/

/-- A nonempty semantic domain in `Type 0`. -/
structure SemTy where
  Carrier : Type
  inhabited : Nonempty Carrier

def semBool : SemTy := ⟨Bool, ⟨false⟩⟩
def semUnit : SemTy := ⟨Unit, ⟨()⟩⟩

noncomputable def semFun (a b : SemTy) : SemTy :=
  ⟨a.Carrier → b.Carrier, ⟨fun _ => Classical.choice b.inhabited⟩⟩

def tyArgsEnv (args : List SemTy) : Nat → SemTy :=
  fun v => match args[v]? with
    | some T => T
    | none => semBool

/-- Standard set-theoretic HOL-W model:
    - `indTy` is any Dedekind-infinite nonempty type (witnessed by `indInf`)
    - `tyCtor` interprets non-built-in type constructors into nonempty types
    - `constVal` interprets non-built-in polymorphic constants -/
structure Model where
  indTy : SemTy
  indInf : ∃ f : indTy.Carrier → indTy.Carrier,
    (∀ x y, f x = f y → x = y) ∧ ¬ (∀ y, ∃ x, f x = y)
  tyCtor : Nat → List SemTy → SemTy
  constVal : Nat → List SemTy → Σ T : SemTy, T.Carrier

/-- Semantic type constructor application (handles built-in `0, 1, 2` uniformly). -/
noncomputable def evalTyApp (M : Model) (c : Nat) : List SemTy → SemTy
  | [] => if c = TY_BOOL then semBool else if c = TY_IND then M.indTy else M.tyCtor c []
  | [a, b] => if c = TY_FUN then semFun a b else M.tyCtor c [a, b]
  | ds => M.tyCtor c ds

/-- Type denotation in `M` under type-variable assignment `ρ`. -/
noncomputable def evalTy (M : Model) (ρ : Nat → SemTy) : HTy → SemTy
  | .var v => ρ v
  | .app c args => evalTyApp M c (evalTyList M ρ args)
where
  evalTyList (M : Model) (ρ : Nat → SemTy) : List HTy → List SemTy
    | [] => []
    | a :: as => evalTy M ρ a :: evalTyList M ρ as

theorem evalTyList_eq_map (M : Model) (ρ : Nat → SemTy) (args : List HTy) :
    evalTy.evalTyList M ρ args = args.map (evalTy M ρ) := by
  induction args with
  | nil => rfl
  | cons x xs ih => simp [evalTy.evalTyList, ih]

@[simp] theorem evalTy_var (M : Model) (ρ : Nat → SemTy) (v : Nat) :
    evalTy M ρ (.var v) = ρ v := rfl

theorem evalTy_app (M : Model) (ρ : Nat → SemTy) (c : Nat) (args : List HTy) :
    evalTy M ρ (.app c args) = evalTyApp M c (args.map (evalTy M ρ)) := by
  simp [evalTy, evalTyList_eq_map]

@[simp] theorem evalTy_bool (M : Model) (ρ : Nat → SemTy) :
    evalTy M ρ htyBool = semBool := rfl

@[simp] theorem evalTy_fun (M : Model) (ρ : Nat → SemTy) (a b : HTy) :
    evalTy M ρ (htyFun a b) = semFun (evalTy M ρ a) (evalTy M ρ b) := rfl

@[simp] theorem evalTy_ind (M : Model) (ρ : Nat → SemTy) :
    evalTy M ρ htyInd = M.indTy := rfl

/-- `valid_model M sig`: `sig` is well-formed and every non-built-in constant in `sig`
    has a polymorphic semantic value inhabiting its signature type. -/
def valid_model (M : Model) (sig : Sig) : Prop :=
  sig_wf sig ∧
  ∀ c ar sigTy,
    c > 1 →
    sigConstSig sig c = some (ar, sigTy) →
    ∀ args : List SemTy, args.length = ar →
      (M.constVal c args).1 = evalTy M (tyArgsEnv args) sigTy

theorem evalTy_substMap (M : Model) (ρ : Nat → SemTy) (sub : List (Nat × HTy)) :
    ∀ t : HTy, evalTy M ρ (tySubstMap sub t) =
      evalTy M (fun v => evalTy M ρ (tySubstMap sub (.var v))) t := by
  intro t
  induction t using HTy.ind with
  | hvar v => rfl
  | happ c args ih =>
    rw [tySubstMap_app, evalTy_app, evalTy_app, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact ih a ha

theorem evalTy_substList (M : Model) (ρ : Nat → SemTy) (ts : List HTy) :
    ∀ {t : HTy}, tyMaxVarLt ts.length t →
      evalTy M ρ (tySubstList ts t) = evalTy M (tyArgsEnv (ts.map (evalTy M ρ))) t := by
  intro t
  induction t using HTy.ind with
  | hvar v =>
    intro hv
    simp only [tyMaxVarLt_var] at hv
    simp only [tySubstList_var, evalTy_var, tyArgsEnv, List.getElem?_map,
      List.getElem?_eq_getElem hv, Option.map_some]
  | happ c args ih =>
    intro hmax
    simp only [tyMaxVarLt_app] at hmax
    rw [tySubstList_app, evalTy_app, evalTy_app, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact ih a ha (hmax a ha)

/-- Classical boolean equality on any semantic domain `T`. -/
noncomputable def semEq (T : SemTy) : T.Carrier → T.Carrier → Bool :=
  fun x y => @decide (x = y) (Classical.propDecidable _)

theorem semEq_eq_true (T : SemTy) (x y : T.Carrier) :
    semEq T x y = true ↔ x = y := by
  simp [semEq]

/-- Classical Hilbert ε-choice operator on any nonempty semantic domain `T`. -/
noncomputable def semChoice (T : SemTy) : (T.Carrier → Bool) → T.Carrier :=
  open Classical in
  fun P =>
    if h : ∃ x, P x = true then Classical.choose h
    else Classical.choice T.inhabited

/-- Semantic interpretation of a constant application `Const(c, tys)` at type `ty`. -/
noncomputable def evalConst (M : Model) (ρ : Nat → SemTy)
    (c : Nat) (tys : List HTy) (ty : HTy) : (evalTy M ρ ty).Carrier :=
  open Classical in
  if c = CONST_EQ then
    match tys, ty with
    | [τ], .app 1 [τ1, .app 1 [τ2, .app 0 []]] =>
        if h1 : τ1 = τ then
          if h2 : τ2 = τ then
            fun x y => semEq (evalTy M ρ τ) (h1 ▸ x) (h2 ▸ y)
          else Classical.choice (evalTy M ρ _).inhabited
        else Classical.choice (evalTy M ρ _).inhabited
    | _, ty' => Classical.choice (evalTy M ρ ty').inhabited
  else if c = CONST_CHOICE then
    match tys, ty with
    | [τ], .app 1 [.app 1 [τ1, .app 0 []], τ2] =>
        if h1 : τ1 = τ then
          if h2 : τ2 = τ then
            fun P => h2 ▸ semChoice (evalTy M ρ τ) (fun x => P (h1 ▸ x))
          else Classical.choice (evalTy M ρ _).inhabited
        else Classical.choice (evalTy M ρ _).inhabited
    | _, ty' => Classical.choice (evalTy M ρ ty').inhabited
  else
    let cv := M.constVal c (tys.map (evalTy M ρ))
    if h : cv.1 = evalTy M ρ ty then h ▸ cv.2
    else Classical.choice (evalTy M ρ ty).inhabited

abbrev FEnv (M : Model) (ρ : Nat → SemTy) :=
  (id : Nat) → (ty : HTy) → (evalTy M ρ ty).Carrier

abbrev BEnv (M : Model) (ρ : Nat → SemTy) :=
  (i : Nat) → (ty : HTy) → (evalTy M ρ ty).Carrier

noncomputable def defaultBEnv (M : Model) (ρ : Nat → SemTy) : BEnv M ρ :=
  fun _ ty => Classical.choice (evalTy M ρ ty).inhabited

noncomputable def pushBEnv {M : Model} {ρ : Nat → SemTy}
    (benv : BEnv M ρ) (dom : HTy) (x : (evalTy M ρ dom).Carrier) : BEnv M ρ
  | 0, ty =>
      if h : ty = dom then h ▸ x
      else Classical.choice (evalTy M ρ ty).inhabited
  | i + 1, ty => benv i ty

noncomputable def updateFVar {M : Model} {ρ : Nat → SemTy}
    (fenv : FEnv M ρ) (id : Nat) (τ : HTy) (v : (evalTy M ρ τ).Carrier) : FEnv M ρ :=
  fun id' ty' =>
    if h : id' = id ∧ ty' = τ then h.2 ▸ v else fenv id' ty'

theorem updateFVar_self {M : Model} {ρ : Nat → SemTy} (fenv : FEnv M ρ)
    (id : Nat) (τ : HTy) (v : (evalTy M ρ τ).Carrier) :
    updateFVar fenv id τ v id τ = v := by
  simp [updateFVar]

theorem updateFVar_ne {M : Model} {ρ : Nat → SemTy} (fenv : FEnv M ρ)
    {id id' : Nat} {τ τ' : HTy} (v : (evalTy M ρ τ).Carrier)
    (hne : (id', τ') ≠ (id, τ)) :
    updateFVar fenv id τ v id' τ' = fenv id' τ' := by
  unfold updateFVar
  split
  · next h => exact absurd (by rw [h.1, h.2]) hne
  · rfl

noncomputable def setBEnv {M : Model} {ρ : Nat → SemTy}
    (benv : BEnv M ρ) (k : Nat) (τ : HTy) (v : (evalTy M ρ τ).Carrier) : BEnv M ρ :=
  fun i ty =>
    if h : i = k ∧ ty = τ then h.2 ▸ v else benv i ty

noncomputable def insertBEnv {M : Model} {ρ : Nat → SemTy}
    (benv : BEnv M ρ) (k : Nat) (τ : HTy) (v : (evalTy M ρ τ).Carrier) : BEnv M ρ :=
  fun i ty =>
    if h : i = k ∧ ty = τ then h.2 ▸ v
    else if k < i then benv (i - 1) ty
    else benv i ty

/-- Term denotation in `(M, sig)` under `(ρ, fenv, benv)` at syntactic type `ty`. -/
noncomputable def evalTm (M : Model) (sig : Sig) (ρ : Nat → SemTy)
    (fenv : FEnv M ρ) (benv : BEnv M ρ) (tyEnv : List HTy) :
    HTm → (ty : HTy) → (evalTy M ρ ty).Carrier
  | .bvar i _, ty => benv i ty
  | .fvar id _, ty => fenv id ty
  | .const c tys, ty => evalConst M ρ c tys ty
  | .app f x, ty =>
      match inferTy sig tyEnv x with
      | some dom =>
          let vf : (evalTy M ρ (htyFun dom ty)).Carrier :=
            evalTm M sig ρ fenv benv tyEnv f (htyFun dom ty)
          let vx : (evalTy M ρ dom).Carrier :=
            evalTm M sig ρ fenv benv tyEnv x dom
          vf vx
      | none => Classical.choice (evalTy M ρ ty).inhabited
  | .abs dom body, .app 1 [dom', cod] =>
      if h : dom' = dom then
        fun x => evalTm M sig ρ fenv (pushBEnv benv dom (h ▸ x)) (dom :: tyEnv) body cod
      else Classical.choice (evalTy M ρ (.app 1 [dom', cod])).inhabited
  | .abs _ _, ty => Classical.choice (evalTy M ρ ty).inhabited

/-- Truth of a closed boolean term at a specific `(ρ, fenv)` assignment. -/
def holdsAt (M : Model) (sig : Sig) (ρ : Nat → SemTy) (fenv : FEnv M ρ) (t : HTm) : Prop :=
  evalTm M sig ρ fenv (defaultBEnv M ρ) [] t htyBool = true

/-- Semantic validity of a sequent `hyps ⊢ concl` in `(M, sig)`. -/
def sequentValid (M : Model) (sig : Sig) (hyps : List HTm) (concl : HTm) : Prop :=
  ∀ (ρ : Nat → SemTy) (fenv : FEnv M ρ),
    (∀ h ∈ hyps, holdsAt M sig ρ fenv h) → holdsAt M sig ρ fenv concl

/-- Standard HOL-W satisfaction `M ⊨ c` (valid under all type and free-variable valuations). -/
def satisfies (M : Model) (sig : Sig) (c : HTm) : Prop :=
  ∀ (ρ : Nat → SemTy) (fenv : FEnv M ρ), holdsAt M sig ρ fenv c

/-! ## Section 10: Semantic Evaluation Lemmas -/

theorem evalTm_app_eq {M : Model} {sig : Sig} {ρ : Nat → SemTy}
    {fenv : FEnv M ρ} {benv : BEnv M ρ} {tyEnv : List HTy}
    {f x : HTm} {dom cod : HTy}
    (hx : tm_has_ty sig tyEnv x dom) :
    evalTm M sig ρ fenv benv tyEnv (.app f x) cod =
      (evalTm M sig ρ fenv benv tyEnv f (htyFun dom cod))
      (evalTm M sig ρ fenv benv tyEnv x dom) := by
  simp [evalTm, inferTy_of_tm_has_ty hx]

theorem evalTm_abs_eq {M : Model} {sig : Sig} {ρ : Nat → SemTy}
    {fenv : FEnv M ρ} {benv : BEnv M ρ} {tyEnv : List HTy}
    {dom cod : HTy} {body : HTm} :
    evalTm M sig ρ fenv benv tyEnv (.abs dom body) (htyFun dom cod) =
      fun x => evalTm M sig ρ fenv (pushBEnv benv dom x) (dom :: tyEnv) body cod := by
  simp only [evalTm, htyFun, TY_FUN, ↓reduceDIte]
  rfl

theorem evalConst_eq (M : Model) (ρ : Nat → SemTy) (ty : HTy) :
    evalConst M ρ CONST_EQ [ty] (htyFun ty (htyFun ty htyBool)) =
      semEq (evalTy M ρ ty) := by
  simp only [evalConst, CONST_EQ, htyFun, htyBool, TY_FUN, TY_BOOL, ↓reduceIte, ↓reduceDIte]
  rfl

theorem evalConst_choice (M : Model) (ρ : Nat → SemTy) (ty : HTy) :
    evalConst M ρ CONST_CHOICE [ty] (htyFun (htyFun ty htyBool) ty) =
      semChoice (evalTy M ρ ty) := by
  simp only [evalConst, CONST_EQ, CONST_CHOICE, htyFun, htyBool, TY_FUN, TY_BOOL,
    show (1 : Nat) ≠ 0 by decide, ↓reduceIte, ↓reduceDIte]
  rfl

theorem evalTm_eq {M : Model} {sig : Sig} {ρ : Nat → SemTy}
    {fenv : FEnv M ρ} {benv : BEnv M ρ} {tyEnv : List HTy}
    {ty : HTy} {l r : HTm}
    (hl : tm_has_ty sig tyEnv l ty) (hr : tm_has_ty sig tyEnv r ty) :
    evalTm M sig ρ fenv benv tyEnv (htmEq ty l r) htyBool =
      semEq (evalTy M ρ ty)
        (evalTm M sig ρ fenv benv tyEnv l ty)
        (evalTm M sig ρ fenv benv tyEnv r ty) := by
  unfold htmEq
  rw [evalTm_app_eq hr, evalTm_app_eq hl]
  simp only [evalTm, evalConst_eq]
  rfl

theorem evalTm_eq_true_iff {M : Model} {sig : Sig} {ρ : Nat → SemTy}
    {fenv : FEnv M ρ} {benv : BEnv M ρ} {tyEnv : List HTy}
    {ty : HTy} {l r : HTm}
    (hl : tm_has_ty sig tyEnv l ty) (hr : tm_has_ty sig tyEnv r ty) :
    evalTm M sig ρ fenv benv tyEnv (htmEq ty l r) htyBool = true ↔
      evalTm M sig ρ fenv benv tyEnv l ty = evalTm M sig ρ fenv benv tyEnv r ty := by
  rw [evalTm_eq hl hr]
  exact semEq_eq_true (evalTy M ρ ty) _ _

theorem evalTm_benv_congr {M : Model} {sig : Sig} {ρ : Nat → SemTy}
    {fenv : FEnv M ρ} {benv1 benv2 : BEnv M ρ} {tyEnv : List HTy} {t : HTm} {ty : HTy}
    (ht : tm_has_ty sig tyEnv t ty)
    (hcongr : ∀ i τ, tyEnv[i]? = some τ → benv1 i τ = benv2 i τ) :
    evalTm M sig ρ fenv benv1 tyEnv t ty = evalTm M sig ρ fenv benv2 tyEnv t ty := by
  induction ht generalizing benv1 benv2 with
  | bvar _ hget => exact hcongr _ _ hget
  | fvar _ => rfl
  | const _ _ _ => rfl
  | app _ hx ihf ihx =>
    rw [evalTm_app_eq hx, evalTm_app_eq hx, ihf hcongr, ihx hcongr]
  | abs _ _ ihb =>
    rw [evalTm_abs_eq, evalTm_abs_eq]
    funext x
    apply ihb
    intro i τ hget
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [pushBEnv]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hget
      exact hcongr j τ hget

theorem evalTm_fenv_congr {M : Model} {sig : Sig} {ρ : Nat → SemTy}
    {fenv1 fenv2 : FEnv M ρ} {benv : BEnv M ρ} {tyEnv : List HTy} {t : HTm} {ty : HTy}
    (ht : tm_has_ty sig tyEnv t ty)
    (hcongr : ∀ id τ, tmFreeIn id τ t = true → fenv1 id τ = fenv2 id τ) :
    evalTm M sig ρ fenv1 benv tyEnv t ty = evalTm M sig ρ fenv2 benv tyEnv t ty := by
  induction ht generalizing benv with
  | bvar _ _ => rfl
  | @fvar _ id ty _ =>
    exact hcongr id ty (by simp [tmFreeIn])
  | const _ _ _ => rfl
  | app _ hx ihf ihx =>
    rw [evalTm_app_eq hx, evalTm_app_eq hx]
    rw [ihf (fun id τ h => hcongr id τ (by simp [tmFreeIn, h])),
        ihx (fun id τ h => hcongr id τ (by simp [tmFreeIn, h]))]
  | abs _ _ ihb =>
    rw [evalTm_abs_eq, evalTm_abs_eq]
    funext x
    exact ihb (fun id τ h => hcongr id τ (by simpa [tmFreeIn] using h))

theorem evalTm_weaken {M : Model} {sig : Sig} {ρ : Nat → SemTy}
    {fenv : FEnv M ρ} {benv : BEnv M ρ} {tyEnv ext : List HTy} {t : HTm} {ty : HTy}
    (ht : tm_has_ty sig tyEnv t ty) :
    evalTm M sig ρ fenv benv (tyEnv ++ ext) t ty = evalTm M sig ρ fenv benv tyEnv t ty := by
  induction ht generalizing benv with
  | bvar _ _ => rfl
  | fvar _ => rfl
  | const _ _ _ => rfl
  | app _ hx ihf ihx =>
    rw [evalTm_app_eq (tm_has_ty_weaken hx), evalTm_app_eq hx, ihf, ihx]
  | abs _ _ ihb =>
    rw [evalTm_abs_eq, evalTm_abs_eq]
    funext x
    exact ihb

theorem pushBEnv_setBEnv {M : Model} {ρ : Nat → SemTy}
    (benv : BEnv M ρ) (k : Nat) (τ dom : HTy)
    (v : (evalTy M ρ τ).Carrier) (u : (evalTy M ρ dom).Carrier) :
    pushBEnv (setBEnv benv k τ v) dom u = setBEnv (pushBEnv benv dom u) (k + 1) τ v := by
  funext i ty
  cases i with
  | zero => simp [pushBEnv, setBEnv]
  | succ j => simp [pushBEnv, setBEnv]

theorem evalTm_abstract {M : Model} {sig : Sig} {ρ : Nat → SemTy}
    {fenv : FEnv M ρ} {benv : BEnv M ρ} {id : Nat} {τ : HTy}
    (hτ : ty_wf sig τ) (v : (evalTy M ρ τ).Carrier)
    {tyEnv : List HTy} {t : HTm} {ty : HTy}
    (ht : tm_has_ty sig tyEnv t ty) :
    evalTm M sig ρ fenv (setBEnv benv tyEnv.length τ v) (tyEnv ++ [τ])
      (tmAbstract id τ tyEnv.length t) ty =
    evalTm M sig ρ (updateFVar fenv id τ v) benv tyEnv t ty := by
  induction ht generalizing benv with
  | @bvar env i ty _ hget =>
    have hlt : i < env.length := by
      cases Nat.lt_or_ge i env.length with
      | inl h => exact h
      | inr h =>
        rw [List.getElem?_eq_none h] at hget
        cases hget
    have hne : i ≠ env.length := Nat.ne_of_lt hlt
    simp [tmAbstract, evalTm, setBEnv, hne]
  | @fvar env id' ty' _ =>
    simp only [tmAbstract]
    split
    · next hcond =>
      obtain ⟨hid, hty⟩ := hcond
      subst hid; subst hty
      simp [evalTm, setBEnv, updateFVar]
    · next hcond =>
      simp only [evalTm]
      have hne : (id', ty') ≠ (id, τ) := fun h => hcond ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      exact (updateFVar_ne fenv v hne).symm
  | const _ _ _ => rfl
  | app _ hx ihf ihx =>
    have hx' := tm_has_ty_abstract (id := id) hτ hx
    simp only [tmAbstract]
    rw [evalTm_app_eq hx', evalTm_app_eq hx, ihf, ihx]
  | @abs env dom body cod _ _ ihb =>
    simp only [tmAbstract]
    rw [evalTm_abs_eq, evalTm_abs_eq]
    funext u
    have hpush := pushBEnv_setBEnv benv env.length τ dom v u
    rw [hpush]
    exact ihb (benv := pushBEnv benv dom u)

theorem evalTm_abstract_zero {M : Model} {sig : Sig} {ρ : Nat → SemTy}
    {fenv : FEnv M ρ} {benv : BEnv M ρ} {id : Nat} {τ : HTy}
    (hτ : ty_wf sig τ) (v : (evalTy M ρ τ).Carrier)
    {t : HTm} {ty : HTy} (ht : tm_has_ty sig [] t ty) :
    evalTm M sig ρ fenv (pushBEnv benv τ v) [τ] (tmAbstract id τ 0 t) ty =
      evalTm M sig ρ (updateFVar fenv id τ v) benv [] t ty := by
  have habs : tm_has_ty sig [τ] (tmAbstract id τ 0 t) ty :=
    tm_has_ty_abstract (id := id) hτ ht
  have hcongr : evalTm M sig ρ fenv (pushBEnv benv τ v) [τ] (tmAbstract id τ 0 t) ty =
      evalTm M sig ρ fenv (setBEnv benv 0 τ v) [τ] (tmAbstract id τ 0 t) ty := by
    apply evalTm_benv_congr habs
    intro i σ hget
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [pushBEnv, setBEnv]
    | succ j => simp at hget
  rw [hcongr]
  exact evalTm_abstract hτ v ht

theorem pushBEnv_insertBEnv {M : Model} {ρ : Nat → SemTy}
    (benv : BEnv M ρ) (k : Nat) (τ dom : HTy)
    (v : (evalTy M ρ τ).Carrier) (u : (evalTy M ρ dom).Carrier) :
    pushBEnv (insertBEnv benv k τ v) dom u = insertBEnv (pushBEnv benv dom u) (k + 1) τ v := by
  funext i ty
  cases i with
  | zero => simp [pushBEnv, insertBEnv]
  | succ j =>
    simp only [pushBEnv, insertBEnv]
    split
    · next hcond =>
      have hcond' : j + 1 = k + 1 ∧ ty = τ := ⟨by omega, hcond.2⟩
      simp [hcond']
    · next hnot =>
      have hnot' : ¬ (j + 1 = k + 1 ∧ ty = τ) := fun h => hnot ⟨by omega, h.2⟩
      simp only [hnot', ↓reduceDIte]
      split
      · next hlt =>
        have hlt' : k + 1 < j + 1 := by omega
        simp only [hlt', ↓reduceIte]
        have hjpos : j ≠ 0 := by omega
        cases j with
        | zero => exact absurd rfl hjpos
        | succ j' => rfl
      · next hnlt =>
        have hnlt' : ¬ (k + 1 < j + 1) := by omega
        simp [hnlt']

theorem evalTm_instBVar {M : Model} {sig : Sig} {ρ : Nat → SemTy}
    {fenv : FEnv M ρ} {benv : BEnv M ρ} {τ : HTy} {arg : HTm}
    (harg : tm_has_ty sig [] arg τ)
    {env1 env2 : List HTy} {t : HTm} {ty : HTy}
    (ht : tm_has_ty sig (env1 ++ τ :: env2) t ty) :
    evalTm M sig ρ fenv benv (env1 ++ env2) (tmInstBVar env1.length arg t) ty =
      evalTm M sig ρ fenv (insertBEnv benv env1.length τ (evalTm M sig ρ fenv benv [] arg τ))
        (env1 ++ τ :: env2) t ty := by
  generalize henv : env1 ++ τ :: env2 = env at ht
  induction ht generalizing env1 benv with
  | @bvar env i ty _ hget =>
    subst henv
    simp only [tmInstBVar]
    split
    · next hi =>
      subst hi
      rw [List.getElem?_append_right (Nat.le_refl _)] at hget
      simp at hget
      subst hget
      have hw : evalTm M sig ρ fenv benv (env1 ++ env2) arg τ =
          evalTm M sig ρ fenv benv [] arg τ := by
        simpa using evalTm_weaken (M := M) (ρ := ρ) (fenv := fenv) (benv := benv)
          (ext := env1 ++ env2) harg
      rw [hw]
      simp [evalTm, insertBEnv]
    · next hne =>
      split
      · next hlt =>
        simp [evalTm, insertBEnv, hne, hlt]
      · next hnlt =>
        simp [evalTm, insertBEnv, hne, hnlt]
  | fvar _ => rfl
  | const _ _ _ => rfl
  | app _ hx ihf ihx =>
    subst henv
    have hx' := tm_has_ty_instBVar harg hx
    simp only [tmInstBVar]
    rw [evalTm_app_eq hx', evalTm_app_eq hx, ihf rfl, ihx rfl]
  | @abs env dom body cod _ _ ihb =>
    subst henv
    simp only [tmInstBVar]
    rw [evalTm_abs_eq, evalTm_abs_eq]
    funext u
    have harg_benv : evalTm M sig ρ fenv (pushBEnv benv dom u) [] arg τ =
        evalTm M sig ρ fenv benv [] arg τ :=
      evalTm_benv_congr harg (fun _ _ h => by cases h)
    have hpush := pushBEnv_insertBEnv benv env1.length τ dom (evalTm M sig ρ fenv benv [] arg τ) u
    have hstep := ihb (env1 := dom :: env1) (benv := pushBEnv benv dom u) rfl
    simp only [List.length_cons, List.cons_append] at hstep
    rw [harg_benv, ← hpush] at hstep
    exact hstep

theorem evalTm_substFVar {M : Model} {sig : Sig} {ρ : Nat → SemTy}
    {fenv : FEnv M ρ} {benv : BEnv M ρ}
    {sub : List ((Nat × HTy) × HTm)}
    (hsub : ∀ e ∈ sub, tm_has_ty sig [] e.2 e.1.2)
    {tyEnv : List HTy} {t : HTm} {ty : HTy}
    (ht : tm_has_ty sig tyEnv t ty) :
    let fenv' : FEnv M ρ := fun id σ =>
      match listLookup (id, σ) sub with
      | some u => evalTm M sig ρ fenv (defaultBEnv M ρ) [] u σ
      | none => fenv id σ
    evalTm M sig ρ fenv benv tyEnv (tmSubstFVar sub t) ty =
      evalTm M sig ρ fenv' benv tyEnv t ty := by
  intro fenv'
  induction ht generalizing benv with
  | bvar _ _ => rfl
  | @fvar env id ty _ =>
    simp only [tmSubstFVar, evalTm, fenv']
    cases hlu : listLookup (id, ty) sub with
    | none => rfl
    | some u =>
      have hu := hsub ((id, ty), u) (listLookup_mem hlu)
      have hw : evalTm M sig ρ fenv benv env u ty = evalTm M sig ρ fenv benv [] u ty := by
        simpa using evalTm_weaken (M := M) (ρ := ρ) (fenv := fenv) (benv := benv) (ext := env) hu
      rw [hw]
      exact evalTm_benv_congr hu (fun _ _ h => by cases h)
  | const _ _ _ => rfl
  | app _ hx ihf ihx =>
    have hx' := tm_has_ty_substFVar hsub hx
    simp only [tmSubstFVar]
    rw [evalTm_app_eq hx', evalTm_app_eq hx, ihf, ihx]
  | abs _ _ ihb =>
    simp only [tmSubstFVar]
    rw [evalTm_abs_eq, evalTm_abs_eq]
    funext u
    exact ihb

-- Heterogeneous equality helpers for `evalTm_substTy` and `model_extend`
theorem heq_app {A A' B B' : Type} (hA : A = A') (hB : B = B')
    (f : A → B) (f' : A' → B') (x : A) (x' : A')
    (hf : HEq f f') (hx : HEq x x') : HEq (f x) (f' x') := by
  subst hA; subst hB
  cases hf; cases hx
  exact HEq.rfl

theorem heq_funext {A A' B B' : Type} (hA : A = A') (hB : B = B')
    (f : A → B) (f' : A' → B')
    (h : ∀ (x : A) (x' : A'), HEq x x' → HEq (f x) (f' x')) : HEq f f' := by
  subst hA; subst hB
  apply heq_of_eq
  funext x
  exact eq_of_heq (h x x HEq.rfl)

theorem heq_semCast {T1 T2 : SemTy} (h : T1 = T2) (x : T1.Carrier) :
    HEq (h ▸ x : T2.Carrier) x := by
  subst h
  exact HEq.rfl

theorem heq_choice {T1 T2 : SemTy} (h : T1 = T2) :
    HEq (Classical.choice T1.inhabited) (Classical.choice T2.inhabited) := by
  subst h
  exact HEq.rfl

theorem heq_semEq {T1 T2 : SemTy} (h : T1 = T2) : HEq (semEq T1) (semEq T2) := by
  subst h; exact HEq.rfl

theorem heq_semChoice {T1 T2 : SemTy} (h : T1 = T2) : HEq (semChoice T1) (semChoice T2) := by
  subst h; exact HEq.rfl

theorem evalConst_other {M : Model} {ρ : Nat → SemTy} {c : Nat} {tys : List HTy} {ty : HTy}
    (hc0 : c ≠ CONST_EQ) (hc1 : c ≠ CONST_CHOICE)
    (hty : (M.constVal c (tys.map (evalTy M ρ))).1 = evalTy M ρ ty) :
    evalConst M ρ c tys ty = hty ▸ (M.constVal c (tys.map (evalTy M ρ))).2 := by
  unfold evalConst
  simp only [hc0, hc1, ↓reduceIte, hty, ↓reduceDIte]

theorem evalTm_substTy {M : Model} {sig : Sig} (hvm : valid_model M sig)
    {ρ : Nat → SemTy} {fenv : FEnv M ρ} {benv : BEnv M ρ}
    {sub : List (Nat × HTy)} (hsub : ∀ e ∈ sub, ty_wf sig e.2)
    {tyEnv : List HTy} {t : HTm} {ty : HTy}
    (ht : tm_has_ty sig tyEnv t ty) :
    let ρ' : Nat → SemTy := fun v => evalTy M ρ (tySubstMap sub (.var v))
    let fenv' : FEnv M ρ' := fun id σ =>
      (evalTy_substMap M ρ sub σ) ▸ fenv id (tySubstMap sub σ)
    let benv' : BEnv M ρ' := fun i σ =>
      (evalTy_substMap M ρ sub σ) ▸ benv i (tySubstMap sub σ)
    HEq (evalTm M sig ρ fenv benv (tyEnv.map (tySubstMap sub)) (tmSubstTy sub t) (tySubstMap sub ty))
        (evalTm M sig ρ' fenv' benv' tyEnv t ty) := by
  intro ρ' fenv' benv'
  have hsig : sig_wf sig := hvm.1
  induction ht generalizing benv with
  | @bvar env i ty _ _ =>
    simp only [tmSubstTy, evalTm]
    exact (heq_semCast (evalTy_substMap M ρ sub ty) (benv i (tySubstMap sub ty))).symm
  | @fvar env id ty _ =>
    simp only [tmSubstTy, evalTm]
    exact (heq_semCast (evalTy_substMap M ρ sub ty) (fenv id (tySubstMap sub ty))).symm
  | @const env c tys ar sigTy hcs hlen _ =>
    simp only [tmSubstTy, evalTm]
    have ⟨_, hmax⟩ := sigConstSig_wf hsig hcs
    rw [← hlen] at hmax
    by_cases hc0 : c = CONST_EQ
    · subst hc0
      simp only [sigConstSig, CONST_EQ, ite_true] at hcs
      cases hcs
      cases tys with
      | nil => simp at hlen
      | cons τ rest =>
        cases rest with
        | cons _ _ => simp at hlen
        | nil =>
          have h1 : tySubstList [τ] (htyFun (.var 0) (htyFun (.var 0) htyBool)) =
              htyFun τ (htyFun τ htyBool) := by simp [htyFun, htyBool]
          have h2 : tySubstMap sub (htyFun τ (htyFun τ htyBool)) =
              htyFun (tySubstMap sub τ) (htyFun (tySubstMap sub τ) htyBool) := by simp
          rw [h1, h2]
          simp only [List.map_cons, List.map_nil]
          rw [evalConst_eq, evalConst_eq]
          exact heq_semEq (evalTy_substMap M ρ sub τ)
    · by_cases hc1 : c = CONST_CHOICE
      · subst hc1
        simp only [sigConstSig, CONST_EQ, CONST_CHOICE, ite_true] at hcs
        cases hcs
        cases tys with
        | nil => simp at hlen
        | cons τ rest =>
          cases rest with
          | cons _ _ => simp at hlen
          | nil =>
            have h1 : tySubstList [τ] (htyFun (htyFun (.var 0) htyBool) (.var 0)) =
                htyFun (htyFun τ htyBool) τ := by simp [htyFun, htyBool]
            have h2 : tySubstMap sub (htyFun (htyFun τ htyBool) τ) =
                htyFun (htyFun (tySubstMap sub τ) htyBool) (tySubstMap sub τ) := by simp
            rw [h1, h2]
            simp only [List.map_cons, List.map_nil]
            rw [evalConst_choice, evalConst_choice]
            exact heq_semChoice (evalTy_substMap M ρ sub τ)
      · have hcgt : c > 1 := by
          unfold CONST_EQ at hc0
          unfold CONST_CHOICE at hc1
          omega
        have hargs_eq : (tys.map (tySubstMap sub)).map (evalTy M ρ) = tys.map (evalTy M ρ') := by
          rw [List.map_map]
          apply List.map_congr_left
          intro a _
          exact evalTy_substMap M ρ sub a
        have hcv_ty : (M.constVal c (tys.map (evalTy M ρ'))).1 =
            evalTy M (tyArgsEnv (tys.map (evalTy M ρ'))) sigTy :=
          hvm.2 c ar sigTy hcgt hcs (tys.map (evalTy M ρ')) (by simpa using hlen)
        have hty2 : (M.constVal c (tys.map (evalTy M ρ'))).1 =
            evalTy M ρ' (tySubstList tys sigTy) := by
          rw [hcv_ty, ← evalTy_substList M ρ' tys hmax]
        have hty1 : (M.constVal c ((tys.map (tySubstMap sub)).map (evalTy M ρ))).1 =
            evalTy M ρ (tySubstMap sub (tySubstList tys sigTy)) := by
          rw [hargs_eq, hty2, evalTy_substMap M ρ sub (tySubstList tys sigTy)]
        rw [evalConst_other hc0 hc1 hty1, evalConst_other hc0 hc1 hty2]
        have hleft := heq_semCast hty1 (M.constVal c ((tys.map (tySubstMap sub)).map (evalTy M ρ))).2
        have hright := heq_semCast hty2 (M.constVal c (tys.map (evalTy M ρ'))).2
        have hmid : HEq (M.constVal c ((tys.map (tySubstMap sub)).map (evalTy M ρ))).2
            (M.constVal c (tys.map (evalTy M ρ'))).2 := by
          rw [hargs_eq]
        exact hleft.trans (hmid.trans hright.symm)
  | @app env f x dom cod _ hx ihf ihx =>
    have hx' := tm_has_ty_substTy hsig hsub hx
    simp only [tmSubstTy]
    rw [evalTm_app_eq hx', evalTm_app_eq hx]
    have hdom := congrArg SemTy.Carrier (evalTy_substMap M ρ sub dom)
    have hcod := congrArg SemTy.Carrier (evalTy_substMap M ρ sub cod)
    exact heq_app hdom hcod _ _ _ _ ihf ihx
  | @abs env dom body cod _ hbody ihb =>
    change HEq
      (evalTm M sig ρ fenv benv (env.map (tySubstMap sub))
        (.abs (tySubstMap sub dom) (tmSubstTy sub body))
        (htyFun (tySubstMap sub dom) (tySubstMap sub cod)))
      (evalTm M sig ρ' fenv' benv' env (.abs dom body) (htyFun dom cod))
    rw [evalTm_abs_eq, evalTm_abs_eq]
    have hdom := congrArg SemTy.Carrier (evalTy_substMap M ρ sub dom)
    have hcod := congrArg SemTy.Carrier (evalTy_substMap M ρ sub cod)
    apply heq_funext hdom hcod
    intro x x' hxx'
    have hstep := ihb (benv := pushBEnv benv (tySubstMap sub dom) x)
    simp only [List.map_cons] at hstep
    have hcongr : evalTm M sig ρ' fenv'
        (fun i σ => evalTy_substMap M ρ sub σ ▸
          pushBEnv benv (tySubstMap sub dom) x i (tySubstMap sub σ))
        (dom :: env) body cod =
      evalTm M sig ρ' fenv'
        (pushBEnv (fun i σ => evalTy_substMap M ρ sub σ ▸
          benv i (tySubstMap sub σ)) dom x')
        (dom :: env) body cod := by
      apply evalTm_benv_congr hbody
      intro i σ hget
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        simp only [pushBEnv, ↓reduceDIte]
        exact eq_of_heq ((heq_semCast (evalTy_substMap M ρ sub dom) x).trans hxx')
      | succ j =>
        simp only [pushBEnv]
    rw [hcongr] at hstep
    exact hstep

/-! ## Section 11: Semantics of Derived Connectives & Foundational `0x07` Axioms -/

theorem evalTm_true (M : Model) (sig : Sig) (ρ : Nat → SemTy)
    (fenv : FEnv M ρ) (benv : BEnv M ρ) (tyEnv : List HTy) :
    evalTm M sig ρ fenv benv tyEnv htmTrue htyBool = true := by
  have hb := ty_wf_bool sig
  have hid : tm_has_ty sig tyEnv (.abs htyBool (.bvar 0 htyBool)) (htyFun htyBool htyBool) :=
    .abs hb (.bvar hb rfl)
  rw [htmTrue, evalTm_eq_true_iff hid hid]

theorem evalTm_false (M : Model) (sig : Sig) (ρ : Nat → SemTy)
    (fenv : FEnv M ρ) (benv : BEnv M ρ) (tyEnv : List HTy) :
    evalTm M sig ρ fenv benv tyEnv htmFalse htyBool = false := by
  have hb := ty_wf_bool sig
  have hid : tm_has_ty sig tyEnv (.abs htyBool (.bvar 0 htyBool)) (htyFun htyBool htyBool) :=
    .abs hb (.bvar hb rfl)
  have hkt : tm_has_ty sig tyEnv (.abs htyBool htmTrue) (htyFun htyBool htyBool) :=
    .abs hb (tm_has_ty_true sig (htyBool :: tyEnv))
  cases hval : evalTm M sig ρ fenv benv tyEnv htmFalse htyBool with
  | false => rfl
  | true =>
    have heq := (evalTm_eq_true_iff hid hkt).mp hval
    rw [evalTm_abs_eq, evalTm_abs_eq] at heq
    have h0 := congrFun heq false
    simp only [evalTm, pushBEnv, ↓reduceDIte] at h0
    rw [evalTm_true] at h0
    cases h0

theorem evalTm_and {M : Model} {sig : Sig} {ρ : Nat → SemTy}
    {fenv : FEnv M ρ} {benv : BEnv M ρ} {p q : HTm}
    (hp : tm_has_ty sig [] p htyBool) (hq : tm_has_ty sig [] q htyBool) :
    evalTm M sig ρ fenv benv [] (htmAnd p q) htyBool = true ↔
      evalTm M sig ρ fenv benv [] p htyBool = true ∧
      evalTm M sig ρ fenv benv [] q htyBool = true := by
  have hb := ty_wf_bool sig
  have hbb := ty_wf_fun sig hb hb
  have hbbb := ty_wf_fun sig hb hbb
  let bbb := htyFun htyBool (htyFun htyBool htyBool)
  have hf : tm_has_ty sig [bbb] (.bvar 0 bbb) bbb := .bvar hbbb rfl
  have hp' : tm_has_ty sig [bbb] p htyBool := by simpa using tm_has_ty_weaken (ext := [bbb]) hp
  have hq' : tm_has_ty sig [bbb] q htyBool := by simpa using tm_has_ty_weaken (ext := [bbb]) hq
  have ht' : tm_has_ty sig [bbb] htmTrue htyBool := tm_has_ty_true sig [bbb]
  have hlhs : tm_has_ty sig [] (.abs bbb (.app (.app (.bvar 0 bbb) p) q)) (htyFun bbb htyBool) :=
    .abs hbbb (.app (.app hf hp') hq')
  have hrhs : tm_has_ty sig [] (.abs bbb (.app (.app (.bvar 0 bbb) htmTrue) htmTrue)) (htyFun bbb htyBool) :=
    .abs hbbb (.app (.app hf ht') ht')
  unfold htmAnd
  rw [evalTm_eq_true_iff hlhs hrhs, evalTm_abs_eq, evalTm_abs_eq]
  have hstep : ∀ (f : (evalTy M ρ bbb).Carrier),
      evalTm M sig ρ fenv (pushBEnv benv bbb f) [bbb] (.app (.app (.bvar 0 bbb) p) q) htyBool =
        f (evalTm M sig ρ fenv benv [] p htyBool) (evalTm M sig ρ fenv benv [] q htyBool) ∧
      evalTm M sig ρ fenv (pushBEnv benv bbb f) [bbb] (.app (.app (.bvar 0 bbb) htmTrue) htmTrue) htyBool =
        f true true := by
    intro f
    have hp_val : evalTm M sig ρ fenv (pushBEnv benv bbb f) [bbb] p htyBool =
        evalTm M sig ρ fenv benv [] p htyBool := by
      have h1 : evalTm M sig ρ fenv (pushBEnv benv bbb f) [bbb] p htyBool =
          evalTm M sig ρ fenv (pushBEnv benv bbb f) [] p htyBool := by
        simpa using evalTm_weaken (M := M) (ρ := ρ) (fenv := fenv) (benv := pushBEnv benv bbb f)
          (ext := [bbb]) hp
      rw [h1]
      exact evalTm_benv_congr hp (fun _ _ h => by cases h)
    have hq_val : evalTm M sig ρ fenv (pushBEnv benv bbb f) [bbb] q htyBool =
        evalTm M sig ρ fenv benv [] q htyBool := by
      have h1 : evalTm M sig ρ fenv (pushBEnv benv bbb f) [bbb] q htyBool =
          evalTm M sig ρ fenv (pushBEnv benv bbb f) [] q htyBool := by
        simpa using evalTm_weaken (M := M) (ρ := ρ) (fenv := fenv) (benv := pushBEnv benv bbb f)
          (ext := [bbb]) hq
      rw [h1]
      exact evalTm_benv_congr hq (fun _ _ h => by cases h)
    constructor
    · rw [evalTm_app_eq hq', evalTm_app_eq hp', hp_val, hq_val]
      simp only [evalTm, pushBEnv, bbb, ↓reduceDIte]
    · rw [evalTm_app_eq ht', evalTm_app_eq ht', evalTm_true]
      simp only [evalTm, pushBEnv, bbb, ↓reduceDIte]
  constructor
  · intro heq
    have h1 := congrFun heq (fun a _ => a)
    have h2 := congrFun heq (fun _ b => b)
    have hs1 := hstep (fun a _ => a)
    have hs2 := hstep (fun _ b => b)
    rw [hs1.1, hs1.2] at h1
    rw [hs2.1, hs2.2] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨hpT, hqT⟩
    funext f
    have hsf := hstep f
    rw [hsf.1, hsf.2, hpT, hqT]

theorem evalTm_imp {M : Model} {sig : Sig} {ρ : Nat → SemTy}
    {fenv : FEnv M ρ} {benv : BEnv M ρ} {p q : HTm}
    (hp : tm_has_ty sig [] p htyBool) (hq : tm_has_ty sig [] q htyBool) :
    evalTm M sig ρ fenv benv [] (htmImp p q) htyBool = true ↔
      (evalTm M sig ρ fenv benv [] p htyBool = true →
       evalTm M sig ρ fenv benv [] q htyBool = true) := by
  unfold htmImp
  rw [evalTm_eq_true_iff (tm_has_ty_and hp hq) hp]
  have hand := evalTm_and (M := M) (ρ := ρ) (fenv := fenv) (benv := benv) hp hq
  cases ha : evalTm M sig ρ fenv benv [] (htmAnd p q) htyBool <;>
  cases hpv : evalTm M sig ρ fenv benv [] p htyBool <;>
  cases hqv : evalTm M sig ρ fenv benv [] q htyBool <;>
  simp [ha, hpv, hqv] at hand ⊢ <;>
  first | rfl | exact False.elim (hand rfl)

theorem evalTm_not {M : Model} {sig : Sig} {ρ : Nat → SemTy}
    {fenv : FEnv M ρ} {benv : BEnv M ρ} {p : HTm}
    (hp : tm_has_ty sig [] p htyBool) :
    evalTm M sig ρ fenv benv [] (htmNot p) htyBool = true ↔
      evalTm M sig ρ fenv benv [] p htyBool ≠ true := by
  unfold htmNot
  rw [evalTm_imp hp (tm_has_ty_false sig []), evalTm_false]
  simp

theorem evalTm_forall {M : Model} {sig : Sig} {ρ : Nat → SemTy}
    {fenv : FEnv M ρ} {benv : BEnv M ρ} {id : Nat} {ty : HTy} {body : HTm}
    (hty : ty_wf sig ty) (hbody : tm_has_ty sig [] body htyBool) :
    evalTm M sig ρ fenv benv [] (htmForall id ty body) htyBool = true ↔
      ∀ x : (evalTy M ρ ty).Carrier,
        evalTm M sig ρ (updateFVar fenv id ty x) benv [] body htyBool = true := by
  unfold htmForall
  have hlhs : tm_has_ty sig [] (.abs ty (tmAbstract id ty 0 body)) (htyFun ty htyBool) :=
    .abs hty (tm_has_ty_abstract hty hbody)
  have hrhs : tm_has_ty sig [] (.abs ty htmTrue) (htyFun ty htyBool) :=
    .abs hty (tm_has_ty_true sig [ty])
  rw [evalTm_eq_true_iff hlhs hrhs, evalTm_abs_eq, evalTm_abs_eq]
  constructor
  · intro heq x
    have hx := congrFun heq x
    rw [evalTm_abstract_zero hty x hbody, evalTm_true] at hx
    exact hx
  · intro hall
    funext x
    rw [evalTm_abstract_zero hty x hbody, evalTm_true]
    exact hall x

theorem evalTm_exists {M : Model} {sig : Sig} {ρ : Nat → SemTy}
    {fenv : FEnv M ρ} {benv : BEnv M ρ} {id qid : Nat} {ty : HTy} {body : HTm}
    (hty : ty_wf sig ty) (hbody : tm_has_ty sig [] body htyBool)
    (hfresh : tmFreeIn qid htyBool body = false)
    (hne : (qid, htyBool) ≠ (id, ty)) :
    evalTm M sig ρ fenv benv [] (htmExists id ty body qid) htyBool = true ↔
      ∃ x : (evalTy M ρ ty).Carrier,
        evalTm M sig ρ (updateFVar fenv id ty x) benv [] body htyBool = true := by
  have hb := ty_wf_bool sig
  have hq : tm_has_ty sig [] (.fvar qid htyBool) htyBool := .fvar hb
  have hinner : tm_has_ty sig [] (htmForall id ty (htmImp body (.fvar qid htyBool))) htyBool :=
    tm_has_ty_forall hty (tm_has_ty_imp hbody hq)
  unfold htmExists
  rw [evalTm_forall hb (tm_has_ty_imp hinner hq)]
  have hbody_indep : ∀ (q : (evalTy M ρ htyBool).Carrier) (x : (evalTy M ρ ty).Carrier),
      evalTm M sig ρ (updateFVar (updateFVar fenv qid htyBool q) id ty x) benv [] body htyBool =
        evalTm M sig ρ (updateFVar fenv id ty x) benv [] body htyBool := by
    intro q x
    apply evalTm_fenv_congr hbody
    intro id' ty' hfree
    by_cases h1 : (id', ty') = (id, ty)
    · cases h1
      rw [updateFVar_self, updateFVar_self]
    · rw [updateFVar_ne _ _ h1, updateFVar_ne _ _ h1]
      have h2 : (id', ty') ≠ (qid, htyBool) := by
        intro heq
        cases heq
        rw [hfresh] at hfree
        cases hfree
      exact updateFVar_ne fenv q h2
  have hq_val : ∀ (q : (evalTy M ρ htyBool).Carrier) (x : (evalTy M ρ ty).Carrier),
      evalTm M sig ρ (updateFVar (updateFVar fenv qid htyBool q) id ty x) benv [] (.fvar qid htyBool) htyBool = q := by
    intro q x
    simp only [evalTm]
    rw [updateFVar_ne _ x hne, updateFVar_self]
  constructor
  · intro hall
    apply Classical.byContradiction
    intro hnex
    let qFalse : (evalTy M ρ htyBool).Carrier := false
    have hfalse := hall qFalse
    rw [evalTm_imp hinner hq] at hfalse
    have hprem : evalTm M sig ρ (updateFVar fenv qid htyBool qFalse) benv []
        (htmForall id ty (htmImp body (.fvar qid htyBool))) htyBool = true := by
      rw [evalTm_forall hty (tm_has_ty_imp hbody hq)]
      intro x
      rw [evalTm_imp hbody hq, hbody_indep qFalse x, hq_val qFalse x]
      intro hx
      exact absurd ⟨x, hx⟩ hnex
    have hres := hfalse hprem
    simp only [evalTm] at hres
    rw [updateFVar_self] at hres
    exact Bool.noConfusion hres
  · rintro ⟨x, hx⟩ q
    rw [evalTm_imp hinner hq]
    intro hprem
    rw [evalTm_forall hty (tm_has_ty_imp hbody hq)] at hprem
    have hpx := hprem x
    rw [evalTm_imp hbody hq, hbody_indep q x, hq_val q x] at hpx
    have hqT := hpx hx
    simp only [evalTm]
    rw [updateFVar_self]
    exact hqT

theorem hol_ax_eta_sound (M : Model) (sig : Sig) : satisfies M sig htmAxEta := by
  intro ρ fenv
  unfold holdsAt htmAxEta
  have hfty : ty_wf sig (htyFun (.var 0) (.var 1)) := ty_wf_fun sig trivial trivial
  have hf : tm_has_ty sig [] (.fvar 0 (htyFun (.var 0) (.var 1))) (htyFun (.var 0) (.var 1)) :=
    .fvar hfty
  have hlhs : tm_has_ty sig []
      (.abs (.var 0) (.app (.fvar 0 (htyFun (.var 0) (.var 1))) (.bvar 0 (.var 0))))
      (htyFun (.var 0) (.var 1)) :=
    .abs trivial (.app (.fvar hfty) (.bvar trivial rfl))
  rw [evalTm_eq_true_iff hlhs hf, evalTm_abs_eq]
  funext x
  have hx : tm_has_ty sig [.var 0] (.bvar 0 (.var 0)) (.var 0) := .bvar trivial rfl
  rw [evalTm_app_eq hx]
  simp only [evalTm, pushBEnv, ↓reduceDIte]

theorem hol_ax_choice_sound (M : Model) (sig : Sig) : satisfies M sig htmAxChoice := by
  intro ρ fenv
  unfold holdsAt htmAxChoice
  have hb := ty_wf_bool sig
  have hpty : ty_wf sig (htyFun (.var 0) htyBool) := ty_wf_fun sig trivial hb
  have hP : tm_has_ty sig [] (.fvar 0 (htyFun (.var 0) htyBool)) (htyFun (.var 0) htyBool) :=
    .fvar hpty
  have hx : tm_has_ty sig [] (.fvar 1 (.var 0)) (.var 0) := .fvar trivial
  have hch : tm_has_ty sig [] (.const CONST_CHOICE [.var 0])
      (htyFun (htyFun (.var 0) htyBool) (.var 0)) := by
    have hc : sigConstSig sig CONST_CHOICE = some (1, htyFun (htyFun (.var 0) htyBool) (.var 0)) := by
      simp [sigConstSig, CONST_EQ, CONST_CHOICE]
    have h0 := tm_has_ty.const (env := []) (tys := [.var 0]) hc rfl (fun τ hτ => by
      cases hτ with
      | head => trivial
      | tail _ h2 => cases h2)
    simpa [htyFun, htyBool] using h0
  rw [evalTm_imp (.app hP hx) (.app hP (.app hch hP))]
  rw [evalTm_app_eq hx, evalTm_app_eq (.app hch hP), evalTm_app_eq hP]
  simp only [evalTm, evalConst_choice]
  intro hPx
  let vP : (evalTy M ρ (.var 0)).Carrier → Bool := fenv 0 (htyFun (.var 0) htyBool)
  have hex : ∃ y, vP y = true := ⟨fenv 1 (.var 0), hPx⟩
  change vP (semChoice (evalTy M ρ (.var 0)) vP) = true
  unfold semChoice
  split
  · next h => exact Classical.choose_spec h
  · next h => exact absurd hex h

theorem hol_ax_infinity_sound (M : Model) (sig : Sig) : satisfies M sig htmAxInfinity := by
  intro ρ fenv
  unfold holdsAt htmAxInfinity
  have hi := ty_wf_ind sig
  have hfn := ty_wf_fun sig hi hi
  let indFn := htyFun htyInd htyInd
  let f := HTm.fvar 0 indFn
  let x := HTm.fvar 1 htyInd
  let y := HTm.fvar 2 htyInd
  have hf : tm_has_ty sig [] f indFn := .fvar hfn
  have hx : tm_has_ty sig [] x htyInd := .fvar hi
  have hy : tm_has_ty sig [] y htyInd := .fvar hi
  let eq_fxfy := htmEq htyInd (.app f x) (.app f y)
  let eq_xy := htmEq htyInd x y
  let injBody := htmImp eq_fxfy eq_xy
  let inj := htmForall 1 htyInd (htmForall 2 htyInd injBody)
  let eq_fxy := htmEq htyInd (.app f x) y
  let exX := htmExists 1 htyInd eq_fxy 10
  let surj := htmForall 2 htyInd exX
  let both := htmAnd inj (htmNot surj)
  have heq_fxfy : tm_has_ty sig [] eq_fxfy htyBool :=
    tm_has_ty_eq_intro hi (.app hf hx) (.app hf hy)
  have heq_xy : tm_has_ty sig [] eq_xy htyBool :=
    tm_has_ty_eq_intro hi hx hy
  have hinjBody : tm_has_ty sig [] injBody htyBool := tm_has_ty_imp heq_fxfy heq_xy
  have hinj : tm_has_ty sig [] inj htyBool :=
    tm_has_ty_forall hi (tm_has_ty_forall hi hinjBody)
  have heq_fxy : tm_has_ty sig [] eq_fxy htyBool :=
    tm_has_ty_eq_intro hi (.app hf hx) hy
  have hexX : tm_has_ty sig [] exX htyBool := tm_has_ty_exists hi heq_fxy
  have hsurj : tm_has_ty sig [] surj htyBool := tm_has_ty_forall hi hexX
  have hboth : tm_has_ty sig [] both htyBool := tm_has_ty_and hinj (tm_has_ty_not hsurj)
  have hfresh11 : tmFreeIn 11 htyBool both = false := by decide
  have hne11 : (11, htyBool) ≠ (0, indFn) := by decide
  have hfresh10 : tmFreeIn 10 htyBool eq_fxy = false := by decide
  have hne10 : (10, htyBool) ≠ (1, htyInd) := by decide
  have hne_f_y : (0, indFn) ≠ (2, htyInd) := by decide
  have hne_f_x : (0, indFn) ≠ (1, htyInd) := by decide
  have hne_x_y : (1, htyInd) ≠ (2, htyInd) := by decide
  have hne_y_x : (2, htyInd) ≠ (1, htyInd) := by decide
  change evalTm M sig ρ fenv (defaultBEnv M ρ) [] (htmExists 0 indFn both 11) htyBool = true
  rw [evalTm_exists hfn hboth hfresh11 hne11]
  obtain ⟨fn, hfn_inj, hfn_nsurj⟩ := M.indInf
  let fn' : (evalTy M ρ indFn).Carrier := fn
  refine ⟨fn', ?_⟩
  rw [evalTm_and hinj (tm_has_ty_not hsurj)]
  constructor
  · rw [evalTm_forall hi (tm_has_ty_forall hi hinjBody)]
    intro a
    rw [evalTm_forall hi hinjBody]
    intro b
    rw [evalTm_imp heq_fxfy heq_xy,
        evalTm_eq_true_iff (.app hf hx) (.app hf hy),
        evalTm_eq_true_iff hx hy,
        evalTm_app_eq hx, evalTm_app_eq hy]
    simp only [evalTm, f, x, y]
    rw [updateFVar_ne _ b hne_f_y, updateFVar_ne _ a hne_f_x, updateFVar_self,
        updateFVar_ne _ b hne_x_y, updateFVar_self, updateFVar_self]
    exact hfn_inj a b
  · rw [evalTm_not hsurj]
    intro hsurjT
    apply hfn_nsurj
    rw [evalTm_forall hi hexX] at hsurjT
    intro b
    let b' : (evalTy M ρ htyInd).Carrier := b
    have hbT := hsurjT b'
    rw [evalTm_exists hi heq_fxy hfresh10 hne10] at hbT
    obtain ⟨a, haT⟩ := hbT
    rw [evalTm_eq_true_iff (.app hf hx) hy, evalTm_app_eq hx] at haT
    simp only [evalTm, f, x, y] at haT
    rw [updateFVar_ne _ a hne_f_x, updateFVar_ne _ b' hne_f_y, updateFVar_self,
        updateFVar_self, updateFVar_ne _ a hne_y_x, updateFVar_self] at haT
    exact ⟨a, haT⟩

/-! ## Section 12: Theorem 1 (`hol_derivable_sound`), Model Extension, and `prov_holw_sound` -/

/-- General sequent soundness across all 14 clauses of `HolDerivable`. -/
theorem hol_derivable_sequent_sound {sig : Sig} {M : Model} {ctx hyps : List HTm} {concl : HTm}
    (hvm : valid_model M sig)
    (hctx : ∀ h ∈ ctx, satisfies M sig h)
    (hd : HolDerivable sig ctx hyps concl) :
    sequentValid M sig hyps concl := by
  have hsig : sig_wf sig := hvm.1
  induction hd with
  | refl ht =>
    intro ρ fenv _
    unfold holdsAt
    exact (evalTm_eq_true_iff ht ht).mpr rfl
  | trans hd1 hd2 ih1 ih2 =>
    have hwf1 := (hol_derivable_wf hsig hd1).2
    have hwf2 := (hol_derivable_wf hsig hd2).2
    have ⟨_, ht1, ht2⟩ := tm_has_ty_eq_inv hwf1
    have ⟨_, _, ht3⟩ := tm_has_ty_eq_inv hwf2
    intro ρ fenv hhyps
    have h12 := ih1 ρ fenv (fun h hm => hhyps h (List.mem_append_left _ hm))
    have h23 := ih2 ρ fenv (fun h hm => hhyps h (List.mem_append_right _ hm))
    unfold holdsAt at h12 h23 ⊢
    rw [evalTm_eq_true_iff ht1 ht2] at h12
    rw [evalTm_eq_true_iff ht2 ht3] at h23
    rw [evalTm_eq_true_iff ht1 ht3]
    exact h12.trans h23
  | mk_comb hd1 hd2 ih1 ih2 =>
    have hwf1 := (hol_derivable_wf hsig hd1).2
    have hwf2 := (hol_derivable_wf hsig hd2).2
    have ⟨_, hf1, hf2⟩ := tm_has_ty_eq_inv hwf1
    have ⟨_, hx1, hx2⟩ := tm_has_ty_eq_inv hwf2
    intro ρ fenv hhyps
    have hf := ih1 ρ fenv (fun h hm => hhyps h (List.mem_append_left _ hm))
    have hx := ih2 ρ fenv (fun h hm => hhyps h (List.mem_append_right _ hm))
    unfold holdsAt at hf hx ⊢
    rw [evalTm_eq_true_iff hf1 hf2] at hf
    rw [evalTm_eq_true_iff hx1 hx2] at hx
    rw [evalTm_eq_true_iff (.app hf1 hx1) (.app hf2 hx2), evalTm_app_eq hx1, evalTm_app_eq hx2, hf, hx]
  | @abs g1 id ty1 ty2 t1 t2 hty1 hd1 hfree ih =>
    have ⟨hg1wf, hwf1⟩ := hol_derivable_wf hsig hd1
    have ⟨_, ht1, ht2⟩ := tm_has_ty_eq_inv hwf1
    have hlhs : tm_has_ty sig [] (.abs ty1 (tmAbstract id ty1 0 t1)) (htyFun ty1 ty2) :=
      .abs hty1 (tm_has_ty_abstract hty1 ht1)
    have hrhs : tm_has_ty sig [] (.abs ty1 (tmAbstract id ty1 0 t2)) (htyFun ty1 ty2) :=
      .abs hty1 (tm_has_ty_abstract hty1 ht2)
    intro ρ fenv hhyps
    unfold holdsAt
    rw [evalTm_eq_true_iff hlhs hrhs, evalTm_abs_eq, evalTm_abs_eq]
    funext x
    rw [evalTm_abstract_zero hty1 x ht1, evalTm_abstract_zero hty1 x ht2]
    have hhyps' : ∀ h ∈ g1, holdsAt M sig ρ (updateFVar fenv id ty1 x) h := by
      intro h hm
      have hh := hhyps h hm
      unfold holdsAt at hh ⊢
      have hcg : evalTm M sig ρ (updateFVar fenv id ty1 x) (defaultBEnv M ρ) [] h htyBool =
          evalTm M sig ρ fenv (defaultBEnv M ρ) [] h htyBool := by
        apply evalTm_fenv_congr (hg1wf h hm)
        intro id' ty' hfr
        have hnf := hfree h hm
        have hne : (id', ty') ≠ (id, ty1) := by
          intro heq
          cases heq
          rw [hnf] at hfr
          cases hfr
        exact updateFVar_ne fenv x hne
      rw [hcg]
      exact hh
    have heq := ih ρ (updateFVar fenv id ty1 x) hhyps'
    unfold holdsAt at heq
    exact (evalTm_eq_true_iff ht1 ht2).mp heq
  | @beta ty1 ty2 body arg hbody harg =>
    have hty1 := tm_has_ty_ty_wf hsig harg
    have hlhs : tm_has_ty sig [] (.app (.abs ty1 body) arg) ty2 := .app (.abs hty1 hbody) harg
    have hrhs : tm_has_ty sig [] (tmInstBVar 0 arg body) ty2 :=
      tm_has_ty_instBVar (env1 := []) (env2 := []) harg hbody
    intro ρ fenv _
    unfold holdsAt
    rw [evalTm_eq_true_iff hlhs hrhs, evalTm_app_eq harg, evalTm_abs_eq]
    have hinst := evalTm_instBVar (M := M) (ρ := ρ) (fenv := fenv) (benv := defaultBEnv M ρ)
      (env1 := []) (env2 := []) harg hbody
    simp only [List.length_nil, List.nil_append] at hinst
    rw [hinst]
    apply evalTm_benv_congr hbody
    intro i σ hget
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [pushBEnv, insertBEnv]
    | succ j => simp at hget
  | assume _ =>
    intro ρ fenv hhyps
    exact hhyps _ List.mem_cons_self
  | eq_mp hd1 hd2 ih1 ih2 =>
    have hwf1 := (hol_derivable_wf hsig hd1).2
    have ⟨_, hp, hq⟩ := tm_has_ty_eq_inv hwf1
    intro ρ fenv hhyps
    have heq := ih1 ρ fenv (fun h hm => hhyps h (List.mem_append_left _ hm))
    have hpT := ih2 ρ fenv (fun h hm => hhyps h (List.mem_append_right _ hm))
    unfold holdsAt at heq hpT ⊢
    rw [evalTm_eq_true_iff hp hq] at heq
    rw [← heq]
    exact hpT
  | @deduct_antisym g1 g2 p q hd1 hd2 ih1 ih2 =>
    have hp := (hol_derivable_wf hsig hd1).2
    have hq := (hol_derivable_wf hsig hd2).2
    intro ρ fenv hhyps
    unfold holdsAt
    rw [evalTm_eq_true_iff hp hq]
    have hp_imp_q : evalTm M sig ρ fenv (defaultBEnv M ρ) [] p htyBool = true →
        evalTm M sig ρ fenv (defaultBEnv M ρ) [] q htyBool = true := by
      intro hpT
      apply ih2 ρ fenv
      intro h hm
      by_cases hhp : h = p
      · subst hhp; exact hpT
      · exact hhyps h (List.mem_append_right _ (mem_filterNeq.mpr ⟨hm, hhp⟩))
    have hq_imp_p : evalTm M sig ρ fenv (defaultBEnv M ρ) [] q htyBool = true →
        evalTm M sig ρ fenv (defaultBEnv M ρ) [] p htyBool = true := by
      intro hqT
      apply ih1 ρ fenv
      intro h hm
      by_cases hhq : h = q
      · subst hhq; exact hqT
      · exact hhyps h (List.mem_append_left _ (mem_filterNeq.mpr ⟨hm, hhq⟩))
    cases hvp : evalTm M sig ρ fenv (defaultBEnv M ρ) [] p htyBool <;>
    cases hvq : evalTm M sig ρ fenv (defaultBEnv M ρ) [] q htyBool
    · rfl
    · exact (hq_imp_p hvq).symm.trans hvp |> fun h => nomatch h
    · exact (hp_imp_q hvp).symm.trans hvq
    · rfl
  | @inst_type g1 t1 tsub _ htwf hd1 ih =>
    have ⟨hg1wf, ht1wf⟩ := hol_derivable_wf hsig hd1
    intro ρ fenv hhyps
    let ρ' : Nat → SemTy := fun v => evalTy M ρ (tySubstMap tsub (.var v))
    let fenv' : FEnv M ρ' := fun id σ =>
      (evalTy_substMap M ρ tsub σ) ▸ fenv id (tySubstMap tsub σ)
    have hhyps' : ∀ h ∈ g1, holdsAt M sig ρ' fenv' h := by
      intro h hm
      have hh := hhyps (tmSubstTy tsub h) (List.mem_map_of_mem hm)
      have hheq := evalTm_substTy hvm htwf (ρ := ρ) (fenv := fenv) (benv := defaultBEnv M ρ)
        (hg1wf h hm)
      simp only [List.map_nil] at hheq
      have h1 : evalTm M sig ρ fenv (defaultBEnv M ρ) [] (tmSubstTy tsub h) htyBool =
          evalTm M sig ρ' fenv'
            (fun i σ => evalTy_substMap M ρ tsub σ ▸ defaultBEnv M ρ i (tySubstMap tsub σ))
            [] h htyBool := eq_of_heq hheq
      have h2 := evalTm_benv_congr (M := M) (ρ := ρ') (fenv := fenv')
        (benv1 := fun i σ => evalTy_substMap M ρ tsub σ ▸ defaultBEnv M ρ i (tySubstMap tsub σ))
        (benv2 := defaultBEnv M ρ') (hg1wf h hm) (fun _ _ h0 => by cases h0)
      unfold holdsAt at hh ⊢
      rw [← h2, ← h1]
      exact hh
    have ht1' := ih ρ' fenv' hhyps'
    have hheq := evalTm_substTy hvm htwf (ρ := ρ) (fenv := fenv) (benv := defaultBEnv M ρ) ht1wf
    simp only [List.map_nil] at hheq
    have h1 : evalTm M sig ρ fenv (defaultBEnv M ρ) [] (tmSubstTy tsub t1) htyBool =
        evalTm M sig ρ' fenv'
          (fun i σ => evalTy_substMap M ρ tsub σ ▸ defaultBEnv M ρ i (tySubstMap tsub σ))
          [] t1 htyBool := eq_of_heq hheq
    have h2 := evalTm_benv_congr (M := M) (ρ := ρ') (fenv := fenv')
      (benv1 := fun i σ => evalTy_substMap M ρ tsub σ ▸ defaultBEnv M ρ i (tySubstMap tsub σ))
      (benv2 := defaultBEnv M ρ') ht1wf (fun _ _ h0 => by cases h0)
    unfold holdsAt at ht1' ⊢
    rw [h1, h2]
    exact ht1'
  | @inst_term g1 t1 fsub _ hfwf hd1 ih =>
    have ⟨hg1wf, ht1wf⟩ := hol_derivable_wf hsig hd1
    intro ρ fenv hhyps
    let fenv' : FEnv M ρ := fun id σ =>
      match listLookup (id, σ) fsub with
      | some u => evalTm M sig ρ fenv (defaultBEnv M ρ) [] u σ
      | none => fenv id σ
    have hhyps' : ∀ h ∈ g1, holdsAt M sig ρ fenv' h := by
      intro h hm
      have hh := hhyps (tmSubstFVar fsub h) (List.mem_map_of_mem hm)
      have heq := evalTm_substFVar (M := M) (ρ := ρ) (fenv := fenv) (benv := defaultBEnv M ρ)
        hfwf (hg1wf h hm)
      unfold holdsAt at hh ⊢
      rw [← heq]
      exact hh
    have ht1' := ih ρ fenv' hhyps'
    have heq := evalTm_substFVar (M := M) (ρ := ρ) (fenv := fenv) (benv := defaultBEnv M ρ)
      hfwf ht1wf
    unfold holdsAt at ht1' ⊢
    rw [heq]
    exact ht1'
  | hol_eta =>
    intro ρ fenv _
    exact hol_ax_eta_sound M sig ρ fenv
  | hol_choice =>
    intro ρ fenv _
    exact hol_ax_choice_sound M sig ρ fenv
  | hol_infinity =>
    intro ρ fenv _
    exact hol_ax_infinity_sound M sig ρ fenv
  | ref_ctx hmem _ =>
    intro ρ fenv _
    exact hctx _ hmem ρ fenv

/-- **Theorem 1 (`hol_derivable_sound`):** Soundness of all 14 clauses of `HolDerivable`
    over any signature extension `sig_extends sig sig'` and any valid HOL-W model `M` of `sig'`. -/
theorem hol_derivable_sound
    {sig sig' : Sig} {M : Model} {ctx : List HTm} {c : HTm}
    (_hext : sig_extends sig sig')
    (hvm : valid_model M sig')
    (hctx : ∀ h ∈ ctx, satisfies M sig' h)
    (hd : HolDerivable sig' ctx [] c) :
    satisfies M sig' c := by
  intro ρ fenv
  exact hol_derivable_sequent_sound hvm hctx hd ρ fenv (fun _ hm => by cases hm)

/-! ## Section 13: Conservative Model Extension (`model_extend`), `prov_holw_sound` & Consistency -/

/-- Auxiliary base model used to evaluate types for `extendModel`. -/
def extendModelBase (M : Model) (sig : Sig) : Model :=
  { indTy := M.indTy
    indInf := M.indInf
    tyCtor := fun c args => if (sigCtorArity sig c).isSome then M.tyCtor c args else semUnit
    constVal := M.constVal }

/-- Conservative model extension (§3.3): interpret `sig' \ sig` with singleton types (`semUnit`)
    and `Classical.choice`-picked constant values, agreeing identically with `M` on `sig`. -/
noncomputable def extendModel (M : Model) (sig sig' : Sig) : Model :=
  { indTy := M.indTy
    indInf := M.indInf
    tyCtor := (extendModelBase M sig).tyCtor
    constVal := fun c args =>
      if (sigConstSig sig c).isSome then M.constVal c args
      else match sigConstSig sig' c with
        | some (_, sigTy) =>
            let T := evalTy (extendModelBase M sig) (tyArgsEnv args) sigTy
            ⟨T, Classical.choice T.inhabited⟩
        | none => ⟨semUnit, ()⟩ }

theorem evalTy_model_congr {M1 M2 : Model}
    (hind : M1.indTy = M2.indTy)
    (hctor : ∀ c ds, M1.tyCtor c ds = M2.tyCtor c ds)
    (ρ : Nat → SemTy) :
    ∀ t : HTy, evalTy M1 ρ t = evalTy M2 ρ t := by
  intro t
  induction t using HTy.ind with
  | hvar _ => rfl
  | happ c args ih =>
    rw [evalTy_app, evalTy_app]
    have hmap : args.map (evalTy M1 ρ) = args.map (evalTy M2 ρ) :=
      List.map_congr_left (fun a ha => ih a ha)
    rw [hmap]
    cases args.map (evalTy M2 ρ) with
    | nil => simp [evalTyApp, hind, hctor]
    | cons a l1 =>
      cases l1 with
      | nil => simp [evalTyApp, hctor]
      | cons b l2 =>
        cases l2 with
        | nil => simp [evalTyApp, hctor]
        | cons _ _ => simp [evalTyApp, hctor]

theorem evalTy_extendModel_base (M : Model) (sig sig' : Sig) (ρ : Nat → SemTy) (t : HTy) :
    evalTy (extendModelBase M sig) ρ t = evalTy (extendModel M sig sig') ρ t :=
  evalTy_model_congr (M1 := extendModelBase M sig) (M2 := extendModel M sig sig')
    rfl (fun _ _ => rfl) ρ t

theorem evalTy_extendModel (M : Model) (sig sig' : Sig) (ρ : Nat → SemTy) :
    ∀ {t : HTy}, ty_wf sig t →
      evalTy (extendModel M sig sig') ρ t = evalTy M ρ t := by
  intro t
  induction t using HTy.ind with
  | hvar _ => intro _; rfl
  | happ c args ih =>
    intro hwf
    simp only [ty_wf_app] at hwf
    obtain ⟨⟨ar, hca, _⟩, hall⟩ := hwf
    rw [evalTy_app, evalTy_app]
    have hmap : args.map (evalTy (extendModel M sig sig') ρ) = args.map (evalTy M ρ) :=
      List.map_congr_left (fun a ha => ih a ha (hall a ha))
    rw [hmap]
    cases args.map (evalTy M ρ) with
    | nil => simp [evalTyApp, extendModel, extendModelBase, hca]
    | cons a l1 =>
      cases l1 with
      | nil => simp [evalTyApp, extendModel, extendModelBase, hca]
      | cons b l2 =>
        cases l2 with
        | nil => simp [evalTyApp, extendModel, extendModelBase, hca]
        | cons _ _ => simp [evalTyApp, extendModel, extendModelBase, hca]

theorem valid_model_extendModel {M : Model} {sig sig' : Sig}
    (hext : sig_extends sig sig') (hvm : valid_model M sig) :
    valid_model (extendModel M sig sig') sig' := by
  refine ⟨hext.1, ?_⟩
  intro c ar sigTy hcgt hcs' args hlen
  cases hcs : sigConstSig sig c with
  | some p =>
    cases p with
    | mk ar0 sigTy0 =>
      have hval : ((extendModel M sig sig').constVal c args).1 = (M.constVal c args).1 := by
        simp [extendModel, hcs]
      rw [hval]
      have hcs0' := sig_extends_constSig hext hcs
      rw [hcs'] at hcs0'
      cases hcs0'
      have hty_eq := hvm.2 c ar sigTy hcgt hcs args hlen
      have ⟨hst_wf, _⟩ := sigConstSig_wf hvm.1 hcs
      rw [hty_eq, evalTy_extendModel M sig sig' (tyArgsEnv args) hst_wf]
  | none =>
    have hval : ((extendModel M sig sig').constVal c args).1 =
        evalTy (extendModelBase M sig) (tyArgsEnv args) sigTy := by
      simp [extendModel, hcs, hcs']
    rw [hval]
    exact evalTy_extendModel_base M sig sig' (tyArgsEnv args) sigTy

theorem evalTm_extendModel {M : Model} {sig sig' : Sig}
    (hext : sig_extends sig sig') (hvm : valid_model M sig)
    {ρ : Nat → SemTy} {fenv : FEnv M ρ} {benv : BEnv M ρ}
    {fenv' : FEnv (extendModel M sig sig') ρ} {benv' : BEnv (extendModel M sig sig') ρ}
    (hf_agree : ∀ id τ, ty_wf sig τ → HEq (fenv' id τ) (fenv id τ))
    (hb_agree : ∀ i τ, ty_wf sig τ → HEq (benv' i τ) (benv i τ))
    {tyEnv : List HTy} {t : HTm} {ty : HTy}
    (ht : tm_has_ty sig tyEnv t ty) :
    HEq (evalTm (extendModel M sig sig') sig' ρ fenv' benv' tyEnv t ty)
        (evalTm M sig ρ fenv benv tyEnv t ty) := by
  let M' := extendModel M sig sig'
  induction ht generalizing benv benv' with
  | @bvar env i ty hwf _ =>
    exact hb_agree i ty hwf
  | @fvar env id ty hwf =>
    exact hf_agree id ty hwf
  | @const env c tys ar sigTy hcs hlen hall =>
    simp only [evalTm]
    have ⟨hst_wf, hmax⟩ := sigConstSig_wf hvm.1 hcs
    rw [← hlen] at hmax
    by_cases hc0 : c = CONST_EQ
    · subst hc0
      simp only [sigConstSig, CONST_EQ, ite_true] at hcs
      cases hcs
      cases tys with
      | nil => simp at hlen
      | cons τ rest =>
        cases rest with
        | cons _ _ => simp at hlen
        | nil =>
          have hτ := hall τ List.mem_cons_self
          have hτeq := evalTy_extendModel M sig sig' ρ hτ
          have htyeq : tySubstList [τ] (htyFun (.var 0) (htyFun (.var 0) htyBool)) =
              htyFun τ (htyFun τ htyBool) := by simp [htyFun, htyBool]
          rw [htyeq, evalConst_eq, evalConst_eq]
          exact heq_semEq hτeq
    · by_cases hc1 : c = CONST_CHOICE
      · subst hc1
        simp only [sigConstSig, CONST_EQ, CONST_CHOICE, ite_true] at hcs
        cases hcs
        cases tys with
        | nil => simp at hlen
        | cons τ rest =>
          cases rest with
          | cons _ _ => simp at hlen
          | nil =>
            have hτ := hall τ List.mem_cons_self
            have hτeq := evalTy_extendModel M sig sig' ρ hτ
            have htyeq : tySubstList [τ] (htyFun (htyFun (.var 0) htyBool) (.var 0)) =
                htyFun (htyFun τ htyBool) τ := by simp [htyFun, htyBool]
            rw [htyeq, evalConst_choice, evalConst_choice]
            exact heq_semChoice hτeq
      · have hcgt : c > 1 := by
          unfold CONST_EQ at hc0
          unfold CONST_CHOICE at hc1
          omega
        have hargs_eq : tys.map (evalTy M' ρ) = tys.map (evalTy M ρ) := by
          apply List.map_congr_left
          intro a ha
          exact evalTy_extendModel M sig sig' ρ (hall a ha)
        have hcv_eq : M'.constVal c (tys.map (evalTy M' ρ)) = M.constVal c (tys.map (evalTy M ρ)) := by
          rw [hargs_eq]
          simp [M', extendModel, hcs]
        have hty2 : (M.constVal c (tys.map (evalTy M ρ))).1 =
            evalTy M ρ (tySubstList tys sigTy) := by
          rw [hvm.2 c ar sigTy hcgt hcs (tys.map (evalTy M ρ)) (by simpa using hlen),
              ← evalTy_substList M ρ tys hmax]
        have hres_wf : ty_wf sig (tySubstList tys sigTy) := ty_wf_tySubstList hall hst_wf
        have hty1 : (M'.constVal c (tys.map (evalTy M' ρ))).1 =
            evalTy M' ρ (tySubstList tys sigTy) := by
          rw [hcv_eq, hty2, evalTy_extendModel M sig sig' ρ hres_wf]
        change HEq (evalConst M' ρ c tys (tySubstList tys sigTy))
                   (evalConst M ρ c tys (tySubstList tys sigTy))
        rw [evalConst_other hc0 hc1 hty1, evalConst_other hc0 hc1 hty2]
        have hleft := heq_semCast hty1 (M'.constVal c (tys.map (evalTy M' ρ))).2
        have hright := heq_semCast hty2 (M.constVal c (tys.map (evalTy M ρ))).2
        have hmid : HEq (M'.constVal c (tys.map (evalTy M' ρ))).2
            (M.constVal c (tys.map (evalTy M ρ))).2 := by
          rw [hcv_eq]
        exact hleft.trans (hmid.trans hright.symm)
  | @app env f x dom cod hf hx ihf ihx =>
    have hx' := sig_extends_tm_has_ty hext hx
    rw [evalTm_app_eq hx', evalTm_app_eq hx]
    have hdom_wf := tm_has_ty_ty_wf hvm.1 hx
    have hcod_wf := (ty_wf_fun_inv (tm_has_ty_ty_wf hvm.1 hf)).2
    have hdom := congrArg SemTy.Carrier (evalTy_extendModel M sig sig' ρ hdom_wf)
    have hcod := congrArg SemTy.Carrier (evalTy_extendModel M sig sig' ρ hcod_wf)
    exact heq_app hdom hcod _ _ _ _ (ihf hb_agree) (ihx hb_agree)
  | @abs env dom body cod hdom hbody ihb =>
    rw [evalTm_abs_eq, evalTm_abs_eq]
    have hcod_wf := tm_has_ty_ty_wf hvm.1 hbody
    have hdom_eq := congrArg SemTy.Carrier (evalTy_extendModel M sig sig' ρ hdom)
    have hcod_eq := congrArg SemTy.Carrier (evalTy_extendModel M sig sig' ρ hcod_wf)
    apply heq_funext hdom_eq hcod_eq
    intro x' x hxx'
    apply ihb
    intro i τ hτ
    cases i with
    | zero =>
      simp only [pushBEnv]
      split
      · next h =>
        subst h
        exact hxx'
      · exact heq_choice (evalTy_extendModel M sig sig' ρ hτ)
    | succ j =>
      exact hb_agree j τ hτ

/-- **Conservative Model Extension (`model_extend`):** Any valid model `M` of `sig` extends to a
    valid model `M'` of `sig'` agreeing on satisfaction of every `sig`-well-typed formula. -/
theorem model_extend {sig sig' : Sig} {M : Model}
    (hext : sig_extends sig sig') (hvm : valid_model M sig) :
    ∃ M' : Model, valid_model M' sig' ∧
      ∀ a, tm_has_ty sig [] a htyBool → (satisfies M' sig' a ↔ satisfies M sig a) := by
  classical
  let M' := extendModel M sig sig'
  refine ⟨M', valid_model_extendModel hext hvm, ?_⟩
  intro a ha
  constructor
  · intro hsat' ρ fenv
    let fenv' : FEnv M' ρ := fun id τ =>
      if h : ty_wf sig τ then
        (evalTy_extendModel M sig sig' ρ h).symm ▸ fenv id τ
      else Classical.choice (evalTy M' ρ τ).inhabited
    have hfa : ∀ id τ, ty_wf sig τ → HEq (fenv' id τ) (fenv id τ) := by
      intro id τ hτ
      simp only [fenv', hτ, ↓reduceDIte]
      exact heq_semCast (evalTy_extendModel M sig sig' ρ hτ).symm (fenv id τ)
    have hba : ∀ i τ, ty_wf sig τ → HEq (defaultBEnv M' ρ i τ) (defaultBEnv M ρ i τ) :=
      fun _ τ hτ => heq_choice (evalTy_extendModel M sig sig' ρ hτ)
    have heq := eq_of_heq (evalTm_extendModel hext hvm hfa hba ha)
    unfold holdsAt
    rw [← heq]
    exact hsat' ρ fenv'
  · intro hsat ρ fenv'
    let fenv : FEnv M ρ := fun id τ =>
      if h : ty_wf sig τ then
        (evalTy_extendModel M sig sig' ρ h) ▸ fenv' id τ
      else Classical.choice (evalTy M ρ τ).inhabited
    have hfa : ∀ id τ, ty_wf sig τ → HEq (fenv' id τ) (fenv id τ) := by
      intro id τ hτ
      simp only [fenv, hτ, ↓reduceDIte]
      exact (heq_semCast (evalTy_extendModel M sig sig' ρ hτ) (fenv' id τ)).symm
    have hba : ∀ i τ, ty_wf sig τ → HEq (defaultBEnv M' ρ i τ) (defaultBEnv M ρ i τ) :=
      fun _ τ hτ => heq_choice (evalTy_extendModel M sig sig' ρ hτ)
    have heq := eq_of_heq (evalTm_extendModel hext hvm hfa hba ha)
    unfold holdsAt
    rw [heq]
    exact hsat ρ fenv

/-- **End-to-End Reflection Soundness (`prov_holw_sound`, Lock 1 §3.3 & §5.7(c)):**
    Combines Theorem 2 (`encode_pkg_injective`), conservative model extension (`model_extend`),
    and Theorem 1 (`hol_derivable_sound`). -/
theorem prov_holw_sound
    {sig : Sig} {ctx : List HTm} {c : HTm} {M : Model}
    (hpwf : pkg_wf sig ctx c)
    (hctx_ty : ∀ h ∈ ctx, tm_has_ty sig [] h htyBool)
    (hc_ty : tm_has_ty sig [] c htyBool)
    (hprov : Prov_HOLW (encode_pkg sig ctx c))
    (hvm : valid_model M sig)
    (hctx_sat : ∀ h ∈ ctx, satisfies M sig h) :
    satisfies M sig c := by
  obtain ⟨sig0, ctx0, c0, sig', henc, hpwf0, hext, _, _, hderiv⟩ := hprov
  have ⟨hsig_eq, hctx_eq, hc_eq⟩ := encode_pkg_injective sig0 sig ctx0 ctx c0 c hpwf0 hpwf henc
  rw [hsig_eq] at hext
  rw [hctx_eq, hc_eq] at hderiv
  obtain ⟨M', hvm', hagree⟩ := model_extend hext hvm
  have hctx_sat' : ∀ h ∈ ctx, satisfies M' sig' h :=
    fun h hm => (hagree h (hctx_ty h hm)).mpr (hctx_sat h hm)
  have hc_sat' : satisfies M' sig' c := hol_derivable_sound hext hvm' hctx_sat' hderiv
  exact (hagree c hc_ty).mp hc_sat'

/-- Base model with `indTy := Nat` and `tyCtor := semUnit`. -/
def canonicalModelBase : Model :=
  { indTy := ⟨Nat, ⟨0⟩⟩
    indInf := ⟨Nat.succ, fun _ _ h => Nat.succ.inj h, fun h => by
      obtain ⟨x, hx⟩ := h 0; cases hx⟩
    tyCtor := fun _ _ => semUnit
    constVal := fun _ _ => ⟨semUnit, ()⟩ }

/-- Existence of a standard HOL-W model for any well-formed signature `sig`. -/
noncomputable def canonicalModel (sig : Sig) : Model :=
  { indTy := canonicalModelBase.indTy
    indInf := canonicalModelBase.indInf
    tyCtor := canonicalModelBase.tyCtor
    constVal := fun c args =>
      match sigConstSig sig c with
      | some (_, sigTy) =>
          let T := evalTy canonicalModelBase (tyArgsEnv args) sigTy
          ⟨T, Classical.choice T.inhabited⟩
      | none => ⟨semUnit, ()⟩ }

theorem exists_valid_model {sig : Sig} (hsig : sig_wf sig) :
    ∃ M : Model, valid_model M sig := by
  refine ⟨canonicalModel sig, hsig, ?_⟩
  intro c ar sigTy _ hcs args _
  have hval : ((canonicalModel sig).constVal c args).1 =
      evalTy canonicalModelBase (tyArgsEnv args) sigTy := by
    simp [canonicalModel, hcs]
  rw [hval]
  exact evalTy_model_congr (M1 := canonicalModelBase) (M2 := canonicalModel sig)
    rfl (fun _ _ => rfl) (tyArgsEnv args) sigTy

/-- Logical consistency of the 14-clause HOL-W logic: `htmFalse` is not derivable from empty ctx. -/
theorem hol_derivable_consistent {sig : Sig} (hsig : sig_wf sig) :
    ¬ HolDerivable sig [] [] htmFalse := by
  intro hd
  obtain ⟨M, hvm⟩ := exists_valid_model hsig
  have hsat := hol_derivable_sound (sig_extends_refl hsig) hvm (fun _ hm => by cases hm) hd
  have h0 := hsat (fun _ => semBool) (fun _ ty => Classical.choice (evalTy M (fun _ => semBool) ty).inhabited)
  unfold holdsAt at h0
  rw [evalTm_false] at h0
  cases h0

/-! ## Section 14: Concrete Byte-Exact & Reflection Sanity Checks -/

theorem canon_type_var0_bytes :
    canon_type (.var 0) = [0x00, 0x00, 0x00] := rfl

theorem canon_type_var_le16_bytes :
    canon_type (.var 0x0102) = [0x00, 0x02, 0x01] := rfl

theorem canon_type_bool_bytes :
    canon_type htyBool = [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := rfl

theorem canon_term_bvar0_bool_bytes :
    canon_term (.bvar 0 htyBool) =
      [0x10, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := rfl

theorem canon_term_fvar_bytes :
    canon_term (.fvar 0x01020304 (.var 7)) =
      [0x11, 0x04, 0x03, 0x02, 0x01, 0x00, 0x07, 0x00] := rfl

theorem canon_term_const_bytes :
    canon_term (.const CONST_EQ [.var 0]) =
      [0x12, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00] := rfl

theorem canon_term_app_abs_bytes :
    canon_term (.app (.abs (.var 0) (.bvar 0 (.var 0))) (.fvar 1 (.var 0))) =
      [0x13,
       0x14, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x11, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := rfl

theorem encode_pkg_layout_bytes :
    let sig : Sig := ⟨[(3, 0)], [(5, (0, .app 3 []))]⟩
    let claim : HTm := .fvar 0 htyBool
    encode_pkg sig [claim] claim =
      -- n_tyc = 1, entry (ext=3, arity=0)
      [0x01, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00,
      -- n_const = 1, entry (ext=5, arity=0, ty = App(3, []))
       0x01, 0x00, 0x00, 0x00, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x01, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00,
      -- n_ctx = 1, ctx[0] = FVar(0, bool)
       0x01, 0x00, 0x00, 0x00,
       0x11, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      -- claim = FVar(0, bool)
       0x11, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := rfl

theorem prov_holw_refl_example :
    Prov_HOLW (encode_pkg emptySig [] (htmEq htyBool htmTrue htmTrue)) := by
  have htrue : tm_has_ty emptySig [] htmTrue htyBool := tm_has_ty_true emptySig []
  have hcl_ty : tm_has_ty emptySig [] (htmEq htyBool htmTrue htmTrue) htyBool :=
    tm_has_ty_eq_intro (ty_wf_bool emptySig) htrue htrue
  have hbool_rng : tyInRange htyBool := by
    simp [htyBool, TY_BOOL, POW2_32, POW2_16]
  have hbb_rng : tyInRange (htyFun htyBool htyBool) := by
    simp [htyFun, TY_FUN, POW2_32, POW2_16, hbool_rng]
  have htrue_rng : tmInRange htmTrue := by
    refine ⟨⟨⟨by decide, by decide, ?_⟩, ⟨hbool_rng, by decide, hbool_rng⟩⟩,
            ⟨hbool_rng, by decide, hbool_rng⟩⟩
    intro τ hτ
    cases hτ with
    | head => exact hbb_rng
    | tail _ h2 => cases h2
  have hcl_rng : tmInRange (htmEq htyBool htmTrue htmTrue) := by
    refine ⟨⟨⟨by decide, by decide, ?_⟩, htrue_rng⟩, htrue_rng⟩
    intro τ hτ
    cases hτ with
    | head => exact hbool_rng
    | tail _ h2 => cases h2
  have hpwf : pkg_wf emptySig [] (htmEq htyBool htmTrue htmTrue) :=
    ⟨sig_wf_empty, by decide, (fun _ hm => by cases hm), hcl_rng⟩
  exact ⟨emptySig, [], htmEq htyBool htmTrue htmTrue, emptySig, rfl, hpwf,
         sig_extends_refl sig_wf_empty, (fun _ hm => by cases hm), hcl_ty,
         HolDerivable.refl htrue⟩

end SeedProofs.ProvHolw

/-! ## Section 15: Mechanical Axiom Audit (`#print axioms`) -/

#print axioms SeedProofs.ProvHolw.canon_type_prefix_free
#print axioms SeedProofs.ProvHolw.canon_term_prefix_free
#print axioms SeedProofs.ProvHolw.encode_pkg_prefix_free
#print axioms SeedProofs.ProvHolw.encode_pkg_injective
#print axioms SeedProofs.ProvHolw.inferTy_iff_tm_has_ty
#print axioms SeedProofs.ProvHolw.hol_derivable_wf
#print axioms SeedProofs.ProvHolw.hol_ax_eta_sound
#print axioms SeedProofs.ProvHolw.hol_ax_choice_sound
#print axioms SeedProofs.ProvHolw.hol_ax_infinity_sound
#print axioms SeedProofs.ProvHolw.hol_derivable_sequent_sound
#print axioms SeedProofs.ProvHolw.hol_derivable_sound
#print axioms SeedProofs.ProvHolw.model_extend
#print axioms SeedProofs.ProvHolw.prov_holw_sound
#print axioms SeedProofs.ProvHolw.exists_valid_model
#print axioms SeedProofs.ProvHolw.hol_derivable_consistent
#print axioms SeedProofs.ProvHolw.canon_type_var0_bytes
#print axioms SeedProofs.ProvHolw.canon_type_var_le16_bytes
#print axioms SeedProofs.ProvHolw.canon_type_bool_bytes
#print axioms SeedProofs.ProvHolw.canon_term_bvar0_bool_bytes
#print axioms SeedProofs.ProvHolw.canon_term_fvar_bytes
#print axioms SeedProofs.ProvHolw.canon_term_const_bytes
#print axioms SeedProofs.ProvHolw.canon_term_app_abs_bytes
#print axioms SeedProofs.ProvHolw.encode_pkg_layout_bytes
#print axioms SeedProofs.ProvHolw.prov_holw_refl_example
