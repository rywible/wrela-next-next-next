import Metatheory.DetWasmRefl
import Metatheory.PolyWasm

namespace Metatheory.HolCore

open Metatheory.DetWasmRefl

/-- Branded content hash for registered deterministic Wasm modules. -/
structure WasmHash where
  bytes : ByteArray
deriving DecidableEq

/-- Module registry mapping content hashes to raw `.wasm` module bytes. -/
abbrev ModuleEnv := WasmHash → Option ByteArray

/-- Core HOL-W simple types with type variables and reflection base types. -/
inductive HolType where
  | var (id : Nat)
  | bool
  | bytes
  | hash
  | u64
  | outcome
  | u32
  | arr (dom cod : HolType)
deriving DecidableEq, Repr

/-- Built-in HOL-W constants matching `core/src/hol.rs`. -/
inductive HolConst where
  | eq
  | evalWasm
  | choice
  | wasmDecodeOk
  | wasmStep
  | wasmIsOk
deriving DecidableEq, Repr

/-- Locally nameless HOL-W terms matching `core/src/hol.rs::TermKind`. -/
inductive HolTerm where
  | bvar (idx : Nat) (ty : HolType)
  | fvar (id : Nat) (ty : HolType)
  | const (c : HolConst) (tyArgs : List HolType)
  | app (f a : HolTerm)
  | abs (domTy : HolType) (body : HolTerm)
  | hashLit (h : WasmHash)
  | bytesLit (b : ByteArray)
  | u32Lit (v : UInt32)
  | u64Lit (v : UInt64)
  | outcomeLit (o : VmOutcome)
deriving DecidableEq

/-- Wasm reflection axiom families matching `core/src/wasm_axioms.rs::WasmAxiomKind`. -/
inductive WasmAxiomKind where
  | decodeDeterminism
  | fuelMonotonicity
  | outOfFuelZero
  | aluIdentity (op : SymbolicAluOp)
  | aluStepEval (op : SymbolicAluOp) (a b : UInt32)
deriving DecidableEq, Repr

/-- Foundational axioms mechanized in the HOL-W core metatheory. -/
inductive FoundationalAxiomKind where
  | holEta
  | holChoice
  | wasm (wk : WasmAxiomKind)
deriving DecidableEq, Repr

-- ============================================================================
-- Typing, substitution, and locally nameless operations
-- ============================================================================

def constType? : HolConst → List HolType → Option HolType
  | .eq, [α] => some (.arr α (.arr α .bool))
  | .choice, [α] => some (.arr (.arr α .bool) α)
  | .evalWasm, [] => some (.arr .hash (.arr .bytes (.arr .u64 .outcome)))
  | .wasmDecodeOk, [] => some (.arr .hash .bool)
  | .wasmStep, [] => some (.arr .u32 (.arr .u32 (.arr .u32 .u32)))
  | .wasmIsOk, [] => some (.arr .outcome .bool)
  | _, _ => none

/-- Computable unique type inference in a bound-variable context `bctx` (innermost at index 0). -/
def typeOf? (bctx : List HolType) : HolTerm → Option HolType
  | .bvar i ty =>
    match bctx[i]? with
    | some ty' => if ty' == ty then some ty else none
    | none => none
  | .fvar _ ty => some ty
  | .const c args => constType? c args
  | .app f a =>
    match typeOf? bctx f, typeOf? bctx a with
    | some (.arr dom cod), some aty => if dom == aty then some cod else none
    | _, _ => none
  | .abs domTy body =>
    match typeOf? (domTy :: bctx) body with
    | some codTy => some (.arr domTy codTy)
    | none => none
  | .hashLit _ => some .hash
  | .bytesLit _ => some .bytes
  | .u32Lit _ => some .u32
  | .u64Lit _ => some .u64
  | .outcomeLit _ => some .outcome

def containsFVar (x : Nat) (ty : HolType) : HolTerm → Bool
  | .fvar id vty => id == x && vty == ty
  | .app f a => containsFVar x ty f || containsFVar x ty a
  | .abs _ b => containsFVar x ty b
  | _ => false

def abstractFVar (x : Nat) (ty : HolType) (depth : Nat) : HolTerm → HolTerm
  | .fvar id vty => if id == x && vty == ty then .bvar depth ty else .fvar id vty
  | .app f a => .app (abstractFVar x ty depth f) (abstractFVar x ty depth a)
  | .abs domTy b => .abs domTy (abstractFVar x ty (depth + 1) b)
  | t => t

def instantiateBVar (target : Nat) (arg : HolTerm) : HolTerm → HolTerm
  | .bvar i ty =>
    if i == target then arg
    else if i > target then .bvar (i - 1) ty
    else .bvar i ty
  | .app f a => .app (instantiateBVar target arg f) (instantiateBVar target arg a)
  | .abs domTy b => .abs domTy (instantiateBVar (target + 1) arg b)
  | t => t

def lookupTySubst (s : List (Nat × HolType)) (v : Nat) : HolType :=
  match s with
  | [] => .var v
  | (k, ty) :: rest => if k == v then ty else lookupTySubst rest v

def substType (σ : Nat → HolType) : HolType → HolType
  | .var v => σ v
  | .bool => .bool
  | .bytes => .bytes
  | .hash => .hash
  | .u64 => .u64
  | .outcome => .outcome
  | .u32 => .u32
  | .arr a b => .arr (substType σ a) (substType σ b)

def substTypeTerm (σ : Nat → HolType) : HolTerm → HolTerm
  | .bvar i ty => .bvar i (substType σ ty)
  | .fvar id ty => .fvar id (substType σ ty)
  | .const c args => .const c (args.map (substType σ))
  | .app f a => .app (substTypeTerm σ f) (substTypeTerm σ a)
  | .abs domTy body => .abs (substType σ domTy) (substTypeTerm σ body)
  | .hashLit h => .hashLit h
  | .bytesLit b => .bytesLit b
  | .u32Lit v => .u32Lit v
  | .u64Lit v => .u64Lit v
  | .outcomeLit o => .outcomeLit o

def lookupFVar (θ : List (Nat × HolType × HolTerm)) (id : Nat) (ty : HolType) : Option HolTerm :=
  match θ with
  | [] => none
  | (k, kt, repl) :: rest =>
    if k == id && kt == ty then some repl else lookupFVar rest id ty

def substFVars (θ : List (Nat × HolType × HolTerm)) : HolTerm → HolTerm
  | .fvar id ty =>
    match lookupFVar θ id ty with
    | some repl => repl
    | none => .fvar id ty
  | .app f a => .app (substFVars θ f) (substFVars θ a)
  | .abs domTy body => .abs domTy (substFVars θ body)
  | t => t

-- ============================================================================
-- Derived HOL Light connectives and Wasm reflection term builders
-- ============================================================================

def mkEq (ty : HolType) (lhs rhs : HolTerm) : HolTerm :=
  .app (.app (.const .eq [ty]) lhs) rhs

def mkTrue : HolTerm :=
  let idBool := HolTerm.abs .bool (.bvar 0 .bool)
  mkEq (.arr .bool .bool) idBool idBool

def mkFalse : HolTerm :=
  let idBool := HolTerm.abs .bool (.bvar 0 .bool)
  let constTrue := HolTerm.abs .bool mkTrue
  mkEq (.arr .bool .bool) idBool constTrue

def mkAnd (p q : HolTerm) : HolTerm :=
  let bbb := HolType.arr .bool (.arr .bool .bool)
  let f := HolTerm.bvar 0 bbb
  let lhs := HolTerm.abs bbb (.app (.app f p) q)
  let rhs := HolTerm.abs bbb (.app (.app f mkTrue) mkTrue)
  mkEq (.arr bbb .bool) lhs rhs

def mkImp (p q : HolTerm) : HolTerm :=
  mkEq .bool (mkAnd p q) p

def mkNot (p : HolTerm) : HolTerm :=
  mkImp p mkFalse

def mkEvalWasm (h inp fuel : HolTerm) : HolTerm :=
  .app (.app (.app (.const .evalWasm []) h) inp) fuel

def mkWasmStep (opByte : UInt8) (a b : HolTerm) : HolTerm :=
  .app (.app (.app (.const .wasmStep []) (.u32Lit opByte.toUInt32)) a) b

/-- Exact term schema for each foundational axiom matching `core/src/hol.rs` and `core/src/wasm_axioms.rs`. -/
def axiomTerm : FoundationalAxiomKind → HolTerm
  | .holEta =>
    let ab := HolType.arr (.var 0) (.var 1)
    let f := HolTerm.fvar 0 ab
    let x := HolTerm.bvar 0 (.var 0)
    mkEq ab (.abs (.var 0) (.app f x)) f
  | .holChoice =>
    let a := HolType.var 0
    let p := HolTerm.fvar 0 (.arr a .bool)
    let x := HolTerm.fvar 1 a
    let choiceP := HolTerm.app (.const .choice [a]) p
    mkImp (.app p x) (.app p choiceP)
  | .wasm .decodeDeterminism =>
    let h1 := HolTerm.fvar 0 .hash
    let h2 := HolTerm.fvar 1 .hash
    let d1 := HolTerm.app (.const .wasmDecodeOk []) h1
    let d2 := HolTerm.app (.const .wasmDecodeOk []) h2
    mkImp (mkEq .hash h1 h2) (mkEq .bool d1 d2)
  | .wasm .fuelMonotonicity =>
    let h := HolTerm.fvar 0 .hash
    let inp := HolTerm.fvar 1 .bytes
    let f1 := HolTerm.fvar 2 .u64
    let f2 := HolTerm.fvar 3 .u64
    let e1 := mkEvalWasm h inp f1
    let e2 := mkEvalWasm h inp f2
    let oof := HolTerm.outcomeLit (.trap .outOfFuel)
    let ne1 := mkNot (mkEq .outcome e1 oof)
    let ne2 := mkNot (mkEq .outcome e2 oof)
    mkImp (mkAnd ne1 ne2) (mkEq .outcome e1 e2)
  | .wasm .outOfFuelZero =>
    let h := HolTerm.fvar 0 .hash
    let inp := HolTerm.fvar 1 .bytes
    let fuel := HolTerm.fvar 2 .u64
    let okRun := HolTerm.app (.const .wasmIsOk []) (mkEvalWasm h inp fuel)
    let eval0 := mkEvalWasm h inp (.u64Lit 0)
    let oof := HolTerm.outcomeLit (.trap .outOfFuel)
    mkImp okRun (mkEq .outcome eval0 oof)
  | .wasm (.aluIdentity op) =>
    let a := HolTerm.fvar 0 .u32
    let z := HolTerm.u32Lit 0
    let one := HolTerm.u32Lit 1
    let b := op.opcodeByte
    let (lhs, rhs) := match op with
      | .i32Add | .i32Shl | .i32ShrU => (mkWasmStep b a z, a)
      | .i32Mul                      => (mkWasmStep b a one, a)
      | .i32Sub | .i32Xor            => (mkWasmStep b a a, z)
      | .i32And | .i32Or             => (mkWasmStep b a a, a)
      | .i32Eq | .i32LeS | .i32GeU   => (mkWasmStep b a a, one)
      | .i32Ne | .i32LtU             => (mkWasmStep b a a, z)
      | .i32Eqz                      => (mkWasmStep b a z, mkWasmStep SymbolicAluOp.i32Eq.opcodeByte a z)
    mkEq .u32 lhs rhs
  | .wasm (.aluStepEval op a b) =>
    let lhs := mkWasmStep op.opcodeByte (.u32Lit a) (.u32Lit b)
    let rhs := HolTerm.u32Lit (op.eval a b)
    mkEq .u32 lhs rhs

-- ============================================================================
-- HOL-W deductive system: 10 HOL Light rules + foundational axioms + Wasm reflection
-- ============================================================================

/-- Derivability judgment `Γ ⊢ φ` relative to a module registry `env`. -/
inductive Derivable (env : ModuleEnv) : List HolTerm → HolTerm → Prop where
  | refl {t : HolTerm} {τ : HolType} :
      typeOf? [] t = some τ →
      Derivable env [] (mkEq τ t t)
  | trans {Γ₁ Γ₂ : List HolTerm} {τ : HolType} {l m r : HolTerm} :
      Derivable env Γ₁ (mkEq τ l m) →
      Derivable env Γ₂ (mkEq τ m r) →
      Derivable env (Γ₁ ++ Γ₂) (mkEq τ l r)
  | mkComb {Γ₁ Γ₂ : List HolTerm} {α β : HolType} {f g x y : HolTerm} :
      Derivable env Γ₁ (mkEq (.arr α β) f g) →
      Derivable env Γ₂ (mkEq α x y) →
      Derivable env (Γ₁ ++ Γ₂) (mkEq β (.app f x) (.app g y))
  | abs {Γ : List HolTerm} {x : Nat} {domTy τ : HolType} {l r : HolTerm} :
      Derivable env Γ (mkEq τ l r) →
      (∀ h ∈ Γ, containsFVar x domTy h = false) →
      Derivable env Γ
        (mkEq (.arr domTy τ)
          (.abs domTy (abstractFVar x domTy 0 l))
          (.abs domTy (abstractFVar x domTy 0 r)))
  | beta {domTy codTy : HolType} {body arg : HolTerm} :
      typeOf? [] (.abs domTy body) = some (.arr domTy codTy) →
      typeOf? [] arg = some domTy →
      Derivable env [] (mkEq codTy (.app (.abs domTy body) arg) (instantiateBVar 0 arg body))
  | assume {p : HolTerm} :
      typeOf? [] p = some .bool →
      Derivable env [p] p
  | eqMp {Γ₁ Γ₂ : List HolTerm} {p q : HolTerm} :
      Derivable env Γ₁ (mkEq .bool p q) →
      Derivable env Γ₂ p →
      Derivable env (Γ₁ ++ Γ₂) q
  | deductAntisym {Γ₁ Γ₂ : List HolTerm} {p q : HolTerm} :
      Derivable env Γ₁ p →
      Derivable env Γ₂ q →
      Derivable env (Γ₁.filter (· != q) ++ Γ₂.filter (· != p)) (mkEq .bool p q)
  | instType {Γ : List HolTerm} {φ : HolTerm} (σ : List (Nat × HolType)) :
      Derivable env Γ φ →
      Derivable env (Γ.map (substTypeTerm (lookupTySubst σ))) (substTypeTerm (lookupTySubst σ) φ)
  | instTerm {Γ : List HolTerm} {φ : HolTerm} (θ : List (Nat × HolType × HolTerm)) :
      (∀ e ∈ θ, typeOf? [] e.2.2 = some e.2.1) →
      Derivable env Γ φ →
      Derivable env (Γ.map (substFVars θ)) (substFVars θ φ)
  | axiom_ (kind : FoundationalAxiomKind) :
      Derivable env [] (axiomTerm kind)
  | wasmEval (h : WasmHash) (bs : ByteArray) (mod : NarrowModule)
      (inp : ByteArray) (fuel : UInt64) :
      env h = some bs →
      decodeNarrowWasm bs = .ok mod →
      Derivable env []
        (mkEq .outcome
          (mkEvalWasm (.hashLit h) (.bytesLit inp) (.u64Lit fuel))
          (.outcomeLit (evalNarrowBytes mod inp fuel.toNat).outcome))
  /-- Lean-only universal reflection rule. The same *free* byte input occurs on both
  sides. Bind both binaries to the registry and check each invocation's own budget. -/
  | wasmPolyEq (l r : WasmHash) (lhs rhs : ByteArray) (lf rf : UInt64) (lc rc : Nat) :
      env l = some lhs → env r = some rhs →
      PolyWasm.check lhs rhs = some (lc, rc) → lc ≤ lf.toNat → rc ≤ rf.toNat →
      Derivable env []
        (mkEq .outcome
          (mkEvalWasm (.hashLit l) (.fvar 0 .bytes) (.u64Lit lf))
          (mkEvalWasm (.hashLit r) (.fvar 0 .bytes) (.u64Lit rf)))

-- ============================================================================
-- Typing preservation lemmas
-- ============================================================================

theorem typeOf?_weaken (bctx ext : List HolType) :
    ∀ (t : HolTerm) (τ : HolType),
      typeOf? bctx t = some τ →
      typeOf? (bctx ++ ext) t = some τ
  | .bvar i ty, τ, h => by
    simp only [typeOf?] at h ⊢
    cases hGet : bctx[i]? with
    | none => rw [hGet] at h; cases h
    | some ty' =>
      rw [hGet] at h
      have ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hGet
      rw [List.getElem?_append_left hlt, hGet]
      exact h
  | .fvar _ _, _, h => h
  | .const _ _, _, h => h
  | .app f a, τ, h => by
    simp only [typeOf?] at h ⊢
    cases hf : typeOf? bctx f with
    | none => rw [hf] at h; cases h
    | some fty =>
      rw [hf] at h
      cases fty with
      | arr dom cod =>
        cases ha : typeOf? bctx a with
        | none => rw [ha] at h; cases h
        | some aty =>
          rw [ha] at h
          rw [typeOf?_weaken bctx ext f (.arr dom cod) hf]
          rw [typeOf?_weaken bctx ext a aty ha]
          exact h
      | _ => cases h
  | .abs domTy body, τ, h => by
    simp only [typeOf?] at h ⊢
    cases hb : typeOf? (domTy :: bctx) body with
    | none => rw [hb] at h; cases h
    | some codTy =>
      rw [hb] at h
      have hb' := typeOf?_weaken (domTy :: bctx) ext body codTy hb
      rw [List.cons_append] at hb'
      rw [hb']
      exact h
  | .hashLit _, _, h => h
  | .bytesLit _, _, h => h
  | .u32Lit _, _, h => h
  | .u64Lit _, _, h => h
  | .outcomeLit _, _, h => h

theorem typeOf?_abstractFVar (x : Nat) (domTy : HolType) :
    ∀ (t : HolTerm) (bctx : List HolType) (τ : HolType),
      typeOf? bctx t = some τ →
      typeOf? (bctx ++ [domTy]) (abstractFVar x domTy bctx.length t) = some τ
  | .bvar i ty, bctx, τ, h => by
    simpa [abstractFVar] using typeOf?_weaken bctx [domTy] (.bvar i ty) τ h
  | .fvar id vty, bctx, τ, h => by
    simp only [typeOf?, Option.some.injEq] at h
    subst h
    simp only [abstractFVar]
    by_cases hEq : (id == x && vty == domTy) = true
    · simp only [hEq, ↓reduceIte, typeOf?]
      have hty : vty = domTy := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hEq
        exact hEq.2
      subst hty
      simp
    · simp [hEq, typeOf?]
  | .const c args, bctx, τ, h => by simpa [abstractFVar, typeOf?] using h
  | .app f a, bctx, τ, h => by
    simp only [typeOf?, abstractFVar] at h ⊢
    cases hf : typeOf? bctx f with
    | none => rw [hf] at h; cases h
    | some fty =>
      rw [hf] at h
      cases fty with
      | arr dom cod =>
        cases ha : typeOf? bctx a with
        | none => rw [ha] at h; cases h
        | some aty =>
          rw [ha] at h
          rw [typeOf?_abstractFVar x domTy f bctx (.arr dom cod) hf]
          rw [typeOf?_abstractFVar x domTy a bctx aty ha]
          exact h
      | _ => cases h
  | .abs bty body, bctx, τ, h => by
    simp only [typeOf?, abstractFVar] at h ⊢
    cases hb : typeOf? (bty :: bctx) body with
    | none => rw [hb] at h; cases h
    | some codTy =>
      rw [hb] at h
      have ih := typeOf?_abstractFVar x domTy body (bty :: bctx) codTy hb
      simp only [List.cons_append, List.length_cons] at ih
      rw [ih]
      exact h
  | .hashLit _, _, _, h => h
  | .bytesLit _, _, _, h => h
  | .u32Lit _, _, _, h => h
  | .u64Lit _, _, _, h => h
  | .outcomeLit _, _, _, h => h

theorem typeOf?_instantiateBVar (domTy : HolType) (arg : HolTerm) (harg : typeOf? [] arg = some domTy) :
    ∀ (body : HolTerm) (bctx : List HolType) (τ : HolType),
      typeOf? (bctx ++ [domTy]) body = some τ →
      typeOf? bctx (instantiateBVar bctx.length arg body) = some τ
  | .bvar i ty, bctx, τ, h => by
    simp only [typeOf?] at h
    cases hGet : (bctx ++ [domTy])[i]? with
    | none => rw [hGet] at h; cases h
    | some ty' =>
      rw [hGet] at h
      have ⟨hlt0, _⟩ := List.getElem?_eq_some_iff.mp hGet
      have hlt : i < bctx.length + 1 := by simpa using hlt0
      by_cases hEq : i = bctx.length
      · subst hEq
        simp only [List.getElem?_append_right (Nat.le_refl bctx.length), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hGet
        subst hGet
        simp only [beq_iff_eq] at h
        split at h
        · rename_i hty
          subst hty
          injection h with hτ; subst hτ
          simp only [instantiateBVar, beq_self_eq_true, ↓reduceIte]
          simpa using typeOf?_weaken [] bctx arg domTy harg
        · cases h
      · have hilt : i < bctx.length := by omega
        have hne : (i == bctx.length) = false := beq_false_of_ne hEq
        have hngt : ¬(i > bctx.length) := by omega
        rw [List.getElem?_append_left hilt] at hGet
        simp only [instantiateBVar, hne, Bool.false_eq_true, ↓reduceIte, hngt, typeOf?, hGet]
        exact h
  | .fvar _ _, _, _, h => h
  | .const _ _, _, _, h => h
  | .app f a, bctx, τ, h => by
    simp only [typeOf?, instantiateBVar] at h ⊢
    cases hf : typeOf? (bctx ++ [domTy]) f with
    | none => rw [hf] at h; cases h
    | some fty =>
      rw [hf] at h
      cases fty with
      | arr dom cod =>
        cases ha : typeOf? (bctx ++ [domTy]) a with
        | none => rw [ha] at h; cases h
        | some aty =>
          rw [ha] at h
          rw [typeOf?_instantiateBVar domTy arg harg f bctx (.arr dom cod) hf]
          rw [typeOf?_instantiateBVar domTy arg harg a bctx aty ha]
          exact h
      | _ => cases h
  | .abs bty inner, bctx, τ, h => by
    simp only [typeOf?, instantiateBVar] at h ⊢
    cases hb : typeOf? (bty :: (bctx ++ [domTy])) inner with
    | none => rw [hb] at h; cases h
    | some codTy =>
      rw [hb] at h
      have ih := typeOf?_instantiateBVar domTy arg harg inner (bty :: bctx) codTy (by simpa using hb)
      simp only [List.length_cons] at ih
      rw [ih]
      exact h
  | .hashLit _, _, _, h => h
  | .bytesLit _, _, _, h => h
  | .u32Lit _, _, _, h => h
  | .u64Lit _, _, _, h => h
  | .outcomeLit _, _, _, h => h

theorem constType?_substType (σ : Nat → HolType) (c : HolConst) (args : List HolType) (τ : HolType)
    (h : constType? c args = some τ) :
    constType? c (args.map (substType σ)) = some (substType σ τ) := by
  cases c with
  | eq =>
    cases args with
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [constType?, Option.some.injEq] at h
        subst h; rfl
      | cons _ _ => simp [constType?] at h
    | nil => simp [constType?] at h
  | choice =>
    cases args with
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [constType?, Option.some.injEq] at h
        subst h; rfl
      | cons _ _ => simp [constType?] at h
    | nil => simp [constType?] at h
  | evalWasm =>
    cases args with
    | nil => simp only [constType?, Option.some.injEq] at h; subst h; rfl
    | cons _ _ => simp [constType?] at h
  | wasmDecodeOk =>
    cases args with
    | nil => simp only [constType?, Option.some.injEq] at h; subst h; rfl
    | cons _ _ => simp [constType?] at h
  | wasmStep =>
    cases args with
    | nil => simp only [constType?, Option.some.injEq] at h; subst h; rfl
    | cons _ _ => simp [constType?] at h
  | wasmIsOk =>
    cases args with
    | nil => simp only [constType?, Option.some.injEq] at h; subst h; rfl
    | cons _ _ => simp [constType?] at h

theorem typeOf?_substType (σ : Nat → HolType) :
    ∀ (t : HolTerm) (bctx : List HolType) (τ : HolType),
      typeOf? bctx t = some τ →
      typeOf? (bctx.map (substType σ)) (substTypeTerm σ t) = some (substType σ τ)
  | .bvar i ty, bctx, τ, h => by
    simp only [typeOf?, substTypeTerm] at h ⊢
    cases hGet : bctx[i]? with
    | none => rw [hGet] at h; cases h
    | some ty' =>
      rw [hGet] at h
      simp only [List.getElem?_map, hGet, Option.map_some]
      by_cases hEq : (ty' == ty) = true
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
        have hty : ty' = ty := beq_iff_eq.mp hEq
        subst hty; subst h
        simp
      · simp [hEq] at h
  | .fvar _ _, _, _, h => by
    simp only [typeOf?, substTypeTerm, Option.some.injEq] at h ⊢
    rw [h]
  | .const c args, _, τ, h => by
    simp only [typeOf?, substTypeTerm] at h ⊢
    exact constType?_substType σ c args τ h
  | .app f a, bctx, τ, h => by
    simp only [typeOf?, substTypeTerm] at h ⊢
    cases hf : typeOf? bctx f with
    | none => rw [hf] at h; cases h
    | some fty =>
      rw [hf] at h
      cases fty with
      | arr dom cod =>
        cases ha : typeOf? bctx a with
        | none => rw [ha] at h; cases h
        | some aty =>
          rw [ha] at h
          rw [typeOf?_substType σ f bctx (.arr dom cod) hf]
          rw [typeOf?_substType σ a bctx aty ha]
          simp only [substType]
          by_cases hEq : (dom == aty) = true
          · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
            have hda : dom = aty := beq_iff_eq.mp hEq
            subst hda; subst h
            simp
          · simp [hEq] at h
      | _ => cases h
  | .abs domTy body, bctx, τ, h => by
    simp only [typeOf?, substTypeTerm] at h ⊢
    cases hb : typeOf? (domTy :: bctx) body with
    | none => rw [hb] at h; cases h
    | some codTy =>
      rw [hb] at h
      have ih := typeOf?_substType σ body (domTy :: bctx) codTy hb
      simp only [List.map_cons] at ih
      rw [ih]
      simp only [Option.some.injEq] at h ⊢
      subst h
      rfl
  | .hashLit _, _, _, h => by simp only [typeOf?, substTypeTerm, Option.some.injEq] at h ⊢; subst h; rfl
  | .bytesLit _, _, _, h => by simp only [typeOf?, substTypeTerm, Option.some.injEq] at h ⊢; subst h; rfl
  | .u32Lit _, _, _, h => by simp only [typeOf?, substTypeTerm, Option.some.injEq] at h ⊢; subst h; rfl
  | .u64Lit _, _, _, h => by simp only [typeOf?, substTypeTerm, Option.some.injEq] at h ⊢; subst h; rfl
  | .outcomeLit _, _, _, h => by simp only [typeOf?, substTypeTerm, Option.some.injEq] at h ⊢; subst h; rfl

theorem lookupFVar_typeOf? (θ : List (Nat × HolType × HolTerm))
    (hθ : ∀ e ∈ θ, typeOf? [] e.2.2 = some e.2.1)
    (id : Nat) (ty : HolType) (repl : HolTerm)
    (hFind : lookupFVar θ id ty = some repl) :
    typeOf? [] repl = some ty := by
  induction θ with
  | nil => simp [lookupFVar] at hFind
  | cons entry rest ih =>
    rcases entry with ⟨k, kt, r⟩
    simp only [lookupFVar] at hFind
    by_cases hEq : (k == id && kt == ty) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hFind
      subst hFind
      have hkt : kt = ty := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hEq).2
      subst hkt
      exact hθ (k, kt, r) (List.mem_cons_self ..)
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hFind
      exact ih (fun e he => hθ e (List.mem_cons_of_mem _ he)) hFind

theorem typeOf?_substFVars (θ : List (Nat × HolType × HolTerm))
    (hθ : ∀ e ∈ θ, typeOf? [] e.2.2 = some e.2.1) :
    ∀ (t : HolTerm) (bctx : List HolType) (τ : HolType),
      typeOf? bctx t = some τ →
      typeOf? bctx (substFVars θ t) = some τ
  | .bvar _ _, _, _, h => h
  | .fvar id ty, bctx, τ, h => by
    simp only [typeOf?, Option.some.injEq] at h
    subst h
    simp only [substFVars]
    cases hFind : lookupFVar θ id ty with
    | none => rfl
    | some repl =>
      have hRepl := lookupFVar_typeOf? θ hθ id ty repl hFind
      simpa using typeOf?_weaken [] bctx repl ty hRepl
  | .const _ _, _, _, h => h
  | .app f a, bctx, τ, h => by
    simp only [typeOf?, substFVars] at h ⊢
    cases hf : typeOf? bctx f with
    | none => rw [hf] at h; cases h
    | some fty =>
      rw [hf] at h
      cases fty with
      | arr dom cod =>
        cases ha : typeOf? bctx a with
        | none => rw [ha] at h; cases h
        | some aty =>
          rw [ha] at h
          rw [typeOf?_substFVars θ hθ f bctx (.arr dom cod) hf]
          rw [typeOf?_substFVars θ hθ a bctx aty ha]
          exact h
      | _ => cases h
  | .abs domTy body, bctx, τ, h => by
    simp only [typeOf?, substFVars] at h ⊢
    cases hb : typeOf? (domTy :: bctx) body with
    | none => rw [hb] at h; cases h
    | some codTy =>
      rw [hb] at h
      rw [typeOf?_substFVars θ hθ body (domTy :: bctx) codTy hb]
      exact h
  | .hashLit _, _, _, h => h
  | .bytesLit _, _, _, h => h
  | .u32Lit _, _, _, h => h
  | .u64Lit _, _, _, h => h
  | .outcomeLit _, _, _, h => h

theorem typeOf?_mkEq {bctx : List HolType} {τ : HolType} {l r : HolTerm}
    (hl : typeOf? bctx l = some τ) (hr : typeOf? bctx r = some τ) :
    typeOf? bctx (mkEq τ l r) = some .bool := by
  simp [mkEq, typeOf?, constType?, hl, hr]

theorem typeOf?_mkEq_inv {bctx : List HolType} {τ : HolType} {l r : HolTerm}
    (h : typeOf? bctx (mkEq τ l r) = some .bool) :
    typeOf? bctx l = some τ ∧ typeOf? bctx r = some τ := by
  simp only [mkEq, typeOf?, constType?] at h
  cases hl : typeOf? bctx l with
  | none => rw [hl] at h; cases h
  | some lty =>
    rw [hl] at h
    by_cases h1 : (τ == lty) = true
    · simp only [h1, ↓reduceIte] at h
      have hτl : τ = lty := beq_iff_eq.mp h1
      subst hτl
      cases hr : typeOf? bctx r with
      | none => rw [hr] at h; cases h
      | some rty =>
        rw [hr] at h
        by_cases h2 : (τ == rty) = true
        · have hτr : τ = rty := beq_iff_eq.mp h2
          subst hτr
          exact ⟨rfl, rfl⟩
        · simp [h2] at h
    · simp [h1] at h

theorem typeOf?_mkTrue (bctx : List HolType) : typeOf? bctx mkTrue = some .bool := by
  simp [mkTrue, mkEq, typeOf?, constType?]

theorem typeOf?_mkFalse (bctx : List HolType) : typeOf? bctx mkFalse = some .bool := by
  simp [mkFalse, mkEq, typeOf?, constType?, typeOf?_mkTrue]

theorem typeOf?_mkAnd {p q : HolTerm}
    (hp : typeOf? [] p = some .bool) (hq : typeOf? [] q = some .bool) :
    typeOf? [] (mkAnd p q) = some .bool := by
  have hp' : typeOf? [.arr .bool (.arr .bool .bool)] p = some .bool := by
    simpa using typeOf?_weaken [] [.arr .bool (.arr .bool .bool)] p .bool hp
  have hq' : typeOf? [.arr .bool (.arr .bool .bool)] q = some .bool := by
    simpa using typeOf?_weaken [] [.arr .bool (.arr .bool .bool)] q .bool hq
  simp [mkAnd, mkEq, typeOf?, constType?, hp', hq', typeOf?_mkTrue]

theorem typeOf?_mkImp {p q : HolTerm}
    (hp : typeOf? [] p = some .bool) (hq : typeOf? [] q = some .bool) :
    typeOf? [] (mkImp p q) = some .bool :=
  typeOf?_mkEq (typeOf?_mkAnd hp hq) hp

theorem typeOf?_mkNot {p : HolTerm} (hp : typeOf? [] p = some .bool) :
    typeOf? [] (mkNot p) = some .bool :=
  typeOf?_mkImp hp (typeOf?_mkFalse [])

theorem typeOf?_axiom (kind : FoundationalAxiomKind) :
    typeOf? [] (axiomTerm kind) = some .bool := by
  cases kind with
  | holEta => simp [axiomTerm, mkEq, typeOf?, constType?]
  | holChoice =>
    apply typeOf?_mkImp <;> simp [typeOf?, constType?]
  | wasm wk =>
    cases wk with
    | decodeDeterminism =>
      apply typeOf?_mkImp
      · simp [mkEq, typeOf?, constType?]
      · simp [mkEq, typeOf?, constType?]
    | fuelMonotonicity =>
      apply typeOf?_mkImp
      · apply typeOf?_mkAnd
        · apply typeOf?_mkNot; simp [mkEq, mkEvalWasm, typeOf?, constType?]
        · apply typeOf?_mkNot; simp [mkEq, mkEvalWasm, typeOf?, constType?]
      · simp [mkEq, mkEvalWasm, typeOf?, constType?]
    | outOfFuelZero =>
      apply typeOf?_mkImp
      · simp [mkEvalWasm, typeOf?, constType?]
      · simp [mkEq, mkEvalWasm, typeOf?, constType?]
    | aluIdentity op =>
      cases op <;> simp [axiomTerm, mkEq, mkWasmStep, typeOf?, constType?]
    | aluStepEval op a b =>
      simp [axiomTerm, mkEq, mkWasmStep, typeOf?, constType?]

/-- Every derivable sequent `Γ ⊢ φ` is well-typed of type `bool` in the empty bound context. -/
theorem derivable_wellTyped {env : ModuleEnv} {Γ : List HolTerm} {φ : HolTerm}
    (hd : Derivable env Γ φ) :
    (∀ h ∈ Γ, typeOf? [] h = some .bool) ∧ typeOf? [] φ = some .bool := by
  induction hd with
  | refl ht =>
    exact ⟨(fun _ hm => by cases hm), typeOf?_mkEq ht ht⟩
  | trans _ _ ih1 ih2 =>
    have ⟨hl, _⟩ := typeOf?_mkEq_inv ih1.2
    have ⟨_, hr⟩ := typeOf?_mkEq_inv ih2.2
    refine ⟨?_, typeOf?_mkEq hl hr⟩
    intro h hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact ih1.1 h h1
    · exact ih2.1 h h2
  | mkComb _ _ ih1 ih2 =>
    have ⟨hf, hg⟩ := typeOf?_mkEq_inv ih1.2
    have ⟨hx, hy⟩ := typeOf?_mkEq_inv ih2.2
    refine ⟨?_, ?_⟩
    · intro h hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact ih1.1 h h1
      · exact ih2.1 h h2
    · apply typeOf?_mkEq <;> simp [typeOf?, hf, hg, hx, hy]
  | @abs _ x domTy τ l r _ _ ih =>
    have ⟨hl, hr⟩ := typeOf?_mkEq_inv ih.2
    refine ⟨ih.1, ?_⟩
    apply typeOf?_mkEq
    · have hl' : typeOf? [domTy] (abstractFVar x domTy 0 l) = some τ := by
        simpa using typeOf?_abstractFVar x domTy l [] τ hl
      simp [typeOf?, hl']
    · have hr' : typeOf? [domTy] (abstractFVar x domTy 0 r) = some τ := by
        simpa using typeOf?_abstractFVar x domTy r [] τ hr
      simp [typeOf?, hr']
  | beta habs harg =>
    refine ⟨(fun _ hm => by cases hm), ?_⟩
    simp only [typeOf?] at habs
    cases hb : typeOf? [_] _ with
    | none => rw [hb] at habs; cases habs
    | some c =>
      rw [hb] at habs
      simp only [Option.some.injEq, HolType.arr.injEq] at habs
      rcases habs with ⟨_, rfl⟩
      apply typeOf?_mkEq
      · simp [typeOf?, hb, harg]
      · simpa using typeOf?_instantiateBVar _ _ harg _ [] c (by simpa using hb)
  | assume hp =>
    exact ⟨(fun h hm => by simp at hm; subst hm; exact hp), hp⟩
  | eqMp _ _ ih1 ih2 =>
    have ⟨_, hq⟩ := typeOf?_mkEq_inv ih1.2
    refine ⟨?_, hq⟩
    intro h hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact ih1.1 h h1
    · exact ih2.1 h h2
  | deductAntisym _ _ ih1 ih2 =>
    refine ⟨?_, typeOf?_mkEq ih1.2 ih2.2⟩
    intro h hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact ih1.1 h (List.mem_filter.mp h1).1
    · exact ih2.1 h (List.mem_filter.mp h2).1
  | instType σ _ ih =>
    refine ⟨?_, ?_⟩
    · intro h hm
      rcases List.mem_map.mp hm with ⟨h0, hm0, rfl⟩
      simpa [substType] using typeOf?_substType (lookupTySubst σ) h0 [] .bool (ih.1 h0 hm0)
    · simpa [substType] using typeOf?_substType (lookupTySubst σ) _ [] .bool ih.2
  | instTerm θ hθ _ ih =>
    refine ⟨?_, ?_⟩
    · intro h hm
      rcases List.mem_map.mp hm with ⟨h0, hm0, rfl⟩
      exact typeOf?_substFVars θ hθ h0 [] .bool (ih.1 h0 hm0)
    · exact typeOf?_substFVars θ hθ _ [] .bool ih.2
  | axiom_ kind =>
    exact ⟨(fun _ hm => by cases hm), typeOf?_axiom kind⟩
  | wasmEval | wasmPolyEq =>
    exact ⟨(fun _ hm => by cases hm), by simp [mkEq, mkEvalWasm, typeOf?, constType?]⟩

-- ============================================================================
-- Set-theoretic / Lean-Type semantic model and satisfaction relation
-- ============================================================================

/-- Nonempty semantic domain for a HOL type variable. -/
structure SemDom where
  ty : Type
  inh : Nonempty ty

/-- Interpret a HOL-W type in a type-variable assignment `ρ`. -/
@[reducible] def interpType (ρ : Nat → SemDom) : HolType → Type
  | .var v => (ρ v).ty
  | .bool => Bool
  | .bytes => ByteArray
  | .hash => WasmHash
  | .u64 => UInt64
  | .outcome => VmOutcome
  | .u32 => UInt32
  | .arr dom cod => interpType ρ dom → interpType ρ cod

/-- Every HOL-W type denotes a nonempty type. -/
theorem interpType_nonempty (ρ : Nat → SemDom) : ∀ (τ : HolType), Nonempty (interpType ρ τ)
  | .var v => (ρ v).inh
  | .bool => ⟨false⟩
  | .bytes => ⟨ByteArray.empty⟩
  | .hash => ⟨⟨ByteArray.empty⟩⟩
  | .u64 => ⟨(0 : UInt64)⟩
  | .outcome => ⟨.trap .unreachable⟩
  | .u32 => ⟨(0 : UInt32)⟩
  | .arr _ cod =>
    let ⟨b⟩ := interpType_nonempty ρ cod
    ⟨fun _ => b⟩

/-- Free-variable assignment matching each `(id, τ)` to an element of `interpType ρ τ`. -/
abbrev FVarEnv (ρ : Nat → SemDom) := ∀ (_id : Nat) (τ : HolType), interpType ρ τ

/-- Bound-variable assignment indexed by the bound-variable typing context. -/
inductive BEnv (ρ : Nat → SemDom) : List HolType → Type
  | nil : BEnv ρ []
  | cons : ∀ {τ bctx}, interpType ρ τ → BEnv ρ bctx → BEnv ρ (τ :: bctx)

def BEnv.get {ρ : Nat → SemDom} :
    ∀ {bctx : List HolType} (_β : BEnv ρ bctx) (i : Nat) {τ : HolType},
      bctx[i]? = some τ → interpType ρ τ
  | [], .nil, _, _, h => by simp at h
  | _ :: _, .cons v _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact h ▸ v
  | _ :: _, .cons _ rest, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    exact rest.get i h

def BEnv.append {ρ : Nat → SemDom} :
    ∀ {b1 b2 : List HolType}, BEnv ρ b1 → BEnv ρ b2 → BEnv ρ (b1 ++ b2)
  | [], _, .nil, γ => γ
  | _ :: _, _, .cons v β, γ => .cons v (β.append γ)

/-- Classical boolean equality at any semantic type. -/
noncomputable def decideCl (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

theorem decideCl_eq_true {P : Prop} : decideCl P = true ↔ P := by
  unfold decideCl
  exact @decide_eq_true_iff P (Classical.propDecidable P)

theorem decideCl_eq_false {P : Prop} : decideCl P = false ↔ ¬P := by
  unfold decideCl
  exact @decide_eq_false_iff_not P (Classical.propDecidable P)

/-- Classical Hilbert choice operator `ε : (α → Bool) → α` on any nonempty type. -/
noncomputable def holChoice {α : Type} (h : Nonempty α) (p : α → Bool) : α :=
  @dite α (∃ x : α, p x = true) (Classical.propDecidable _)
    (fun hex => Classical.choose hex)
    (fun _ => Classical.choice h)

theorem holChoice_spec {α : Type} (h : Nonempty α) (p : α → Bool) {x : α} (hx : p x = true) :
    p (holChoice h p) = true := by
  unfold holChoice
  have hex : ∃ y : α, p y = true := ⟨x, hx⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- Semantic interpretation of `CONST_WASM_DECODE_OK` in `env`. -/
def semDecodeOk (env : ModuleEnv) (h : WasmHash) : Bool :=
  match env h with
  | none => false
  | some bs =>
    match decodeNarrowWasm bs with
    | .ok _ => true
    | .error _ => false

/-- Semantic interpretation of `CONST_EVAL_WASM` in `env`, coupled directly to `DetWasmRefl`. -/
def semEvalWasm (env : ModuleEnv) (h : WasmHash) (inp : ByteArray) (fuel : UInt64) : VmOutcome :=
  match env h with
  | none => .trap .badFunc
  | some bs =>
    match decodeNarrowWasm bs with
    | .error _ => .trap .badFunc
    | .ok mod => (evalNarrowBytes mod inp fuel.toNat).outcome

private theorem semEvalWasm_of_oracle {env : ModuleEnv} {h bs inp fuel res}
    (hreg : env h = some bs) (hrun : evalWasmBytesOracle bs inp (UInt64.toNat fuel) = .ok res) :
    semEvalWasm env h inp fuel = res.outcome := by
  unfold evalWasmBytesOracle at hrun
  cases hd : decodeNarrowWasm bs with
  | error _ => simp [hd] at hrun
  | ok m =>
    simp [hd] at hrun
    simp [semEvalWasm, hreg, hd, hrun]

/-- Semantic interpretation of `CONST_WASM_IS_OK`. -/
def semWasmIsOk : VmOutcome → Bool
  | .ok _ => true
  | .trap _ => false

/-- Semantic evaluation of a constant given a valid `constType?` witness. -/
noncomputable def evalConst (env : ModuleEnv) (ρ : Nat → SemDom) :
    (c : HolConst) → (args : List HolType) → (τ : HolType) →
    constType? c args = some τ → interpType ρ τ
  | .eq, [α], τ, h =>
    have hτ : HolType.arr α (.arr α .bool) = τ := Option.some.inj h
    hτ ▸ (fun (x y : interpType ρ α) => decideCl (x = y))
  | .choice, [α], τ, h =>
    have hτ : HolType.arr (.arr α .bool) α = τ := Option.some.inj h
    hτ ▸ holChoice (interpType_nonempty ρ α)
  | .evalWasm, [], τ, h =>
    have hτ : HolType.arr .hash (.arr .bytes (.arr .u64 .outcome)) = τ := Option.some.inj h
    hτ ▸ semEvalWasm env
  | .wasmDecodeOk, [], τ, h =>
    have hτ : HolType.arr .hash .bool = τ := Option.some.inj h
    hτ ▸ semDecodeOk env
  | .wasmStep, [], τ, h =>
    have hτ : HolType.arr .u32 (.arr .u32 (.arr .u32 .u32)) = τ := Option.some.inj h
    hτ ▸ wasmStepEval
  | .wasmIsOk, [], τ, h =>
    have hτ : HolType.arr .outcome .bool = τ := Option.some.inj h
    hτ ▸ semWasmIsOk
  | .eq, [], _, h => absurd h (by simp [constType?])
  | .eq, _ :: _ :: _, _, h => absurd h (by simp [constType?])
  | .choice, [], _, h => absurd h (by simp [constType?])
  | .choice, _ :: _ :: _, _, h => absurd h (by simp [constType?])
  | .evalWasm, _ :: _, _, h => absurd h (by simp [constType?])
  | .wasmDecodeOk, _ :: _, _, h => absurd h (by simp [constType?])
  | .wasmStep, _ :: _, _, h => absurd h (by simp [constType?])
  | .wasmIsOk, _ :: _, _, h => absurd h (by simp [constType?])

/-- Semantic evaluation of a well-typed HOL-W term (pure term-mode definition for fast checking). -/
noncomputable def evalTyped (env : ModuleEnv) (ρ : Nat → SemDom) (ν : FVarEnv ρ) :
    (t : HolTerm) → (bctx : List HolType) → BEnv ρ bctx →
    (τ : HolType) → typeOf? bctx t = some τ → interpType ρ τ
  | .bvar i ty, bctx, β, τ, h =>
    match hGet : bctx[i]? with
    | some ty' =>
      if hEq : ty' = ty then
        have hτ : ty = τ := by simp [typeOf?, hGet, hEq] at h; exact h
        hτ ▸ (hEq ▸ β.get i hGet)
      else
        absurd h (by simp [typeOf?, hGet, hEq])
    | none => absurd h (by simp [typeOf?, hGet])
  | .fvar id ty, _, _, τ, h =>
    have hτ : ty = τ := Option.some.inj h
    hτ ▸ ν id ty
  | .const c args, _, _, τ, h => evalConst env ρ c args τ h
  | .app f a, bctx, β, τ, h =>
    match hf : typeOf? bctx f, ha : typeOf? bctx a with
    | some (.arr dom cod), some aty =>
      if hEq : dom = aty then
        have hτ : cod = τ := by simp [typeOf?, hf, ha, hEq] at h; exact h
        hτ ▸ (evalTyped env ρ ν f bctx β (.arr dom cod) hf
                (evalTyped env ρ ν a bctx β dom (hEq ▸ ha)))
      else
        absurd h (by simp [typeOf?, hf, ha, hEq])
    | none, _ => absurd h (by simp [typeOf?, hf])
    | some (.var _), _ => absurd h (by simp [typeOf?, hf])
    | some .bool, _ => absurd h (by simp [typeOf?, hf])
    | some .bytes, _ => absurd h (by simp [typeOf?, hf])
    | some .hash, _ => absurd h (by simp [typeOf?, hf])
    | some .u64, _ => absurd h (by simp [typeOf?, hf])
    | some .outcome, _ => absurd h (by simp [typeOf?, hf])
    | some .u32, _ => absurd h (by simp [typeOf?, hf])
    | some (.arr _ _), none => absurd h (by simp [typeOf?, hf, ha])
  | .abs domTy body, bctx, β, τ, h =>
    match hb : typeOf? (domTy :: bctx) body with
    | some codTy =>
      have hτ : HolType.arr domTy codTy = τ := by simp [typeOf?, hb] at h; exact h
      hτ ▸ (fun x => evalTyped env ρ ν body (domTy :: bctx) (.cons x β) codTy hb)
    | none => absurd h (by simp [typeOf?, hb])
  | .hashLit v, _, _, τ, h =>
    have hτ : HolType.hash = τ := Option.some.inj h
    hτ ▸ v
  | .bytesLit v, _, _, τ, h =>
    have hτ : HolType.bytes = τ := Option.some.inj h
    hτ ▸ v
  | .u32Lit v, _, _, τ, h =>
    have hτ : HolType.u32 = τ := Option.some.inj h
    hτ ▸ v
  | .u64Lit v, _, _, τ, h =>
    have hτ : HolType.u64 = τ := Option.some.inj h
    hτ ▸ v
  | .outcomeLit v, _, _, τ, h =>
    have hτ : HolType.outcome = τ := Option.some.inj h
    hτ ▸ v

/-- A semantic model of HOL-W: a module registry, type-variable assignment, and free-variable assignment. -/
structure Model where
  modules : ModuleEnv
  tyVal : Nat → SemDom
  fvarVal : FVarEnv tyVal

/-- Satisfaction of a closed-in-bvars boolean formula in a model `M`. -/
def Satisfies (M : Model) (φ : HolTerm) : Prop :=
  ∃ h : typeOf? [] φ = some .bool,
    evalTyped M.modules M.tyVal M.fvarVal φ [] .nil .bool h = true

/-- Semantic validity of a sequent `Γ ⊨ φ` over all models agreeing with module registry `env`. -/
def Valid (env : ModuleEnv) (Γ : List HolTerm) (φ : HolTerm) : Prop :=
  ∀ (M : Model), M.modules = env → (∀ h ∈ Γ, Satisfies M h) → Satisfies M φ

-- ============================================================================
-- Clean constructor equation lemmas for `evalTyped`
-- ============================================================================

theorem typeOf?_bvar_inv {bctx : List HolType} {i : Nat} {ty τ : HolType}
    (h : typeOf? bctx (.bvar i ty) = some τ) :
    bctx[i]? = some ty ∧ ty = τ := by
  simp only [typeOf?] at h
  cases hGet : bctx[i]? with
  | none => rw [hGet] at h; cases h
  | some ty' =>
    rw [hGet] at h
    by_cases hEq : (ty' == ty) = true
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
      have hty : ty' = ty := beq_iff_eq.mp hEq
      subst hty
      exact ⟨rfl, h⟩
    · simp [hEq] at h

theorem typeOf?_app_inv {bctx : List HolType} {f a : HolTerm} {τ : HolType}
    (h : typeOf? bctx (.app f a) = some τ) :
    ∃ dom, typeOf? bctx f = some (.arr dom τ) ∧ typeOf? bctx a = some dom := by
  simp only [typeOf?] at h
  cases hf : typeOf? bctx f with
  | none => rw [hf] at h; cases h
  | some fty =>
    rw [hf] at h
    cases fty with
    | arr dom cod =>
      cases ha : typeOf? bctx a with
      | none => rw [ha] at h; cases h
      | some aty =>
        rw [ha] at h
        by_cases hEq : (dom == aty) = true
        · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
          have hda : dom = aty := beq_iff_eq.mp hEq
          subst hda; subst h
          exact ⟨dom, rfl, rfl⟩
        · simp [hEq] at h
    | _ => cases h

theorem typeOf?_abs_inv {bctx : List HolType} {domTy : HolType} {body : HolTerm} {τ : HolType}
    (h : typeOf? bctx (.abs domTy body) = some τ) :
    ∃ codTy, τ = .arr domTy codTy ∧ typeOf? (domTy :: bctx) body = some codTy := by
  simp only [typeOf?] at h
  cases hb : typeOf? (domTy :: bctx) body with
  | none => rw [hb] at h; cases h
  | some codTy =>
    rw [hb] at h
    simp only [Option.some.injEq] at h
    exact ⟨codTy, h.symm, rfl⟩

theorem evalTyped_bvar {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {bctx : List HolType} {β : BEnv ρ bctx} {i : Nat} {ty : HolType}
    (hGet : bctx[i]? = some ty) {h : typeOf? bctx (.bvar i ty) = some ty} :
    evalTyped env ρ ν (.bvar i ty) bctx β ty h = β.get i hGet := by
  conv => lhs; unfold evalTyped
  split
  · rename_i ty' hGet'
    have hty : ty' = ty := Option.some.inj (hGet'.symm.trans hGet)
    subst hty
    simp
  · rename_i hNone
    rw [hGet] at hNone
    cases hNone

theorem evalTyped_fvar {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {bctx : List HolType} {β : BEnv ρ bctx} {id : Nat} {ty : HolType}
    {h : typeOf? bctx (.fvar id ty) = some ty} :
    evalTyped env ρ ν (.fvar id ty) bctx β ty h = ν id ty := rfl

theorem evalTyped_const_eq {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {bctx : List HolType} {β : BEnv ρ bctx} {α : HolType}
    {h : typeOf? bctx (.const .eq [α]) = some (.arr α (.arr α .bool))} :
    evalTyped env ρ ν (.const .eq [α]) bctx β (.arr α (.arr α .bool)) h =
      fun x y => decideCl (x = y) := rfl

theorem evalTyped_const_choice {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {bctx : List HolType} {β : BEnv ρ bctx} {α : HolType}
    {h : typeOf? bctx (.const .choice [α]) = some (.arr (.arr α .bool) α)} :
    evalTyped env ρ ν (.const .choice [α]) bctx β (.arr (.arr α .bool) α) h =
      holChoice (interpType_nonempty ρ α) := rfl

theorem evalTyped_const_evalWasm {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {bctx : List HolType} {β : BEnv ρ bctx}
    {h : typeOf? bctx (.const .evalWasm []) = some (.arr .hash (.arr .bytes (.arr .u64 .outcome)))} :
    evalTyped env ρ ν (.const .evalWasm []) bctx β (.arr .hash (.arr .bytes (.arr .u64 .outcome))) h =
      semEvalWasm env := rfl

theorem evalTyped_const_wasmDecodeOk {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {bctx : List HolType} {β : BEnv ρ bctx}
    {h : typeOf? bctx (.const .wasmDecodeOk []) = some (.arr .hash .bool)} :
    evalTyped env ρ ν (.const .wasmDecodeOk []) bctx β (.arr .hash .bool) h =
      semDecodeOk env := rfl

theorem evalTyped_const_wasmStep {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {bctx : List HolType} {β : BEnv ρ bctx}
    {h : typeOf? bctx (.const .wasmStep []) = some (.arr .u32 (.arr .u32 (.arr .u32 .u32)))} :
    evalTyped env ρ ν (.const .wasmStep []) bctx β (.arr .u32 (.arr .u32 (.arr .u32 .u32))) h =
      wasmStepEval := rfl

theorem evalTyped_const_wasmIsOk {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {bctx : List HolType} {β : BEnv ρ bctx}
    {h : typeOf? bctx (.const .wasmIsOk []) = some (.arr .outcome .bool)} :
    evalTyped env ρ ν (.const .wasmIsOk []) bctx β (.arr .outcome .bool) h =
      semWasmIsOk := rfl

theorem evalTyped_app {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {bctx : List HolType} {β : BEnv ρ bctx} {f a : HolTerm} {dom cod : HolType}
    (hf : typeOf? bctx f = some (.arr dom cod))
    (ha : typeOf? bctx a = some dom)
    {hfa : typeOf? bctx (.app f a) = some cod} :
    evalTyped env ρ ν (.app f a) bctx β cod hfa =
      evalTyped env ρ ν f bctx β (.arr dom cod) hf (evalTyped env ρ ν a bctx β dom ha) := by
  conv => lhs; unfold evalTyped
  split
  · rename_i dom' cod' aty' hf' ha'
    have h1 := Option.some.inj (hf'.symm.trans hf)
    injection h1 with hdom hcod
    have haty : aty' = dom := Option.some.inj (ha'.symm.trans ha)
    subst hdom; subst hcod; subst haty
    simp
  all_goals (try rw [hf] at *; try rw [ha] at *; simp_all)

theorem evalTyped_abs {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {bctx : List HolType} {β : BEnv ρ bctx} {domTy codTy : HolType} {body : HolTerm}
    (hb : typeOf? (domTy :: bctx) body = some codTy)
    {habs : typeOf? bctx (.abs domTy body) = some (.arr domTy codTy)} :
    evalTyped env ρ ν (.abs domTy body) bctx β (.arr domTy codTy) habs =
      fun x => evalTyped env ρ ν body (domTy :: bctx) (.cons x β) codTy hb := by
  conv => lhs; unfold evalTyped
  split
  · rename_i cod' hb'
    have hcod : cod' = codTy := Option.some.inj (hb'.symm.trans hb)
    subst hcod
    rfl
  · rename_i hNone
    rw [hb] at hNone
    cases hNone

theorem evalTyped_mkEq {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {bctx : List HolType} {β : BEnv ρ bctx} {τ : HolType} {l r : HolTerm}
    (hl : typeOf? bctx l = some τ) (hr : typeOf? bctx r = some τ)
    {heq : typeOf? bctx (mkEq τ l r) = some .bool} :
    evalTyped env ρ ν (mkEq τ l r) bctx β .bool heq =
      decideCl (evalTyped env ρ ν l bctx β τ hl = evalTyped env ρ ν r bctx β τ hr) := by
  have hc : typeOf? bctx (.const .eq [τ]) = some (.arr τ (.arr τ .bool)) := rfl
  have hcl : typeOf? bctx (.app (.const .eq [τ]) l) = some (.arr τ .bool) := by
    simp only [typeOf?, constType?, hl, beq_self_eq_true, ↓reduceIte]
  have hApp : typeOf? bctx (.app (.app (.const .eq [τ]) l) r) = some .bool := heq
  exact (evalTyped_app hcl hr (hfa := hApp)).trans (by rw [evalTyped_app hc hl, evalTyped_const_eq])

theorem evalTyped_mkEvalWasm {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {bctx : List HolType} {β : BEnv ρ bctx} {th ti tf : HolTerm}
    (hh : typeOf? bctx th = some .hash)
    (hi : typeOf? bctx ti = some .bytes)
    (hf : typeOf? bctx tf = some .u64)
    {hall : typeOf? bctx (mkEvalWasm th ti tf) = some .outcome} :
    evalTyped env ρ ν (mkEvalWasm th ti tf) bctx β .outcome hall =
      semEvalWasm env
        (evalTyped env ρ ν th bctx β .hash hh)
        (evalTyped env ρ ν ti bctx β .bytes hi)
        (evalTyped env ρ ν tf bctx β .u64 hf) := by
  have hc : typeOf? bctx (.const .evalWasm []) = some (.arr .hash (.arr .bytes (.arr .u64 .outcome))) := rfl
  have h1 : typeOf? bctx (.app (.const .evalWasm []) th) = some (.arr .bytes (.arr .u64 .outcome)) := by
    show (match typeOf? bctx (.const .evalWasm []), typeOf? bctx th with
      | some (.arr dom cod), some aty => if dom == aty then some cod else none
      | _, _ => none) = _
    rw [hc, hh]; rfl
  have h2 : typeOf? bctx (.app (.app (.const .evalWasm []) th) ti) = some (.arr .u64 .outcome) := by
    show (match typeOf? bctx (.app (.const .evalWasm []) th), typeOf? bctx ti with
      | some (.arr dom cod), some aty => if dom == aty then some cod else none
      | _, _ => none) = _
    rw [h1, hi]; rfl
  have hApp : typeOf? bctx (.app (.app (.app (.const .evalWasm []) th) ti) tf) = some .outcome := hall
  exact (evalTyped_app h2 hf (hfa := hApp)).trans (by
    rw [evalTyped_app h1 hi, evalTyped_app hc hh, evalTyped_const_evalWasm])

theorem evalTyped_mkWasmStep {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {bctx : List HolType} {β : BEnv ρ bctx} {opByte : UInt8} {ta tb : HolTerm}
    (ha : typeOf? bctx ta = some .u32)
    (hb : typeOf? bctx tb = some .u32)
    {hall : typeOf? bctx (mkWasmStep opByte ta tb) = some .u32} :
    evalTyped env ρ ν (mkWasmStep opByte ta tb) bctx β .u32 hall =
      wasmStepEval opByte.toUInt32
        (evalTyped env ρ ν ta bctx β .u32 ha)
        (evalTyped env ρ ν tb bctx β .u32 hb) := by
  have hc : typeOf? bctx (.const .wasmStep []) = some (.arr .u32 (.arr .u32 (.arr .u32 .u32))) := rfl
  have hop : typeOf? bctx (.u32Lit opByte.toUInt32) = some .u32 := rfl
  have h1 : typeOf? bctx (.app (.const .wasmStep []) (.u32Lit opByte.toUInt32)) = some (.arr .u32 (.arr .u32 .u32)) := rfl
  have h2 : typeOf? bctx (.app (.app (.const .wasmStep []) (.u32Lit opByte.toUInt32)) ta) = some (.arr .u32 .u32) := by
    show (match typeOf? bctx (.app (.const .wasmStep []) (.u32Lit opByte.toUInt32)), typeOf? bctx ta with
      | some (.arr dom cod), some aty => if dom == aty then some cod else none
      | _, _ => none) = _
    rw [h1, ha]; rfl
  have hApp : typeOf? bctx (.app (.app (.app (.const .wasmStep []) (.u32Lit opByte.toUInt32)) ta) tb) = some .u32 := hall
  exact (evalTyped_app h2 hb (hfa := hApp)).trans (by
    rw [evalTyped_app h1 ha, evalTyped_app hc hop, evalTyped_const_wasmStep]; rfl)

theorem evalTyped_mkTrue {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {bctx : List HolType} {β : BEnv ρ bctx}
    {h : typeOf? bctx mkTrue = some .bool} :
    evalTyped env ρ ν mkTrue bctx β .bool h = true := by
  have h1 : typeOf? bctx (.abs .bool (.bvar 0 .bool)) = some (.arr .bool .bool) := by simp [typeOf?]
  have hEq : typeOf? bctx (mkEq (.arr .bool .bool) (.abs .bool (.bvar 0 .bool)) (.abs .bool (.bvar 0 .bool))) = some .bool := h
  exact (evalTyped_mkEq h1 h1 (heq := hEq)).trans (decideCl_eq_true.mpr rfl)

theorem evalTyped_mkFalse {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {bctx : List HolType} {β : BEnv ρ bctx}
    {h : typeOf? bctx mkFalse = some .bool} :
    evalTyped env ρ ν mkFalse bctx β .bool h = false := by
  have hL : typeOf? bctx (.abs .bool (.bvar 0 .bool)) = some (.arr .bool .bool) := by simp [typeOf?]
  have hR : typeOf? bctx (.abs .bool mkTrue) = some (.arr .bool .bool) := by simp [typeOf?, typeOf?_mkTrue]
  have hEq : typeOf? bctx (mkEq (.arr .bool .bool) (.abs .bool (.bvar 0 .bool)) (.abs .bool mkTrue)) = some .bool := h
  refine (evalTyped_mkEq hL hR (heq := hEq)).trans (decideCl_eq_false.mpr ?_)
  intro hFun
  have hbL : typeOf? (.bool :: bctx) (.bvar 0 .bool) = some .bool := by simp [typeOf?]
  have hbR : typeOf? (.bool :: bctx) mkTrue = some .bool := typeOf?_mkTrue (.bool :: bctx)
  rw [evalTyped_abs hbL, evalTyped_abs hbR] at hFun
  have hFalse := congrFun hFun false
  rw [evalTyped_bvar (by simp), evalTyped_mkTrue] at hFalse
  cases hFalse

-- ============================================================================
-- Weakening, abstraction, beta-instantiation, and substitution semantics
-- ============================================================================

theorem BEnv.get_append_left {ρ : Nat → SemDom} :
    ∀ {b1 b2 : List HolType} (β : BEnv ρ b1) (γ : BEnv ρ b2) (i : Nat) {τ : HolType}
      (h1 : b1[i]? = some τ) (h2 : (b1 ++ b2)[i]? = some τ),
      (β.append γ).get i h2 = β.get i h1
  | [], _, .nil, _, _, _, h1, _ => by simp at h1
  | _ :: _, _, .cons v _, _, 0, _, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    subst h1
    rfl
  | _ :: _, _, .cons _ β, γ, i + 1, _, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1 h2
    exact BEnv.get_append_left β γ i h1 h2

theorem BEnv.get_append_snoc_last {ρ : Nat → SemDom} :
    ∀ {b1 : List HolType} (β : BEnv ρ b1) {domTy : HolType} (v : interpType ρ domTy)
      (h : (b1 ++ [domTy])[b1.length]? = some domTy),
      (β.append (.cons v .nil)).get b1.length h = v
  | [], .nil, _, _, _ => rfl
  | _ :: _, .cons _ β, _, v, h => by
    simp only [List.length_cons, BEnv.append, BEnv.get]
    exact BEnv.get_append_snoc_last β v _

theorem evalTyped_weaken (env : ModuleEnv) (ρ : Nat → SemDom) (ν : FVarEnv ρ) :
    ∀ (t : HolTerm) (bctx ext : List HolType) (β : BEnv ρ bctx) (γ : BEnv ρ ext)
      (τ : HolType) (h : typeOf? bctx t = some τ) (h' : typeOf? (bctx ++ ext) t = some τ),
      evalTyped env ρ ν t (bctx ++ ext) (β.append γ) τ h' = evalTyped env ρ ν t bctx β τ h
  | .bvar i ty, bctx, ext, β, γ, τ, h, h' => by
    have ⟨hGet, hEq⟩ := typeOf?_bvar_inv h
    subst hEq
    have ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hGet
    have hGet' : (bctx ++ ext)[i]? = some ty := by rw [List.getElem?_append_left hlt, hGet]
    rw [evalTyped_bvar hGet', evalTyped_bvar hGet]
    exact BEnv.get_append_left β γ i hGet hGet'
  | .fvar _ _, _, _, _, _, _, h, _ => by
    have hEq : _ = _ := Option.some.inj h; subst hEq; rfl
  | .const _ _, _, _, _, _, _, _, _ => rfl
  | .app f a, bctx, ext, β, γ, τ, h, h' => by
    have ⟨dom, hf, ha⟩ := typeOf?_app_inv h
    have hf' := typeOf?_weaken bctx ext f (.arr dom τ) hf
    have ha' := typeOf?_weaken bctx ext a dom ha
    rw [evalTyped_app hf' ha', evalTyped_app hf ha]
    rw [evalTyped_weaken env ρ ν f bctx ext β γ (.arr dom τ) hf hf']
    rw [evalTyped_weaken env ρ ν a bctx ext β γ dom ha ha']
  | .abs domTy body, bctx, ext, β, γ, τ, h, h' => by
    have ⟨codTy, hτ, hb⟩ := typeOf?_abs_inv h
    subst hτ
    have hb' : typeOf? (domTy :: (bctx ++ ext)) body = some codTy := by
      simpa [List.cons_append] using typeOf?_weaken (domTy :: bctx) ext body codTy hb
    rw [evalTyped_abs hb', evalTyped_abs hb]
    funext x
    exact evalTyped_weaken env ρ ν body (domTy :: bctx) ext (.cons x β) γ codTy hb hb'
  | .hashLit _, _, _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .bytesLit _, _, _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u32Lit _, _, _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u64Lit _, _, _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .outcomeLit _, _, _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl

theorem evalTyped_mkAnd {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {p q : HolTerm} (hp : typeOf? [] p = some .bool) (hq : typeOf? [] q = some .bool)
    {h : typeOf? [] (mkAnd p q) = some .bool} :
    evalTyped env ρ ν (mkAnd p q) [] .nil .bool h =
      (evalTyped env ρ ν p [] .nil .bool hp && evalTyped env ρ ν q [] .nil .bool hq) := by
  let bbb := HolType.arr .bool (.arr .bool .bool)
  have hp' : typeOf? [bbb] p = some .bool := by simpa using typeOf?_weaken [] [bbb] p .bool hp
  have hq' : typeOf? [bbb] q = some .bool := by simpa using typeOf?_weaken [] [bbb] q .bool hq
  have htr' : typeOf? [bbb] mkTrue = some .bool := typeOf?_mkTrue [bbb]
  have hf0 : typeOf? [bbb] (.bvar 0 bbb) = some bbb := by simp [typeOf?]
  have hfp : typeOf? [bbb] (.app (.bvar 0 bbb) p) = some (.arr .bool .bool) := by
    simp [bbb, typeOf?, hp']
  have hfpq : typeOf? [bbb] (.app (.app (.bvar 0 bbb) p) q) = some .bool := by
    simp [bbb, typeOf?, hp', hq']
  have hft : typeOf? [bbb] (.app (.bvar 0 bbb) mkTrue) = some (.arr .bool .bool) := by
    simp [bbb, typeOf?, htr']
  have hftt : typeOf? [bbb] (.app (.app (.bvar 0 bbb) mkTrue) mkTrue) = some .bool := by
    simp [bbb, typeOf?, htr']
  have hL : typeOf? [] (.abs bbb (.app (.app (.bvar 0 bbb) p) q)) = some (.arr bbb .bool) := by
    show (match typeOf? [bbb] (.app (.app (.bvar 0 bbb) p) q) with | some c => some (HolType.arr bbb c) | none => none) = _
    rw [hfpq]
  have hR : typeOf? [] (.abs bbb (.app (.app (.bvar 0 bbb) mkTrue) mkTrue)) = some (.arr bbb .bool) := by
    show (match typeOf? [bbb] (.app (.app (.bvar 0 bbb) mkTrue) mkTrue) with | some c => some (HolType.arr bbb c) | none => none) = _
    rw [hftt]
  have hEq : typeOf? [] (mkEq (.arr bbb .bool)
      (.abs bbb (.app (.app (.bvar 0 bbb) p) q))
      (.abs bbb (.app (.app (.bvar 0 bbb) mkTrue) mkTrue))) = some .bool := h
  refine (evalTyped_mkEq hL hR (heq := hEq)).trans ?_
  have hEvalL : ∀ (f : Bool → Bool → Bool),
      evalTyped env ρ ν (.abs bbb (.app (.app (.bvar 0 bbb) p) q)) [] .nil (.arr bbb .bool) hL f =
        f (evalTyped env ρ ν p [] .nil .bool hp) (evalTyped env ρ ν q [] .nil .bool hq) := by
    intro f
    rw [evalTyped_abs hfpq]
    dsimp only
    rw [evalTyped_app hfp hq', evalTyped_app hf0 hp', evalTyped_bvar (by simp)]
    have hwP : evalTyped env ρ ν p [bbb] (.cons f .nil) .bool hp' = evalTyped env ρ ν p [] .nil .bool hp :=
      evalTyped_weaken env ρ ν p [] [bbb] .nil (.cons f .nil) .bool hp hp'
    have hwQ : evalTyped env ρ ν q [bbb] (.cons f .nil) .bool hq' = evalTyped env ρ ν q [] .nil .bool hq :=
      evalTyped_weaken env ρ ν q [] [bbb] .nil (.cons f .nil) .bool hq hq'
    rw [hwP, hwQ]
    rfl
  have hEvalR : ∀ (f : Bool → Bool → Bool),
      evalTyped env ρ ν (.abs bbb (.app (.app (.bvar 0 bbb) mkTrue) mkTrue)) [] .nil (.arr bbb .bool) hR f =
        f true true := by
    intro f
    rw [evalTyped_abs hftt]
    dsimp only
    rw [evalTyped_app hft htr', evalTyped_app hf0 htr', evalTyped_bvar (by simp)]
    rw [evalTyped_mkTrue]
    rfl
  cases hvp : evalTyped env ρ ν p [] .nil .bool hp <;>
  cases hvq : evalTyped env ρ ν q [] .nil .bool hq
  · apply decideCl_eq_false.mpr
    intro hFun
    have hf := congrFun hFun (fun a _ => a)
    rw [hEvalL, hEvalR, hvp] at hf
    cases hf
  · apply decideCl_eq_false.mpr
    intro hFun
    have hf := congrFun hFun (fun a _ => a)
    rw [hEvalL, hEvalR, hvp] at hf
    cases hf
  · apply decideCl_eq_false.mpr
    intro hFun
    have hf := congrFun hFun (fun _ b => b)
    rw [hEvalL, hEvalR, hvq] at hf
    cases hf
  · apply decideCl_eq_true.mpr
    funext f
    rw [hEvalL, hEvalR, hvp, hvq]

theorem evalTyped_mkImp {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {p q : HolTerm} (hp : typeOf? [] p = some .bool) (hq : typeOf? [] q = some .bool)
    {h : typeOf? [] (mkImp p q) = some .bool} :
    evalTyped env ρ ν (mkImp p q) [] .nil .bool h = true ↔
      (evalTyped env ρ ν p [] .nil .bool hp = true → evalTyped env ρ ν q [] .nil .bool hq = true) := by
  have hand := typeOf?_mkAnd hp hq
  have hEq : typeOf? [] (mkEq .bool (mkAnd p q) p) = some .bool := h
  show evalTyped env ρ ν (mkEq .bool (mkAnd p q) p) [] .nil .bool hEq = true ↔ _
  rw [evalTyped_mkEq hand hp, evalTyped_mkAnd hp hq, decideCl_eq_true]
  cases evalTyped env ρ ν p [] .nil .bool hp <;>
  cases evalTyped env ρ ν q [] .nil .bool hq <;> simp

theorem evalTyped_mkNot {env : ModuleEnv} {ρ : Nat → SemDom} {ν : FVarEnv ρ}
    {p : HolTerm} (hp : typeOf? [] p = some .bool)
    {h : typeOf? [] (mkNot p) = some .bool} :
    evalTyped env ρ ν (mkNot p) [] .nil .bool h = true ↔
      evalTyped env ρ ν p [] .nil .bool hp ≠ true := by
  have hF := typeOf?_mkFalse []
  have hImp : typeOf? [] (mkImp p mkFalse) = some .bool := h
  show evalTyped env ρ ν (mkImp p mkFalse) [] .nil .bool hImp = true ↔ _
  rw [evalTyped_mkImp hp hF, evalTyped_mkFalse]
  cases evalTyped env ρ ν p [] .nil .bool hp <;> simp

/-- Update a free-variable valuation at `(x, domTy)` to `v`. -/
def updateFVar {ρ : Nat → SemDom} (ν : FVarEnv ρ) (x : Nat) (domTy : HolType)
    (v : interpType ρ domTy) : FVarEnv ρ :=
  fun id ty =>
    if h : id = x ∧ ty = domTy then
      h.2 ▸ v
    else
      ν id ty

theorem evalTyped_updateFVar_unused (env : ModuleEnv) (ρ : Nat → SemDom) (ν : FVarEnv ρ)
    (x : Nat) (domTy : HolType) (v : interpType ρ domTy) :
    ∀ (t : HolTerm) (bctx : List HolType) (β : BEnv ρ bctx) (τ : HolType)
      (h : typeOf? bctx t = some τ),
      containsFVar x domTy t = false →
      evalTyped env ρ (updateFVar ν x domTy v) t bctx β τ h = evalTyped env ρ ν t bctx β τ h
  | .bvar i ty, bctx, β, τ, h, _ => by
    have ⟨hGet, hEq⟩ := typeOf?_bvar_inv h
    subst hEq
    rw [evalTyped_bvar hGet, evalTyped_bvar hGet]
  | .fvar id ty, _, _, τ, h, hUnused => by
    have hEq := Option.some.inj h; subst hEq
    simp only [containsFVar, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hUnused
    rw [evalTyped_fvar, evalTyped_fvar]
    unfold updateFVar
    have hNe : ¬(id = x ∧ ty = domTy) := by
      intro ⟨h1, h2⟩
      rcases hUnused with hne | hne
      · exact hne h1
      · exact hne h2
    simp [hNe]
  | .const _ _, _, _, _, _, _ => rfl
  | .app f a, bctx, β, τ, h, hUnused => by
    simp only [containsFVar, Bool.or_eq_false_iff] at hUnused
    have ⟨dom, hf, ha⟩ := typeOf?_app_inv h
    rw [evalTyped_app hf ha, evalTyped_app hf ha]
    rw [evalTyped_updateFVar_unused env ρ ν x domTy v f bctx β (.arr dom τ) hf hUnused.1]
    rw [evalTyped_updateFVar_unused env ρ ν x domTy v a bctx β dom ha hUnused.2]
  | .abs bty body, bctx, β, τ, h, hUnused => by
    simp only [containsFVar] at hUnused
    have ⟨codTy, hτ, hb⟩ := typeOf?_abs_inv h
    subst hτ
    rw [evalTyped_abs hb, evalTyped_abs hb]
    funext w
    exact evalTyped_updateFVar_unused env ρ ν x domTy v body (bty :: bctx) (.cons w β) codTy hb hUnused
  | .hashLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .bytesLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u32Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u64Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .outcomeLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl

theorem evalTyped_abstractFVar (env : ModuleEnv) (ρ : Nat → SemDom) (ν : FVarEnv ρ)
    (x : Nat) (domTy : HolType) (v : interpType ρ domTy) :
    ∀ (t : HolTerm) (bctx : List HolType) (β : BEnv ρ bctx) (τ : HolType)
      (h : typeOf? bctx t = some τ)
      (h' : typeOf? (bctx ++ [domTy]) (abstractFVar x domTy bctx.length t) = some τ),
      evalTyped env ρ ν (abstractFVar x domTy bctx.length t) (bctx ++ [domTy]) (β.append (.cons v .nil)) τ h' =
      evalTyped env ρ (updateFVar ν x domTy v) t bctx β τ h
  | .bvar i ty, bctx, β, τ, h, h' => by
    have ⟨hGet, hEq⟩ := typeOf?_bvar_inv h
    subst hEq
    have hW := evalTyped_weaken env ρ ν (.bvar i ty) bctx [domTy] β (.cons v .nil) ty h h'
    change evalTyped env ρ ν (.bvar i ty) (bctx ++ [domTy]) (β.append (.cons v .nil)) ty h' = _
    rw [hW, evalTyped_bvar hGet, evalTyped_bvar hGet]
  | .fvar id ty, bctx, β, τ, h, h' => by
    have hEqTy := Option.some.inj h; subst hEqTy
    by_cases hEq : (id == x && ty == domTy) = true
    · have hid : id = x := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hEq).1
      have hty : ty = domTy := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hEq).2
      subst hid; subst hty
      have hLast : (bctx ++ [ty])[bctx.length]? = some ty := by simp
      have hAbsEq : abstractFVar id ty bctx.length (.fvar id ty) = .bvar bctx.length ty := by
        simp [abstractFVar]
      have h'b : typeOf? (bctx ++ [ty]) (.bvar bctx.length ty) = some ty := by
        simpa [hAbsEq] using h'
      have hL : evalTyped env ρ ν (abstractFVar id ty bctx.length (.fvar id ty)) (bctx ++ [ty])
          (β.append (.cons v .nil)) ty h' =
          evalTyped env ρ ν (.bvar bctx.length ty) (bctx ++ [ty]) (β.append (.cons v .nil)) ty h'b := by
        generalize hTerm : abstractFVar id ty bctx.length (.fvar id ty) = tm at h' ⊢
        rw [hAbsEq] at hTerm; subst hTerm; rfl
      rw [hL, evalTyped_bvar hLast, evalTyped_fvar]
      simp only [updateFVar, and_self, dite_true]
      exact BEnv.get_append_snoc_last β v hLast
    · have hNe : ¬(id = x ∧ ty = domTy) := by
        intro ⟨h1, h2⟩
        subst h1; subst h2
        simp at hEq
      have h'f : typeOf? (bctx ++ [domTy]) (.fvar id ty) = some ty := rfl
      have hAbsEq : abstractFVar x domTy bctx.length (.fvar id ty) = .fvar id ty := by
        simp [abstractFVar, hEq]
      have hL : evalTyped env ρ ν (abstractFVar x domTy bctx.length (.fvar id ty)) (bctx ++ [domTy])
          (β.append (.cons v .nil)) ty h' = ν id ty := by
        generalize hTerm : abstractFVar x domTy bctx.length (.fvar id ty) = tm at h' ⊢
        rw [hAbsEq] at hTerm; subst hTerm; rfl
      rw [hL, evalTyped_fvar]
      simp [updateFVar, hNe]
  | .const _ _, _, _, _, _, _ => rfl
  | .app f a, bctx, β, τ, h, h' => by
    have ⟨dom, hf, ha⟩ := typeOf?_app_inv h
    have hf' := typeOf?_abstractFVar x domTy f bctx (.arr dom τ) hf
    have ha' := typeOf?_abstractFVar x domTy a bctx dom ha
    have hApp : typeOf? (bctx ++ [domTy]) (.app (abstractFVar x domTy bctx.length f) (abstractFVar x domTy bctx.length a)) = some τ := h'
    exact (evalTyped_app hf' ha' (hfa := hApp)).trans (by
      rw [evalTyped_app hf ha,
        evalTyped_abstractFVar env ρ ν x domTy v f bctx β (.arr dom τ) hf hf',
        evalTyped_abstractFVar env ρ ν x domTy v a bctx β dom ha ha'])
  | .abs bty body, bctx, β, τ, h, h' => by
    have ⟨codTy, hτ, hb⟩ := typeOf?_abs_inv h
    subst hτ
    have hb' : typeOf? (bty :: (bctx ++ [domTy])) (abstractFVar x domTy (bctx.length + 1) body) = some codTy := by
      simpa [List.cons_append, List.length_cons] using typeOf?_abstractFVar x domTy body (bty :: bctx) codTy hb
    have hAbs : typeOf? (bctx ++ [domTy]) (.abs bty (abstractFVar x domTy (bctx.length + 1) body)) = some (.arr bty codTy) := h'
    exact (evalTyped_abs hb' (habs := hAbs)).trans (by
      rw [evalTyped_abs hb]
      funext w
      exact evalTyped_abstractFVar env ρ ν x domTy v body (bty :: bctx) (.cons w β) codTy hb hb')
  | .hashLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .bytesLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u32Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u64Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .outcomeLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl

theorem evalTyped_instantiateBVar (env : ModuleEnv) (ρ : Nat → SemDom) (ν : FVarEnv ρ)
    (domTy : HolType) (arg : HolTerm) (harg : typeOf? [] arg = some domTy) :
    ∀ (body : HolTerm) (bctx : List HolType) (β : BEnv ρ bctx) (τ : HolType)
      (h : typeOf? (bctx ++ [domTy]) body = some τ)
      (h' : typeOf? bctx (instantiateBVar bctx.length arg body) = some τ),
      evalTyped env ρ ν (instantiateBVar bctx.length arg body) bctx β τ h' =
      evalTyped env ρ ν body (bctx ++ [domTy]) (β.append (.cons (evalTyped env ρ ν arg [] .nil domTy harg) .nil)) τ h
  | .bvar i ty, bctx, β, τ, h, h' => by
    have ⟨hGet, hEqTy⟩ := typeOf?_bvar_inv h
    subst hEqTy
    have ⟨hlt0, _⟩ := List.getElem?_eq_some_iff.mp hGet
    have hlt : i < bctx.length + 1 := by simpa using hlt0
    by_cases hEq : i = bctx.length
    · subst hEq
      have hLast : (bctx ++ [domTy])[bctx.length]? = some domTy := by simp
      have htd : ty = domTy := Option.some.inj (hGet.symm.trans hLast)
      subst htd
      have hInst : instantiateBVar bctx.length arg (.bvar bctx.length ty) = arg := by
        simp [instantiateBVar]
      have h'arg : typeOf? bctx arg = some ty := by simpa [hInst] using h'
      have hL : evalTyped env ρ ν (instantiateBVar bctx.length arg (.bvar bctx.length ty)) bctx β ty h' =
          evalTyped env ρ ν arg bctx β ty h'arg := by
        generalize hTm : instantiateBVar bctx.length arg (.bvar bctx.length ty) = tm at h' ⊢
        rw [hInst] at hTm; subst hTm; rfl
      rw [hL, evalTyped_bvar hLast, BEnv.get_append_snoc_last β _ hLast]
      exact evalTyped_weaken env ρ ν arg [] bctx .nil β ty harg h'arg
    · have hilt : i < bctx.length := by omega
      have hne : (i == bctx.length) = false := beq_false_of_ne hEq
      have hngt : ¬(i > bctx.length) := by omega
      have hGetLeft : bctx[i]? = some ty := by
        rw [List.getElem?_append_left hilt] at hGet
        exact hGet
      have hInst : instantiateBVar bctx.length arg (.bvar i ty) = .bvar i ty := by
        simp [instantiateBVar, hne, hngt]
      have h'bv : typeOf? bctx (.bvar i ty) = some ty := by simpa [hInst] using h'
      have hL : evalTyped env ρ ν (instantiateBVar bctx.length arg (.bvar i ty)) bctx β ty h' =
          evalTyped env ρ ν (.bvar i ty) bctx β ty h'bv := by
        generalize hTm : instantiateBVar bctx.length arg (.bvar i ty) = tm at h' ⊢
        rw [hInst] at hTm; subst hTm; rfl
      rw [hL, evalTyped_bvar hGetLeft, evalTyped_bvar hGet]
      exact (BEnv.get_append_left β (.cons _ .nil) i hGetLeft hGet).symm
  | .fvar _ _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .const _ _, _, _, _, _, _ => rfl
  | .app f a, bctx, β, τ, h, h' => by
    have ⟨dom, hf, ha⟩ := typeOf?_app_inv h
    have hf' := typeOf?_instantiateBVar domTy arg harg f bctx (.arr dom τ) hf
    have ha' := typeOf?_instantiateBVar domTy arg harg a bctx dom ha
    have hApp : typeOf? bctx (.app (instantiateBVar bctx.length arg f) (instantiateBVar bctx.length arg a)) = some τ := h'
    exact (evalTyped_app hf' ha' (hfa := hApp)).trans (by
      rw [evalTyped_app hf ha,
        evalTyped_instantiateBVar env ρ ν domTy arg harg f bctx β (.arr dom τ) hf hf',
        evalTyped_instantiateBVar env ρ ν domTy arg harg a bctx β dom ha ha'])
  | .abs bty inner, bctx, β, τ, h, h' => by
    have ⟨codTy, hτ, hb⟩ := typeOf?_abs_inv h
    subst hτ
    have hb' : typeOf? (bty :: bctx) (instantiateBVar (bctx.length + 1) arg inner) = some codTy := by
      simpa [List.length_cons] using typeOf?_instantiateBVar domTy arg harg inner (bty :: bctx) codTy (by simpa using hb)
    have hAbs : typeOf? bctx (.abs bty (instantiateBVar (bctx.length + 1) arg inner)) = some (.arr bty codTy) := h'
    exact (evalTyped_abs hb' (habs := hAbs)).trans (by
      rw [evalTyped_abs hb]
      funext w
      exact evalTyped_instantiateBVar env ρ ν domTy arg harg inner (bty :: bctx) (.cons w β) codTy hb hb')
  | .hashLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .bytesLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u32Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u64Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .outcomeLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl

-- Type-substitution semantics (`InstType`)

def substTyVal (ρ : Nat → SemDom) (σ : Nat → HolType) : Nat → SemDom :=
  fun v => ⟨interpType ρ (σ v), interpType_nonempty ρ (σ v)⟩

theorem interpType_subst (ρ : Nat → SemDom) (σ : Nat → HolType) :
    ∀ (τ : HolType), interpType ρ (substType σ τ) = interpType (substTyVal ρ σ) τ
  | .var _ => rfl
  | .bool => rfl
  | .bytes => rfl
  | .hash => rfl
  | .u64 => rfl
  | .outcome => rfl
  | .u32 => rfl
  | .arr a b => by
    simp only [substType, interpType]
    rw [interpType_subst ρ σ a, interpType_subst ρ σ b]

def substFVarEnv (ρ : Nat → SemDom) (σ : Nat → HolType) (ν : FVarEnv ρ) :
    FVarEnv (substTyVal ρ σ) :=
  fun id τ => cast (interpType_subst ρ σ τ) (ν id (substType σ τ))

def castBEnv {ρ : Nat → SemDom} (σ : Nat → HolType) :
    ∀ {bctx : List HolType}, BEnv ρ (bctx.map (substType σ)) → BEnv (substTyVal ρ σ) bctx
  | [], .nil => .nil
  | τ :: _, .cons v rest => .cons (cast (interpType_subst ρ σ τ) v) (castBEnv σ rest)

private theorem BEnv.get_castBEnv {ρ : Nat → SemDom} (σ : Nat → HolType) :
    ∀ {bctx : List HolType} (β : BEnv ρ (bctx.map (substType σ))) (i : Nat) {τ : HolType}
      (h : bctx[i]? = some τ) (h' : (bctx.map (substType σ))[i]? = some (substType σ τ)),
      β.get i h' ≍ (castBEnv σ β).get i h
  | [], .nil, _, _, h, _ => by simp at h
  | τ0 :: _, .cons v _, 0, τ, h, h' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [castBEnv, BEnv.get]
    exact (cast_heq (interpType_subst ρ σ τ0) v).symm
  | _ :: _, .cons _ rest, i + 1, _, h, h' => by
    simp only [List.getElem?_cons_succ] at h h'
    exact BEnv.get_castBEnv σ rest i h h'

private theorem heq_decideEq {α β : Type} (h : α = β) :
    (fun (x y : α) => decideCl (x = y)) ≍ (fun (x y : β) => decideCl (x = y)) := by
  subst h; exact HEq.rfl

private theorem heq_holChoice {α β : Type} (h : α = β) (ha : Nonempty α) (hb : Nonempty β) :
    (@holChoice α ha) ≍ (@holChoice β hb) := by
  subst h; exact HEq.rfl

private theorem heq_app {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂} {x₁ : α₁} {x₂ : α₂}
    (hf : f₁ ≍ f₂) (hx : x₁ ≍ x₂) :
    f₁ x₁ ≍ f₂ x₂ := by
  subst hα; subst hβ; cases hf; cases hx; exact HEq.rfl

private theorem heq_fun {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    (f₁ : α₁ → β₁) (f₂ : α₂ → β₂)
    (h : ∀ (x₁ : α₁) (x₂ : α₂), x₁ ≍ x₂ → f₁ x₁ ≍ f₂ x₂) :
    f₁ ≍ f₂ := by
  subst hα; subst hβ
  exact heq_of_eq (funext fun x => eq_of_heq (h x x HEq.rfl))

theorem evalTyped_substType (env : ModuleEnv) (ρ : Nat → SemDom) (σ : Nat → HolType) (ν : FVarEnv ρ) :
    ∀ (t : HolTerm) (bctx : List HolType) (β : BEnv ρ (bctx.map (substType σ)))
      (τ : HolType) (h : typeOf? bctx t = some τ)
      (h' : typeOf? (bctx.map (substType σ)) (substTypeTerm σ t) = some (substType σ τ)),
      evalTyped env ρ ν (substTypeTerm σ t) (bctx.map (substType σ)) β (substType σ τ) h' ≍
      evalTyped env (substTyVal ρ σ) (substFVarEnv ρ σ ν) t bctx (castBEnv σ β) τ h
  | .bvar i ty, bctx, β, τ, h, h' => by
    have ⟨hGet, hEqTy⟩ := typeOf?_bvar_inv h
    subst hEqTy
    have hGet' : (bctx.map (substType σ))[i]? = some (substType σ ty) := by
      simp [List.getElem?_map, hGet]
    have h'b : typeOf? (bctx.map (substType σ)) (.bvar i (substType σ ty)) = some (substType σ ty) := h'
    show evalTyped env ρ ν (.bvar i (substType σ ty)) (bctx.map (substType σ)) β (substType σ ty) h'b ≍ _
    rw [evalTyped_bvar hGet', evalTyped_bvar hGet]
    exact BEnv.get_castBEnv σ β i hGet hGet'
  | .fvar id ty, _, _, τ, h, h' => by
    have hEq := Option.some.inj h; subst hEq
    exact (cast_heq (interpType_subst ρ σ ty) (ν id (substType σ ty))).symm
  | .const c args, _, _, τ, h, h' => by
    cases c with
    | eq =>
      cases args with
      | cons α rest =>
        cases rest with
        | nil =>
          have hEq : HolType.arr α (.arr α .bool) = τ := Option.some.inj h; subst hEq
          exact heq_decideEq (interpType_subst ρ σ α)
        | cons _ _ => simp [typeOf?, constType?] at h
      | nil => simp [typeOf?, constType?] at h
    | choice =>
      cases args with
      | cons α rest =>
        cases rest with
        | nil =>
          have hEq : HolType.arr (.arr α .bool) α = τ := Option.some.inj h; subst hEq
          exact heq_holChoice (interpType_subst ρ σ α) _ _
        | cons _ _ => simp [typeOf?, constType?] at h
      | nil => simp [typeOf?, constType?] at h
    | evalWasm =>
      cases args with
      | nil => have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
      | cons _ _ => simp [typeOf?, constType?] at h
    | wasmDecodeOk =>
      cases args with
      | nil => have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
      | cons _ _ => simp [typeOf?, constType?] at h
    | wasmStep =>
      cases args with
      | nil => have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
      | cons _ _ => simp [typeOf?, constType?] at h
    | wasmIsOk =>
      cases args with
      | nil => have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
      | cons _ _ => simp [typeOf?, constType?] at h
  | .app f a, bctx, β, τ, h, h' => by
    have ⟨dom, hf, ha⟩ := typeOf?_app_inv h
    have hf' : typeOf? (bctx.map (substType σ)) (substTypeTerm σ f) =
        some (.arr (substType σ dom) (substType σ τ)) := by
      simpa [substType] using typeOf?_substType σ f bctx (.arr dom τ) hf
    have ha' : typeOf? (bctx.map (substType σ)) (substTypeTerm σ a) =
        some (substType σ dom) := typeOf?_substType σ a bctx dom ha
    have hApp : typeOf? (bctx.map (substType σ)) (.app (substTypeTerm σ f) (substTypeTerm σ a)) = some (substType σ τ) := h'
    show evalTyped env ρ ν (.app (substTypeTerm σ f) (substTypeTerm σ a)) (bctx.map (substType σ)) β (substType σ τ) hApp ≍ _
    rw [evalTyped_app hf' ha', evalTyped_app hf ha]
    exact heq_app (interpType_subst ρ σ dom) (interpType_subst ρ σ τ)
      (evalTyped_substType env ρ σ ν f bctx β (.arr dom τ) hf hf')
      (evalTyped_substType env ρ σ ν a bctx β dom ha ha')
  | .abs domTy body, bctx, β, τ, h, h' => by
    have ⟨codTy, hτ, hb⟩ := typeOf?_abs_inv h
    subst hτ
    have hb' : typeOf? ((substType σ domTy) :: bctx.map (substType σ)) (substTypeTerm σ body) =
        some (substType σ codTy) := by
      simpa [List.map_cons] using typeOf?_substType σ body (domTy :: bctx) codTy hb
    have hAbs : typeOf? (bctx.map (substType σ)) (.abs (substType σ domTy) (substTypeTerm σ body)) =
        some (.arr (substType σ domTy) (substType σ codTy)) := h'
    show evalTyped env ρ ν (.abs (substType σ domTy) (substTypeTerm σ body)) (bctx.map (substType σ)) β (.arr (substType σ domTy) (substType σ codTy)) hAbs ≍ _
    rw [evalTyped_abs hb', evalTyped_abs hb]
    refine heq_fun (interpType_subst ρ σ domTy) (interpType_subst ρ σ codTy) _ _ ?_
    intro x1 x2 hx
    have hCastEq : cast (interpType_subst ρ σ domTy) x1 = x2 :=
      eq_of_heq ((cast_heq (interpType_subst ρ σ domTy) x1).trans hx)
    rw [← hCastEq]
    exact evalTyped_substType env ρ σ ν body (domTy :: bctx) (.cons x1 β) codTy hb hb'
  | .hashLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
  | .bytesLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
  | .u32Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
  | .u64Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
  | .outcomeLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl

-- Term-substitution semantics (`InstTerm`)

noncomputable def substTermEnv (env : ModuleEnv) (ρ : Nat → SemDom) (ν : FVarEnv ρ)
    (θ : List (Nat × HolType × HolTerm))
    (hθ : ∀ e ∈ θ, typeOf? [] e.2.2 = some e.2.1) : FVarEnv ρ :=
  fun id ty =>
    match hFind : lookupFVar θ id ty with
    | some repl => evalTyped env ρ ν repl [] .nil ty (lookupFVar_typeOf? θ hθ id ty repl hFind)
    | none => ν id ty

theorem evalTyped_substFVars (env : ModuleEnv) (ρ : Nat → SemDom) (ν : FVarEnv ρ)
    (θ : List (Nat × HolType × HolTerm))
    (hθ : ∀ e ∈ θ, typeOf? [] e.2.2 = some e.2.1) :
    ∀ (t : HolTerm) (bctx : List HolType) (β : BEnv ρ bctx) (τ : HolType)
      (h : typeOf? bctx t = some τ)
      (h' : typeOf? bctx (substFVars θ t) = some τ),
      evalTyped env ρ ν (substFVars θ t) bctx β τ h' =
      evalTyped env ρ (substTermEnv env ρ ν θ hθ) t bctx β τ h
  | .bvar i ty, bctx, β, τ, h, h' => by
    have ⟨hGet, hEqTy⟩ := typeOf?_bvar_inv h
    subst hEqTy
    have h'b : typeOf? bctx (.bvar i ty) = some ty := h'
    show evalTyped env ρ ν (.bvar i ty) bctx β ty h'b = _
    rw [evalTyped_bvar hGet, evalTyped_bvar hGet]
  | .fvar id ty, bctx, β, τ, h, h' => by
    have hEqTy := Option.some.inj h; subst hEqTy
    rw [evalTyped_fvar]
    cases hFind : lookupFVar θ id ty with
    | none =>
      have hSub : substFVars θ (.fvar id ty) = .fvar id ty := by simp [substFVars, hFind]
      have hL : evalTyped env ρ ν (substFVars θ (.fvar id ty)) bctx β ty h' = ν id ty := by
        generalize hTm : substFVars θ (.fvar id ty) = tm at h' ⊢
        rw [hSub] at hTm; subst hTm; rfl
      rw [hL]
      unfold substTermEnv
      split
      · rename_i repl hF; rw [hFind] at hF; cases hF
      · rfl
    | some repl =>
      have hSub : substFVars θ (.fvar id ty) = repl := by simp [substFVars, hFind]
      have h'r : typeOf? bctx repl = some ty := by simpa [hSub] using h'
      have hL : evalTyped env ρ ν (substFVars θ (.fvar id ty)) bctx β ty h' =
          evalTyped env ρ ν repl bctx β ty h'r := by
        generalize hTm : substFVars θ (.fvar id ty) = tm at h' ⊢
        rw [hSub] at hTm; subst hTm; rfl
      rw [hL]
      unfold substTermEnv
      split
      · rename_i repl2 hF
        have hEqR : repl2 = repl := Option.some.inj (hF.symm.trans hFind)
        cases hEqR
        exact evalTyped_weaken env ρ ν repl [] bctx .nil β ty
          (lookupFVar_typeOf? θ hθ id ty repl hFind) h'r
      · rename_i hF; rw [hFind] at hF; cases hF
  | .const _ _, _, _, _, _, _ => rfl
  | .app f a, bctx, β, τ, h, h' => by
    have ⟨dom, hf, ha⟩ := typeOf?_app_inv h
    have hf' := typeOf?_substFVars θ hθ f bctx (.arr dom τ) hf
    have ha' := typeOf?_substFVars θ hθ a bctx dom ha
    have hApp : typeOf? bctx (.app (substFVars θ f) (substFVars θ a)) = some τ := h'
    exact (evalTyped_app hf' ha' (hfa := hApp)).trans (by
      rw [evalTyped_app hf ha,
        evalTyped_substFVars env ρ ν θ hθ f bctx β (.arr dom τ) hf hf',
        evalTyped_substFVars env ρ ν θ hθ a bctx β dom ha ha'])
  | .abs domTy body, bctx, β, τ, h, h' => by
    have ⟨codTy, hτ, hb⟩ := typeOf?_abs_inv h
    subst hτ
    have hb' := typeOf?_substFVars θ hθ body (domTy :: bctx) codTy hb
    have hAbs : typeOf? bctx (.abs domTy (substFVars θ body)) = some (.arr domTy codTy) := h'
    exact (evalTyped_abs hb' (habs := hAbs)).trans (by
      rw [evalTyped_abs hb]
      funext w
      exact evalTyped_substFVars env ρ ν θ hθ body (domTy :: bctx) (.cons w β) codTy hb hb')
  | .hashLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .bytesLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u32Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u64Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .outcomeLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl

-- ============================================================================
-- Foundational axiom validity lemmas
-- ============================================================================

private theorem axiom_valid (env : ModuleEnv) (kind : FoundationalAxiomKind) (M : Model)
    (hEnv : M.modules = env) :
    Satisfies M (axiomTerm kind) := by
  cases hEnv
  cases kind with
  | holEta =>
    dsimp only [axiomTerm]
    let ab := HolType.arr (.var 0) (.var 1)
    let f := HolTerm.fvar 0 ab
    let x := HolTerm.bvar 0 (.var 0)
    have hf : typeOf? [.var 0] f = some ab := rfl
    have hx : typeOf? [.var 0] x = some (.var 0) := by simp [x, typeOf?]
    have hfx : typeOf? [.var 0] (.app f x) = some (.var 1) := by simp [ab, f, x, typeOf?]
    have hL : typeOf? [] (.abs (.var 0) (.app f x)) = some ab := by
      show (match typeOf? [.var 0] (.app f x) with | some c => some (HolType.arr (.var 0) c) | none => none) = _
      rw [hfx]
    have hR : typeOf? [] f = some ab := rfl
    refine ⟨typeOf?_mkEq hL hR, ?_⟩
    rw [evalTyped_mkEq hL hR]
    apply decideCl_eq_true.mpr
    rw [evalTyped_abs hfx, evalTyped_fvar]
    funext v
    rw [evalTyped_app hf hx, evalTyped_fvar, evalTyped_bvar (by simp)]
    rfl
  | holChoice =>
    dsimp only [axiomTerm]
    let a := HolType.var 0
    let p := HolTerm.fvar 0 (.arr a .bool)
    let x := HolTerm.fvar 1 a
    let choiceP := HolTerm.app (.const .choice [a]) p
    have hp : typeOf? [] p = some (.arr a .bool) := rfl
    have hx : typeOf? [] x = some a := rfl
    have hc : typeOf? [] (.const .choice [a]) = some (.arr (.arr a .bool) a) := rfl
    have hcp : typeOf? [] choiceP = some a := by simp [choiceP, p, a, typeOf?, constType?]
    have hP : typeOf? [] (.app p x) = some .bool := by simp [p, x, a, typeOf?]
    have hQ : typeOf? [] (.app p choiceP) = some .bool := by simp [p, a, typeOf?, hcp]
    refine ⟨typeOf?_mkImp hP hQ, ?_⟩
    rw [evalTyped_mkImp hP hQ]
    intro hpx
    rw [evalTyped_app hp hx, evalTyped_fvar, evalTyped_fvar] at hpx
    rw [evalTyped_app hp hcp, evalTyped_fvar, evalTyped_app hc hp,
      evalTyped_const_choice, evalTyped_fvar]
    exact holChoice_spec (interpType_nonempty M.tyVal a) (M.fvarVal 0 (.arr a .bool)) hpx
  | wasm wk =>
    cases wk with
    | decodeDeterminism =>
      dsimp only [axiomTerm]
      let h1 := HolTerm.fvar 0 .hash
      let h2 := HolTerm.fvar 1 .hash
      let d1 := HolTerm.app (.const .wasmDecodeOk []) h1
      let d2 := HolTerm.app (.const .wasmDecodeOk []) h2
      have hh1 : typeOf? [] h1 = some .hash := rfl
      have hh2 : typeOf? [] h2 = some .hash := rfl
      have hc : typeOf? [] (.const .wasmDecodeOk []) = some (.arr .hash .bool) := rfl
      have hd1 : typeOf? [] d1 = some .bool := by simp [d1, h1, typeOf?, constType?]
      have hd2 : typeOf? [] d2 = some .bool := by simp [d2, h2, typeOf?, constType?]
      have hP : typeOf? [] (mkEq .hash h1 h2) = some .bool := typeOf?_mkEq hh1 hh2
      have hQ : typeOf? [] (mkEq .bool d1 d2) = some .bool := typeOf?_mkEq hd1 hd2
      refine ⟨typeOf?_mkImp hP hQ, ?_⟩
      rw [evalTyped_mkImp hP hQ]
      intro hEq
      rw [evalTyped_mkEq hh1 hh2, decideCl_eq_true, evalTyped_fvar, evalTyped_fvar] at hEq
      rw [evalTyped_mkEq hd1 hd2, decideCl_eq_true]
      rw [evalTyped_app hc hh1, evalTyped_app hc hh2,
        evalTyped_const_wasmDecodeOk, evalTyped_fvar, evalTyped_fvar]
      exact congrArg (semDecodeOk M.modules) hEq
    | fuelMonotonicity =>
      dsimp only [axiomTerm]
      let h := HolTerm.fvar 0 .hash
      let inp := HolTerm.fvar 1 .bytes
      let f1 := HolTerm.fvar 2 .u64
      let f2 := HolTerm.fvar 3 .u64
      let e1 := mkEvalWasm h inp f1
      let e2 := mkEvalWasm h inp f2
      let oof := HolTerm.outcomeLit (.trap .outOfFuel)
      have hh : typeOf? [] h = some .hash := rfl
      have hi : typeOf? [] inp = some .bytes := rfl
      have hf1 : typeOf? [] f1 = some .u64 := rfl
      have hf2 : typeOf? [] f2 = some .u64 := rfl
      have he1 : typeOf? [] e1 = some .outcome := by simp [e1, h, inp, f1, mkEvalWasm, typeOf?, constType?]
      have he2 : typeOf? [] e2 = some .outcome := by simp [e2, h, inp, f2, mkEvalWasm, typeOf?, constType?]
      have hoof : typeOf? [] oof = some .outcome := rfl
      have hEq1 : typeOf? [] (mkEq .outcome e1 oof) = some .bool := typeOf?_mkEq he1 hoof
      have hEq2 : typeOf? [] (mkEq .outcome e2 oof) = some .bool := typeOf?_mkEq he2 hoof
      have hNe1 : typeOf? [] (mkNot (mkEq .outcome e1 oof)) = some .bool := typeOf?_mkNot hEq1
      have hNe2 : typeOf? [] (mkNot (mkEq .outcome e2 oof)) = some .bool := typeOf?_mkNot hEq2
      have hHyp : typeOf? [] (mkAnd (mkNot (mkEq .outcome e1 oof)) (mkNot (mkEq .outcome e2 oof))) = some .bool :=
        typeOf?_mkAnd hNe1 hNe2
      have hConcl : typeOf? [] (mkEq .outcome e1 e2) = some .bool := typeOf?_mkEq he1 he2
      refine ⟨typeOf?_mkImp hHyp hConcl, ?_⟩
      rw [evalTyped_mkImp hHyp hConcl]
      intro hAnd
      rw [evalTyped_mkAnd hNe1 hNe2, Bool.and_eq_true] at hAnd
      rcases hAnd with ⟨hNot1, hNot2⟩
      rw [evalTyped_mkNot hEq1, evalTyped_mkEq he1 hoof, ne_eq, decideCl_eq_true] at hNot1
      rw [evalTyped_mkNot hEq2, evalTyped_mkEq he2 hoof, ne_eq, decideCl_eq_true] at hNot2
      rw [evalTyped_mkEq he1 he2, decideCl_eq_true]
      rw [evalTyped_mkEvalWasm hh hi hf1, evalTyped_fvar, evalTyped_fvar, evalTyped_fvar] at hNot1 ⊢
      rw [evalTyped_mkEvalWasm hh hi hf2, evalTyped_fvar, evalTyped_fvar, evalTyped_fvar] at hNot2 ⊢
      unfold semEvalWasm at hNot1 hNot2 ⊢
      cases hMod : M.modules (M.fvarVal 0 .hash) with
      | none => rfl
      | some bs =>
        simp only [hMod] at hNot1 hNot2 ⊢
        cases hDec : decodeNarrowWasm bs with
        | error _ => rfl
        | ok mod =>
          simp only [hDec] at hNot1 hNot2 ⊢
          exact fuel_monotonicity mod (M.fvarVal 1 .bytes)
            (M.fvarVal 2 .u64).toNat (M.fvarVal 3 .u64).toNat hNot1 hNot2
    | outOfFuelZero =>
      dsimp only [axiomTerm]
      let h := HolTerm.fvar 0 .hash
      let inp := HolTerm.fvar 1 .bytes
      let fuel := HolTerm.fvar 2 .u64
      let ef := mkEvalWasm h inp fuel
      let okRun := HolTerm.app (.const .wasmIsOk []) ef
      let e0 := mkEvalWasm h inp (.u64Lit 0)
      let oof := HolTerm.outcomeLit (.trap .outOfFuel)
      have hh : typeOf? [] h = some .hash := rfl
      have hi : typeOf? [] inp = some .bytes := rfl
      have hf : typeOf? [] fuel = some .u64 := rfl
      have hz : typeOf? [] (.u64Lit 0) = some .u64 := rfl
      have hc : typeOf? [] (.const .wasmIsOk []) = some (.arr .outcome .bool) := rfl
      have hef : typeOf? [] ef = some .outcome := by simp [ef, h, inp, fuel, mkEvalWasm, typeOf?, constType?]
      have hOkRun : typeOf? [] okRun = some .bool := by simp [okRun, typeOf?, constType?, hef]
      have he0 : typeOf? [] e0 = some .outcome := by simp [e0, h, inp, mkEvalWasm, typeOf?, constType?]
      have hoof : typeOf? [] oof = some .outcome := rfl
      have hConcl : typeOf? [] (mkEq .outcome e0 oof) = some .bool := typeOf?_mkEq he0 hoof
      refine ⟨typeOf?_mkImp hOkRun hConcl, ?_⟩
      rw [evalTyped_mkImp hOkRun hConcl]
      intro hOk
      rw [evalTyped_app hc hef, evalTyped_const_wasmIsOk,
        evalTyped_mkEvalWasm hh hi hf, evalTyped_fvar, evalTyped_fvar, evalTyped_fvar] at hOk
      rw [evalTyped_mkEq he0 hoof, decideCl_eq_true,
        evalTyped_mkEvalWasm hh hi hz, evalTyped_fvar, evalTyped_fvar]
      unfold semEvalWasm at hOk ⊢
      cases hMod : M.modules (M.fvarVal 0 .hash) with
      | none => simp only [hMod, semWasmIsOk] at hOk; cases hOk
      | some bs =>
        simp only [hMod] at hOk ⊢
        cases hDec : decodeNarrowWasm bs with
        | error _ => simp only [hDec, semWasmIsOk] at hOk; cases hOk
        | ok mod =>
          simp only [hDec] at hOk ⊢
          cases hOut : (evalNarrowBytes mod (M.fvarVal 1 .bytes) (M.fvarVal 2 .u64).toNat).outcome with
          | trap _ => simp only [hOut, semWasmIsOk] at hOk; cases hOk
          | ok v =>
            exact out_of_fuel_zero mod (M.fvarVal 1 .bytes) (M.fvarVal 2 .u64).toNat v hOut
    | aluIdentity op =>
      have hId := alu_identity_sound op (M.fvarVal 0 .u32)
      have ha : typeOf? [] (.fvar 0 .u32) = some .u32 := rfl
      have hz : typeOf? [] (.u32Lit 0) = some .u32 := rfl
      have h1 : typeOf? [] (.u32Lit 1) = some .u32 := rfl
      have hStep : ∀ (b : UInt8) {x y : HolTerm},
          typeOf? [] x = some .u32 → typeOf? [] y = some .u32 →
          typeOf? [] (mkWasmStep b x y) = some .u32 := by
        intro b x y hx hy
        simp [mkWasmStep, typeOf?, constType?, hx, hy]
      cases op with
      | i32Add =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Add.opcodeByte ha hz
        refine ⟨typeOf?_mkEq hL ha, ?_⟩
        rw [evalTyped_mkEq hL ha, decideCl_eq_true, evalTyped_mkWasmStep ha hz, evalTyped_fvar]
        exact hId
      | i32Shl =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Shl.opcodeByte ha hz
        refine ⟨typeOf?_mkEq hL ha, ?_⟩
        rw [evalTyped_mkEq hL ha, decideCl_eq_true, evalTyped_mkWasmStep ha hz, evalTyped_fvar]
        exact hId
      | i32ShrU =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32ShrU.opcodeByte ha hz
        refine ⟨typeOf?_mkEq hL ha, ?_⟩
        rw [evalTyped_mkEq hL ha, decideCl_eq_true, evalTyped_mkWasmStep ha hz, evalTyped_fvar]
        exact hId
      | i32Mul =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Mul.opcodeByte ha h1
        refine ⟨typeOf?_mkEq hL ha, ?_⟩
        rw [evalTyped_mkEq hL ha, decideCl_eq_true, evalTyped_mkWasmStep ha h1, evalTyped_fvar]
        exact hId
      | i32Sub =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Sub.opcodeByte ha ha
        refine ⟨typeOf?_mkEq hL hz, ?_⟩
        rw [evalTyped_mkEq hL hz, decideCl_eq_true, evalTyped_mkWasmStep ha ha, evalTyped_fvar]
        exact hId
      | i32Xor =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Xor.opcodeByte ha ha
        refine ⟨typeOf?_mkEq hL hz, ?_⟩
        rw [evalTyped_mkEq hL hz, decideCl_eq_true, evalTyped_mkWasmStep ha ha, evalTyped_fvar]
        exact hId
      | i32And =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32And.opcodeByte ha ha
        refine ⟨typeOf?_mkEq hL ha, ?_⟩
        rw [evalTyped_mkEq hL ha, decideCl_eq_true, evalTyped_mkWasmStep ha ha, evalTyped_fvar]
        exact hId
      | i32Or =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Or.opcodeByte ha ha
        refine ⟨typeOf?_mkEq hL ha, ?_⟩
        rw [evalTyped_mkEq hL ha, decideCl_eq_true, evalTyped_mkWasmStep ha ha, evalTyped_fvar]
        exact hId
      | i32Eq =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Eq.opcodeByte ha ha
        refine ⟨typeOf?_mkEq hL h1, ?_⟩
        rw [evalTyped_mkEq hL h1, decideCl_eq_true, evalTyped_mkWasmStep ha ha, evalTyped_fvar]
        exact hId
      | i32LeS =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32LeS.opcodeByte ha ha
        refine ⟨typeOf?_mkEq hL h1, ?_⟩
        rw [evalTyped_mkEq hL h1, decideCl_eq_true, evalTyped_mkWasmStep ha ha, evalTyped_fvar]
        exact hId
      | i32GeU =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32GeU.opcodeByte ha ha
        refine ⟨typeOf?_mkEq hL h1, ?_⟩
        rw [evalTyped_mkEq hL h1, decideCl_eq_true, evalTyped_mkWasmStep ha ha, evalTyped_fvar]
        exact hId
      | i32Ne =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Ne.opcodeByte ha ha
        refine ⟨typeOf?_mkEq hL hz, ?_⟩
        rw [evalTyped_mkEq hL hz, decideCl_eq_true, evalTyped_mkWasmStep ha ha, evalTyped_fvar]
        exact hId
      | i32LtU =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32LtU.opcodeByte ha ha
        refine ⟨typeOf?_mkEq hL hz, ?_⟩
        rw [evalTyped_mkEq hL hz, decideCl_eq_true, evalTyped_mkWasmStep ha ha, evalTyped_fvar]
        exact hId
      | i32Eqz =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Eqz.opcodeByte ha hz
        have hR := hStep SymbolicAluOp.i32Eq.opcodeByte ha hz
        refine ⟨typeOf?_mkEq hL hR, ?_⟩
        rw [evalTyped_mkEq hL hR, decideCl_eq_true, evalTyped_mkWasmStep ha hz, evalTyped_mkWasmStep ha hz, evalTyped_fvar]
        exact hId
    | aluStepEval op a b =>
      dsimp only [axiomTerm]
      have ha : typeOf? [] (.u32Lit a) = some .u32 := rfl
      have hb : typeOf? [] (.u32Lit b) = some .u32 := rfl
      have hL : typeOf? [] (mkWasmStep op.opcodeByte (.u32Lit a) (.u32Lit b)) = some .u32 := by
        simp [mkWasmStep, typeOf?, constType?]
      have hR : typeOf? [] (.u32Lit (op.eval a b)) = some .u32 := rfl
      refine ⟨typeOf?_mkEq hL hR, ?_⟩
      rw [evalTyped_mkEq hL hR, decideCl_eq_true, evalTyped_mkWasmStep ha hb]
      exact alu_step_eval_sound op a b

-- ============================================================================
-- Main soundness and consistency theorems (ZERO sorry, ZERO native_decide)
-- ============================================================================

/-- Soundness of the formalized HOL-W core: every theorem derivable using the 10 HOL Light
rules, foundational axioms (`HolEta`, `HolChoice`, `WasmAxiomKind`), and Wasm reflection
is semantically valid in every standard model agreeing with `env`. -/
theorem hol_core_sound {env : ModuleEnv} {Γ : List HolTerm} {φ : HolTerm}
    (hd : Derivable env Γ φ) :
    Valid env Γ φ := by
  induction hd with
  | refl ht =>
    intro M _ _
    refine ⟨typeOf?_mkEq ht ht, ?_⟩
    rw [evalTyped_mkEq ht ht]
    exact decideCl_eq_true.mpr rfl
  | trans d1 d2 ih1 ih2 =>
    intro M hEnv hSat
    have h1 := ih1 M hEnv (fun h hm => hSat h (List.mem_append_left _ hm))
    have h2 := ih2 M hEnv (fun h hm => hSat h (List.mem_append_right _ hm))
    rcases h1 with ⟨ht1, hv1⟩
    rcases h2 with ⟨ht2, hv2⟩
    have ⟨hl, hm1⟩ := typeOf?_mkEq_inv ht1
    have ⟨hm2, hr⟩ := typeOf?_mkEq_inv ht2
    rw [evalTyped_mkEq hl hm1, decideCl_eq_true] at hv1
    rw [evalTyped_mkEq hm2 hr, decideCl_eq_true] at hv2
    refine ⟨typeOf?_mkEq hl hr, ?_⟩
    rw [evalTyped_mkEq hl hr, decideCl_eq_true]
    exact hv1.trans hv2
  | @mkComb _ _ α β f g x y d1 d2 ih1 ih2 =>
    intro M hEnv hSat
    have h1 := ih1 M hEnv (fun h hm => hSat h (List.mem_append_left _ hm))
    have h2 := ih2 M hEnv (fun h hm => hSat h (List.mem_append_right _ hm))
    rcases h1 with ⟨ht1, hv1⟩
    rcases h2 with ⟨ht2, hv2⟩
    have ⟨hf, hg⟩ := typeOf?_mkEq_inv ht1
    have ⟨hx, hy⟩ := typeOf?_mkEq_inv ht2
    rw [evalTyped_mkEq hf hg, decideCl_eq_true] at hv1
    rw [evalTyped_mkEq hx hy, decideCl_eq_true] at hv2
    have hfx : typeOf? [] (.app f x) = some β := by simp [typeOf?, hf, hx]
    have hgy : typeOf? [] (.app g y) = some β := by simp [typeOf?, hg, hy]
    refine ⟨typeOf?_mkEq hfx hgy, ?_⟩
    rw [evalTyped_mkEq hfx hgy, decideCl_eq_true]
    rw [evalTyped_app hf hx, evalTyped_app hg hy, hv1, hv2]
  | @abs Γ x domTy τ l r d hFresh ih =>
    intro M hEnv hSat
    have ⟨_, hEqTy⟩ := derivable_wellTyped d
    have ⟨hl, hr⟩ := typeOf?_mkEq_inv hEqTy
    have hl' : typeOf? [domTy] (abstractFVar x domTy 0 l) = some τ := by
      simpa using typeOf?_abstractFVar x domTy l [] τ hl
    have hr' : typeOf? [domTy] (abstractFVar x domTy 0 r) = some τ := by
      simpa using typeOf?_abstractFVar x domTy r [] τ hr
    have hAbsL : typeOf? [] (.abs domTy (abstractFVar x domTy 0 l)) = some (.arr domTy τ) := by
      simp [typeOf?, hl']
    have hAbsR : typeOf? [] (.abs domTy (abstractFVar x domTy 0 r)) = some (.arr domTy τ) := by
      simp [typeOf?, hr']
    refine ⟨typeOf?_mkEq hAbsL hAbsR, ?_⟩
    rw [evalTyped_mkEq hAbsL hAbsR, decideCl_eq_true]
    rw [evalTyped_abs hl', evalTyped_abs hr']
    funext v
    let M' : Model := { modules := M.modules, tyVal := M.tyVal, fvarVal := updateFVar M.fvarVal x domTy v }
    have hSat' : ∀ h ∈ Γ, Satisfies M' h := by
      intro h hm
      rcases hSat h hm with ⟨ht, hv⟩
      refine ⟨ht, ?_⟩
      rw [evalTyped_updateFVar_unused M.modules M.tyVal M.fvarVal x domTy v h [] .nil .bool ht (hFresh h hm)]
      exact hv
    rcases ih M' hEnv hSat' with ⟨htEq, hvEq⟩
    rw [evalTyped_mkEq hl hr, decideCl_eq_true] at hvEq
    have hLval := evalTyped_abstractFVar M.modules M.tyVal M.fvarVal x domTy v l [] .nil τ hl hl'
    have hRval := evalTyped_abstractFVar M.modules M.tyVal M.fvarVal x domTy v r [] .nil τ hr hr'
    exact hLval.trans (hvEq.trans hRval.symm)
  | @beta domTy codTy body arg habs harg =>
    intro M _ _
    have hBody : typeOf? [domTy] body = some codTy := by
      simp only [typeOf?] at habs
      cases hb : typeOf? [domTy] body with
      | none => rw [hb] at habs; cases habs
      | some c =>
        rw [hb] at habs
        simp only [Option.some.injEq, HolType.arr.injEq] at habs
        rcases habs with ⟨_, rfl⟩
        rfl
    have hL : typeOf? [] (.app (.abs domTy body) arg) = some codTy := by
      simp [typeOf?, hBody, harg]
    have hR : typeOf? [] (instantiateBVar 0 arg body) = some codTy := by
      simpa using typeOf?_instantiateBVar domTy arg harg body [] codTy (by simpa using hBody)
    refine ⟨typeOf?_mkEq hL hR, ?_⟩
    rw [evalTyped_mkEq hL hR, decideCl_eq_true]
    rw [evalTyped_app habs harg, evalTyped_abs hBody]
    exact (evalTyped_instantiateBVar M.modules M.tyVal M.fvarVal domTy arg harg body [] .nil codTy hBody hR).symm
  | assume hp =>
    intro M _ hSat
    exact hSat _ (List.mem_cons_self ..)
  | eqMp d1 d2 ih1 ih2 =>
    intro M hEnv hSat
    rcases ih1 M hEnv (fun h hm => hSat h (List.mem_append_left _ hm)) with ⟨htEq, hvEq⟩
    rcases ih2 M hEnv (fun h hm => hSat h (List.mem_append_right _ hm)) with ⟨htP, hvP⟩
    have ⟨htP', htQ⟩ := typeOf?_mkEq_inv htEq
    rw [evalTyped_mkEq htP' htQ, decideCl_eq_true] at hvEq
    refine ⟨htQ, ?_⟩
    rw [← hvEq]
    exact hvP
  | @deductAntisym Γ₁ Γ₂ p q d1 d2 ih1 ih2 =>
    intro M hEnv hSat
    have ⟨_, htp⟩ := derivable_wellTyped d1
    have ⟨_, htq⟩ := derivable_wellTyped d2
    refine ⟨typeOf?_mkEq htp htq, ?_⟩
    rw [evalTyped_mkEq htp htq, decideCl_eq_true]
    cases hvp : evalTyped M.modules M.tyVal M.fvarVal p [] .nil .bool htp <;>
    cases hvq : evalTyped M.modules M.tyVal M.fvarVal q [] .nil .bool htq
    · rfl
    · exfalso
      have hSat1 : ∀ h ∈ Γ₁, Satisfies M h := by
        intro h hm
        by_cases hEq : h = q
        · subst hEq; exact ⟨htq, hvq⟩
        · apply hSat h
          apply List.mem_append_left
          exact List.mem_filter.mpr ⟨hm, bne_iff_ne.mpr hEq⟩
      rcases ih1 M hEnv hSat1 with ⟨_, hpTrue⟩
      rw [hvp] at hpTrue
      cases hpTrue
    · exfalso
      have hSat2 : ∀ h ∈ Γ₂, Satisfies M h := by
        intro h hm
        by_cases hEq : h = p
        · subst hEq; exact ⟨htp, hvp⟩
        · apply hSat h
          apply List.mem_append_right
          exact List.mem_filter.mpr ⟨hm, bne_iff_ne.mpr hEq⟩
      rcases ih2 M hEnv hSat2 with ⟨_, hqTrue⟩
      rw [hvq] at hqTrue
      cases hqTrue
    · rfl
  | @instType Γ φ σ d ih =>
    intro M hEnv hSat
    have ⟨hΓTy, hφTy⟩ := derivable_wellTyped d
    let σfn := lookupTySubst σ
    let M' : Model := {
      modules := M.modules
      tyVal := substTyVal M.tyVal σfn
      fvarVal := substFVarEnv M.tyVal σfn M.fvarVal
    }
    have hSat' : ∀ h ∈ Γ, Satisfies M' h := by
      intro h hm
      have hTy := hΓTy h hm
      have hTy' : typeOf? [] (substTypeTerm σfn h) = some .bool := by
        simpa [substType] using typeOf?_substType σfn h [] .bool hTy
      rcases hSat (substTypeTerm σfn h) (List.mem_map.mpr ⟨h, hm, rfl⟩) with ⟨_, hv⟩
      refine ⟨hTy, ?_⟩
      have hHeq := evalTyped_substType M.modules M.tyVal σfn M.fvarVal h [] .nil .bool hTy hTy'
      exact (eq_of_heq hHeq).symm.trans hv
    rcases ih M' hEnv hSat' with ⟨_, hφTrue⟩
    have hφTy' : typeOf? [] (substTypeTerm σfn φ) = some .bool := by
      simpa [substType] using typeOf?_substType σfn φ [] .bool hφTy
    refine ⟨hφTy', ?_⟩
    have hHeq := evalTyped_substType M.modules M.tyVal σfn M.fvarVal φ [] .nil .bool hφTy hφTy'
    exact (eq_of_heq hHeq).trans hφTrue
  | @instTerm Γ φ θ hθ d ih =>
    intro M hEnv hSat
    have ⟨hΓTy, hφTy⟩ := derivable_wellTyped d
    let M' : Model := {
      modules := M.modules
      tyVal := M.tyVal
      fvarVal := substTermEnv M.modules M.tyVal M.fvarVal θ hθ
    }
    have hSat' : ∀ h ∈ Γ, Satisfies M' h := by
      intro h hm
      have hTy := hΓTy h hm
      have hTy' := typeOf?_substFVars θ hθ h [] .bool hTy
      rcases hSat (substFVars θ h) (List.mem_map.mpr ⟨h, hm, rfl⟩) with ⟨_, hv⟩
      refine ⟨hTy, ?_⟩
      rw [← evalTyped_substFVars M.modules M.tyVal M.fvarVal θ hθ h [] .nil .bool hTy hTy']
      exact hv
    rcases ih M' hEnv hSat' with ⟨_, hφTrue⟩
    have hφTy' := typeOf?_substFVars θ hθ φ [] .bool hφTy
    refine ⟨hφTy', ?_⟩
    rw [evalTyped_substFVars M.modules M.tyVal M.fvarVal θ hθ φ [] .nil .bool hφTy hφTy']
    exact hφTrue
  | axiom_ kind =>
    intro M hEnv _
    exact axiom_valid env kind M hEnv
  | wasmEval h bs mod inp fuel hReg hDec =>
    intro M hEnv _
    subst hEnv
    have hh : typeOf? [] (.hashLit h) = some .hash := rfl
    have hi : typeOf? [] (.bytesLit inp) = some .bytes := rfl
    have hf : typeOf? [] (.u64Lit fuel) = some .u64 := rfl
    have hL : typeOf? [] (mkEvalWasm (.hashLit h) (.bytesLit inp) (.u64Lit fuel)) = some .outcome := by
      simp [mkEvalWasm, typeOf?, constType?]
    have hR : typeOf? [] (.outcomeLit (evalNarrowBytes mod inp fuel.toNat).outcome) = some .outcome := rfl
    refine ⟨typeOf?_mkEq hL hR, ?_⟩
    rw [evalTyped_mkEq hL hR, decideCl_eq_true, evalTyped_mkEvalWasm hh hi hf]
    have hRefl := (wasm_eval_reflection_sound bs inp fuel.toNat).2 mod hDec
    rcases hRefl with ⟨res, _, _, _, _, _⟩
    simp only [evalTyped, semEvalWasm, hReg, hDec]
  | wasmPolyEq l r lhs rhs lf rf lc rc hl hr hc bl br =>
    intro M hEnv _
    subst hEnv
    have ht (h : WasmHash) (fuel : UInt64) :
        typeOf? [] (mkEvalWasm (.hashLit h) (.fvar 0 .bytes) (.u64Lit fuel)) = some .outcome := rfl
    refine ⟨typeOf?_mkEq (ht l lf) (ht r rf), ?_⟩
    rw [evalTyped_mkEq (ht l lf) (ht r rf), decideCl_eq_true]
    change semEvalWasm M.modules l (M.fvarVal 0 .bytes) lf =
      semEvalWasm M.modules r (M.fvarVal 0 .bytes) rf
    obtain ⟨f, _, he⟩ := PolyWasm.check_sound hc
    rw [semEvalWasm_of_oracle hl ((he _ _).1 bl), semEvalWasm_of_oracle hr ((he _ _).2 br)]
    unfold PolyWasm.expected
    split <;> rfl

/-- Default standard model for any module registry `env`. -/
noncomputable def defaultModel (env : ModuleEnv) : Model where
  modules := env
  tyVal := fun _ => ⟨Bool, ⟨false⟩⟩
  fvarVal := fun _ τ => Classical.choice (interpType_nonempty (fun _ => ⟨Bool, ⟨false⟩⟩) τ)

/-- Consistency of the formalized HOL-W core: `mkFalse` is not derivable from empty hypotheses
in any module registry `env`. -/
theorem no_false_derivable (env : ModuleEnv) : ¬ Derivable env [] mkFalse := by
  intro hDer
  have hValid := hol_core_sound hDer
  rcases hValid (defaultModel env) rfl (fun _ hm => by cases hm) with ⟨hTy, hTrue⟩
  rw [evalTyped_mkFalse] at hTrue
  cases hTrue

end Metatheory.HolCore
