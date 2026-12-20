import Metatheory.DetWasmRefl

namespace Metatheory.HolCore

open Metatheory.DetWasmRefl

/-- Branded content hash for registered deterministic Wasm modules. -/
structure WasmHash where
  bytes : ByteArray
deriving DecidableEq

/-- Module registry mapping content hashes to raw `.wasm` module bytes. -/
abbrev ModuleEnv := WasmHash → Option ByteArray

/-- Core HOL-W simple types with type variables, reflection base types, `ind`, and user-defined type constructors. -/
inductive HolType where
  | var (id : Nat)
  | bool
  | bytes
  | hash
  | u64
  | outcome
  | u32
  | ind
  | arr (dom cod : HolType)
  | user (id : Nat) (args : List HolType)
deriving Repr

mutual
  def beqHolType : HolType → HolType → Bool
    | .var a, .var b => a == b
    | .bool, .bool => true
    | .bytes, .bytes => true
    | .hash, .hash => true
    | .u64, .u64 => true
    | .outcome, .outcome => true
    | .u32, .u32 => true
    | .ind, .ind => true
    | .arr d1 c1, .arr d2 c2 => beqHolType d1 d2 && beqHolType c1 c2
    | .user id1 a1, .user id2 a2 => id1 == id2 && beqHolTypeList a1 a2
    | _, _ => false

  def beqHolTypeList : List HolType → List HolType → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqHolType x y && beqHolTypeList xs ys
    | _, _ => false
end

mutual
  private theorem beqHolType_refl : ∀ (t : HolType), beqHolType t t = true
    | .var _ => by simp [beqHolType]
    | .bool | .bytes | .hash | .u64 | .outcome | .u32 | .ind => rfl
    | .arr d c => by simp [beqHolType, beqHolType_refl d, beqHolType_refl c]
    | .user _ args => by simp [beqHolType, beqHolTypeList_refl args]

  private theorem beqHolTypeList_refl : ∀ (ts : List HolType), beqHolTypeList ts ts = true
    | [] => rfl
    | t :: ts => by simp [beqHolTypeList, beqHolType_refl t, beqHolTypeList_refl ts]
end

mutual
  private theorem eq_of_beqHolType : ∀ {t1 t2 : HolType}, beqHolType t1 t2 = true → t1 = t2
    | .var a, .var b, h => by simp [beqHolType] at h; rw [h]
    | .bool, .bool, _ => rfl
    | .bytes, .bytes, _ => rfl
    | .hash, .hash, _ => rfl
    | .u64, .u64, _ => rfl
    | .outcome, .outcome, _ => rfl
    | .u32, .u32, _ => rfl
    | .ind, .ind, _ => rfl
    | .arr d1 c1, .arr d2 c2, h => by
      simp only [beqHolType, Bool.and_eq_true] at h
      rw [eq_of_beqHolType h.1, eq_of_beqHolType h.2]
    | .user id1 a1, .user id2 a2, h => by
      simp only [beqHolType, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, eq_of_beqHolTypeList h.2]
    | .var _, .bool, h | .var _, .bytes, h | .var _, .hash, h | .var _, .u64, h
    | .var _, .outcome, h | .var _, .u32, h | .var _, .ind, h | .var _, .arr _ _, h | .var _, .user _ _, h
    | .bool, .var _, h | .bool, .bytes, h | .bool, .hash, h | .bool, .u64, h
    | .bool, .outcome, h | .bool, .u32, h | .bool, .ind, h | .bool, .arr _ _, h | .bool, .user _ _, h
    | .bytes, .var _, h | .bytes, .bool, h | .bytes, .hash, h | .bytes, .u64, h
    | .bytes, .outcome, h | .bytes, .u32, h | .bytes, .ind, h | .bytes, .arr _ _, h | .bytes, .user _ _, h
    | .hash, .var _, h | .hash, .bool, h | .hash, .bytes, h | .hash, .u64, h
    | .hash, .outcome, h | .hash, .u32, h | .hash, .ind, h | .hash, .arr _ _, h | .hash, .user _ _, h
    | .u64, .var _, h | .u64, .bool, h | .u64, .bytes, h | .u64, .hash, h
    | .u64, .outcome, h | .u64, .u32, h | .u64, .ind, h | .u64, .arr _ _, h | .u64, .user _ _, h
    | .outcome, .var _, h | .outcome, .bool, h | .outcome, .bytes, h | .outcome, .hash, h
    | .outcome, .u64, h | .outcome, .u32, h | .outcome, .ind, h | .outcome, .arr _ _, h | .outcome, .user _ _, h
    | .u32, .var _, h | .u32, .bool, h | .u32, .bytes, h | .u32, .hash, h
    | .u32, .u64, h | .u32, .outcome, h | .u32, .ind, h | .u32, .arr _ _, h | .u32, .user _ _, h
    | .ind, .var _, h | .ind, .bool, h | .ind, .bytes, h | .ind, .hash, h
    | .ind, .u64, h | .ind, .outcome, h | .ind, .u32, h | .ind, .arr _ _, h | .ind, .user _ _, h
    | .arr _ _, .var _, h | .arr _ _, .bool, h | .arr _ _, .bytes, h | .arr _ _, .hash, h
    | .arr _ _, .u64, h | .arr _ _, .outcome, h | .arr _ _, .u32, h | .arr _ _, .ind, h | .arr _ _, .user _ _, h
    | .user _ _, .var _, h | .user _ _, .bool, h | .user _ _, .bytes, h | .user _ _, .hash, h
    | .user _ _, .u64, h | .user _ _, .outcome, h | .user _ _, .u32, h | .user _ _, .ind, h | .user _ _, .arr _ _, h =>
      by simp [beqHolType] at h

  private theorem eq_of_beqHolTypeList : ∀ {a1 a2 : List HolType}, beqHolTypeList a1 a2 = true → a1 = a2
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
      simp only [beqHolTypeList, Bool.and_eq_true] at h
      rw [eq_of_beqHolType h.1, eq_of_beqHolTypeList h.2]
    | [], _ :: _, h | _ :: _, [], h => by simp [beqHolTypeList] at h
end

instance : DecidableEq HolType := fun a b =>
  if h : beqHolType a b = true then
    isTrue (eq_of_beqHolType h)
  else
    isFalse (fun heq => by subst heq; exact h (beqHolType_refl a))

/-- Built-in and user-defined HOL-W constants matching `core/src/hol.rs`. -/
inductive HolConst where
  | eq
  | evalWasm
  | choice
  | wasmDecodeOk
  | wasmStep
  | wasmIsOk
  | user (id : Nat)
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
  | holInfinity
  | wasm (wk : WasmAxiomKind)
deriving DecidableEq, Repr

-- ============================================================================
-- Stateful theory signatures (DefConst / DefType declarations and axioms)
-- ============================================================================

/-- Polymorphic constant declaration matching `core/src/hol.rs::ConstSig`. -/
structure ConstDecl where
  tyArity : Nat
  ty : HolType
deriving DecidableEq, Repr

/-- Theory signature recording user-defined types, user-defined constants, and definitional axioms. -/
structure TheorySig where
  types : List (Nat × Nat)
  consts : List (Nat × ConstDecl)
  axioms : List HolTerm
deriving DecidableEq

def TheorySig.empty : TheorySig := ⟨[], [], []⟩

def TheorySig.typeArity? (sig : TheorySig) (id : Nat) : Option Nat :=
  (sig.types.find? (fun p => p.1 == id)).map Prod.snd

def TheorySig.constDecl? (sig : TheorySig) (id : Nat) : Option ConstDecl :=
  (sig.consts.find? (fun p => p.1 == id)).map Prod.snd

def mkTyVarList (k : Nat) : List HolType :=
  (List.range k).map HolType.var

def TheorySig.addConst (sig : TheorySig) (id tyArity : Nat) (ty : HolType) (ax : HolTerm) : TheorySig where
  types := sig.types
  consts := (id, ⟨tyArity, ty⟩) :: sig.consts
  axioms := ax :: sig.axioms

def TheorySig.addType (sig : TheorySig) (tyId tyArity absId repId : Nat) (repTy : HolType)
    (absRepAx repAbsAx : HolTerm) : TheorySig :=
  let newTy := HolType.user tyId (mkTyVarList tyArity)
  { types := (tyId, tyArity) :: sig.types
    consts := (absId, ⟨tyArity, .arr repTy newTy⟩) :: (repId, ⟨tyArity, .arr newTy repTy⟩) :: sig.consts
    axioms := absRepAx :: repAbsAx :: sig.axioms }

/-- Signature extension relation: every old type and constant declaration is preserved. -/
structure SigExtends (sig sig' : TheorySig) : Prop where
  typesPreserved : ∀ id a, sig.typeArity? id = some a → sig'.typeArity? id = some a
  constsPreserved : ∀ id d, sig.constDecl? id = some d → sig'.constDecl? id = some d
  axiomsPreserved : ∀ ax, ax ∈ sig.axioms → ax ∈ sig'.axioms

-- ============================================================================
-- Type validation, tyvar bounds, substitution, and locally nameless operations
-- ============================================================================

mutual
  def tyVarsUnder (bound : Nat) : HolType → Bool
    | .var v => decide (v < bound)
    | .bool | .bytes | .hash | .u64 | .outcome | .u32 | .ind => true
    | .arr a b => tyVarsUnder bound a && tyVarsUnder bound b
    | .user _ args => tyVarsUnderList bound args

  def tyVarsUnderList (bound : Nat) : List HolType → Bool
    | [] => true
    | t :: ts => tyVarsUnder bound t && tyVarsUnderList bound ts
end

mutual
  def typeValid (sig : TheorySig) : HolType → Bool
    | .var _ => true
    | .bool | .bytes | .hash | .u64 | .outcome | .u32 | .ind => true
    | .arr a b => typeValid sig a && typeValid sig b
    | .user id args =>
      match sig.typeArity? id with
      | some ar => args.length == ar && typeValidList sig args
      | none => false

  def typeValidList (sig : TheorySig) : List HolType → Bool
    | [] => true
    | t :: ts => typeValid sig t && typeValidList sig ts
end

def listTySubst (args : List HolType) (v : Nat) : HolType :=
  args[v]?.getD (.var v)

def lookupTySubst (s : List (Nat × HolType)) (v : Nat) : HolType :=
  match s with
  | [] => .var v
  | (k, ty) :: rest => if k == v then ty else lookupTySubst rest v

mutual
  def substType (σ : Nat → HolType) : HolType → HolType
    | .var v => σ v
    | .bool => .bool
    | .bytes => .bytes
    | .hash => .hash
    | .u64 => .u64
    | .outcome => .outcome
    | .u32 => .u32
    | .ind => .ind
    | .arr a b => .arr (substType σ a) (substType σ b)
    | .user id args => .user id (substTypeList σ args)

  def substTypeList (σ : Nat → HolType) : List HolType → List HolType
    | [] => []
    | t :: ts => substType σ t :: substTypeList σ ts
end

def hasFVar : HolTerm → Bool
  | .fvar _ _ => true
  | .app f a => hasFVar f || hasFVar a
  | .abs _ b => hasFVar b
  | _ => false

def tyVarsUnderTerm (bound : Nat) : HolTerm → Bool
  | .bvar _ ty => tyVarsUnder bound ty
  | .fvar _ ty => tyVarsUnder bound ty
  | .const _ args => tyVarsUnderList bound args
  | .app f a => tyVarsUnderTerm bound f && tyVarsUnderTerm bound a
  | .abs domTy b => tyVarsUnder bound domTy && tyVarsUnderTerm bound b
  | .hashLit _ | .bytesLit _ | .u32Lit _ | .u64Lit _ | .outcomeLit _ => true

def constTypeSig? (sig : TheorySig) : HolConst → List HolType → Option HolType
  | .eq, [α] => if typeValid sig α then some (.arr α (.arr α .bool)) else none
  | .choice, [α] => if typeValid sig α then some (.arr (.arr α .bool) α) else none
  | .evalWasm, [] => some (.arr .hash (.arr .bytes (.arr .u64 .outcome)))
  | .wasmDecodeOk, [] => some (.arr .hash .bool)
  | .wasmStep, [] => some (.arr .u32 (.arr .u32 (.arr .u32 .u32)))
  | .wasmIsOk, [] => some (.arr .outcome .bool)
  | .user id, args =>
    match sig.constDecl? id with
    | some d =>
      if args.length == d.tyArity && tyVarsUnder d.tyArity d.ty &&
         typeValid sig d.ty && typeValidList sig args then
        some (substType (listTySubst args) d.ty)
      else
        none
    | none => none
  | _, _ => none

def constType? : HolConst → List HolType → Option HolType :=
  constTypeSig? TheorySig.empty

/-- Computable unique type inference in theory signature `sig` and bound-variable context `bctx`. -/
def typeOfSig? (sig : TheorySig) (bctx : List HolType) : HolTerm → Option HolType
  | .bvar i ty =>
    match bctx[i]? with
    | some ty' => if ty' == ty && typeValid sig ty then some ty else none
    | none => none
  | .fvar _ ty => if typeValid sig ty then some ty else none
  | .const c args => constTypeSig? sig c args
  | .app f a =>
    match typeOfSig? sig bctx f, typeOfSig? sig bctx a with
    | some (.arr dom cod), some aty => if dom == aty then some cod else none
    | _, _ => none
  | .abs domTy body =>
    if typeValid sig domTy then
      match typeOfSig? sig (domTy :: bctx) body with
      | some codTy => some (.arr domTy codTy)
      | none => none
    else none
  | .hashLit _ => some .hash
  | .bytesLit _ => some .bytes
  | .u32Lit _ => some .u32
  | .u64Lit _ => some .u64
  | .outcomeLit _ => some .outcome

def typeOf? (bctx : List HolType) : HolTerm → Option HolType :=
  typeOfSig? TheorySig.empty bctx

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

def substTypeTerm (σ : Nat → HolType) : HolTerm → HolTerm
  | .bvar i ty => .bvar i (substType σ ty)
  | .fvar id ty => .fvar id (substType σ ty)
  | .const c args => .const c (substTypeList σ args)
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
-- Derived HOL Light connectives, quantifiers, and definitional axiom builders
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

def mkForall (varId : Nat) (varTy : HolType) (body : HolTerm) : HolTerm :=
  let ab := abstractFVar varId varTy 0 body
  mkEq (.arr varTy .bool) (.abs varTy ab) (.abs varTy mkTrue)

def mkExists (varId : Nat) (varTy : HolType) (body : HolTerm) (freshQ : Nat) : HolTerm :=
  let q := HolTerm.fvar freshQ .bool
  let inner := mkImp body q
  let allX := mkForall varId varTy inner
  let outer := mkImp allX q
  mkForall freshQ .bool outer

def mkEvalWasm (h inp fuel : HolTerm) : HolTerm :=
  .app (.app (.app (.const .evalWasm []) h) inp) fuel

def mkWasmStep (opByte : UInt8) (a b : HolTerm) : HolTerm :=
  .app (.app (.app (.const .wasmStep []) (.u32Lit opByte.toUInt32)) a) b

/-- Defining equation introduced by `DefConst`, matching `core/src/hol.rs`. -/
def mkDefConstAxiom (id tyArity : Nat) (rhsTy : HolType) (rhs : HolTerm) : HolTerm :=
  mkEq rhsTy (.const (.user id) (mkTyVarList tyArity)) rhs

/-- Bijection axiom `(\a:T. abs (rep a)) = (\a:T. a)` introduced by `DefType`, matching `core/src/hol.rs`. -/
def mkDefTypeAbsRepAxiom (tyId tyArity absId repId : Nat) : HolTerm :=
  let tyArgs := mkTyVarList tyArity
  let newTy := HolType.user tyId tyArgs
  let absC := HolTerm.const (.user absId) tyArgs
  let repC := HolTerm.const (.user repId) tyArgs
  let a0 := HolTerm.bvar 0 newTy
  mkEq (.arr newTy newTy) (.abs newTy (.app absC (.app repC a0))) (.abs newTy a0)

/-- Bijection axiom `(\r:R. P r) = (\r:R. rep (abs r) = r)` introduced by `DefType`, matching `core/src/hol.rs`. -/
def mkDefTypeRepAbsAxiom (tyArity absId repId : Nat) (repTy : HolType) (pred : HolTerm) : HolTerm :=
  let tyArgs := mkTyVarList tyArity
  let absC := HolTerm.const (.user absId) tyArgs
  let repC := HolTerm.const (.user repId) tyArgs
  let r0 := HolTerm.bvar 0 repTy
  let lhs := HolTerm.abs repTy (.app pred r0)
  let rhs := HolTerm.abs repTy (mkEq repTy (.app repC (.app absC r0)) r0)
  mkEq (.arr repTy .bool) lhs rhs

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
  | .holInfinity =>
    let indTy := HolType.ind
    let indFn := HolType.arr indTy indTy
    let f := HolTerm.fvar 0 indFn
    let x := HolTerm.fvar 1 indTy
    let y := HolTerm.fvar 2 indTy
    let fx := HolTerm.app f x
    let fy := HolTerm.app f y
    let inj := mkForall 1 indTy (mkForall 2 indTy (mkImp (mkEq indTy fx fy) (mkEq indTy x y)))
    let exX := mkExists 1 indTy (mkEq indTy fx y) 10
    let surj := mkForall 2 indTy exX
    let notSurj := mkNot surj
    let both := mkAnd inj notSurj
    mkExists 0 indFn both 11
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
-- HOL-W deductive systems: signature-parameterized `SigDerivable` & base `Derivable`
-- ============================================================================

/-- Derivability judgment `Γ ⊢_sig φ` in theory signature `sig` and module registry `env`. -/
inductive SigDerivable (env : ModuleEnv) (sig : TheorySig) : List HolTerm → HolTerm → Prop where
  | refl {t : HolTerm} {τ : HolType} :
      typeOfSig? sig [] t = some τ →
      SigDerivable env sig [] (mkEq τ t t)
  | trans {Γ₁ Γ₂ : List HolTerm} {τ : HolType} {l m r : HolTerm} :
      SigDerivable env sig Γ₁ (mkEq τ l m) →
      SigDerivable env sig Γ₂ (mkEq τ m r) →
      SigDerivable env sig (Γ₁ ++ Γ₂) (mkEq τ l r)
  | mkComb {Γ₁ Γ₂ : List HolTerm} {α β : HolType} {f g x y : HolTerm} :
      SigDerivable env sig Γ₁ (mkEq (.arr α β) f g) →
      SigDerivable env sig Γ₂ (mkEq α x y) →
      SigDerivable env sig (Γ₁ ++ Γ₂) (mkEq β (.app f x) (.app g y))
  | abs {Γ : List HolTerm} {x : Nat} {domTy τ : HolType} {l r : HolTerm} :
      typeValid sig domTy = true →
      SigDerivable env sig Γ (mkEq τ l r) →
      (∀ h ∈ Γ, containsFVar x domTy h = false) →
      SigDerivable env sig Γ
        (mkEq (.arr domTy τ)
          (.abs domTy (abstractFVar x domTy 0 l))
          (.abs domTy (abstractFVar x domTy 0 r)))
  | beta {domTy codTy : HolType} {body arg : HolTerm} :
      typeOfSig? sig [] (.abs domTy body) = some (.arr domTy codTy) →
      typeOfSig? sig [] arg = some domTy →
      SigDerivable env sig [] (mkEq codTy (.app (.abs domTy body) arg) (instantiateBVar 0 arg body))
  | assume {p : HolTerm} :
      typeOfSig? sig [] p = some .bool →
      SigDerivable env sig [p] p
  | eqMp {Γ₁ Γ₂ : List HolTerm} {p q : HolTerm} :
      SigDerivable env sig Γ₁ (mkEq .bool p q) →
      SigDerivable env sig Γ₂ p →
      SigDerivable env sig (Γ₁ ++ Γ₂) q
  | deductAntisym {Γ₁ Γ₂ : List HolTerm} {p q : HolTerm} :
      SigDerivable env sig Γ₁ p →
      SigDerivable env sig Γ₂ q →
      SigDerivable env sig (Γ₁.filter (· != q) ++ Γ₂.filter (· != p)) (mkEq .bool p q)
  | instType {Γ : List HolTerm} {φ : HolTerm} (σ : List (Nat × HolType)) :
      (∀ e ∈ σ, typeValid sig e.2 = true) →
      SigDerivable env sig Γ φ →
      SigDerivable env sig (Γ.map (substTypeTerm (lookupTySubst σ))) (substTypeTerm (lookupTySubst σ) φ)
  | instTerm {Γ : List HolTerm} {φ : HolTerm} (θ : List (Nat × HolType × HolTerm)) :
      (∀ e ∈ θ, typeOfSig? sig [] e.2.2 = some e.2.1) →
      SigDerivable env sig Γ φ →
      SigDerivable env sig (Γ.map (substFVars θ)) (substFVars θ φ)
  | axiom_ (kind : FoundationalAxiomKind) :
      SigDerivable env sig [] (axiomTerm kind)
  | defAxiom {ax : HolTerm} :
      ax ∈ sig.axioms →
      typeOfSig? sig [] ax = some .bool →
      SigDerivable env sig [] ax
  | wasmEval (h : WasmHash) (bs : ByteArray) (mod : NarrowModule)
      (inp : ByteArray) (fuel : UInt64) :
      env h = some bs →
      decodeNarrowWasm bs = .ok mod →
      SigDerivable env sig []
        (mkEq .outcome
          (mkEvalWasm (.hashLit h) (.bytesLit inp) (.u64Lit fuel))
          (.outcomeLit (evalNarrowBytes mod inp fuel.toNat).outcome))

/-- Base-signature derivability judgment `Γ ⊢ φ` relative to a module registry `env`. -/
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
      typeValid TheorySig.empty domTy = true →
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
      (∀ e ∈ σ, typeValid TheorySig.empty e.2 = true) →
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

/-- Convenience constructor deriving the axiom of infinity in `Derivable`. -/
theorem Derivable.holInfinity (env : ModuleEnv) :
    Derivable env [] (axiomTerm .holInfinity) :=
  .axiom_ .holInfinity

theorem Derivable.toSig {env : ModuleEnv} {Γ : List HolTerm} {φ : HolTerm}
    (h : Derivable env Γ φ) : SigDerivable env TheorySig.empty Γ φ := by
  induction h with
  | refl ht => exact .refl ht
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | mkComb _ _ ih1 ih2 => exact .mkComb ih1 ih2
  | abs hDom _ hFresh ih => exact .abs hDom ih hFresh
  | beta habs harg => exact .beta habs harg
  | assume hp => exact .assume hp
  | eqMp _ _ ih1 ih2 => exact .eqMp ih1 ih2
  | deductAntisym _ _ ih1 ih2 => exact .deductAntisym ih1 ih2
  | instType σ hσ _ ih => exact .instType σ hσ ih
  | instTerm θ hθ _ ih => exact .instTerm θ hθ ih
  | axiom_ kind => exact .axiom_ kind
  | wasmEval h bs mod inp fuel hReg hDec => exact .wasmEval h bs mod inp fuel hReg hDec

/-- Single stateful definitional extension step (`DefConst` or `DefType`) matching `core/src/hol.rs`. -/
inductive DefStep (env : ModuleEnv) : TheorySig → TheorySig → Prop where
  | defConst {sig : TheorySig} (id tyArity : Nat) (rhs : HolTerm) (rhsTy : HolType) :
      sig.constDecl? id = none →
      typeOfSig? sig [] rhs = some rhsTy →
      hasFVar rhs = false →
      tyVarsUnderTerm tyArity rhs = true →
      tyVarsUnder tyArity rhsTy = true →
      DefStep env sig (sig.addConst id tyArity rhsTy (mkDefConstAxiom id tyArity rhsTy rhs))
  | defType {sig : TheorySig} (tyId tyArity absId repId : Nat)
      (pred witness : HolTerm) (repTy : HolType) :
      sig.typeArity? tyId = none →
      absId ≠ repId →
      sig.constDecl? absId = none →
      sig.constDecl? repId = none →
      SigDerivable env sig [] (.app pred witness) →
      typeOfSig? sig [] pred = some (.arr repTy .bool) →
      hasFVar pred = false →
      tyVarsUnderTerm tyArity pred = true →
      tyVarsUnder tyArity repTy = true →
      DefStep env sig
        (sig.addType tyId tyArity absId repId repTy
          (mkDefTypeAbsRepAxiom tyId tyArity absId repId)
          (mkDefTypeRepAbsAxiom tyArity absId repId repTy pred))

/-- Finite sequence of valid definitional extensions `sig1 ↝* sig2`. -/
inductive DefExtension (env : ModuleEnv) : TheorySig → TheorySig → Prop where
  | refl (sig : TheorySig) : DefExtension env sig sig
  | step {sig1 sig2 sig3 : TheorySig} :
      DefExtension env sig1 sig2 →
      DefStep env sig2 sig3 →
      DefExtension env sig1 sig3

-- ============================================================================
-- Basic type, substitution, and signature monotonicity lemmas
-- ============================================================================

theorem substTypeList_eq_map (σ : Nat → HolType) :
    ∀ (ts : List HolType), substTypeList σ ts = ts.map (substType σ)
  | [] => rfl
  | t :: ts => by simp [substTypeList, substTypeList_eq_map σ ts]

theorem substTypeList_length (σ : Nat → HolType) (ts : List HolType) :
    (substTypeList σ ts).length = ts.length := by
  rw [substTypeList_eq_map, List.length_map]

theorem typeValidList_eq_all (sig : TheorySig) :
    ∀ (ts : List HolType), typeValidList sig ts = ts.all (typeValid sig)
  | [] => rfl
  | t :: ts => by simp [typeValidList, typeValidList_eq_all sig ts]

theorem tyVarsUnderList_eq_all (k : Nat) :
    ∀ (ts : List HolType), tyVarsUnderList k ts = ts.all (tyVarsUnder k)
  | [] => rfl
  | t :: ts => by simp [tyVarsUnderList, tyVarsUnderList_eq_all k ts]

theorem mkTyVarList_length (k : Nat) : (mkTyVarList k).length = k := by
  simp [mkTyVarList]

theorem mkTyVarList_getElem? (k i : Nat) (hi : i < k) :
    (mkTyVarList k)[i]? = some (.var i) := by
  simp [mkTyVarList, List.getElem?_range hi]

theorem typeValidList_mkTyVarList (sig : TheorySig) (k : Nat) :
    typeValidList sig (mkTyVarList k) = true := by
  rw [typeValidList_eq_all, List.all_eq_true]
  intro t ht
  simp only [mkTyVarList, List.mem_map] at ht
  rcases ht with ⟨i, _, rfl⟩
  rfl

theorem tyVarsUnderList_mkTyVarList (k : Nat) :
    tyVarsUnderList k (mkTyVarList k) = true := by
  rw [tyVarsUnderList_eq_all, List.all_eq_true]
  intro t ht
  simp only [mkTyVarList, List.mem_map, List.mem_range] at ht
  rcases ht with ⟨i, hi, rfl⟩
  simp [tyVarsUnder, hi]

mutual
  theorem substType_mkTyVarList (k : Nat) :
      ∀ (τ : HolType), tyVarsUnder k τ = true →
        substType (listTySubst (mkTyVarList k)) τ = τ
    | .var v, h => by
      simp only [tyVarsUnder, decide_eq_true_eq] at h
      simp [substType, listTySubst, mkTyVarList_getElem? k v h]
    | .bool, _ | .bytes, _ | .hash, _ | .u64, _ | .outcome, _ | .u32, _ | .ind, _ => rfl
    | .arr a b, h => by
      simp only [tyVarsUnder, Bool.and_eq_true] at h
      simp [substType, substType_mkTyVarList k a h.1, substType_mkTyVarList k b h.2]
    | .user id args, h => by
      simp only [tyVarsUnder] at h
      simp [substType, substTypeList_mkTyVarList k args h]

  theorem substTypeList_mkTyVarList (k : Nat) :
      ∀ (ts : List HolType), tyVarsUnderList k ts = true →
        substTypeList (listTySubst (mkTyVarList k)) ts = ts
    | [], _ => rfl
    | t :: ts, h => by
      simp only [tyVarsUnderList, Bool.and_eq_true] at h
      simp [substTypeList, substType_mkTyVarList k t h.1, substTypeList_mkTyVarList k ts h.2]
end

mutual
  theorem substType_comp (σ : Nat → HolType) (args : List HolType) :
      ∀ (τ : HolType), tyVarsUnder args.length τ = true →
        substType (listTySubst (substTypeList σ args)) τ = substType σ (substType (listTySubst args) τ)
    | .var v, h => by
      simp only [tyVarsUnder, decide_eq_true_eq] at h
      simp only [substType, listTySubst, substTypeList_eq_map, List.getElem?_map]
      cases hGet : args[v]? with
      | none =>
        have hGe := List.getElem?_eq_none_iff.mp hGet
        omega
      | some a =>
        simp
    | .bool, _ | .bytes, _ | .hash, _ | .u64, _ | .outcome, _ | .u32, _ | .ind, _ => rfl
    | .arr a b, h => by
      simp only [tyVarsUnder, Bool.and_eq_true] at h
      simp [substType, substType_comp σ args a h.1, substType_comp σ args b h.2]
    | .user id ps, h => by
      simp only [tyVarsUnder] at h
      simp [substType, substTypeList_comp σ args ps h]

  theorem substTypeList_comp (σ : Nat → HolType) (args : List HolType) :
      ∀ (ps : List HolType), tyVarsUnderList args.length ps = true →
        substTypeList (listTySubst (substTypeList σ args)) ps =
        substTypeList σ (substTypeList (listTySubst args) ps)
    | [], _ => rfl
    | t :: ts, h => by
      simp only [tyVarsUnderList, Bool.and_eq_true] at h
      simp [substTypeList, substType_comp σ args t h.1, substTypeList_comp σ args ts h.2]
end

mutual
  theorem typeValid_substType (sig : TheorySig) (σ : Nat → HolType)
      (hσ : ∀ v, typeValid sig (σ v) = true) :
      ∀ (τ : HolType), typeValid sig τ = true → typeValid sig (substType σ τ) = true
    | .var v, _ => hσ v
    | .bool, _ | .bytes, _ | .hash, _ | .u64, _ | .outcome, _ | .u32, _ | .ind, _ => rfl
    | .arr a b, h => by
      simp only [substType, typeValid, Bool.and_eq_true] at h ⊢
      exact ⟨typeValid_substType sig σ hσ a h.1, typeValid_substType sig σ hσ b h.2⟩
    | .user id args, h => by
      simp only [substType, typeValid] at h ⊢
      cases hAr : sig.typeArity? id with
      | none => rw [hAr] at h; cases h
      | some ar =>
        simp only [hAr] at h ⊢
        simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
        exact ⟨by rw [substTypeList_length, h.1], typeValidList_substType sig σ hσ args h.2⟩

  theorem typeValidList_substType (sig : TheorySig) (σ : Nat → HolType)
      (hσ : ∀ v, typeValid sig (σ v) = true) :
      ∀ (ts : List HolType), typeValidList sig ts = true → typeValidList sig (substTypeList σ ts) = true
    | [], _ => rfl
    | t :: ts, h => by
      simp only [substTypeList, typeValidList, Bool.and_eq_true] at h ⊢
      exact ⟨typeValid_substType sig σ hσ t h.1, typeValidList_substType sig σ hσ ts h.2⟩
end

theorem typeValid_listTySubst (sig : TheorySig) (args : List HolType)
    (hArgs : typeValidList sig args = true) (v : Nat) :
    typeValid sig (listTySubst args v) = true := by
  unfold listTySubst
  cases hGet : args[v]? with
  | none => rfl
  | some a =>
    have hMem : a ∈ args := List.mem_of_getElem? hGet
    rw [typeValidList_eq_all, List.all_eq_true] at hArgs
    exact hArgs a hMem

theorem typeValid_lookupTySubst (sig : TheorySig) (σ : List (Nat × HolType))
    (hσ : ∀ e ∈ σ, typeValid sig e.2 = true) (v : Nat) :
    typeValid sig (lookupTySubst σ v) = true := by
  induction σ with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨k, ty⟩
    simp only [lookupTySubst]
    by_cases hEq : (k == v) = true
    · simp only [hEq, ↓reduceIte]
      exact hσ (k, ty) (List.mem_cons_self ..)
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun e he => hσ e (List.mem_cons_of_mem _ he))

mutual
  theorem typeValid_mono {sig sig' : TheorySig} (hExt : SigExtends sig sig') :
      ∀ (τ : HolType), typeValid sig τ = true → typeValid sig' τ = true
    | .var _, _ | .bool, _ | .bytes, _ | .hash, _ | .u64, _ | .outcome, _ | .u32, _ | .ind, _ => rfl
    | .arr a b, h => by
      simp only [typeValid, Bool.and_eq_true] at h ⊢
      exact ⟨typeValid_mono hExt a h.1, typeValid_mono hExt b h.2⟩
    | .user id args, h => by
      simp only [typeValid] at h ⊢
      cases hAr : sig.typeArity? id with
      | none => rw [hAr] at h; cases h
      | some ar =>
        rw [hAr] at h
        rw [hExt.typesPreserved id ar hAr]
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, typeValidList_mono hExt args h.2⟩

  theorem typeValidList_mono {sig sig' : TheorySig} (hExt : SigExtends sig sig') :
      ∀ (ts : List HolType), typeValidList sig ts = true → typeValidList sig' ts = true
    | [], _ => rfl
    | t :: ts, h => by
      simp only [typeValidList, Bool.and_eq_true] at h ⊢
      exact ⟨typeValid_mono hExt t h.1, typeValidList_mono hExt ts h.2⟩
end

theorem constTypeSig?_mono {sig sig' : TheorySig} (hExt : SigExtends sig sig')
    (c : HolConst) (args : List HolType) (τ : HolType)
    (h : constTypeSig? sig c args = some τ) :
    constTypeSig? sig' c args = some τ := by
  cases c with
  | eq =>
    cases args with
    | cons α rest =>
      cases rest with
      | nil =>
        simp only [constTypeSig?] at h ⊢
        split at h
        · rename_i hv
          rw [typeValid_mono hExt α hv]; exact h
        · cases h
      | cons _ _ => simp [constTypeSig?] at h
    | nil => simp [constTypeSig?] at h
  | choice =>
    cases args with
    | cons α rest =>
      cases rest with
      | nil =>
        simp only [constTypeSig?] at h ⊢
        split at h
        · rename_i hv
          rw [typeValid_mono hExt α hv]; exact h
        · cases h
      | cons _ _ => simp [constTypeSig?] at h
    | nil => simp [constTypeSig?] at h
  | evalWasm | wasmDecodeOk | wasmStep | wasmIsOk =>
    cases args <;> exact h
  | user id =>
    simp only [constTypeSig?] at h ⊢
    cases hDecl : sig.constDecl? id with
    | none => rw [hDecl] at h; cases h
    | some d =>
      simp only [hDecl] at h
      simp only [hExt.constsPreserved id d hDecl]
      split at h
      · rename_i hCond
        simp only [Bool.and_eq_true] at hCond
        have hCond' : ((args.length == d.tyArity && tyVarsUnder d.tyArity d.ty &&
            typeValid sig' d.ty && typeValidList sig' args) = true) := by
          simp only [Bool.and_eq_true]
          exact ⟨⟨⟨hCond.1.1.1, hCond.1.1.2⟩, typeValid_mono hExt d.ty hCond.1.2⟩,
            typeValidList_mono hExt args hCond.2⟩
        simp [hCond', h]
      · cases h

theorem typeOfSig?_mono {sig sig' : TheorySig} (hExt : SigExtends sig sig') :
    ∀ (t : HolTerm) (bctx : List HolType) (τ : HolType),
      typeOfSig? sig bctx t = some τ →
      typeOfSig? sig' bctx t = some τ
  | .bvar i ty, bctx, τ, h => by
    simp only [typeOfSig?] at h ⊢
    cases hGet : bctx[i]? with
    | none => rw [hGet] at h; cases h
    | some ty' =>
      simp only [hGet] at h ⊢
      split at h
      · rename_i hCond
        simp only [Bool.and_eq_true] at hCond
        have hCond' : ((ty' == ty && typeValid sig' ty) = true) := by
          simp only [Bool.and_eq_true]
          exact ⟨hCond.1, typeValid_mono hExt ty hCond.2⟩
        simp [hCond', h]
      · cases h
  | .fvar _ ty, _, _, h => by
    simp only [typeOfSig?] at h ⊢
    split at h
    · rename_i hv; rw [typeValid_mono hExt ty hv]; exact h
    · cases h
  | .const c args, _, τ, h => constTypeSig?_mono hExt c args τ h
  | .app f a, bctx, τ, h => by
    simp only [typeOfSig?] at h ⊢
    cases hf : typeOfSig? sig bctx f with
    | none => rw [hf] at h; cases h
    | some fty =>
      rw [hf] at h
      cases fty with
      | arr dom cod =>
        cases ha : typeOfSig? sig bctx a with
        | none => rw [ha] at h; cases h
        | some aty =>
          rw [ha] at h
          rw [typeOfSig?_mono hExt f bctx (.arr dom cod) hf]
          rw [typeOfSig?_mono hExt a bctx aty ha]
          exact h
      | _ => cases h
  | .abs domTy body, bctx, τ, h => by
    simp only [typeOfSig?] at h ⊢
    split at h
    · rename_i hv
      rw [typeValid_mono hExt domTy hv]
      simp only [↓reduceIte]
      cases hb : typeOfSig? sig (domTy :: bctx) body with
      | none => rw [hb] at h; cases h
      | some codTy =>
        rw [hb] at h
        rw [typeOfSig?_mono hExt body (domTy :: bctx) codTy hb]
        exact h
    · cases h
  | .hashLit _, _, _, h | .bytesLit _, _, _, h | .u32Lit _, _, _, h
  | .u64Lit _, _, _, h | .outcomeLit _, _, _, h => h

theorem constTypeSig?_typeValid {sig : TheorySig} {c : HolConst} {args : List HolType} {τ : HolType}
    (h : constTypeSig? sig c args = some τ) : typeValid sig τ = true := by
  cases c with
  | eq =>
    cases args with
    | cons α rest =>
      cases rest with
      | nil =>
        simp only [constTypeSig?] at h
        split at h
        · rename_i hv
          injection h with hτ; subst hτ
          simp [typeValid, hv]
        · cases h
      | cons _ _ => simp [constTypeSig?] at h
    | nil => simp [constTypeSig?] at h
  | choice =>
    cases args with
    | cons α rest =>
      cases rest with
      | nil =>
        simp only [constTypeSig?] at h
        split at h
        · rename_i hv
          injection h with hτ; subst hτ
          simp [typeValid, hv]
        · cases h
      | cons _ _ => simp [constTypeSig?] at h
    | nil => simp [constTypeSig?] at h
  | evalWasm =>
    cases args with
    | nil => injection h with hτ; subst hτ; rfl
    | cons _ _ => simp [constTypeSig?] at h
  | wasmDecodeOk =>
    cases args with
    | nil => injection h with hτ; subst hτ; rfl
    | cons _ _ => simp [constTypeSig?] at h
  | wasmStep =>
    cases args with
    | nil => injection h with hτ; subst hτ; rfl
    | cons _ _ => simp [constTypeSig?] at h
  | wasmIsOk =>
    cases args with
    | nil => injection h with hτ; subst hτ; rfl
    | cons _ _ => simp [constTypeSig?] at h
  | user id =>
    simp only [constTypeSig?] at h
    cases hDecl : sig.constDecl? id with
    | none => rw [hDecl] at h; cases h
    | some d =>
      simp only [hDecl] at h
      split at h
      · rename_i hCond
        simp only [Bool.and_eq_true] at hCond
        injection h with hτ; subst hτ
        exact typeValid_substType sig (listTySubst args) (typeValid_listTySubst sig args hCond.2) d.ty hCond.1.2
      · cases h

theorem typeOfSig?_typeValid {sig : TheorySig} :
    ∀ {bctx : List HolType} {t : HolTerm} {τ : HolType},
      typeOfSig? sig bctx t = some τ → typeValid sig τ = true
  | bctx, .bvar i ty, τ, h => by
    simp only [typeOfSig?] at h
    cases hGet : bctx[i]? with
    | none => rw [hGet] at h; cases h
    | some ty' =>
      simp only [hGet] at h
      split at h
      · rename_i hCond
        simp only [Bool.and_eq_true] at hCond
        injection h with hτ; subst hτ; exact hCond.2
      · cases h
  | _, .fvar _ ty, τ, h => by
    simp only [typeOfSig?] at h
    split at h
    · rename_i hv; injection h with hτ; subst hτ; exact hv
    · cases h
  | _, .const _ _, _, h => constTypeSig?_typeValid h
  | bctx, .app f a, τ, h => by
    simp only [typeOfSig?] at h
    cases hf : typeOfSig? sig bctx f with
    | none => rw [hf] at h; cases h
    | some fty =>
      simp only [hf] at h
      cases fty with
      | arr dom cod =>
        have hfv := typeOfSig?_typeValid hf
        simp only [typeValid, Bool.and_eq_true] at hfv
        cases ha : typeOfSig? sig bctx a with
        | none => rw [ha] at h; cases h
        | some aty =>
          simp only [ha] at h
          split at h
          · injection h with hτ; subst hτ; exact hfv.2
          · cases h
      | _ => cases h
  | bctx, .abs domTy body, τ, h => by
    simp only [typeOfSig?] at h
    split at h
    · rename_i hv
      cases hb : typeOfSig? sig (domTy :: bctx) body with
      | none => rw [hb] at h; cases h
      | some codTy =>
        rw [hb] at h
        injection h with hτ; subst hτ
        simp [typeValid, hv, typeOfSig?_typeValid hb]
    · cases h
  | _, .hashLit _, _, h | _, .bytesLit _, _, h | _, .u32Lit _, _, h
  | _, .u64Lit _, _, h | _, .outcomeLit _, _, h => by
    injection h with hτ; subst hτ; rfl

-- ============================================================================
-- Typing preservation lemmas (parameterized by `sig`)
-- ============================================================================

theorem typeOfSig?_weaken (sig : TheorySig) (bctx ext : List HolType) :
    ∀ (t : HolTerm) (τ : HolType),
      typeOfSig? sig bctx t = some τ →
      typeOfSig? sig (bctx ++ ext) t = some τ
  | .bvar i ty, τ, h => by
    simp only [typeOfSig?] at h ⊢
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
    simp only [typeOfSig?] at h ⊢
    cases hf : typeOfSig? sig bctx f with
    | none => rw [hf] at h; cases h
    | some fty =>
      rw [hf] at h
      cases fty with
      | arr dom cod =>
        cases ha : typeOfSig? sig bctx a with
        | none => rw [ha] at h; cases h
        | some aty =>
          rw [ha] at h
          rw [typeOfSig?_weaken sig bctx ext f (.arr dom cod) hf]
          rw [typeOfSig?_weaken sig bctx ext a aty ha]
          exact h
      | _ => cases h
  | .abs domTy body, τ, h => by
    simp only [typeOfSig?] at h ⊢
    split at h
    · rename_i hv
      simp only [hv, ↓reduceIte]
      cases hb : typeOfSig? sig (domTy :: bctx) body with
      | none => rw [hb] at h; cases h
      | some codTy =>
        rw [hb] at h
        have hb' := typeOfSig?_weaken sig (domTy :: bctx) ext body codTy hb
        rw [List.cons_append] at hb'
        rw [hb']
        exact h
    · cases h
  | .hashLit _, _, h | .bytesLit _, _, h | .u32Lit _, _, h
  | .u64Lit _, _, h | .outcomeLit _, _, h => h

theorem typeOfSig?_abstractFVar (sig : TheorySig) (x : Nat) (domTy : HolType) :
    ∀ (t : HolTerm) (bctx : List HolType) (τ : HolType),
      typeOfSig? sig bctx t = some τ →
      typeOfSig? sig (bctx ++ [domTy]) (abstractFVar x domTy bctx.length t) = some τ
  | .bvar i ty, bctx, τ, h => by
    simpa [abstractFVar] using typeOfSig?_weaken sig bctx [domTy] (.bvar i ty) τ h
  | .fvar id vty, bctx, τ, h => by
    simp only [typeOfSig?] at h
    split at h
    · rename_i hv
      injection h with hτ; subst hτ
      simp only [abstractFVar]
      by_cases hEq : (id == x && vty == domTy) = true
      · simp only [hEq, ↓reduceIte, typeOfSig?]
        have hty : vty = domTy := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hEq
          exact hEq.2
        subst hty
        simp [hv]
      · simp [hEq, typeOfSig?, hv]
    · cases h
  | .const c args, bctx, τ, h => by simpa [abstractFVar, typeOfSig?] using h
  | .app f a, bctx, τ, h => by
    simp only [typeOfSig?, abstractFVar] at h ⊢
    cases hf : typeOfSig? sig bctx f with
    | none => rw [hf] at h; cases h
    | some fty =>
      rw [hf] at h
      cases fty with
      | arr dom cod =>
        cases ha : typeOfSig? sig bctx a with
        | none => rw [ha] at h; cases h
        | some aty =>
          rw [ha] at h
          rw [typeOfSig?_abstractFVar sig x domTy f bctx (.arr dom cod) hf]
          rw [typeOfSig?_abstractFVar sig x domTy a bctx aty ha]
          exact h
      | _ => cases h
  | .abs bty body, bctx, τ, h => by
    simp only [typeOfSig?, abstractFVar] at h ⊢
    split at h
    · rename_i hv
      simp only [hv, ↓reduceIte]
      cases hb : typeOfSig? sig (bty :: bctx) body with
      | none => rw [hb] at h; cases h
      | some codTy =>
        rw [hb] at h
        have ih := typeOfSig?_abstractFVar sig x domTy body (bty :: bctx) codTy hb
        simp only [List.cons_append, List.length_cons] at ih
        rw [ih]
        exact h
    · cases h
  | .hashLit _, _, _, h | .bytesLit _, _, _, h | .u32Lit _, _, _, h
  | .u64Lit _, _, _, h | .outcomeLit _, _, _, h => h

theorem typeOfSig?_instantiateBVar (sig : TheorySig) (domTy : HolType) (arg : HolTerm)
    (harg : typeOfSig? sig [] arg = some domTy) :
    ∀ (body : HolTerm) (bctx : List HolType) (τ : HolType),
      typeOfSig? sig (bctx ++ [domTy]) body = some τ →
      typeOfSig? sig bctx (instantiateBVar bctx.length arg body) = some τ
  | .bvar i ty, bctx, τ, h => by
    simp only [typeOfSig?] at h
    cases hGet : (bctx ++ [domTy])[i]? with
    | none => rw [hGet] at h; cases h
    | some ty' =>
      simp only [hGet] at h
      have ⟨hlt0, _⟩ := List.getElem?_eq_some_iff.mp hGet
      have hlt : i < bctx.length + 1 := by simpa using hlt0
      by_cases hEq : i = bctx.length
      · subst hEq
        simp only [List.getElem?_append_right (Nat.le_refl bctx.length), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hGet
        subst hGet
        split at h
        · rename_i hCond
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          rcases hCond with ⟨hty, _⟩
          subst hty
          injection h with hτ; subst hτ
          simp only [instantiateBVar, beq_self_eq_true, ↓reduceIte]
          simpa using typeOfSig?_weaken sig [] bctx arg domTy harg
        · cases h
      · have hilt : i < bctx.length := by omega
        have hne : (i == bctx.length) = false := beq_false_of_ne hEq
        have hngt : ¬(i > bctx.length) := by omega
        rw [List.getElem?_append_left hilt] at hGet
        simp only [instantiateBVar, hne, Bool.false_eq_true, ↓reduceIte, hngt, typeOfSig?, hGet]
        exact h
  | .fvar _ _, _, _, h => h
  | .const _ _, _, _, h => h
  | .app f a, bctx, τ, h => by
    simp only [typeOfSig?, instantiateBVar] at h ⊢
    cases hf : typeOfSig? sig (bctx ++ [domTy]) f with
    | none => rw [hf] at h; cases h
    | some fty =>
      rw [hf] at h
      cases fty with
      | arr dom cod =>
        cases ha : typeOfSig? sig (bctx ++ [domTy]) a with
        | none => rw [ha] at h; cases h
        | some aty =>
          rw [ha] at h
          rw [typeOfSig?_instantiateBVar sig domTy arg harg f bctx (.arr dom cod) hf]
          rw [typeOfSig?_instantiateBVar sig domTy arg harg a bctx aty ha]
          exact h
      | _ => cases h
  | .abs bty inner, bctx, τ, h => by
    simp only [typeOfSig?, instantiateBVar] at h ⊢
    split at h
    · rename_i hv
      simp only [hv, ↓reduceIte]
      cases hb : typeOfSig? sig (bty :: (bctx ++ [domTy])) inner with
      | none => rw [hb] at h; cases h
      | some codTy =>
        rw [hb] at h
        have ih := typeOfSig?_instantiateBVar sig domTy arg harg inner (bty :: bctx) codTy (by simpa using hb)
        simp only [List.length_cons] at ih
        rw [ih]
        exact h
    · cases h
  | .hashLit _, _, _, h | .bytesLit _, _, _, h | .u32Lit _, _, _, h
  | .u64Lit _, _, _, h | .outcomeLit _, _, _, h => h

theorem constTypeSig?_substType (sig : TheorySig) (σ : Nat → HolType)
    (hσ : ∀ v, typeValid sig (σ v) = true)
    (c : HolConst) (args : List HolType) (τ : HolType)
    (h : constTypeSig? sig c args = some τ) :
    constTypeSig? sig c (substTypeList σ args) = some (substType σ τ) := by
  cases c with
  | eq =>
    cases args with
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [constTypeSig?, substTypeList] at h ⊢
        split at h
        · rename_i hv
          injection h with hτ; subst hτ
          rw [typeValid_substType sig σ hσ a hv]; rfl
        · cases h
      | cons _ _ => simp [constTypeSig?] at h
    | nil => simp [constTypeSig?] at h
  | choice =>
    cases args with
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [constTypeSig?, substTypeList] at h ⊢
        split at h
        · rename_i hv
          injection h with hτ; subst hτ
          rw [typeValid_substType sig σ hσ a hv]; rfl
        · cases h
      | cons _ _ => simp [constTypeSig?] at h
    | nil => simp [constTypeSig?] at h
  | evalWasm =>
    cases args with
    | nil => injection h with hτ; subst hτ; rfl
    | cons _ _ => simp [constTypeSig?] at h
  | wasmDecodeOk =>
    cases args with
    | nil => injection h with hτ; subst hτ; rfl
    | cons _ _ => simp [constTypeSig?] at h
  | wasmStep =>
    cases args with
    | nil => injection h with hτ; subst hτ; rfl
    | cons _ _ => simp [constTypeSig?] at h
  | wasmIsOk =>
    cases args with
    | nil => injection h with hτ; subst hτ; rfl
    | cons _ _ => simp [constTypeSig?] at h
  | user id =>
    simp only [constTypeSig?] at h ⊢
    cases hDecl : sig.constDecl? id with
    | none => rw [hDecl] at h; cases h
    | some d =>
      simp only [hDecl] at h ⊢
      split at h
      · rename_i hCond
        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        rcases hCond with ⟨⟨⟨hLen, hBound⟩, hDTyValid⟩, hArgsValid⟩
        injection h with hτ; subst hτ
        have hCond' : ((substTypeList σ args).length == d.tyArity && tyVarsUnder d.tyArity d.ty &&
            typeValid sig d.ty && typeValidList sig (substTypeList σ args)) = true := by
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨⟨⟨by rw [substTypeList_length, hLen], hBound⟩, hDTyValid⟩,
            typeValidList_substType sig σ hσ args hArgsValid⟩
        simp only [hCond', ↓reduceIte, Option.some.injEq]
        exact substType_comp σ args d.ty (hLen.symm ▸ hBound)
      · cases h

theorem typeOfSig?_substType (sig : TheorySig) (σ : Nat → HolType)
    (hσ : ∀ v, typeValid sig (σ v) = true) :
    ∀ (t : HolTerm) (bctx : List HolType) (τ : HolType),
      typeOfSig? sig bctx t = some τ →
      typeOfSig? sig (bctx.map (substType σ)) (substTypeTerm σ t) = some (substType σ τ)
  | .bvar i ty, bctx, τ, h => by
    simp only [typeOfSig?, substTypeTerm] at h ⊢
    cases hGet : bctx[i]? with
    | none => rw [hGet] at h; cases h
    | some ty' =>
      simp only [hGet, List.getElem?_map, Option.map_some] at h ⊢
      split at h
      · rename_i hCond
        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        rcases hCond with ⟨hty, hv⟩
        subst hty
        injection h with hτ; subst hτ
        simp [typeValid_substType sig σ hσ ty' hv]
      · cases h
  | .fvar _ ty, _, _, h => by
    simp only [typeOfSig?, substTypeTerm] at h ⊢
    split at h
    · rename_i hv
      injection h with hτ; subst hτ
      simp [typeValid_substType sig σ hσ ty hv]
    · cases h
  | .const c args, _, τ, h => by
    simp only [typeOfSig?, substTypeTerm] at h ⊢
    exact constTypeSig?_substType sig σ hσ c args τ h
  | .app f a, bctx, τ, h => by
    simp only [typeOfSig?, substTypeTerm] at h ⊢
    cases hf : typeOfSig? sig bctx f with
    | none => rw [hf] at h; cases h
    | some fty =>
      rw [hf] at h
      cases fty with
      | arr dom cod =>
        cases ha : typeOfSig? sig bctx a with
        | none => rw [ha] at h; cases h
        | some aty =>
          rw [ha] at h
          rw [typeOfSig?_substType sig σ hσ f bctx (.arr dom cod) hf]
          rw [typeOfSig?_substType sig σ hσ a bctx aty ha]
          simp only [substType]
          by_cases hEq : (dom == aty) = true
          · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
            have hda : dom = aty := beq_iff_eq.mp hEq
            subst hda; subst h
            simp
          · simp [hEq] at h
      | _ => cases h
  | .abs domTy body, bctx, τ, h => by
    simp only [typeOfSig?, substTypeTerm] at h ⊢
    split at h
    · rename_i hv
      rw [typeValid_substType sig σ hσ domTy hv]
      simp only [↓reduceIte]
      cases hb : typeOfSig? sig (domTy :: bctx) body with
      | none => rw [hb] at h; cases h
      | some codTy =>
        rw [hb] at h
        have ih := typeOfSig?_substType sig σ hσ body (domTy :: bctx) codTy hb
        simp only [List.map_cons] at ih
        rw [ih]
        simp only [Option.some.injEq] at h ⊢
        subst h
        rfl
    · cases h
  | .hashLit _, _, _, h | .bytesLit _, _, _, h | .u32Lit _, _, _, h
  | .u64Lit _, _, _, h | .outcomeLit _, _, _, h => by
    simp only [typeOfSig?, substTypeTerm, Option.some.injEq] at h ⊢; subst h; rfl

theorem lookupFVar_typeOfSig? (sig : TheorySig) (θ : List (Nat × HolType × HolTerm))
    (hθ : ∀ e ∈ θ, typeOfSig? sig [] e.2.2 = some e.2.1)
    (id : Nat) (ty : HolType) (repl : HolTerm)
    (hFind : lookupFVar θ id ty = some repl) :
    typeOfSig? sig [] repl = some ty := by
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

theorem typeOfSig?_substFVars (sig : TheorySig) (θ : List (Nat × HolType × HolTerm))
    (hθ : ∀ e ∈ θ, typeOfSig? sig [] e.2.2 = some e.2.1) :
    ∀ (t : HolTerm) (bctx : List HolType) (τ : HolType),
      typeOfSig? sig bctx t = some τ →
      typeOfSig? sig bctx (substFVars θ t) = some τ
  | .bvar _ _, _, _, h => h
  | .fvar id ty, bctx, τ, h => by
    simp only [typeOfSig?] at h
    split at h
    · rename_i hv
      injection h with hτ; subst hτ
      simp only [substFVars]
      cases hFind : lookupFVar θ id ty with
      | none => simp [typeOfSig?, hv]
      | some repl =>
        have hRepl := lookupFVar_typeOfSig? sig θ hθ id ty repl hFind
        simpa using typeOfSig?_weaken sig [] bctx repl ty hRepl
    · cases h
  | .const _ _, _, _, h => h
  | .app f a, bctx, τ, h => by
    simp only [typeOfSig?, substFVars] at h ⊢
    cases hf : typeOfSig? sig bctx f with
    | none => rw [hf] at h; cases h
    | some fty =>
      rw [hf] at h
      cases fty with
      | arr dom cod =>
        cases ha : typeOfSig? sig bctx a with
        | none => rw [ha] at h; cases h
        | some aty =>
          rw [ha] at h
          rw [typeOfSig?_substFVars sig θ hθ f bctx (.arr dom cod) hf]
          rw [typeOfSig?_substFVars sig θ hθ a bctx aty ha]
          exact h
      | _ => cases h
  | .abs domTy body, bctx, τ, h => by
    simp only [typeOfSig?, substFVars] at h ⊢
    split at h
    · rename_i hv
      simp only [hv, ↓reduceIte]
      cases hb : typeOfSig? sig (domTy :: bctx) body with
      | none => rw [hb] at h; cases h
      | some codTy =>
        rw [hb] at h
        rw [typeOfSig?_substFVars sig θ hθ body (domTy :: bctx) codTy hb]
        exact h
    · cases h
  | .hashLit _, _, _, h | .bytesLit _, _, _, h | .u32Lit _, _, _, h
  | .u64Lit _, _, _, h | .outcomeLit _, _, _, h => h

theorem typeOfSig?_mkEq {sig : TheorySig} {bctx : List HolType} {τ : HolType} {l r : HolTerm}
    (hl : typeOfSig? sig bctx l = some τ) (hr : typeOfSig? sig bctx r = some τ) :
    typeOfSig? sig bctx (mkEq τ l r) = some .bool := by
  have hv := typeOfSig?_typeValid hl
  simp [mkEq, typeOfSig?, constTypeSig?, hv, hl, hr]

theorem typeOfSig?_mkEq_inv {sig : TheorySig} {bctx : List HolType} {τ : HolType} {l r : HolTerm}
    (h : typeOfSig? sig bctx (mkEq τ l r) = some .bool) :
    typeOfSig? sig bctx l = some τ ∧ typeOfSig? sig bctx r = some τ := by
  simp only [mkEq, typeOfSig?, constTypeSig?] at h
  by_cases hv : typeValid sig τ = true
  · simp only [hv, ↓reduceIte] at h
    cases hl : typeOfSig? sig bctx l with
    | none => simp [hl] at h
    | some lty =>
      simp only [hl] at h
      by_cases h1 : (τ == lty) = true
      · simp only [h1, ↓reduceIte] at h
        have hτl : τ = lty := beq_iff_eq.mp h1
        subst hτl
        cases hr : typeOfSig? sig bctx r with
        | none => simp [hr] at h
        | some rty =>
          simp only [hr] at h
          by_cases h2 : (τ == rty) = true
          · have hτr : τ = rty := beq_iff_eq.mp h2
            subst hτr
            exact ⟨rfl, rfl⟩
          · simp [h2] at h
      · simp [h1] at h
  · simp [hv] at h

theorem typeOfSig?_mkTrue (sig : TheorySig) (bctx : List HolType) :
    typeOfSig? sig bctx mkTrue = some .bool := by
  simp [mkTrue, mkEq, typeOfSig?, constTypeSig?, typeValid]

theorem typeOfSig?_mkFalse (sig : TheorySig) (bctx : List HolType) :
    typeOfSig? sig bctx mkFalse = some .bool := by
  simp [mkFalse, mkEq, typeOfSig?, constTypeSig?, typeValid, typeOfSig?_mkTrue]

theorem typeOfSig?_mkAnd {sig : TheorySig} {p q : HolTerm}
    (hp : typeOfSig? sig [] p = some .bool) (hq : typeOfSig? sig [] q = some .bool) :
    typeOfSig? sig [] (mkAnd p q) = some .bool := by
  have hp' : typeOfSig? sig [.arr .bool (.arr .bool .bool)] p = some .bool := by
    simpa using typeOfSig?_weaken sig [] [.arr .bool (.arr .bool .bool)] p .bool hp
  have hq' : typeOfSig? sig [.arr .bool (.arr .bool .bool)] q = some .bool := by
    simpa using typeOfSig?_weaken sig [] [.arr .bool (.arr .bool .bool)] q .bool hq
  simp [mkAnd, mkEq, typeOfSig?, constTypeSig?, typeValid, hp', hq', typeOfSig?_mkTrue]

theorem typeOfSig?_mkImp {sig : TheorySig} {p q : HolTerm}
    (hp : typeOfSig? sig [] p = some .bool) (hq : typeOfSig? sig [] q = some .bool) :
    typeOfSig? sig [] (mkImp p q) = some .bool :=
  typeOfSig?_mkEq (typeOfSig?_mkAnd hp hq) hp

theorem typeOfSig?_mkNot {sig : TheorySig} {p : HolTerm} (hp : typeOfSig? sig [] p = some .bool) :
    typeOfSig? sig [] (mkNot p) = some .bool :=
  typeOfSig?_mkImp hp (typeOfSig?_mkFalse sig [])

theorem typeOfSig?_mkForall {sig : TheorySig} {varId : Nat} {varTy : HolType} {body : HolTerm}
    (hv : typeValid sig varTy = true) (hb : typeOfSig? sig [] body = some .bool) :
    typeOfSig? sig [] (mkForall varId varTy body) = some .bool := by
  have hab : typeOfSig? sig [varTy] (abstractFVar varId varTy 0 body) = some .bool := by
    simpa using typeOfSig?_abstractFVar sig varId varTy body [] .bool hb
  apply typeOfSig?_mkEq
  · simp [typeOfSig?, hv, hab]
  · simp [typeOfSig?, hv, typeOfSig?_mkTrue]

theorem typeOfSig?_mkExists {sig : TheorySig} {varId : Nat} {varTy : HolType} {body : HolTerm}
    {freshQ : Nat} (hv : typeValid sig varTy = true) (hb : typeOfSig? sig [] body = some .bool) :
    typeOfSig? sig [] (mkExists varId varTy body freshQ) = some .bool := by
  have hq : typeOfSig? sig [] (.fvar freshQ .bool) = some .bool := rfl
  have hInner := typeOfSig?_mkImp hb hq
  have hAll := typeOfSig?_mkForall (varId := varId) hv hInner
  have hOuter := typeOfSig?_mkImp hAll hq
  exact typeOfSig?_mkForall (varId := freshQ) (by rfl) hOuter

theorem typeOfSig?_axiom (sig : TheorySig) (kind : FoundationalAxiomKind) :
    typeOfSig? sig [] (axiomTerm kind) = some .bool := by
  cases kind with
  | holEta => simp [axiomTerm, mkEq, typeOfSig?, constTypeSig?, typeValid]
  | holChoice =>
    apply typeOfSig?_mkImp <;> simp [typeOfSig?, constTypeSig?, typeValid]
  | holInfinity =>
    dsimp only [axiomTerm]
    apply typeOfSig?_mkExists (by rfl)
    apply typeOfSig?_mkAnd
    · apply typeOfSig?_mkForall (by rfl)
      apply typeOfSig?_mkForall (by rfl)
      apply typeOfSig?_mkImp
      · apply typeOfSig?_mkEq <;> simp [typeOfSig?, typeValid]
      · apply typeOfSig?_mkEq <;> simp [typeOfSig?, typeValid]
    · apply typeOfSig?_mkNot
      apply typeOfSig?_mkForall (by rfl)
      apply typeOfSig?_mkExists (by rfl)
      apply typeOfSig?_mkEq <;> simp [typeOfSig?, typeValid]
  | wasm wk =>
    cases wk with
    | decodeDeterminism =>
      apply typeOfSig?_mkImp
      · simp [mkEq, typeOfSig?, constTypeSig?, typeValid]
      · simp [mkEq, typeOfSig?, constTypeSig?, typeValid]
    | fuelMonotonicity =>
      apply typeOfSig?_mkImp
      · apply typeOfSig?_mkAnd
        · apply typeOfSig?_mkNot; simp [mkEq, mkEvalWasm, typeOfSig?, constTypeSig?, typeValid]
        · apply typeOfSig?_mkNot; simp [mkEq, mkEvalWasm, typeOfSig?, constTypeSig?, typeValid]
      · simp [mkEq, mkEvalWasm, typeOfSig?, constTypeSig?, typeValid]
    | outOfFuelZero =>
      apply typeOfSig?_mkImp
      · simp [mkEvalWasm, typeOfSig?, constTypeSig?, typeValid]
      · simp [mkEq, mkEvalWasm, typeOfSig?, constTypeSig?, typeValid]
    | aluIdentity op =>
      cases op <;> simp [axiomTerm, mkEq, mkWasmStep, typeOfSig?, constTypeSig?, typeValid]
    | aluStepEval op a b =>
      simp [axiomTerm, mkEq, mkWasmStep, typeOfSig?, constTypeSig?, typeValid]

/-- Every derivable sequent `Γ ⊢_sig φ` is well-typed of type `bool` in the empty bound context. -/
theorem sigDerivable_wellTyped {env : ModuleEnv} {sig : TheorySig} {Γ : List HolTerm} {φ : HolTerm}
    (hd : SigDerivable env sig Γ φ) :
    (∀ h ∈ Γ, typeOfSig? sig [] h = some .bool) ∧ typeOfSig? sig [] φ = some .bool := by
  induction hd with
  | refl ht =>
    exact ⟨(fun _ hm => by cases hm), typeOfSig?_mkEq ht ht⟩
  | trans _ _ ih1 ih2 =>
    have ⟨hl, _⟩ := typeOfSig?_mkEq_inv ih1.2
    have ⟨_, hr⟩ := typeOfSig?_mkEq_inv ih2.2
    refine ⟨?_, typeOfSig?_mkEq hl hr⟩
    intro h hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact ih1.1 h h1
    · exact ih2.1 h h2
  | mkComb _ _ ih1 ih2 =>
    have ⟨hf, hg⟩ := typeOfSig?_mkEq_inv ih1.2
    have ⟨hx, hy⟩ := typeOfSig?_mkEq_inv ih2.2
    refine ⟨?_, ?_⟩
    · intro h hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact ih1.1 h h1
      · exact ih2.1 h h2
    · apply typeOfSig?_mkEq <;> simp [typeOfSig?, hf, hg, hx, hy]
  | @abs _ x domTy τ l r hDom _ _ ih =>
    have ⟨hl, hr⟩ := typeOfSig?_mkEq_inv ih.2
    refine ⟨ih.1, ?_⟩
    apply typeOfSig?_mkEq
    · have hl' : typeOfSig? sig [domTy] (abstractFVar x domTy 0 l) = some τ := by
        simpa using typeOfSig?_abstractFVar sig x domTy l [] τ hl
      simp [typeOfSig?, hDom, hl']
    · have hr' : typeOfSig? sig [domTy] (abstractFVar x domTy 0 r) = some τ := by
        simpa using typeOfSig?_abstractFVar sig x domTy r [] τ hr
      simp [typeOfSig?, hDom, hr']
  | beta habs harg =>
    refine ⟨(fun _ hm => by cases hm), ?_⟩
    simp only [typeOfSig?] at habs
    split at habs
    · rename_i hDom
      cases hb : typeOfSig? sig [_] _ with
      | none => rw [hb] at habs; cases habs
      | some c =>
        rw [hb] at habs
        simp only [Option.some.injEq, HolType.arr.injEq] at habs
        rcases habs with ⟨_, rfl⟩
        apply typeOfSig?_mkEq
        · simp [typeOfSig?, hDom, hb, harg]
        · simpa using typeOfSig?_instantiateBVar sig _ _ harg _ [] c (by simpa using hb)
    · cases habs
  | assume hp =>
    exact ⟨(fun h hm => by simp at hm; subst hm; exact hp), hp⟩
  | eqMp _ _ ih1 ih2 =>
    have ⟨_, hq⟩ := typeOfSig?_mkEq_inv ih1.2
    refine ⟨?_, hq⟩
    intro h hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact ih1.1 h h1
    · exact ih2.1 h h2
  | deductAntisym _ _ ih1 ih2 =>
    refine ⟨?_, typeOfSig?_mkEq ih1.2 ih2.2⟩
    intro h hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact ih1.1 h (List.mem_filter.mp h1).1
    · exact ih2.1 h (List.mem_filter.mp h2).1
  | instType σ hσ _ ih =>
    have hσ' := typeValid_lookupTySubst sig σ hσ
    refine ⟨?_, ?_⟩
    · intro h hm
      rcases List.mem_map.mp hm with ⟨h0, hm0, rfl⟩
      simpa [substType] using typeOfSig?_substType sig (lookupTySubst σ) hσ' h0 [] .bool (ih.1 h0 hm0)
    · simpa [substType] using typeOfSig?_substType sig (lookupTySubst σ) hσ' _ [] .bool ih.2
  | instTerm θ hθ _ ih =>
    refine ⟨?_, ?_⟩
    · intro h hm
      rcases List.mem_map.mp hm with ⟨h0, hm0, rfl⟩
      exact typeOfSig?_substFVars sig θ hθ h0 [] .bool (ih.1 h0 hm0)
    · exact typeOfSig?_substFVars sig θ hθ _ [] .bool ih.2
  | axiom_ kind =>
    exact ⟨(fun _ hm => by cases hm), typeOfSig?_axiom sig kind⟩
  | defAxiom _ hAx =>
    exact ⟨(fun _ hm => by cases hm), hAx⟩
  | wasmEval _ _ _ _ _ _ _ =>
    exact ⟨(fun _ hm => by cases hm), by simp [mkEq, mkEvalWasm, typeOfSig?, constTypeSig?, typeValid]⟩

-- ============================================================================
-- Set-theoretic / Lean-Type semantic model and stateful interpretations
-- ============================================================================

/-- Nonempty semantic domain for a HOL type variable or type constructor result. -/
structure SemDom where
  ty : Type
  inh : Nonempty ty

theorem SemDom.ext {a b : SemDom} (h : a.ty = b.ty) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

def defaultDom : SemDom := ⟨Bool, ⟨false⟩⟩

/-- Interpretation of user-defined type constructors as nonempty-set operators. -/
abbrev TyOpInterp := Nat → List SemDom → SemDom

def defaultTyOpInterp : TyOpInterp := fun _ _ => defaultDom

def domsTyVal (doms : List SemDom) (v : Nat) : SemDom :=
  doms[v]?.getD defaultDom

@[reducible] def arrDom (d c : SemDom) : SemDom :=
  ⟨d.ty → c.ty, Nonempty.elim c.inh (fun y => ⟨fun _ => y⟩)⟩

mutual
  /-- Interpret a HOL-W type into a nonempty `SemDom` under type-op interpretation `tyOps` and `ρ`. -/
  @[reducible] def interpTypeDom (tyOps : TyOpInterp) (ρ : Nat → SemDom) : HolType → SemDom
    | .var v => ρ v
    | .bool => ⟨Bool, ⟨false⟩⟩
    | .bytes => ⟨ByteArray, ⟨ByteArray.empty⟩⟩
    | .hash => ⟨WasmHash, ⟨⟨ByteArray.empty⟩⟩⟩
    | .u64 => ⟨UInt64, ⟨(0 : UInt64)⟩⟩
    | .outcome => ⟨VmOutcome, ⟨.trap .unreachable⟩⟩
    | .u32 => ⟨UInt32, ⟨(0 : UInt32)⟩⟩
    | .ind => ⟨Nat, ⟨0⟩⟩
    | .arr dom cod => arrDom (interpTypeDom tyOps ρ dom) (interpTypeDom tyOps ρ cod)
    | .user id args => tyOps id (interpTypeDomList tyOps ρ args)

  @[reducible] def interpTypeDomList (tyOps : TyOpInterp) (ρ : Nat → SemDom) : List HolType → List SemDom
    | [] => []
    | t :: ts => interpTypeDom tyOps ρ t :: interpTypeDomList tyOps ρ ts
end

abbrev interpTypeSig (tyOps : TyOpInterp) (ρ : Nat → SemDom) (τ : HolType) : Type :=
  (interpTypeDom tyOps ρ τ).ty

theorem interpTypeSig_nonempty (tyOps : TyOpInterp) (ρ : Nat → SemDom) (τ : HolType) :
    Nonempty (interpTypeSig tyOps ρ τ) :=
  (interpTypeDom tyOps ρ τ).inh

/-- Base-signature type interpretation (with `HolType.ind` interpreted as `Nat`). -/
@[reducible] def interpType (ρ : Nat → SemDom) (τ : HolType) : Type :=
  interpTypeSig defaultTyOpInterp ρ τ

theorem interpType_nonempty (ρ : Nat → SemDom) (τ : HolType) : Nonempty (interpType ρ τ) :=
  interpTypeSig_nonempty defaultTyOpInterp ρ τ

theorem interpTypeDomList_eq_map (tyOps : TyOpInterp) (ρ : Nat → SemDom) :
    ∀ (ts : List HolType), interpTypeDomList tyOps ρ ts = ts.map (interpTypeDom tyOps ρ)
  | [] => rfl
  | t :: ts => by simp [interpTypeDomList, interpTypeDomList_eq_map tyOps ρ ts]

theorem interpTypeDomList_length (tyOps : TyOpInterp) (ρ : Nat → SemDom) (ts : List HolType) :
    (interpTypeDomList tyOps ρ ts).length = ts.length := by
  rw [interpTypeDomList_eq_map, List.length_map]

/-- Free-variable assignment matching each `(id, τ)` to an element of `interpTypeSig tyOps ρ τ`. -/
abbrev FVarEnv (tyOps : TyOpInterp) (ρ : Nat → SemDom) :=
  ∀ (_id : Nat) (τ : HolType), interpTypeSig tyOps ρ τ

noncomputable def defaultFVarEnv (tyOps : TyOpInterp) (ρ : Nat → SemDom) : FVarEnv tyOps ρ :=
  fun _ τ => Classical.choice (interpTypeSig_nonempty tyOps ρ τ)

/-- Bound-variable assignment indexed by the bound-variable typing context. -/
inductive BEnv (tyOps : TyOpInterp) (ρ : Nat → SemDom) : List HolType → Type
  | nil : BEnv tyOps ρ []
  | cons : ∀ {τ bctx}, interpTypeSig tyOps ρ τ → BEnv tyOps ρ bctx → BEnv tyOps ρ (τ :: bctx)

def BEnv.get {tyOps : TyOpInterp} {ρ : Nat → SemDom} :
    ∀ {bctx : List HolType} (_β : BEnv tyOps ρ bctx) (i : Nat) {τ : HolType},
      bctx[i]? = some τ → interpTypeSig tyOps ρ τ
  | [], .nil, _, _, h => by simp at h
  | _ :: _, .cons v _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact h ▸ v
  | _ :: _, .cons _ rest, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    exact rest.get i h

def BEnv.append {tyOps : TyOpInterp} {ρ : Nat → SemDom} :
    ∀ {b1 b2 : List HolType}, BEnv tyOps ρ b1 → BEnv tyOps ρ b2 → BEnv tyOps ρ (b1 ++ b2)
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

/-- Semantic interpretation of `CONST_WASM_IS_OK`. -/
def semWasmIsOk : VmOutcome → Bool
  | .ok _ => true
  | .trap _ => false

/-- Interpretation of all user-defined types and constants in a theory signature `sig`. -/
structure TheoryInterp (sig : TheorySig) where
  tyOps : TyOpInterp
  constVal : ∀ (id : Nat) (d : ConstDecl), sig.constDecl? id = some d →
    (doms : List SemDom) → doms.length = d.tyArity →
    interpTypeSig tyOps (domsTyVal doms) d.ty

def emptyTheoryInterp : TheoryInterp TheorySig.empty where
  tyOps := defaultTyOpInterp
  constVal := fun _ _ h => by simp [TheorySig.empty, TheorySig.constDecl?] at h

mutual
  theorem interpTypeDom_subst_list (tyOps : TyOpInterp) (ρ : Nat → SemDom) (args : List HolType) :
      ∀ (τ : HolType), tyVarsUnder args.length τ = true →
        interpTypeDom tyOps ρ (substType (listTySubst args) τ) =
        interpTypeDom tyOps (domsTyVal (interpTypeDomList tyOps ρ args)) τ
    | .var v, h => by
      simp only [tyVarsUnder, decide_eq_true_eq] at h
      simp only [substType, listTySubst, interpTypeDom, domsTyVal, interpTypeDomList_eq_map,
        List.getElem?_map]
      cases hGet : args[v]? with
      | none =>
        have hGe := List.getElem?_eq_none_iff.mp hGet
        omega
      | some a =>
        simp
    | .bool, _ | .bytes, _ | .hash, _ | .u64, _ | .outcome, _ | .u32, _ | .ind, _ => rfl
    | .arr a b, h => by
      simp only [tyVarsUnder, Bool.and_eq_true] at h
      apply SemDom.ext
      change ((interpTypeDom tyOps ρ (substType (listTySubst args) a)).ty →
              (interpTypeDom tyOps ρ (substType (listTySubst args) b)).ty) =
             ((interpTypeDom tyOps (domsTyVal (interpTypeDomList tyOps ρ args)) a).ty →
              (interpTypeDom tyOps (domsTyVal (interpTypeDomList tyOps ρ args)) b).ty)
      rw [congrArg SemDom.ty (interpTypeDom_subst_list tyOps ρ args a h.1),
          congrArg SemDom.ty (interpTypeDom_subst_list tyOps ρ args b h.2)]
    | .user id ps, h => by
      simp only [tyVarsUnder] at h
      simp only [substType, interpTypeDom]
      exact congrArg (tyOps id) (interpTypeDomList_subst_list tyOps ρ args ps h)

  theorem interpTypeDomList_subst_list (tyOps : TyOpInterp) (ρ : Nat → SemDom) (args : List HolType) :
      ∀ (ps : List HolType), tyVarsUnderList args.length ps = true →
        interpTypeDomList tyOps ρ (substTypeList (listTySubst args) ps) =
        interpTypeDomList tyOps (domsTyVal (interpTypeDomList tyOps ρ args)) ps
    | [], _ => rfl
    | t :: ts, h => by
      simp only [tyVarsUnderList, Bool.and_eq_true] at h
      simp only [substTypeList, interpTypeDomList]
      rw [interpTypeDom_subst_list tyOps ρ args t h.1, interpTypeDomList_subst_list tyOps ρ args ts h.2]
end

/-- Semantic evaluation of a constant in theory signature `sig` under interpretation `I`. -/
noncomputable def evalConstSig {sig : TheorySig} (env : ModuleEnv) (I : TheoryInterp sig)
    (ρ : Nat → SemDom) :
    (c : HolConst) → (args : List HolType) → (τ : HolType) →
    constTypeSig? sig c args = some τ → interpTypeSig I.tyOps ρ τ
  | .eq, [α], τ, h =>
    if hv : typeValid sig α = true then
      have hτ : HolType.arr α (.arr α .bool) = τ := by simp [constTypeSig?, hv] at h; exact h
      hτ ▸ (fun (x y : interpTypeSig I.tyOps ρ α) => decideCl (x = y))
    else absurd h (by simp [constTypeSig?, hv])
  | .choice, [α], τ, h =>
    if hv : typeValid sig α = true then
      have hτ : HolType.arr (.arr α .bool) α = τ := by simp [constTypeSig?, hv] at h; exact h
      hτ ▸ holChoice (interpTypeSig_nonempty I.tyOps ρ α)
    else absurd h (by simp [constTypeSig?, hv])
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
  | .user id, args, τ, h =>
    match hDecl : sig.constDecl? id with
    | some d =>
      if hCond : (args.length == d.tyArity && tyVarsUnder d.tyArity d.ty &&
                  typeValid sig d.ty && typeValidList sig args) = true then
        have hLen : args.length = d.tyArity := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond; exact hCond.1.1.1
        have hBound : tyVarsUnder args.length d.ty = true := by
          simp only [Bool.and_eq_true] at hCond; exact hLen.symm ▸ hCond.1.1.2
        have hτ : substType (listTySubst args) d.ty = τ := by
          simp [constTypeSig?, hDecl, hCond] at h; exact h
        have hDomLen : (interpTypeDomList I.tyOps ρ args).length = d.tyArity := by
          rw [interpTypeDomList_length, hLen]
        have hTyEq :
            interpTypeSig I.tyOps (domsTyVal (interpTypeDomList I.tyOps ρ args)) d.ty =
            interpTypeSig I.tyOps ρ (substType (listTySubst args) d.ty) :=
          (congrArg SemDom.ty (interpTypeDom_subst_list I.tyOps ρ args d.ty hBound)).symm
        hτ ▸ cast hTyEq (I.constVal id d hDecl (interpTypeDomList I.tyOps ρ args) hDomLen)
      else absurd h (by simp [constTypeSig?, hDecl, hCond])
    | none => absurd h (by simp [constTypeSig?, hDecl])
  | .eq, [], _, h => absurd h (by simp [constTypeSig?])
  | .eq, _ :: _ :: _, _, h => absurd h (by simp [constTypeSig?])
  | .choice, [], _, h => absurd h (by simp [constTypeSig?])
  | .choice, _ :: _ :: _, _, h => absurd h (by simp [constTypeSig?])
  | .evalWasm, _ :: _, _, h => absurd h (by simp [constTypeSig?])
  | .wasmDecodeOk, _ :: _, _, h => absurd h (by simp [constTypeSig?])
  | .wasmStep, _ :: _, _, h => absurd h (by simp [constTypeSig?])
  | .wasmIsOk, _ :: _, _, h => absurd h (by simp [constTypeSig?])

/-- Semantic evaluation of a well-typed HOL-W term in signature `sig` under interpretation `I`. -/
noncomputable def evalTypedSig {sig : TheorySig} (env : ModuleEnv) (I : TheoryInterp sig)
    (ρ : Nat → SemDom) (ν : FVarEnv I.tyOps ρ) :
    (t : HolTerm) → (bctx : List HolType) → BEnv I.tyOps ρ bctx →
    (τ : HolType) → typeOfSig? sig bctx t = some τ → interpTypeSig I.tyOps ρ τ
  | .bvar i ty, bctx, β, τ, h =>
    match hGet : bctx[i]? with
    | some ty' =>
      if hEq : ty' = ty then
        if hv : typeValid sig ty = true then
          have hτ : ty = τ := by simp [typeOfSig?, hGet, hEq, hv] at h; exact h
          hτ ▸ (hEq ▸ β.get i hGet)
        else absurd h (by simp [typeOfSig?, hGet, hEq, hv])
      else absurd h (by simp [typeOfSig?, hGet, hEq])
    | none => absurd h (by simp [typeOfSig?, hGet])
  | .fvar id ty, _, _, τ, h =>
    if hv : typeValid sig ty = true then
      have hτ : ty = τ := by simp [typeOfSig?, hv] at h; exact h
      hτ ▸ ν id ty
    else absurd h (by simp [typeOfSig?, hv])
  | .const c args, _, _, τ, h => evalConstSig env I ρ c args τ h
  | .app f a, bctx, β, τ, h =>
    match hf : typeOfSig? sig bctx f, ha : typeOfSig? sig bctx a with
    | some (.arr dom cod), some aty =>
      if hEq : dom = aty then
        have hτ : cod = τ := by simp [typeOfSig?, hf, ha, hEq] at h; exact h
        hτ ▸ (evalTypedSig env I ρ ν f bctx β (.arr dom cod) hf
                (evalTypedSig env I ρ ν a bctx β dom (hEq ▸ ha)))
      else absurd h (by simp [typeOfSig?, hf, ha, hEq])
    | none, _ => absurd h (by simp [typeOfSig?, hf])
    | some (.var _), _ => absurd h (by simp [typeOfSig?, hf])
    | some .bool, _ => absurd h (by simp [typeOfSig?, hf])
    | some .bytes, _ => absurd h (by simp [typeOfSig?, hf])
    | some .hash, _ => absurd h (by simp [typeOfSig?, hf])
    | some .u64, _ => absurd h (by simp [typeOfSig?, hf])
    | some .outcome, _ => absurd h (by simp [typeOfSig?, hf])
    | some .u32, _ => absurd h (by simp [typeOfSig?, hf])
    | some .ind, _ => absurd h (by simp [typeOfSig?, hf])
    | some (.user _ _), _ => absurd h (by simp [typeOfSig?, hf])
    | some (.arr _ _), none => absurd h (by simp [typeOfSig?, hf, ha])
  | .abs domTy body, bctx, β, τ, h =>
    if hv : typeValid sig domTy = true then
      match hb : typeOfSig? sig (domTy :: bctx) body with
      | some codTy =>
        have hτ : HolType.arr domTy codTy = τ := by simp [typeOfSig?, hv, hb] at h; exact h
        hτ ▸ (fun x => evalTypedSig env I ρ ν body (domTy :: bctx) (.cons x β) codTy hb)
      | none => absurd h (by simp [typeOfSig?, hv, hb])
    else absurd h (by simp [typeOfSig?, hv])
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

/-- Base-signature evaluation alias. -/
noncomputable abbrev evalTyped (env : ModuleEnv) (ρ : Nat → SemDom)
    (ν : FVarEnv defaultTyOpInterp ρ) :=
  evalTypedSig env emptyTheoryInterp ρ ν

/-- Satisfaction of a formula `φ` under fixed `(I, ρ, ν)`. -/
def InterpSatisfiesAt {sig : TheorySig} (env : ModuleEnv) (I : TheoryInterp sig)
    (ρ : Nat → SemDom) (ν : FVarEnv I.tyOps ρ) (φ : HolTerm) : Prop :=
  ∃ h : typeOfSig? sig [] φ = some .bool,
    evalTypedSig env I ρ ν φ [] .nil .bool h = true

/-- Validity of a sequent `Γ ⊨_I φ` in theory interpretation `I` (for all `ρ, ν`). -/
def InterpValidSeq {sig : TheorySig} (env : ModuleEnv) (I : TheoryInterp sig)
    (Γ : List HolTerm) (φ : HolTerm) : Prop :=
  ∀ (ρ : Nat → SemDom) (ν : FVarEnv I.tyOps ρ),
    (∀ h ∈ Γ, InterpSatisfiesAt env I ρ ν h) →
    InterpSatisfiesAt env I ρ ν φ

/-- `TheoryModel env sig` is an interpretation of `sig` validating all definitional axioms in `sig`. -/
structure TheoryModel (env : ModuleEnv) (sig : TheorySig) where
  interp : TheoryInterp sig
  axiomsValid : ∀ ax ∈ sig.axioms, InterpValidSeq env interp [] ax

/-- Semantic validity of `Γ ⊨_sig φ` across every valid model of theory `sig` in `env`. -/
def SigValid (env : ModuleEnv) (sig : TheorySig) (Γ : List HolTerm) (φ : HolTerm) : Prop :=
  ∀ (M : TheoryModel env sig), InterpValidSeq env M.interp Γ φ

/-- Base-signature semantic model (keeping backwards-compatible signature for `hol_core_sound`). -/
structure Model where
  modules : ModuleEnv
  tyVal : Nat → SemDom
  fvarVal : FVarEnv defaultTyOpInterp tyVal

/-- Satisfaction of a closed-in-bvars boolean formula in a base model `M`. -/
def Satisfies (M : Model) (φ : HolTerm) : Prop :=
  InterpSatisfiesAt M.modules emptyTheoryInterp M.tyVal M.fvarVal φ

/-- Semantic validity of a sequent `Γ ⊨ φ` over all base models agreeing with module registry `env`. -/
def Valid (env : ModuleEnv) (Γ : List HolTerm) (φ : HolTerm) : Prop :=
  ∀ (M : Model), M.modules = env → (∀ h ∈ Γ, Satisfies M h) → Satisfies M φ

-- ============================================================================
-- Constructor equation lemmas for `evalTypedSig`
-- ============================================================================

theorem typeOfSig?_bvar_inv {sig : TheorySig} {bctx : List HolType} {i : Nat} {ty τ : HolType}
    (h : typeOfSig? sig bctx (.bvar i ty) = some τ) :
    bctx[i]? = some ty ∧ ty = τ ∧ typeValid sig ty = true := by
  simp only [typeOfSig?] at h
  cases hGet : bctx[i]? with
  | none => rw [hGet] at h; cases h
  | some ty' =>
    simp only [hGet] at h
    split at h
    · rename_i hCond
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      rcases hCond with ⟨hty, hv⟩
      subst hty
      injection h with hτ
      exact ⟨rfl, hτ, hv⟩
    · cases h

theorem typeOfSig?_fvar_inv {sig : TheorySig} {bctx : List HolType} {id : Nat} {ty τ : HolType}
    (h : typeOfSig? sig bctx (.fvar id ty) = some τ) :
    ty = τ ∧ typeValid sig ty = true := by
  simp only [typeOfSig?] at h
  split at h
  · rename_i hv; injection h with hτ; exact ⟨hτ, hv⟩
  · cases h

theorem typeOfSig?_app_inv {sig : TheorySig} {bctx : List HolType} {f a : HolTerm} {τ : HolType}
    (h : typeOfSig? sig bctx (.app f a) = some τ) :
    ∃ dom, typeOfSig? sig bctx f = some (.arr dom τ) ∧ typeOfSig? sig bctx a = some dom := by
  simp only [typeOfSig?] at h
  cases hf : typeOfSig? sig bctx f with
  | none => rw [hf] at h; cases h
  | some fty =>
    rw [hf] at h
    cases fty with
    | arr dom cod =>
      cases ha : typeOfSig? sig bctx a with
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

theorem typeOfSig?_abs_inv {sig : TheorySig} {bctx : List HolType} {domTy : HolType} {body : HolTerm}
    {τ : HolType} (h : typeOfSig? sig bctx (.abs domTy body) = some τ) :
    ∃ codTy, τ = .arr domTy codTy ∧ typeValid sig domTy = true ∧ typeOfSig? sig (domTy :: bctx) body = some codTy := by
  simp only [typeOfSig?] at h
  split at h
  · rename_i hv
    cases hb : typeOfSig? sig (domTy :: bctx) body with
    | none => rw [hb] at h; cases h
    | some codTy =>
      rw [hb] at h
      simp only [Option.some.injEq] at h
      exact ⟨codTy, h.symm, hv, rfl⟩
  · cases h

theorem evalTypedSig_bvar {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {bctx : List HolType} {β : BEnv I.tyOps ρ bctx} {i : Nat} {ty : HolType}
    (hGet : bctx[i]? = some ty) {h : typeOfSig? sig bctx (.bvar i ty) = some ty} :
    evalTypedSig env I ρ ν (.bvar i ty) bctx β ty h = β.get i hGet := by
  have ⟨_, _, hv⟩ := typeOfSig?_bvar_inv h
  conv => lhs; unfold evalTypedSig
  split
  · rename_i ty' hGet'
    have hty : ty' = ty := Option.some.inj (hGet'.symm.trans hGet)
    subst hty
    simp [hv]
  · rename_i hNone
    rw [hGet] at hNone
    cases hNone

theorem evalTypedSig_fvar {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {bctx : List HolType} {β : BEnv I.tyOps ρ bctx} {id : Nat} {ty : HolType}
    {h : typeOfSig? sig bctx (.fvar id ty) = some ty} :
    evalTypedSig env I ρ ν (.fvar id ty) bctx β ty h = ν id ty := by
  have ⟨_, hv⟩ := typeOfSig?_fvar_inv h
  simp [evalTypedSig, hv]

theorem evalTypedSig_const_eq {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {bctx : List HolType} {β : BEnv I.tyOps ρ bctx} {α : HolType}
    {h : typeOfSig? sig bctx (.const .eq [α]) = some (.arr α (.arr α .bool))} :
    evalTypedSig env I ρ ν (.const .eq [α]) bctx β (.arr α (.arr α .bool)) h =
      fun x y => decideCl (x = y) := by
  have hv : typeValid sig α = true := by
    simp only [typeOfSig?, constTypeSig?] at h
    split at h
    · assumption
    · cases h
  simp only [evalTypedSig, evalConstSig, hv, ↓reduceDIte]

theorem evalTypedSig_const_choice {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {bctx : List HolType} {β : BEnv I.tyOps ρ bctx} {α : HolType}
    {h : typeOfSig? sig bctx (.const .choice [α]) = some (.arr (.arr α .bool) α)} :
    evalTypedSig env I ρ ν (.const .choice [α]) bctx β (.arr (.arr α .bool) α) h =
      holChoice (interpTypeSig_nonempty I.tyOps ρ α) := by
  have hv : typeValid sig α = true := by
    simp only [typeOfSig?, constTypeSig?] at h
    split at h
    · assumption
    · cases h
  simp only [evalTypedSig, evalConstSig, hv, ↓reduceDIte]

theorem evalTypedSig_const_evalWasm {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {bctx : List HolType} {β : BEnv I.tyOps ρ bctx}
    {h : typeOfSig? sig bctx (.const .evalWasm []) = some (.arr .hash (.arr .bytes (.arr .u64 .outcome)))} :
    evalTypedSig env I ρ ν (.const .evalWasm []) bctx β (.arr .hash (.arr .bytes (.arr .u64 .outcome))) h =
      semEvalWasm env := rfl

theorem evalTypedSig_const_wasmDecodeOk {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {bctx : List HolType} {β : BEnv I.tyOps ρ bctx}
    {h : typeOfSig? sig bctx (.const .wasmDecodeOk []) = some (.arr .hash .bool)} :
    evalTypedSig env I ρ ν (.const .wasmDecodeOk []) bctx β (.arr .hash .bool) h =
      semDecodeOk env := rfl

theorem evalTypedSig_const_wasmStep {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {bctx : List HolType} {β : BEnv I.tyOps ρ bctx}
    {h : typeOfSig? sig bctx (.const .wasmStep []) = some (.arr .u32 (.arr .u32 (.arr .u32 .u32)))} :
    evalTypedSig env I ρ ν (.const .wasmStep []) bctx β (.arr .u32 (.arr .u32 (.arr .u32 .u32))) h =
      wasmStepEval := rfl

theorem evalTypedSig_const_wasmIsOk {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {bctx : List HolType} {β : BEnv I.tyOps ρ bctx}
    {h : typeOfSig? sig bctx (.const .wasmIsOk []) = some (.arr .outcome .bool)} :
    evalTypedSig env I ρ ν (.const .wasmIsOk []) bctx β (.arr .outcome .bool) h =
      semWasmIsOk := rfl

theorem evalTypedSig_const_user {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {bctx : List HolType} {β : BEnv I.tyOps ρ bctx} {id : Nat} {args : List HolType}
    {d : ConstDecl} (hDecl : sig.constDecl? id = some d)
    (hLen : args.length = d.tyArity)
    {τ : HolType} (h : typeOfSig? sig bctx (.const (.user id) args) = some τ) :
    evalTypedSig env I ρ ν (.const (.user id) args) bctx β τ h ≍
      I.constVal id d hDecl (interpTypeDomList I.tyOps ρ args) (by rw [interpTypeDomList_length, hLen]) := by
  have hRec : ∀ {t1 t2 : HolType} (heq : t1 = t2) (x : interpTypeSig I.tyOps ρ t1),
      (heq ▸ x : interpTypeSig I.tyOps ρ t2) ≍ x := by
    intro t1 t2 heq x; subst heq; exact HEq.rfl
  change evalConstSig env I ρ (.user id) args τ h ≍ _
  unfold evalConstSig
  dsimp only
  split
  · rename_i d' hDecl'
    have hdEq : d' = d := Option.some.inj (hDecl'.symm.trans hDecl)
    subst hdEq
    split
    · rename_i hCond
      exact (hRec _ _).trans (cast_heq _ _)
    · rename_i hNot
      exfalso
      simp only [typeOfSig?, constTypeSig?, hDecl] at h
      simp [hNot] at h
  · rename_i hNone
    rw [hDecl] at hNone; cases hNone

theorem evalTypedSig_app {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {bctx : List HolType} {β : BEnv I.tyOps ρ bctx} {f a : HolTerm} {dom cod : HolType}
    (hf : typeOfSig? sig bctx f = some (.arr dom cod))
    (ha : typeOfSig? sig bctx a = some dom)
    {hfa : typeOfSig? sig bctx (.app f a) = some cod} :
    evalTypedSig env I ρ ν (.app f a) bctx β cod hfa =
      evalTypedSig env I ρ ν f bctx β (.arr dom cod) hf (evalTypedSig env I ρ ν a bctx β dom ha) := by
  conv => lhs; unfold evalTypedSig
  split
  · rename_i dom' cod' aty' hf' ha'
    have h1 := Option.some.inj (hf'.symm.trans hf)
    injection h1 with hdom hcod
    have haty : aty' = dom := Option.some.inj (ha'.symm.trans ha)
    subst hdom; subst hcod; subst haty
    simp
  all_goals (try rw [hf] at *; try rw [ha] at *; simp_all)

theorem evalTypedSig_abs {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {bctx : List HolType} {β : BEnv I.tyOps ρ bctx} {domTy codTy : HolType} {body : HolTerm}
    (hb : typeOfSig? sig (domTy :: bctx) body = some codTy)
    {habs : typeOfSig? sig bctx (.abs domTy body) = some (.arr domTy codTy)} :
    evalTypedSig env I ρ ν (.abs domTy body) bctx β (.arr domTy codTy) habs =
      fun x => evalTypedSig env I ρ ν body (domTy :: bctx) (.cons x β) codTy hb := by
  have ⟨_, _, hv, _⟩ := typeOfSig?_abs_inv habs
  conv => lhs; unfold evalTypedSig
  rw [dite_eq_left hv]
  split
  · rename_i cod' hb'
    have hcod : cod' = codTy := Option.some.inj (hb'.symm.trans hb)
    subst hcod
    rfl
  · rename_i hNone
    rw [hb] at hNone
    cases hNone

theorem evalTypedSig_mkEq {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {bctx : List HolType} {β : BEnv I.tyOps ρ bctx} {τ : HolType} {l r : HolTerm}
    (hl : typeOfSig? sig bctx l = some τ) (hr : typeOfSig? sig bctx r = some τ)
    {heq : typeOfSig? sig bctx (mkEq τ l r) = some .bool} :
    evalTypedSig env I ρ ν (mkEq τ l r) bctx β .bool heq =
      decideCl (evalTypedSig env I ρ ν l bctx β τ hl = evalTypedSig env I ρ ν r bctx β τ hr) := by
  have hv := typeOfSig?_typeValid hl
  have hc : typeOfSig? sig bctx (.const .eq [τ]) = some (.arr τ (.arr τ .bool)) := by
    simp [typeOfSig?, constTypeSig?, hv]
  have hcl : typeOfSig? sig bctx (.app (.const .eq [τ]) l) = some (.arr τ .bool) := by
    simp only [typeOfSig?, constTypeSig?, hv, ↓reduceIte, hl, beq_self_eq_true]
  have hApp : typeOfSig? sig bctx (.app (.app (.const .eq [τ]) l) r) = some .bool := heq
  exact (evalTypedSig_app hcl hr (hfa := hApp)).trans
    (by rw [evalTypedSig_app hc hl, evalTypedSig_const_eq])

theorem evalTypedSig_mkEvalWasm {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {bctx : List HolType} {β : BEnv I.tyOps ρ bctx} {th ti tf : HolTerm}
    (hh : typeOfSig? sig bctx th = some .hash)
    (hi : typeOfSig? sig bctx ti = some .bytes)
    (hf : typeOfSig? sig bctx tf = some .u64)
    {hall : typeOfSig? sig bctx (mkEvalWasm th ti tf) = some .outcome} :
    evalTypedSig env I ρ ν (mkEvalWasm th ti tf) bctx β .outcome hall =
      semEvalWasm env
        (evalTypedSig env I ρ ν th bctx β .hash hh)
        (evalTypedSig env I ρ ν ti bctx β .bytes hi)
        (evalTypedSig env I ρ ν tf bctx β .u64 hf) := by
  have hc : typeOfSig? sig bctx (.const .evalWasm []) = some (.arr .hash (.arr .bytes (.arr .u64 .outcome))) := rfl
  have h1 : typeOfSig? sig bctx (.app (.const .evalWasm []) th) = some (.arr .bytes (.arr .u64 .outcome)) := by
    show (match typeOfSig? sig bctx (.const .evalWasm []), typeOfSig? sig bctx th with
      | some (.arr dom cod), some aty => if dom == aty then some cod else none
      | _, _ => none) = _
    rw [hc, hh]; rfl
  have h2 : typeOfSig? sig bctx (.app (.app (.const .evalWasm []) th) ti) = some (.arr .u64 .outcome) := by
    show (match typeOfSig? sig bctx (.app (.const .evalWasm []) th), typeOfSig? sig bctx ti with
      | some (.arr dom cod), some aty => if dom == aty then some cod else none
      | _, _ => none) = _
    rw [h1, hi]; rfl
  have hApp : typeOfSig? sig bctx (.app (.app (.app (.const .evalWasm []) th) ti) tf) = some .outcome := hall
  exact (evalTypedSig_app h2 hf (hfa := hApp)).trans (by
    rw [evalTypedSig_app h1 hi, evalTypedSig_app hc hh, evalTypedSig_const_evalWasm])

theorem evalTypedSig_mkWasmStep {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {bctx : List HolType} {β : BEnv I.tyOps ρ bctx} {opByte : UInt8} {ta tb : HolTerm}
    (ha : typeOfSig? sig bctx ta = some .u32)
    (hb : typeOfSig? sig bctx tb = some .u32)
    {hall : typeOfSig? sig bctx (mkWasmStep opByte ta tb) = some .u32} :
    evalTypedSig env I ρ ν (mkWasmStep opByte ta tb) bctx β .u32 hall =
      wasmStepEval opByte.toUInt32
        (evalTypedSig env I ρ ν ta bctx β .u32 ha)
        (evalTypedSig env I ρ ν tb bctx β .u32 hb) := by
  have hc : typeOfSig? sig bctx (.const .wasmStep []) = some (.arr .u32 (.arr .u32 (.arr .u32 .u32))) := rfl
  have hop : typeOfSig? sig bctx (.u32Lit opByte.toUInt32) = some .u32 := rfl
  have h1 : typeOfSig? sig bctx (.app (.const .wasmStep []) (.u32Lit opByte.toUInt32)) = some (.arr .u32 (.arr .u32 .u32)) := rfl
  have h2 : typeOfSig? sig bctx (.app (.app (.const .wasmStep []) (.u32Lit opByte.toUInt32)) ta) = some (.arr .u32 .u32) := by
    show (match typeOfSig? sig bctx (.app (.const .wasmStep []) (.u32Lit opByte.toUInt32)), typeOfSig? sig bctx ta with
      | some (.arr dom cod), some aty => if dom == aty then some cod else none
      | _, _ => none) = _
    rw [h1, ha]; rfl
  have hApp : typeOfSig? sig bctx (.app (.app (.app (.const .wasmStep []) (.u32Lit opByte.toUInt32)) ta) tb) = some .u32 := hall
  exact (evalTypedSig_app h2 hb (hfa := hApp)).trans (by
    rw [evalTypedSig_app h1 ha, evalTypedSig_app hc hop, evalTypedSig_const_wasmStep]; rfl)

theorem evalTypedSig_mkTrue {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {bctx : List HolType} {β : BEnv I.tyOps ρ bctx}
    {h : typeOfSig? sig bctx mkTrue = some .bool} :
    evalTypedSig env I ρ ν mkTrue bctx β .bool h = true := by
  have h1 : typeOfSig? sig bctx (.abs .bool (.bvar 0 .bool)) = some (.arr .bool .bool) := by
    simp [typeOfSig?, typeValid]
  have hEq : typeOfSig? sig bctx (mkEq (.arr .bool .bool) (.abs .bool (.bvar 0 .bool)) (.abs .bool (.bvar 0 .bool))) = some .bool := h
  exact (evalTypedSig_mkEq h1 h1 (heq := hEq)).trans (decideCl_eq_true.mpr rfl)

theorem evalTypedSig_mkFalse {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {bctx : List HolType} {β : BEnv I.tyOps ρ bctx}
    {h : typeOfSig? sig bctx mkFalse = some .bool} :
    evalTypedSig env I ρ ν mkFalse bctx β .bool h = false := by
  have hL : typeOfSig? sig bctx (.abs .bool (.bvar 0 .bool)) = some (.arr .bool .bool) := by
    simp [typeOfSig?, typeValid]
  have hR : typeOfSig? sig bctx (.abs .bool mkTrue) = some (.arr .bool .bool) := by
    simp [typeOfSig?, typeValid, typeOfSig?_mkTrue]
  have hEq : typeOfSig? sig bctx (mkEq (.arr .bool .bool) (.abs .bool (.bvar 0 .bool)) (.abs .bool mkTrue)) = some .bool := h
  refine (evalTypedSig_mkEq hL hR (heq := hEq)).trans (decideCl_eq_false.mpr ?_)
  intro hFun
  have hbL : typeOfSig? sig (.bool :: bctx) (.bvar 0 .bool) = some .bool := by
    simp [typeOfSig?, typeValid]
  have hbR : typeOfSig? sig (.bool :: bctx) mkTrue = some .bool := typeOfSig?_mkTrue sig (.bool :: bctx)
  rw [evalTypedSig_abs hbL, evalTypedSig_abs hbR] at hFun
  have hFalse := congrFun hFun false
  rw [evalTypedSig_bvar (by simp), evalTypedSig_mkTrue] at hFalse
  cases hFalse

-- ============================================================================
-- Weakening, abstraction, beta-instantiation, and substitution semantics
-- ============================================================================

theorem BEnv.get_append_left {tyOps : TyOpInterp} {ρ : Nat → SemDom} :
    ∀ {b1 b2 : List HolType} (β : BEnv tyOps ρ b1) (γ : BEnv tyOps ρ b2) (i : Nat) {τ : HolType}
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

theorem BEnv.get_append_snoc_last {tyOps : TyOpInterp} {ρ : Nat → SemDom} :
    ∀ {b1 : List HolType} (β : BEnv tyOps ρ b1) {domTy : HolType} (v : interpTypeSig tyOps ρ domTy)
      (h : (b1 ++ [domTy])[b1.length]? = some domTy),
      (β.append (.cons v .nil)).get b1.length h = v
  | [], .nil, _, _, _ => rfl
  | _ :: _, .cons _ β, _, v, h => by
    simp only [List.length_cons, BEnv.append, BEnv.get]
    exact BEnv.get_append_snoc_last β v _

theorem evalTypedSig_weaken {sig : TheorySig} (env : ModuleEnv) (I : TheoryInterp sig)
    (ρ : Nat → SemDom) (ν : FVarEnv I.tyOps ρ) :
    ∀ (t : HolTerm) (bctx ext : List HolType) (β : BEnv I.tyOps ρ bctx) (γ : BEnv I.tyOps ρ ext)
      (τ : HolType) (h : typeOfSig? sig bctx t = some τ) (h' : typeOfSig? sig (bctx ++ ext) t = some τ),
      evalTypedSig env I ρ ν t (bctx ++ ext) (β.append γ) τ h' = evalTypedSig env I ρ ν t bctx β τ h
  | .bvar i ty, bctx, ext, β, γ, τ, h, h' => by
    have ⟨hGet, hEq, _⟩ := typeOfSig?_bvar_inv h
    subst hEq
    have ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hGet
    have hGet' : (bctx ++ ext)[i]? = some ty := by rw [List.getElem?_append_left hlt, hGet]
    rw [evalTypedSig_bvar hGet', evalTypedSig_bvar hGet]
    exact BEnv.get_append_left β γ i hGet hGet'
  | .fvar _ _, _, _, _, _, _, h, _ => by
    have ⟨hEq, _⟩ := typeOfSig?_fvar_inv h; subst hEq
    rw [evalTypedSig_fvar, evalTypedSig_fvar]
  | .const _ _, _, _, _, _, _, _, _ => rfl
  | .app f a, bctx, ext, β, γ, τ, h, h' => by
    have ⟨dom, hf, ha⟩ := typeOfSig?_app_inv h
    have hf' := typeOfSig?_weaken sig bctx ext f (.arr dom τ) hf
    have ha' := typeOfSig?_weaken sig bctx ext a dom ha
    rw [evalTypedSig_app hf' ha', evalTypedSig_app hf ha]
    rw [evalTypedSig_weaken env I ρ ν f bctx ext β γ (.arr dom τ) hf hf']
    rw [evalTypedSig_weaken env I ρ ν a bctx ext β γ dom ha ha']
  | .abs domTy body, bctx, ext, β, γ, τ, h, h' => by
    have ⟨codTy, hτ, _, hb⟩ := typeOfSig?_abs_inv h
    subst hτ
    have hb' : typeOfSig? sig (domTy :: (bctx ++ ext)) body = some codTy := by
      simpa [List.cons_append] using typeOfSig?_weaken sig (domTy :: bctx) ext body codTy hb
    rw [evalTypedSig_abs hb', evalTypedSig_abs hb]
    funext x
    exact evalTypedSig_weaken env I ρ ν body (domTy :: bctx) ext (.cons x β) γ codTy hb hb'
  | .hashLit _, _, _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .bytesLit _, _, _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u32Lit _, _, _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u64Lit _, _, _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .outcomeLit _, _, _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl

theorem evalTypedSig_mkAnd {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {p q : HolTerm} (hp : typeOfSig? sig [] p = some .bool) (hq : typeOfSig? sig [] q = some .bool)
    {h : typeOfSig? sig [] (mkAnd p q) = some .bool} :
    evalTypedSig env I ρ ν (mkAnd p q) [] .nil .bool h =
      (evalTypedSig env I ρ ν p [] .nil .bool hp && evalTypedSig env I ρ ν q [] .nil .bool hq) := by
  let bbb := HolType.arr .bool (.arr .bool .bool)
  have hp' : typeOfSig? sig [bbb] p = some .bool := by simpa using typeOfSig?_weaken sig [] [bbb] p .bool hp
  have hq' : typeOfSig? sig [bbb] q = some .bool := by simpa using typeOfSig?_weaken sig [] [bbb] q .bool hq
  have htr' : typeOfSig? sig [bbb] mkTrue = some .bool := typeOfSig?_mkTrue sig [bbb]
  have hf0 : typeOfSig? sig [bbb] (.bvar 0 bbb) = some bbb := by simp [bbb, typeOfSig?, typeValid]
  have hfp : typeOfSig? sig [bbb] (.app (.bvar 0 bbb) p) = some (.arr .bool .bool) := by
    simp [bbb, typeOfSig?, typeValid, hp']
  have hfpq : typeOfSig? sig [bbb] (.app (.app (.bvar 0 bbb) p) q) = some .bool := by
    simp [bbb, typeOfSig?, typeValid, hp', hq']
  have hft : typeOfSig? sig [bbb] (.app (.bvar 0 bbb) mkTrue) = some (.arr .bool .bool) := by
    simp [bbb, typeOfSig?, typeValid, htr']
  have hftt : typeOfSig? sig [bbb] (.app (.app (.bvar 0 bbb) mkTrue) mkTrue) = some .bool := by
    simp [bbb, typeOfSig?, typeValid, htr']
  have hL : typeOfSig? sig [] (.abs bbb (.app (.app (.bvar 0 bbb) p) q)) = some (.arr bbb .bool) := by
    show (if typeValid sig bbb then match typeOfSig? sig [bbb] (.app (.app (.bvar 0 bbb) p) q) with | some c => some (HolType.arr bbb c) | none => none else none) = _
    rw [hfpq]; rfl
  have hR : typeOfSig? sig [] (.abs bbb (.app (.app (.bvar 0 bbb) mkTrue) mkTrue)) = some (.arr bbb .bool) := by
    show (if typeValid sig bbb then match typeOfSig? sig [bbb] (.app (.app (.bvar 0 bbb) mkTrue) mkTrue) with | some c => some (HolType.arr bbb c) | none => none else none) = _
    rw [hftt]; rfl
  have hEq : typeOfSig? sig [] (mkEq (.arr bbb .bool)
      (.abs bbb (.app (.app (.bvar 0 bbb) p) q))
      (.abs bbb (.app (.app (.bvar 0 bbb) mkTrue) mkTrue))) = some .bool := h
  refine (evalTypedSig_mkEq hL hR (heq := hEq)).trans ?_
  have hEvalL : ∀ (f : Bool → Bool → Bool),
      evalTypedSig env I ρ ν (.abs bbb (.app (.app (.bvar 0 bbb) p) q)) [] .nil (.arr bbb .bool) hL f =
        f (evalTypedSig env I ρ ν p [] .nil .bool hp) (evalTypedSig env I ρ ν q [] .nil .bool hq) := by
    intro f
    rw [evalTypedSig_abs hfpq]
    dsimp only
    rw [evalTypedSig_app hfp hq', evalTypedSig_app hf0 hp', evalTypedSig_bvar (by simp)]
    have hwP : evalTypedSig env I ρ ν p [bbb] (.cons f .nil) .bool hp' = evalTypedSig env I ρ ν p [] .nil .bool hp :=
      evalTypedSig_weaken env I ρ ν p [] [bbb] .nil (.cons f .nil) .bool hp hp'
    have hwQ : evalTypedSig env I ρ ν q [bbb] (.cons f .nil) .bool hq' = evalTypedSig env I ρ ν q [] .nil .bool hq :=
      evalTypedSig_weaken env I ρ ν q [] [bbb] .nil (.cons f .nil) .bool hq hq'
    rw [hwP, hwQ]
    rfl
  have hEvalR : ∀ (f : Bool → Bool → Bool),
      evalTypedSig env I ρ ν (.abs bbb (.app (.app (.bvar 0 bbb) mkTrue) mkTrue)) [] .nil (.arr bbb .bool) hR f =
        f true true := by
    intro f
    rw [evalTypedSig_abs hftt]
    dsimp only
    rw [evalTypedSig_app hft htr', evalTypedSig_app hf0 htr', evalTypedSig_bvar (by simp)]
    rw [evalTypedSig_mkTrue]
    rfl
  cases hvp : evalTypedSig env I ρ ν p [] .nil .bool hp <;>
  cases hvq : evalTypedSig env I ρ ν q [] .nil .bool hq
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

theorem evalTypedSig_mkImp {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {p q : HolTerm} (hp : typeOfSig? sig [] p = some .bool) (hq : typeOfSig? sig [] q = some .bool)
    {h : typeOfSig? sig [] (mkImp p q) = some .bool} :
    evalTypedSig env I ρ ν (mkImp p q) [] .nil .bool h = true ↔
      (evalTypedSig env I ρ ν p [] .nil .bool hp = true → evalTypedSig env I ρ ν q [] .nil .bool hq = true) := by
  have hand := typeOfSig?_mkAnd hp hq
  have hEq : typeOfSig? sig [] (mkEq .bool (mkAnd p q) p) = some .bool := h
  show evalTypedSig env I ρ ν (mkEq .bool (mkAnd p q) p) [] .nil .bool hEq = true ↔ _
  rw [evalTypedSig_mkEq hand hp, evalTypedSig_mkAnd hp hq, decideCl_eq_true]
  cases evalTypedSig env I ρ ν p [] .nil .bool hp <;>
  cases evalTypedSig env I ρ ν q [] .nil .bool hq <;> simp

theorem evalTypedSig_mkNot {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {p : HolTerm} (hp : typeOfSig? sig [] p = some .bool)
    {h : typeOfSig? sig [] (mkNot p) = some .bool} :
    evalTypedSig env I ρ ν (mkNot p) [] .nil .bool h = true ↔
      evalTypedSig env I ρ ν p [] .nil .bool hp ≠ true := by
  have hF := typeOfSig?_mkFalse sig []
  have hImp : typeOfSig? sig [] (mkImp p mkFalse) = some .bool := h
  show evalTypedSig env I ρ ν (mkImp p mkFalse) [] .nil .bool hImp = true ↔ _
  rw [evalTypedSig_mkImp hp hF, evalTypedSig_mkFalse]
  cases evalTypedSig env I ρ ν p [] .nil .bool hp <;> simp

/-- Update a free-variable valuation at `(x, domTy)` to `v`. -/
def updateFVar {tyOps : TyOpInterp} {ρ : Nat → SemDom} (ν : FVarEnv tyOps ρ) (x : Nat)
    (domTy : HolType) (v : interpTypeSig tyOps ρ domTy) : FVarEnv tyOps ρ :=
  fun id ty =>
    if h : id = x ∧ ty = domTy then
      h.2 ▸ v
    else
      ν id ty

theorem updateFVar_comm {tyOps : TyOpInterp} {ρ : Nat → SemDom} (ν : FVarEnv tyOps ρ)
    {x₁ x₂ : Nat} {ty₁ ty₂ : HolType}
    (v₁ : interpTypeSig tyOps ρ ty₁) (v₂ : interpTypeSig tyOps ρ ty₂)
    (hNe : ¬(x₁ = x₂ ∧ ty₁ = ty₂)) :
    updateFVar (updateFVar ν x₁ ty₁ v₁) x₂ ty₂ v₂ =
    updateFVar (updateFVar ν x₂ ty₂ v₂) x₁ ty₁ v₁ := by
  funext id ty
  unfold updateFVar
  by_cases h1 : id = x₁ ∧ ty = ty₁
  · by_cases h2 : id = x₂ ∧ ty = ty₂
    · exact absurd ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩ hNe
    · rw [dite_eq_right h2, dite_eq_left h1, dite_eq_left h1]
  · by_cases h2 : id = x₂ ∧ ty = ty₂
    · rw [dite_eq_left h2, dite_eq_right h1, dite_eq_left h2]
    · rw [dite_eq_right h2, dite_eq_right h1, dite_eq_right h1, dite_eq_right h2]

theorem evalTypedSig_updateFVar_unused {sig : TheorySig} (env : ModuleEnv) (I : TheoryInterp sig)
    (ρ : Nat → SemDom) (ν : FVarEnv I.tyOps ρ)
    (x : Nat) (domTy : HolType) (v : interpTypeSig I.tyOps ρ domTy) :
    ∀ (t : HolTerm) (bctx : List HolType) (β : BEnv I.tyOps ρ bctx) (τ : HolType)
      (h : typeOfSig? sig bctx t = some τ),
      containsFVar x domTy t = false →
      evalTypedSig env I ρ (updateFVar ν x domTy v) t bctx β τ h = evalTypedSig env I ρ ν t bctx β τ h
  | .bvar i ty, bctx, β, τ, h, _ => by
    have ⟨hGet, hEq, _⟩ := typeOfSig?_bvar_inv h
    subst hEq
    rw [evalTypedSig_bvar hGet, evalTypedSig_bvar hGet]
  | .fvar id ty, _, _, τ, h, hUnused => by
    have ⟨hEq, _⟩ := typeOfSig?_fvar_inv h; subst hEq
    simp only [containsFVar, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hUnused
    rw [evalTypedSig_fvar, evalTypedSig_fvar]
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
    have ⟨dom, hf, ha⟩ := typeOfSig?_app_inv h
    rw [evalTypedSig_app hf ha, evalTypedSig_app hf ha]
    rw [evalTypedSig_updateFVar_unused env I ρ ν x domTy v f bctx β (.arr dom τ) hf hUnused.1]
    rw [evalTypedSig_updateFVar_unused env I ρ ν x domTy v a bctx β dom ha hUnused.2]
  | .abs bty body, bctx, β, τ, h, hUnused => by
    simp only [containsFVar] at hUnused
    have ⟨codTy, hτ, _, hb⟩ := typeOfSig?_abs_inv h
    subst hτ
    rw [evalTypedSig_abs hb, evalTypedSig_abs hb]
    funext w
    exact evalTypedSig_updateFVar_unused env I ρ ν x domTy v body (bty :: bctx) (.cons w β) codTy hb hUnused
  | .hashLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .bytesLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u32Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u64Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .outcomeLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl

theorem evalTypedSig_abstractFVar {sig : TheorySig} (env : ModuleEnv) (I : TheoryInterp sig)
    (ρ : Nat → SemDom) (ν : FVarEnv I.tyOps ρ)
    (x : Nat) (domTy : HolType) (v : interpTypeSig I.tyOps ρ domTy) :
    ∀ (t : HolTerm) (bctx : List HolType) (β : BEnv I.tyOps ρ bctx) (τ : HolType)
      (h : typeOfSig? sig bctx t = some τ)
      (h' : typeOfSig? sig (bctx ++ [domTy]) (abstractFVar x domTy bctx.length t) = some τ),
      evalTypedSig env I ρ ν (abstractFVar x domTy bctx.length t) (bctx ++ [domTy]) (β.append (.cons v .nil)) τ h' =
      evalTypedSig env I ρ (updateFVar ν x domTy v) t bctx β τ h
  | .bvar i ty, bctx, β, τ, h, h' => by
    have ⟨hGet, hEq, _⟩ := typeOfSig?_bvar_inv h
    subst hEq
    have hW := evalTypedSig_weaken env I ρ ν (.bvar i ty) bctx [domTy] β (.cons v .nil) ty h h'
    change evalTypedSig env I ρ ν (.bvar i ty) (bctx ++ [domTy]) (β.append (.cons v .nil)) ty h' = _
    rw [hW, evalTypedSig_bvar hGet, evalTypedSig_bvar hGet]
  | .fvar id ty, bctx, β, τ, h, h' => by
    have ⟨hEqTy, hv⟩ := typeOfSig?_fvar_inv h; subst hEqTy
    by_cases hEq : (id == x && ty == domTy) = true
    · have hid : id = x := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hEq).1
      have hty : ty = domTy := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hEq).2
      subst hid; subst hty
      have hLast : (bctx ++ [ty])[bctx.length]? = some ty := by simp
      have hAbsEq : abstractFVar id ty bctx.length (.fvar id ty) = .bvar bctx.length ty := by
        simp [abstractFVar]
      have h'b : typeOfSig? sig (bctx ++ [ty]) (.bvar bctx.length ty) = some ty := by
        simpa [hAbsEq] using h'
      have hL : evalTypedSig env I ρ ν (abstractFVar id ty bctx.length (.fvar id ty)) (bctx ++ [ty])
          (β.append (.cons v .nil)) ty h' =
          evalTypedSig env I ρ ν (.bvar bctx.length ty) (bctx ++ [ty]) (β.append (.cons v .nil)) ty h'b := by
        generalize hTerm : abstractFVar id ty bctx.length (.fvar id ty) = tm at h' ⊢
        rw [hAbsEq] at hTerm; subst hTerm; rfl
      rw [hL, evalTypedSig_bvar hLast, evalTypedSig_fvar]
      simp only [updateFVar, and_self, dite_true]
      exact BEnv.get_append_snoc_last β v hLast
    · have hNe : ¬(id = x ∧ ty = domTy) := by
        intro ⟨h1, h2⟩
        subst h1; subst h2
        simp at hEq
      have hAbsEq : abstractFVar x domTy bctx.length (.fvar id ty) = .fvar id ty := by
        simp [abstractFVar, hEq]
      have h'f : typeOfSig? sig (bctx ++ [domTy]) (.fvar id ty) = some ty := by simp [typeOfSig?, hv]
      have hL : evalTypedSig env I ρ ν (abstractFVar x domTy bctx.length (.fvar id ty)) (bctx ++ [domTy])
          (β.append (.cons v .nil)) ty h' = ν id ty := by
        generalize hTerm : abstractFVar x domTy bctx.length (.fvar id ty) = tm at h' ⊢
        rw [hAbsEq] at hTerm; subst hTerm
        exact evalTypedSig_fvar
      rw [hL, evalTypedSig_fvar]
      simp [updateFVar, hNe]
  | .const _ _, _, _, _, _, _ => rfl
  | .app f a, bctx, β, τ, h, h' => by
    have ⟨dom, hf, ha⟩ := typeOfSig?_app_inv h
    have hf' := typeOfSig?_abstractFVar sig x domTy f bctx (.arr dom τ) hf
    have ha' := typeOfSig?_abstractFVar sig x domTy a bctx dom ha
    have hApp : typeOfSig? sig (bctx ++ [domTy]) (.app (abstractFVar x domTy bctx.length f) (abstractFVar x domTy bctx.length a)) = some τ := h'
    exact (evalTypedSig_app hf' ha' (hfa := hApp)).trans (by
      rw [evalTypedSig_app hf ha,
        evalTypedSig_abstractFVar env I ρ ν x domTy v f bctx β (.arr dom τ) hf hf',
        evalTypedSig_abstractFVar env I ρ ν x domTy v a bctx β dom ha ha'])
  | .abs bty body, bctx, β, τ, h, h' => by
    have ⟨codTy, hτ, _, hb⟩ := typeOfSig?_abs_inv h
    subst hτ
    have hb' : typeOfSig? sig (bty :: (bctx ++ [domTy])) (abstractFVar x domTy (bctx.length + 1) body) = some codTy := by
      simpa [List.cons_append, List.length_cons] using typeOfSig?_abstractFVar sig x domTy body (bty :: bctx) codTy hb
    have hAbs : typeOfSig? sig (bctx ++ [domTy]) (.abs bty (abstractFVar x domTy (bctx.length + 1) body)) = some (.arr bty codTy) := h'
    exact (evalTypedSig_abs hb' (habs := hAbs)).trans (by
      rw [evalTypedSig_abs hb]
      funext w
      exact evalTypedSig_abstractFVar env I ρ ν x domTy v body (bty :: bctx) (.cons w β) codTy hb hb')
  | .hashLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .bytesLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u32Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u64Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .outcomeLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl

theorem evalTypedSig_mkForall {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {varId : Nat} {varTy : HolType} {body : HolTerm}
    (hv : typeValid sig varTy = true) (hBody : typeOfSig? sig [] body = some .bool)
    {h : typeOfSig? sig [] (mkForall varId varTy body) = some .bool} :
    evalTypedSig env I ρ ν (mkForall varId varTy body) [] .nil .bool h = true ↔
      ∀ v : interpTypeSig I.tyOps ρ varTy,
        evalTypedSig env I ρ (updateFVar ν varId varTy v) body [] .nil .bool hBody = true := by
  have hab : typeOfSig? sig [varTy] (abstractFVar varId varTy 0 body) = some .bool := by
    simpa using typeOfSig?_abstractFVar sig varId varTy body [] .bool hBody
  have hTr : typeOfSig? sig [varTy] mkTrue = some .bool := typeOfSig?_mkTrue sig [varTy]
  have hL : typeOfSig? sig [] (.abs varTy (abstractFVar varId varTy 0 body)) = some (.arr varTy .bool) := by
    simp [typeOfSig?, hv, hab]
  have hR : typeOfSig? sig [] (.abs varTy mkTrue) = some (.arr varTy .bool) := by
    simp [typeOfSig?, hv, hTr]
  have hEq : typeOfSig? sig [] (mkEq (.arr varTy .bool)
      (.abs varTy (abstractFVar varId varTy 0 body)) (.abs varTy mkTrue)) = some .bool := h
  show evalTypedSig env I ρ ν (mkEq (.arr varTy .bool)
      (.abs varTy (abstractFVar varId varTy 0 body)) (.abs varTy mkTrue)) [] .nil .bool hEq = true ↔ _
  rw [evalTypedSig_mkEq hL hR, decideCl_eq_true, evalTypedSig_abs hab, evalTypedSig_abs hTr]
  constructor
  · intro hFun v
    have hvEq := congrFun hFun v
    rw [evalTypedSig_mkTrue] at hvEq
    have hAbs := evalTypedSig_abstractFVar env I ρ ν varId varTy v body [] .nil .bool hBody hab
    exact hAbs.symm.trans hvEq
  · intro hAll
    funext v
    rw [evalTypedSig_mkTrue]
    have hAbs := evalTypedSig_abstractFVar env I ρ ν varId varTy v body [] .nil .bool hBody hab
    exact hAbs.trans (hAll v)

theorem evalTypedSig_mkExists {sig : TheorySig} {env : ModuleEnv} {I : TheoryInterp sig}
    {ρ : Nat → SemDom} {ν : FVarEnv I.tyOps ρ}
    {varId : Nat} {varTy : HolType} {body : HolTerm} {freshQ : Nat}
    (hv : typeValid sig varTy = true) (hBody : typeOfSig? sig [] body = some .bool)
    (hFresh : containsFVar freshQ .bool body = false)
    (hNe : ¬(varId = freshQ ∧ varTy = .bool))
    {h : typeOfSig? sig [] (mkExists varId varTy body freshQ) = some .bool} :
    evalTypedSig env I ρ ν (mkExists varId varTy body freshQ) [] .nil .bool h = true ↔
      ∃ v : interpTypeSig I.tyOps ρ varTy,
        evalTypedSig env I ρ (updateFVar ν varId varTy v) body [] .nil .bool hBody = true := by
  let q := HolTerm.fvar freshQ .bool
  have hq : typeOfSig? sig [] q = some .bool := rfl
  have hInner : typeOfSig? sig [] (mkImp body q) = some .bool := typeOfSig?_mkImp hBody hq
  have hAll : typeOfSig? sig [] (mkForall varId varTy (mkImp body q)) = some .bool :=
    typeOfSig?_mkForall (varId := varId) hv hInner
  have hOuter : typeOfSig? sig [] (mkImp (mkForall varId varTy (mkImp body q)) q) = some .bool :=
    typeOfSig?_mkImp hAll hq
  have hEx : typeOfSig? sig [] (mkForall freshQ .bool (mkImp (mkForall varId varTy (mkImp body q)) q)) = some .bool := h
  show evalTypedSig env I ρ ν (mkForall freshQ .bool (mkImp (mkForall varId varTy (mkImp body q)) q)) [] .nil .bool hEx = true ↔ _
  rw [evalTypedSig_mkForall (by rfl) hOuter]
  have hSimp : ∀ (qb : Bool),
      evalTypedSig env I ρ (updateFVar ν freshQ .bool qb)
        (mkImp (mkForall varId varTy (mkImp body q)) q) [] .nil .bool hOuter = true ↔
      ((∀ v : interpTypeSig I.tyOps ρ varTy,
          evalTypedSig env I ρ (updateFVar ν varId varTy v) body [] .nil .bool hBody = true → qb = true) →
        qb = true) := by
    intro qb
    rw [evalTypedSig_mkImp hAll hq, evalTypedSig_mkForall hv hInner, evalTypedSig_fvar]
    simp only [updateFVar, and_self, dite_true]
    have hInnerSimp : ∀ v : interpTypeSig I.tyOps ρ varTy,
        evalTypedSig env I ρ (updateFVar (updateFVar ν freshQ .bool qb) varId varTy v)
          (mkImp body q) [] .nil .bool hInner = true ↔
        (evalTypedSig env I ρ (updateFVar ν varId varTy v) body [] .nil .bool hBody = true → qb = true) := by
      intro v
      rw [evalTypedSig_mkImp hBody hq, evalTypedSig_fvar]
      have hqVal : updateFVar (updateFVar ν freshQ .bool qb) varId varTy v freshQ .bool = qb := by
        have hNe' : ¬(freshQ = varId ∧ HolType.bool = varTy) := fun ⟨h1, h2⟩ => hNe ⟨h1.symm, h2.symm⟩
        unfold updateFVar
        rw [dite_eq_right hNe', dite_eq_left ⟨rfl, rfl⟩]
      rw [hqVal]
      have hComm : updateFVar (updateFVar ν freshQ .bool qb) varId varTy v =
          updateFVar (updateFVar ν varId varTy v) freshQ .bool qb :=
        updateFVar_comm ν (ty₁ := .bool) (ty₂ := varTy) qb v (fun ⟨h1, h2⟩ => hNe ⟨h1.symm, h2.symm⟩)
      rw [hComm, evalTypedSig_updateFVar_unused env I ρ (updateFVar ν varId varTy v) freshQ .bool qb body [] .nil .bool hBody hFresh]
    simp only [hInnerSimp]
  simp only [hSimp]
  constructor
  · intro hAllQ
    apply Classical.byContradiction
    intro hNoEx
    have hFalse := hAllQ false (fun v hv => absurd ⟨v, hv⟩ hNoEx)
    cases hFalse
  · rintro ⟨v, hv⟩ qb hImp
    exact hImp v hv

theorem evalTypedSig_instantiateBVar {sig : TheorySig} (env : ModuleEnv) (I : TheoryInterp sig)
    (ρ : Nat → SemDom) (ν : FVarEnv I.tyOps ρ)
    (domTy : HolType) (arg : HolTerm) (harg : typeOfSig? sig [] arg = some domTy) :
    ∀ (body : HolTerm) (bctx : List HolType) (β : BEnv I.tyOps ρ bctx) (τ : HolType)
      (h : typeOfSig? sig (bctx ++ [domTy]) body = some τ)
      (h' : typeOfSig? sig bctx (instantiateBVar bctx.length arg body) = some τ),
      evalTypedSig env I ρ ν (instantiateBVar bctx.length arg body) bctx β τ h' =
      evalTypedSig env I ρ ν body (bctx ++ [domTy]) (β.append (.cons (evalTypedSig env I ρ ν arg [] .nil domTy harg) .nil)) τ h
  | .bvar i ty, bctx, β, τ, h, h' => by
    have ⟨hGet, hEqTy, _⟩ := typeOfSig?_bvar_inv h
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
      have h'arg : typeOfSig? sig bctx arg = some ty := by simpa [hInst] using h'
      have hL : evalTypedSig env I ρ ν (instantiateBVar bctx.length arg (.bvar bctx.length ty)) bctx β ty h' =
          evalTypedSig env I ρ ν arg bctx β ty h'arg := by
        generalize hTm : instantiateBVar bctx.length arg (.bvar bctx.length ty) = tm at h' ⊢
        rw [hInst] at hTm; subst hTm; rfl
      rw [hL, evalTypedSig_bvar hLast, BEnv.get_append_snoc_last β _ hLast]
      exact evalTypedSig_weaken env I ρ ν arg [] bctx .nil β ty harg h'arg
    · have hilt : i < bctx.length := by omega
      have hne : (i == bctx.length) = false := beq_false_of_ne hEq
      have hngt : ¬(i > bctx.length) := by omega
      have hGetLeft : bctx[i]? = some ty := by
        rw [List.getElem?_append_left hilt] at hGet
        exact hGet
      have hInst : instantiateBVar bctx.length arg (.bvar i ty) = .bvar i ty := by
        simp [instantiateBVar, hne, hngt]
      have h'bv : typeOfSig? sig bctx (.bvar i ty) = some ty := by simpa [hInst] using h'
      have hL : evalTypedSig env I ρ ν (instantiateBVar bctx.length arg (.bvar i ty)) bctx β ty h' =
          evalTypedSig env I ρ ν (.bvar i ty) bctx β ty h'bv := by
        generalize hTm : instantiateBVar bctx.length arg (.bvar i ty) = tm at h' ⊢
        rw [hInst] at hTm; subst hTm; rfl
      rw [hL, evalTypedSig_bvar (h := h'bv) hGetLeft, evalTypedSig_bvar (h := h) hGet]
      exact (BEnv.get_append_left β (.cons _ .nil) i hGetLeft hGet).symm
  | .fvar id ty, bctx, β, _, h, h' => by
    have ⟨hEq, _⟩ := typeOfSig?_fvar_inv h; subst hEq
    have h'f : typeOfSig? sig bctx (.fvar id ty) = some ty := h'
    show evalTypedSig env I ρ ν (.fvar id ty) bctx β ty h'f = _
    rw [evalTypedSig_fvar, evalTypedSig_fvar]
  | .const _ _, _, _, _, _, _ => rfl
  | .app f a, bctx, β, τ, h, h' => by
    have ⟨dom, hf, ha⟩ := typeOfSig?_app_inv h
    have hf' := typeOfSig?_instantiateBVar sig domTy arg harg f bctx (.arr dom τ) hf
    have ha' := typeOfSig?_instantiateBVar sig domTy arg harg a bctx dom ha
    have hApp : typeOfSig? sig bctx (.app (instantiateBVar bctx.length arg f) (instantiateBVar bctx.length arg a)) = some τ := h'
    exact (evalTypedSig_app hf' ha' (hfa := hApp)).trans (by
      rw [evalTypedSig_app hf ha,
        evalTypedSig_instantiateBVar env I ρ ν domTy arg harg f bctx β (.arr dom τ) hf hf',
        evalTypedSig_instantiateBVar env I ρ ν domTy arg harg a bctx β dom ha ha'])
  | .abs bty inner, bctx, β, τ, h, h' => by
    have ⟨codTy, hτ, _, hb⟩ := typeOfSig?_abs_inv h
    subst hτ
    have hb' : typeOfSig? sig (bty :: bctx) (instantiateBVar (bctx.length + 1) arg inner) = some codTy := by
      simpa [List.length_cons] using typeOfSig?_instantiateBVar sig domTy arg harg inner (bty :: bctx) codTy (by simpa using hb)
    have hAbs : typeOfSig? sig bctx (.abs bty (instantiateBVar (bctx.length + 1) arg inner)) = some (.arr bty codTy) := h'
    exact (evalTypedSig_abs hb' (habs := hAbs)).trans (by
      rw [evalTypedSig_abs hb]
      funext w
      exact evalTypedSig_instantiateBVar env I ρ ν domTy arg harg inner (bty :: bctx) (.cons w β) codTy hb hb')
  | .hashLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .bytesLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u32Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u64Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .outcomeLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl

-- Type-substitution semantics (`InstType`)

def substTyVal (tyOps : TyOpInterp) (ρ : Nat → SemDom) (σ : Nat → HolType) : Nat → SemDom :=
  fun v => interpTypeDom tyOps ρ (σ v)

mutual
  theorem interpTypeDom_subst (tyOps : TyOpInterp) (ρ : Nat → SemDom) (σ : Nat → HolType) :
      ∀ (τ : HolType),
        interpTypeDom tyOps ρ (substType σ τ) = interpTypeDom tyOps (substTyVal tyOps ρ σ) τ
    | .var _ => rfl
    | .bool | .bytes | .hash | .u64 | .outcome | .u32 | .ind => rfl
    | .arr a b => by
      apply SemDom.ext
      change ((interpTypeDom tyOps ρ (substType σ a)).ty → (interpTypeDom tyOps ρ (substType σ b)).ty) =
             ((interpTypeDom tyOps (substTyVal tyOps ρ σ) a).ty → (interpTypeDom tyOps (substTyVal tyOps ρ σ) b).ty)
      rw [congrArg SemDom.ty (interpTypeDom_subst tyOps ρ σ a),
          congrArg SemDom.ty (interpTypeDom_subst tyOps ρ σ b)]
    | .user id args => by
      simp only [substType, interpTypeDom]
      exact congrArg (tyOps id) (interpTypeDomList_subst tyOps ρ σ args)

  theorem interpTypeDomList_subst (tyOps : TyOpInterp) (ρ : Nat → SemDom) (σ : Nat → HolType) :
      ∀ (args : List HolType),
        interpTypeDomList tyOps ρ (substTypeList σ args) =
        interpTypeDomList tyOps (substTyVal tyOps ρ σ) args
    | [] => rfl
    | t :: ts => by
      simp only [substTypeList, interpTypeDomList]
      rw [interpTypeDom_subst tyOps ρ σ t, interpTypeDomList_subst tyOps ρ σ ts]
end

theorem interpTypeSig_subst (tyOps : TyOpInterp) (ρ : Nat → SemDom) (σ : Nat → HolType) (τ : HolType) :
    interpTypeSig tyOps ρ (substType σ τ) = interpTypeSig tyOps (substTyVal tyOps ρ σ) τ :=
  congrArg SemDom.ty (interpTypeDom_subst tyOps ρ σ τ)

def substFVarEnv (tyOps : TyOpInterp) (ρ : Nat → SemDom) (σ : Nat → HolType) (ν : FVarEnv tyOps ρ) :
    FVarEnv tyOps (substTyVal tyOps ρ σ) :=
  fun id τ => cast (interpTypeSig_subst tyOps ρ σ τ) (ν id (substType σ τ))

def castBEnv {tyOps : TyOpInterp} {ρ : Nat → SemDom} (σ : Nat → HolType) :
    ∀ {bctx : List HolType}, BEnv tyOps ρ (bctx.map (substType σ)) → BEnv tyOps (substTyVal tyOps ρ σ) bctx
  | [], .nil => .nil
  | τ :: _, .cons v rest => .cons (cast (interpTypeSig_subst tyOps ρ σ τ) v) (castBEnv σ rest)

private theorem BEnv.get_castBEnv {tyOps : TyOpInterp} {ρ : Nat → SemDom} (σ : Nat → HolType) :
    ∀ {bctx : List HolType} (β : BEnv tyOps ρ (bctx.map (substType σ))) (i : Nat) {τ : HolType}
      (h : bctx[i]? = some τ) (h' : (bctx.map (substType σ))[i]? = some (substType σ τ)),
      β.get i h' ≍ (castBEnv σ β).get i h
  | [], .nil, _, _, h, _ => by simp at h
  | τ0 :: _, .cons v _, 0, τ, h, h' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [castBEnv, BEnv.get]
    exact (cast_heq (interpTypeSig_subst tyOps ρ σ τ0) v).symm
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

private theorem heq_constVal_congr {sig : TheorySig} (I : TheoryInterp sig)
    (id : Nat) (d : ConstDecl) (hDecl : sig.constDecl? id = some d)
    {doms₁ doms₂ : List SemDom} (hEq : doms₁ = doms₂)
    (hLen₁ : doms₁.length = d.tyArity) (hLen₂ : doms₂.length = d.tyArity) :
    I.constVal id d hDecl doms₁ hLen₁ ≍ I.constVal id d hDecl doms₂ hLen₂ := by
  subst hEq; exact HEq.rfl

theorem evalTypedSig_substType {sig : TheorySig} (env : ModuleEnv) (I : TheoryInterp sig)
    (ρ : Nat → SemDom) (σ : Nat → HolType) (hσ : ∀ v, typeValid sig (σ v) = true)
    (ν : FVarEnv I.tyOps ρ) :
    ∀ (t : HolTerm) (bctx : List HolType) (β : BEnv I.tyOps ρ (bctx.map (substType σ)))
      (τ : HolType) (h : typeOfSig? sig bctx t = some τ)
      (h' : typeOfSig? sig (bctx.map (substType σ)) (substTypeTerm σ t) = some (substType σ τ)),
      evalTypedSig env I ρ ν (substTypeTerm σ t) (bctx.map (substType σ)) β (substType σ τ) h' ≍
      evalTypedSig env I (substTyVal I.tyOps ρ σ) (substFVarEnv I.tyOps ρ σ ν) t bctx (castBEnv σ β) τ h
  | .bvar i ty, bctx, β, τ, h, h' => by
    have ⟨hGet, hEqTy, _⟩ := typeOfSig?_bvar_inv h
    subst hEqTy
    have hGet' : (bctx.map (substType σ))[i]? = some (substType σ ty) := by
      simp [List.getElem?_map, hGet]
    have h'b : typeOfSig? sig (bctx.map (substType σ)) (.bvar i (substType σ ty)) = some (substType σ ty) := h'
    show evalTypedSig env I ρ ν (.bvar i (substType σ ty)) (bctx.map (substType σ)) β (substType σ ty) h'b ≍ _
    rw [evalTypedSig_bvar hGet', evalTypedSig_bvar hGet]
    exact BEnv.get_castBEnv σ β i hGet hGet'
  | .fvar id ty, _, _, τ, h, h' => by
    have ⟨hEq, _⟩ := typeOfSig?_fvar_inv h; subst hEq
    have h'f : typeOfSig? sig _ (.fvar id (substType σ ty)) = some (substType σ ty) := h'
    show evalTypedSig env I ρ ν (.fvar id (substType σ ty)) _ _ (substType σ ty) h'f ≍ _
    rw [evalTypedSig_fvar, evalTypedSig_fvar]
    exact (cast_heq (interpTypeSig_subst I.tyOps ρ σ ty) (ν id (substType σ ty))).symm
  | .const c args, bctx, β, τ, h, h' => by
    cases c with
    | eq =>
      cases args with
      | cons α rest =>
        cases rest with
        | nil =>
          have hv : typeValid sig α = true := by
            simp only [typeOfSig?, constTypeSig?] at h
            split at h
            · assumption
            · cases h
          have hEq : HolType.arr α (.arr α .bool) = τ := by
            simp [typeOfSig?, constTypeSig?, hv] at h; exact h
          subst hEq
          have h'c : typeOfSig? sig _ (.const .eq [substType σ α]) =
              some (.arr (substType σ α) (.arr (substType σ α) .bool)) := h'
          show evalTypedSig env I ρ ν (.const .eq [substType σ α]) _ _ _ h'c ≍ _
          rw [evalTypedSig_const_eq, evalTypedSig_const_eq]
          exact heq_decideEq (interpTypeSig_subst I.tyOps ρ σ α)
        | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
      | nil => simp [typeOfSig?, constTypeSig?] at h
    | choice =>
      cases args with
      | cons α rest =>
        cases rest with
        | nil =>
          have hv : typeValid sig α = true := by
            simp only [typeOfSig?, constTypeSig?] at h
            split at h
            · assumption
            · cases h
          have hEq : HolType.arr (.arr α .bool) α = τ := by
            simp [typeOfSig?, constTypeSig?, hv] at h; exact h
          subst hEq
          have h'c : typeOfSig? sig _ (.const .choice [substType σ α]) =
              some (.arr (.arr (substType σ α) .bool) (substType σ α)) := h'
          show evalTypedSig env I ρ ν (.const .choice [substType σ α]) _ _ _ h'c ≍ _
          rw [evalTypedSig_const_choice, evalTypedSig_const_choice]
          exact heq_holChoice (interpTypeSig_subst I.tyOps ρ σ α) _ _
        | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
      | nil => simp [typeOfSig?, constTypeSig?] at h
    | evalWasm =>
      cases args with
      | nil => have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
      | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
    | wasmDecodeOk =>
      cases args with
      | nil => have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
      | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
    | wasmStep =>
      cases args with
      | nil => have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
      | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
    | wasmIsOk =>
      cases args with
      | nil => have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
      | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
    | user id =>
      have hOrig := h
      simp only [typeOfSig?, constTypeSig?] at h
      cases hDecl : sig.constDecl? id with
      | none => rw [hDecl] at h; cases h
      | some d =>
        simp only [hDecl] at h
        split at h
        · rename_i hCond
          have hLen : args.length = d.tyArity := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond; exact hCond.1.1.1
          have hLen' : (substTypeList σ args).length = d.tyArity := by
            rw [substTypeList_length, hLen]
          have hDomEq :
              interpTypeDomList I.tyOps ρ (substTypeList σ args) =
              interpTypeDomList I.tyOps (substTyVal I.tyOps ρ σ) args :=
            interpTypeDomList_subst I.tyOps ρ σ args
          have h1 := evalTypedSig_const_user (env := env) (I := I) (ρ := ρ) (ν := ν) (β := β) hDecl hLen' h'
          have h2 := evalTypedSig_const_user (env := env) (I := I) (ρ := substTyVal I.tyOps ρ σ)
            (ν := substFVarEnv I.tyOps ρ σ ν) (β := castBEnv σ β) hDecl hLen hOrig
          have h3 := heq_constVal_congr I id d hDecl hDomEq
            (by rw [interpTypeDomList_length, hLen']) (by rw [interpTypeDomList_length, hLen])
          exact h1.trans (h3.trans h2.symm)
        · cases h
  | .app f a, bctx, β, τ, h, h' => by
    have ⟨dom, hf, ha⟩ := typeOfSig?_app_inv h
    have hf' : typeOfSig? sig (bctx.map (substType σ)) (substTypeTerm σ f) =
        some (.arr (substType σ dom) (substType σ τ)) := by
      simpa [substType] using typeOfSig?_substType sig σ hσ f bctx (.arr dom τ) hf
    have ha' : typeOfSig? sig (bctx.map (substType σ)) (substTypeTerm σ a) =
        some (substType σ dom) := typeOfSig?_substType sig σ hσ a bctx dom ha
    have hApp : typeOfSig? sig (bctx.map (substType σ)) (.app (substTypeTerm σ f) (substTypeTerm σ a)) = some (substType σ τ) := h'
    show evalTypedSig env I ρ ν (.app (substTypeTerm σ f) (substTypeTerm σ a)) (bctx.map (substType σ)) β (substType σ τ) hApp ≍ _
    rw [evalTypedSig_app hf' ha', evalTypedSig_app hf ha]
    exact heq_app (interpTypeSig_subst I.tyOps ρ σ dom) (interpTypeSig_subst I.tyOps ρ σ τ)
      (evalTypedSig_substType env I ρ σ hσ ν f bctx β (.arr dom τ) hf hf')
      (evalTypedSig_substType env I ρ σ hσ ν a bctx β dom ha ha')
  | .abs domTy body, bctx, β, τ, h, h' => by
    have ⟨codTy, hτ, _, hb⟩ := typeOfSig?_abs_inv h
    subst hτ
    have hb' : typeOfSig? sig ((substType σ domTy) :: bctx.map (substType σ)) (substTypeTerm σ body) =
        some (substType σ codTy) := by
      simpa [List.map_cons] using typeOfSig?_substType sig σ hσ body (domTy :: bctx) codTy hb
    have hAbs : typeOfSig? sig (bctx.map (substType σ)) (.abs (substType σ domTy) (substTypeTerm σ body)) =
        some (.arr (substType σ domTy) (substType σ codTy)) := h'
    show evalTypedSig env I ρ ν (.abs (substType σ domTy) (substTypeTerm σ body)) (bctx.map (substType σ)) β (.arr (substType σ domTy) (substType σ codTy)) hAbs ≍ _
    rw [evalTypedSig_abs hb', evalTypedSig_abs hb]
    refine heq_fun (interpTypeSig_subst I.tyOps ρ σ domTy) (interpTypeSig_subst I.tyOps ρ σ codTy) _ _ ?_
    intro x1 x2 hx
    have hCastEq : cast (interpTypeSig_subst I.tyOps ρ σ domTy) x1 = x2 :=
      eq_of_heq ((cast_heq (interpTypeSig_subst I.tyOps ρ σ domTy) x1).trans hx)
    rw [← hCastEq]
    exact evalTypedSig_substType env I ρ σ hσ ν body (domTy :: bctx) (.cons x1 β) codTy hb hb'
  | .hashLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
  | .bytesLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
  | .u32Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
  | .u64Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
  | .outcomeLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl

-- Term-substitution semantics (`InstTerm`)

noncomputable def substTermEnv {sig : TheorySig} (env : ModuleEnv) (I : TheoryInterp sig)
    (ρ : Nat → SemDom) (ν : FVarEnv I.tyOps ρ)
    (θ : List (Nat × HolType × HolTerm))
    (hθ : ∀ e ∈ θ, typeOfSig? sig [] e.2.2 = some e.2.1) : FVarEnv I.tyOps ρ :=
  fun id ty =>
    match hFind : lookupFVar θ id ty with
    | some repl => evalTypedSig env I ρ ν repl [] .nil ty (lookupFVar_typeOfSig? sig θ hθ id ty repl hFind)
    | none => ν id ty

theorem evalTypedSig_substFVars {sig : TheorySig} (env : ModuleEnv) (I : TheoryInterp sig)
    (ρ : Nat → SemDom) (ν : FVarEnv I.tyOps ρ)
    (θ : List (Nat × HolType × HolTerm))
    (hθ : ∀ e ∈ θ, typeOfSig? sig [] e.2.2 = some e.2.1) :
    ∀ (t : HolTerm) (bctx : List HolType) (β : BEnv I.tyOps ρ bctx) (τ : HolType)
      (h : typeOfSig? sig bctx t = some τ)
      (h' : typeOfSig? sig bctx (substFVars θ t) = some τ),
      evalTypedSig env I ρ ν (substFVars θ t) bctx β τ h' =
      evalTypedSig env I ρ (substTermEnv env I ρ ν θ hθ) t bctx β τ h
  | .bvar i ty, bctx, β, τ, h, h' => by
    have ⟨hGet, hEqTy, _⟩ := typeOfSig?_bvar_inv h
    subst hEqTy
    have h'b : typeOfSig? sig bctx (.bvar i ty) = some ty := h'
    show evalTypedSig env I ρ ν (.bvar i ty) bctx β ty h'b = _
    rw [evalTypedSig_bvar hGet, evalTypedSig_bvar hGet]
  | .fvar id ty, bctx, β, τ, h, h' => by
    have ⟨hEqTy, hv⟩ := typeOfSig?_fvar_inv h; subst hEqTy
    rw [evalTypedSig_fvar]
    cases hFind : lookupFVar θ id ty with
    | none =>
      have hSub : substFVars θ (.fvar id ty) = .fvar id ty := by simp [substFVars, hFind]
      have hL : evalTypedSig env I ρ ν (substFVars θ (.fvar id ty)) bctx β ty h' = ν id ty := by
        generalize hTm : substFVars θ (.fvar id ty) = tm at h' ⊢
        rw [hSub] at hTm; subst hTm
        exact evalTypedSig_fvar
      rw [hL]
      unfold substTermEnv
      split
      · rename_i repl hF; rw [hFind] at hF; cases hF
      · rfl
    | some repl =>
      have hSub : substFVars θ (.fvar id ty) = repl := by simp [substFVars, hFind]
      have h'r : typeOfSig? sig bctx repl = some ty := by simpa [hSub] using h'
      have hL : evalTypedSig env I ρ ν (substFVars θ (.fvar id ty)) bctx β ty h' =
          evalTypedSig env I ρ ν repl bctx β ty h'r := by
        generalize hTm : substFVars θ (.fvar id ty) = tm at h' ⊢
        rw [hSub] at hTm; subst hTm; rfl
      rw [hL]
      unfold substTermEnv
      split
      · rename_i repl2 hF
        have hEqR : repl2 = repl := Option.some.inj (hF.symm.trans hFind)
        cases hEqR
        exact evalTypedSig_weaken env I ρ ν repl [] bctx .nil β ty
          (lookupFVar_typeOfSig? sig θ hθ id ty repl hFind) h'r
      · rename_i hF; rw [hFind] at hF; cases hF
  | .const _ _, _, _, _, _, _ => rfl
  | .app f a, bctx, β, τ, h, h' => by
    have ⟨dom, hf, ha⟩ := typeOfSig?_app_inv h
    have hf' := typeOfSig?_substFVars sig θ hθ f bctx (.arr dom τ) hf
    have ha' := typeOfSig?_substFVars sig θ hθ a bctx dom ha
    have hApp : typeOfSig? sig bctx (.app (substFVars θ f) (substFVars θ a)) = some τ := h'
    exact (evalTypedSig_app hf' ha' (hfa := hApp)).trans (by
      rw [evalTypedSig_app hf ha,
        evalTypedSig_substFVars env I ρ ν θ hθ f bctx β (.arr dom τ) hf hf',
        evalTypedSig_substFVars env I ρ ν θ hθ a bctx β dom ha ha'])
  | .abs domTy body, bctx, β, τ, h, h' => by
    have ⟨codTy, hτ, _, hb⟩ := typeOfSig?_abs_inv h
    subst hτ
    have hb' := typeOfSig?_substFVars sig θ hθ body (domTy :: bctx) codTy hb
    have hAbs : typeOfSig? sig bctx (.abs domTy (substFVars θ body)) = some (.arr domTy codTy) := h'
    exact (evalTypedSig_abs hb' (habs := hAbs)).trans (by
      rw [evalTypedSig_abs hb]
      funext w
      exact evalTypedSig_substFVars env I ρ ν θ hθ body (domTy :: bctx) (.cons w β) codTy hb hb')
  | .hashLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .bytesLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u32Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .u64Lit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl
  | .outcomeLit _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; rfl

-- ============================================================================
-- Foundational axiom validity (including `HolInfinity` via `Nat.succ`)
-- ============================================================================

private theorem axiom_valid_sig {sig : TheorySig} (env : ModuleEnv) (I : TheoryInterp sig)
    (kind : FoundationalAxiomKind) (ρ : Nat → SemDom) (ν : FVarEnv I.tyOps ρ) :
    InterpSatisfiesAt env I ρ ν (axiomTerm kind) := by
  cases kind with
  | holEta =>
    dsimp only [axiomTerm]
    let ab := HolType.arr (.var 0) (.var 1)
    let f := HolTerm.fvar 0 ab
    let x := HolTerm.bvar 0 (.var 0)
    have hf : typeOfSig? sig [.var 0] f = some ab := rfl
    have hx : typeOfSig? sig [.var 0] x = some (.var 0) := by simp [x, typeOfSig?, typeValid]
    have hfx : typeOfSig? sig [.var 0] (.app f x) = some (.var 1) := by simp [ab, f, x, typeOfSig?, typeValid]
    have hL : typeOfSig? sig [] (.abs (.var 0) (.app f x)) = some ab := by
      show (if typeValid sig (.var 0) then match typeOfSig? sig [.var 0] (.app f x) with | some c => some (HolType.arr (.var 0) c) | none => none else none) = _
      rw [hfx]; rfl
    have hR : typeOfSig? sig [] f = some ab := rfl
    refine ⟨typeOfSig?_mkEq hL hR, ?_⟩
    rw [evalTypedSig_mkEq hL hR]
    apply decideCl_eq_true.mpr
    rw [evalTypedSig_abs hfx, evalTypedSig_fvar]
    funext v
    rw [evalTypedSig_app hf hx, evalTypedSig_fvar, evalTypedSig_bvar (by simp)]
    rfl
  | holChoice =>
    dsimp only [axiomTerm]
    let a := HolType.var 0
    let p := HolTerm.fvar 0 (.arr a .bool)
    let x := HolTerm.fvar 1 a
    let choiceP := HolTerm.app (.const .choice [a]) p
    have hp : typeOfSig? sig [] p = some (.arr a .bool) := rfl
    have hx : typeOfSig? sig [] x = some a := rfl
    have hc : typeOfSig? sig [] (.const .choice [a]) = some (.arr (.arr a .bool) a) := rfl
    have hcp : typeOfSig? sig [] choiceP = some a := by simp [choiceP, p, a, typeOfSig?, constTypeSig?, typeValid]
    have hP : typeOfSig? sig [] (.app p x) = some .bool := by simp [p, x, a, typeOfSig?, typeValid]
    have hQ : typeOfSig? sig [] (.app p choiceP) = some .bool := by simp [p, a, typeOfSig?, typeValid, hcp]
    refine ⟨typeOfSig?_mkImp hP hQ, ?_⟩
    rw [evalTypedSig_mkImp hP hQ]
    intro hpx
    rw [evalTypedSig_app hp hx, evalTypedSig_fvar, evalTypedSig_fvar] at hpx
    rw [evalTypedSig_app hp hcp, evalTypedSig_fvar, evalTypedSig_app hc hp,
      evalTypedSig_const_choice, evalTypedSig_fvar]
    exact holChoice_spec (interpTypeSig_nonempty I.tyOps ρ a) (ν 0 (.arr a .bool)) hpx
  | holInfinity =>
    dsimp only [axiomTerm]
    let indTy := HolType.ind
    let indFn := HolType.arr indTy indTy
    let f := HolTerm.fvar 0 indFn
    let x := HolTerm.fvar 1 indTy
    let y := HolTerm.fvar 2 indTy
    let fx := HolTerm.app f x
    let fy := HolTerm.app f y
    let eqFxFy := mkEq indTy fx fy
    let eqXY := mkEq indTy x y
    let injBody := mkImp eqFxFy eqXY
    let injY := mkForall 2 indTy injBody
    let inj := mkForall 1 indTy injY
    let eqFxY := mkEq indTy fx y
    let exX := mkExists 1 indTy eqFxY 10
    let surj := mkForall 2 indTy exX
    let notSurj := mkNot surj
    let both := mkAnd inj notSurj
    have hf : typeOfSig? sig [] f = some indFn := rfl
    have hx : typeOfSig? sig [] x = some indTy := rfl
    have hy : typeOfSig? sig [] y = some indTy := rfl
    have hfx : typeOfSig? sig [] fx = some indTy := by simp [fx, f, x, indFn, indTy, typeOfSig?, typeValid]
    have hfy : typeOfSig? sig [] fy = some indTy := by simp [fy, f, y, indFn, indTy, typeOfSig?, typeValid]
    have hEqFxFy : typeOfSig? sig [] eqFxFy = some .bool := typeOfSig?_mkEq hfx hfy
    have hEqXY : typeOfSig? sig [] eqXY = some .bool := typeOfSig?_mkEq hx hy
    have hInjBody : typeOfSig? sig [] injBody = some .bool := typeOfSig?_mkImp hEqFxFy hEqXY
    have hInjY : typeOfSig? sig [] injY = some .bool := typeOfSig?_mkForall (by rfl) hInjBody
    have hInj : typeOfSig? sig [] inj = some .bool := typeOfSig?_mkForall (by rfl) hInjY
    have hEqFxY : typeOfSig? sig [] eqFxY = some .bool := typeOfSig?_mkEq hfx hy
    have hExX : typeOfSig? sig [] exX = some .bool := typeOfSig?_mkExists (by rfl) hEqFxY
    have hSurj : typeOfSig? sig [] surj = some .bool := typeOfSig?_mkForall (by rfl) hExX
    have hNotSurj : typeOfSig? sig [] notSurj = some .bool := typeOfSig?_mkNot hSurj
    have hBoth : typeOfSig? sig [] both = some .bool := typeOfSig?_mkAnd hInj hNotSurj
    have hAll : typeOfSig? sig [] (mkExists 0 indFn both 11) = some .bool := typeOfSig?_mkExists (by rfl) hBoth
    have hFresh10 : containsFVar 10 .bool eqFxY = false := rfl
    have hFresh11 : containsFVar 11 .bool both = false := rfl
    refine ⟨hAll, ?_⟩
    rw [evalTypedSig_mkExists (by rfl) hBoth hFresh11 (by simp)]
    refine ⟨Nat.succ, ?_⟩
    rw [evalTypedSig_mkAnd hInj hNotSurj, Bool.and_eq_true]
    constructor
    · rw [evalTypedSig_mkForall (by rfl) hInjY]
      intro vx
      rw [evalTypedSig_mkForall (by rfl) hInjBody]
      intro vy
      rw [evalTypedSig_mkImp hEqFxFy hEqXY]
      rw [evalTypedSig_mkEq hfx hfy, evalTypedSig_mkEq hx hy, decideCl_eq_true, decideCl_eq_true]
      rw [evalTypedSig_app hf hx, evalTypedSig_app hf hy,
        evalTypedSig_fvar, evalTypedSig_fvar, evalTypedSig_fvar]
      simp only [updateFVar, indFn, indTy]
      exact Nat.succ.inj
    · rw [evalTypedSig_mkNot hSurj]
      intro hSurjTrue
      rw [evalTypedSig_mkForall (by rfl) hExX] at hSurjTrue
      have hZero := hSurjTrue (0 : Nat)
      rw [evalTypedSig_mkExists (by rfl) hEqFxY hFresh10 (by simp [indTy])] at hZero
      rcases hZero with ⟨vx, hvx⟩
      rw [evalTypedSig_mkEq hfx hy, decideCl_eq_true] at hvx
      rw [evalTypedSig_app hf hx, evalTypedSig_fvar, evalTypedSig_fvar, evalTypedSig_fvar] at hvx
      simp only [updateFVar, indFn, indTy] at hvx
      exact Nat.succ_ne_zero vx hvx
  | wasm wk =>
    cases wk with
    | decodeDeterminism =>
      dsimp only [axiomTerm]
      let h1 := HolTerm.fvar 0 .hash
      let h2 := HolTerm.fvar 1 .hash
      let d1 := HolTerm.app (.const .wasmDecodeOk []) h1
      let d2 := HolTerm.app (.const .wasmDecodeOk []) h2
      have hh1 : typeOfSig? sig [] h1 = some .hash := rfl
      have hh2 : typeOfSig? sig [] h2 = some .hash := rfl
      have hc : typeOfSig? sig [] (.const .wasmDecodeOk []) = some (.arr .hash .bool) := rfl
      have hd1 : typeOfSig? sig [] d1 = some .bool := by simp [d1, h1, typeOfSig?, constTypeSig?, typeValid]
      have hd2 : typeOfSig? sig [] d2 = some .bool := by simp [d2, h2, typeOfSig?, constTypeSig?, typeValid]
      have hP : typeOfSig? sig [] (mkEq .hash h1 h2) = some .bool := typeOfSig?_mkEq hh1 hh2
      have hQ : typeOfSig? sig [] (mkEq .bool d1 d2) = some .bool := typeOfSig?_mkEq hd1 hd2
      refine ⟨typeOfSig?_mkImp hP hQ, ?_⟩
      rw [evalTypedSig_mkImp hP hQ]
      intro hEq
      rw [evalTypedSig_mkEq hh1 hh2, decideCl_eq_true, evalTypedSig_fvar, evalTypedSig_fvar] at hEq
      rw [evalTypedSig_mkEq hd1 hd2, decideCl_eq_true]
      rw [evalTypedSig_app hc hh1, evalTypedSig_app hc hh2,
        evalTypedSig_const_wasmDecodeOk, evalTypedSig_fvar, evalTypedSig_fvar]
      exact congrArg (semDecodeOk env) hEq
    | fuelMonotonicity =>
      dsimp only [axiomTerm]
      let h := HolTerm.fvar 0 .hash
      let inp := HolTerm.fvar 1 .bytes
      let f1 := HolTerm.fvar 2 .u64
      let f2 := HolTerm.fvar 3 .u64
      let e1 := mkEvalWasm h inp f1
      let e2 := mkEvalWasm h inp f2
      let oof := HolTerm.outcomeLit (.trap .outOfFuel)
      have hh : typeOfSig? sig [] h = some .hash := rfl
      have hi : typeOfSig? sig [] inp = some .bytes := rfl
      have hf1 : typeOfSig? sig [] f1 = some .u64 := rfl
      have hf2 : typeOfSig? sig [] f2 = some .u64 := rfl
      have he1 : typeOfSig? sig [] e1 = some .outcome := by simp [e1, h, inp, f1, mkEvalWasm, typeOfSig?, constTypeSig?, typeValid]
      have he2 : typeOfSig? sig [] e2 = some .outcome := by simp [e2, h, inp, f2, mkEvalWasm, typeOfSig?, constTypeSig?, typeValid]
      have hoof : typeOfSig? sig [] oof = some .outcome := rfl
      have hEq1 : typeOfSig? sig [] (mkEq .outcome e1 oof) = some .bool := typeOfSig?_mkEq he1 hoof
      have hEq2 : typeOfSig? sig [] (mkEq .outcome e2 oof) = some .bool := typeOfSig?_mkEq he2 hoof
      have hNe1 : typeOfSig? sig [] (mkNot (mkEq .outcome e1 oof)) = some .bool := typeOfSig?_mkNot hEq1
      have hNe2 : typeOfSig? sig [] (mkNot (mkEq .outcome e2 oof)) = some .bool := typeOfSig?_mkNot hEq2
      have hHyp : typeOfSig? sig [] (mkAnd (mkNot (mkEq .outcome e1 oof)) (mkNot (mkEq .outcome e2 oof))) = some .bool :=
        typeOfSig?_mkAnd hNe1 hNe2
      have hConcl : typeOfSig? sig [] (mkEq .outcome e1 e2) = some .bool := typeOfSig?_mkEq he1 he2
      refine ⟨typeOfSig?_mkImp hHyp hConcl, ?_⟩
      rw [evalTypedSig_mkImp hHyp hConcl]
      intro hAnd
      rw [evalTypedSig_mkAnd hNe1 hNe2, Bool.and_eq_true] at hAnd
      rcases hAnd with ⟨hNot1, hNot2⟩
      rw [evalTypedSig_mkNot hEq1, evalTypedSig_mkEq he1 hoof, ne_eq, decideCl_eq_true] at hNot1
      rw [evalTypedSig_mkNot hEq2, evalTypedSig_mkEq he2 hoof, ne_eq, decideCl_eq_true] at hNot2
      rw [evalTypedSig_mkEq he1 he2, decideCl_eq_true]
      rw [evalTypedSig_mkEvalWasm hh hi hf1, evalTypedSig_fvar, evalTypedSig_fvar, evalTypedSig_fvar] at hNot1 ⊢
      rw [evalTypedSig_mkEvalWasm hh hi hf2, evalTypedSig_fvar, evalTypedSig_fvar, evalTypedSig_fvar] at hNot2 ⊢
      unfold semEvalWasm at hNot1 hNot2 ⊢
      cases hMod : env (ν 0 .hash) with
      | none => rfl
      | some bs =>
        simp only [hMod] at hNot1 hNot2 ⊢
        cases hDec : decodeNarrowWasm bs with
        | error _ => rfl
        | ok mod =>
          simp only [hDec] at hNot1 hNot2 ⊢
          exact fuel_monotonicity mod (ν 1 .bytes)
            (ν 2 .u64).toNat (ν 3 .u64).toNat hNot1 hNot2
    | outOfFuelZero =>
      dsimp only [axiomTerm]
      let h := HolTerm.fvar 0 .hash
      let inp := HolTerm.fvar 1 .bytes
      let fuel := HolTerm.fvar 2 .u64
      let ef := mkEvalWasm h inp fuel
      let okRun := HolTerm.app (.const .wasmIsOk []) ef
      let e0 := mkEvalWasm h inp (.u64Lit 0)
      let oof := HolTerm.outcomeLit (.trap .outOfFuel)
      have hh : typeOfSig? sig [] h = some .hash := rfl
      have hi : typeOfSig? sig [] inp = some .bytes := rfl
      have hf : typeOfSig? sig [] fuel = some .u64 := rfl
      have hz : typeOfSig? sig [] (.u64Lit 0) = some .u64 := rfl
      have hc : typeOfSig? sig [] (.const .wasmIsOk []) = some (.arr .outcome .bool) := rfl
      have hef : typeOfSig? sig [] ef = some .outcome := by simp [ef, h, inp, fuel, mkEvalWasm, typeOfSig?, constTypeSig?, typeValid]
      have hOkRun : typeOfSig? sig [] okRun = some .bool := by simp [okRun, typeOfSig?, constTypeSig?, hef]
      have he0 : typeOfSig? sig [] e0 = some .outcome := by simp [e0, h, inp, mkEvalWasm, typeOfSig?, constTypeSig?, typeValid]
      have hoof : typeOfSig? sig [] oof = some .outcome := rfl
      have hConcl : typeOfSig? sig [] (mkEq .outcome e0 oof) = some .bool := typeOfSig?_mkEq he0 hoof
      refine ⟨typeOfSig?_mkImp hOkRun hConcl, ?_⟩
      rw [evalTypedSig_mkImp hOkRun hConcl]
      intro hOk
      rw [evalTypedSig_app hc hef, evalTypedSig_const_wasmIsOk,
        evalTypedSig_mkEvalWasm hh hi hf, evalTypedSig_fvar, evalTypedSig_fvar, evalTypedSig_fvar] at hOk
      rw [evalTypedSig_mkEq he0 hoof, decideCl_eq_true,
        evalTypedSig_mkEvalWasm hh hi hz, evalTypedSig_fvar, evalTypedSig_fvar]
      unfold semEvalWasm at hOk ⊢
      cases hMod : env (ν 0 .hash) with
      | none => simp only [hMod, semWasmIsOk] at hOk; cases hOk
      | some bs =>
        simp only [hMod] at hOk ⊢
        cases hDec : decodeNarrowWasm bs with
        | error _ => simp only [hDec, semWasmIsOk] at hOk; cases hOk
        | ok mod =>
          simp only [hDec] at hOk ⊢
          cases hOut : (evalNarrowBytes mod (ν 1 .bytes) (ν 2 .u64).toNat).outcome with
          | trap _ => simp only [hOut, semWasmIsOk] at hOk; cases hOk
          | ok v =>
            exact out_of_fuel_zero mod (ν 1 .bytes) (ν 2 .u64).toNat v hOut
    | aluIdentity op =>
      have hId := alu_identity_sound op (ν 0 .u32)
      have ha : typeOfSig? sig [] (.fvar 0 .u32) = some .u32 := rfl
      have hz : typeOfSig? sig [] (.u32Lit 0) = some .u32 := rfl
      have h1 : typeOfSig? sig [] (.u32Lit 1) = some .u32 := rfl
      have hStep : ∀ (b : UInt8) {x y : HolTerm},
          typeOfSig? sig [] x = some .u32 → typeOfSig? sig [] y = some .u32 →
          typeOfSig? sig [] (mkWasmStep b x y) = some .u32 := by
        intro b x y hx hy
        simp [mkWasmStep, typeOfSig?, constTypeSig?, hx, hy]
      cases op with
      | i32Add =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Add.opcodeByte ha hz
        refine ⟨typeOfSig?_mkEq hL ha, ?_⟩
        rw [evalTypedSig_mkEq hL ha, decideCl_eq_true, evalTypedSig_mkWasmStep ha hz, evalTypedSig_fvar]
        exact hId
      | i32Shl =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Shl.opcodeByte ha hz
        refine ⟨typeOfSig?_mkEq hL ha, ?_⟩
        rw [evalTypedSig_mkEq hL ha, decideCl_eq_true, evalTypedSig_mkWasmStep ha hz, evalTypedSig_fvar]
        exact hId
      | i32ShrU =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32ShrU.opcodeByte ha hz
        refine ⟨typeOfSig?_mkEq hL ha, ?_⟩
        rw [evalTypedSig_mkEq hL ha, decideCl_eq_true, evalTypedSig_mkWasmStep ha hz, evalTypedSig_fvar]
        exact hId
      | i32Mul =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Mul.opcodeByte ha h1
        refine ⟨typeOfSig?_mkEq hL ha, ?_⟩
        rw [evalTypedSig_mkEq hL ha, decideCl_eq_true, evalTypedSig_mkWasmStep ha h1, evalTypedSig_fvar]
        exact hId
      | i32Sub =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Sub.opcodeByte ha ha
        refine ⟨typeOfSig?_mkEq hL hz, ?_⟩
        rw [evalTypedSig_mkEq hL hz, decideCl_eq_true, evalTypedSig_mkWasmStep ha ha, evalTypedSig_fvar]
        exact hId
      | i32Xor =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Xor.opcodeByte ha ha
        refine ⟨typeOfSig?_mkEq hL hz, ?_⟩
        rw [evalTypedSig_mkEq hL hz, decideCl_eq_true, evalTypedSig_mkWasmStep ha ha, evalTypedSig_fvar]
        exact hId
      | i32And =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32And.opcodeByte ha ha
        refine ⟨typeOfSig?_mkEq hL ha, ?_⟩
        rw [evalTypedSig_mkEq hL ha, decideCl_eq_true, evalTypedSig_mkWasmStep ha ha, evalTypedSig_fvar]
        exact hId
      | i32Or =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Or.opcodeByte ha ha
        refine ⟨typeOfSig?_mkEq hL ha, ?_⟩
        rw [evalTypedSig_mkEq hL ha, decideCl_eq_true, evalTypedSig_mkWasmStep ha ha, evalTypedSig_fvar]
        exact hId
      | i32Eq =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Eq.opcodeByte ha ha
        refine ⟨typeOfSig?_mkEq hL h1, ?_⟩
        rw [evalTypedSig_mkEq hL h1, decideCl_eq_true, evalTypedSig_mkWasmStep ha ha, evalTypedSig_fvar]
        exact hId
      | i32LeS =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32LeS.opcodeByte ha ha
        refine ⟨typeOfSig?_mkEq hL h1, ?_⟩
        rw [evalTypedSig_mkEq hL h1, decideCl_eq_true, evalTypedSig_mkWasmStep ha ha, evalTypedSig_fvar]
        exact hId
      | i32GeU =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32GeU.opcodeByte ha ha
        refine ⟨typeOfSig?_mkEq hL h1, ?_⟩
        rw [evalTypedSig_mkEq hL h1, decideCl_eq_true, evalTypedSig_mkWasmStep ha ha, evalTypedSig_fvar]
        exact hId
      | i32Ne =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Ne.opcodeByte ha ha
        refine ⟨typeOfSig?_mkEq hL hz, ?_⟩
        rw [evalTypedSig_mkEq hL hz, decideCl_eq_true, evalTypedSig_mkWasmStep ha ha, evalTypedSig_fvar]
        exact hId
      | i32LtU =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32LtU.opcodeByte ha ha
        refine ⟨typeOfSig?_mkEq hL hz, ?_⟩
        rw [evalTypedSig_mkEq hL hz, decideCl_eq_true, evalTypedSig_mkWasmStep ha ha, evalTypedSig_fvar]
        exact hId
      | i32Eqz =>
        dsimp only [axiomTerm]
        have hL := hStep SymbolicAluOp.i32Eqz.opcodeByte ha hz
        have hR := hStep SymbolicAluOp.i32Eq.opcodeByte ha hz
        refine ⟨typeOfSig?_mkEq hL hR, ?_⟩
        rw [evalTypedSig_mkEq hL hR, decideCl_eq_true, evalTypedSig_mkWasmStep ha hz, evalTypedSig_mkWasmStep ha hz, evalTypedSig_fvar]
        exact hId
    | aluStepEval op a b =>
      dsimp only [axiomTerm]
      have ha : typeOfSig? sig [] (.u32Lit a) = some .u32 := rfl
      have hb : typeOfSig? sig [] (.u32Lit b) = some .u32 := rfl
      have hL : typeOfSig? sig [] (mkWasmStep op.opcodeByte (.u32Lit a) (.u32Lit b)) = some .u32 := by
        simp [mkWasmStep, typeOfSig?, constTypeSig?]
      have hR : typeOfSig? sig [] (.u32Lit (op.eval a b)) = some .u32 := rfl
      refine ⟨typeOfSig?_mkEq hL hR, ?_⟩
      rw [evalTypedSig_mkEq hL hR, decideCl_eq_true, evalTypedSig_mkWasmStep ha hb]
      exact alu_step_eval_sound op a b

/-- Soundness of the axiom of infinity in every standard model (witnessed by `Nat.succ`). -/
theorem holInfinity_sound (env : ModuleEnv) :
    Valid env [] (axiomTerm .holInfinity) := by
  intro M hEnv _
  subst hEnv
  exact axiom_valid_sig M.modules emptyTheoryInterp .holInfinity M.tyVal M.fvarVal

-- ============================================================================
-- Signature-parameterized soundness (`sig_hol_core_sound`) and base soundness
-- ============================================================================

/-- Soundness of the signature-parameterized HOL-W deductive system `SigDerivable`. -/
theorem sig_hol_core_sound {env : ModuleEnv} {sig : TheorySig} {Γ : List HolTerm} {φ : HolTerm}
    (hd : SigDerivable env sig Γ φ) :
    SigValid env sig Γ φ := by
  intro M
  induction hd with
  | refl ht =>
    intro ρ ν _
    refine ⟨typeOfSig?_mkEq ht ht, ?_⟩
    rw [evalTypedSig_mkEq ht ht]
    exact decideCl_eq_true.mpr rfl
  | trans d1 d2 ih1 ih2 =>
    intro ρ ν hSat
    rcases ih1 ρ ν (fun h hm => hSat h (List.mem_append_left _ hm)) with ⟨ht1, hv1⟩
    rcases ih2 ρ ν (fun h hm => hSat h (List.mem_append_right _ hm)) with ⟨ht2, hv2⟩
    have ⟨hl, hm1⟩ := typeOfSig?_mkEq_inv ht1
    have ⟨hm2, hr⟩ := typeOfSig?_mkEq_inv ht2
    rw [evalTypedSig_mkEq hl hm1, decideCl_eq_true] at hv1
    rw [evalTypedSig_mkEq hm2 hr, decideCl_eq_true] at hv2
    refine ⟨typeOfSig?_mkEq hl hr, ?_⟩
    rw [evalTypedSig_mkEq hl hr, decideCl_eq_true]
    exact hv1.trans hv2
  | @mkComb _ _ α β f g x y d1 d2 ih1 ih2 =>
    intro ρ ν hSat
    rcases ih1 ρ ν (fun h hm => hSat h (List.mem_append_left _ hm)) with ⟨ht1, hv1⟩
    rcases ih2 ρ ν (fun h hm => hSat h (List.mem_append_right _ hm)) with ⟨ht2, hv2⟩
    have ⟨hf, hg⟩ := typeOfSig?_mkEq_inv ht1
    have ⟨hx, hy⟩ := typeOfSig?_mkEq_inv ht2
    rw [evalTypedSig_mkEq hf hg, decideCl_eq_true] at hv1
    rw [evalTypedSig_mkEq hx hy, decideCl_eq_true] at hv2
    have hfx : typeOfSig? sig [] (.app f x) = some β := by simp [typeOfSig?, hf, hx]
    have hgy : typeOfSig? sig [] (.app g y) = some β := by simp [typeOfSig?, hg, hy]
    refine ⟨typeOfSig?_mkEq hfx hgy, ?_⟩
    rw [evalTypedSig_mkEq hfx hgy, decideCl_eq_true]
    rw [evalTypedSig_app hf hx, evalTypedSig_app hg hy, hv1, hv2]
  | @abs Γ x domTy τ l r hDom d hFresh ih =>
    intro ρ ν hSat
    have ⟨_, hEqTy⟩ := sigDerivable_wellTyped d
    have ⟨hl, hr⟩ := typeOfSig?_mkEq_inv hEqTy
    have hl' : typeOfSig? sig [domTy] (abstractFVar x domTy 0 l) = some τ := by
      simpa using typeOfSig?_abstractFVar sig x domTy l [] τ hl
    have hr' : typeOfSig? sig [domTy] (abstractFVar x domTy 0 r) = some τ := by
      simpa using typeOfSig?_abstractFVar sig x domTy r [] τ hr
    have hAbsL : typeOfSig? sig [] (.abs domTy (abstractFVar x domTy 0 l)) = some (.arr domTy τ) := by
      simp [typeOfSig?, hDom, hl']
    have hAbsR : typeOfSig? sig [] (.abs domTy (abstractFVar x domTy 0 r)) = some (.arr domTy τ) := by
      simp [typeOfSig?, hDom, hr']
    refine ⟨typeOfSig?_mkEq hAbsL hAbsR, ?_⟩
    rw [evalTypedSig_mkEq hAbsL hAbsR, decideCl_eq_true]
    rw [evalTypedSig_abs hl', evalTypedSig_abs hr']
    funext v
    have hSat' : ∀ h ∈ Γ, InterpSatisfiesAt env M.interp ρ (updateFVar ν x domTy v) h := by
      intro h hm
      rcases hSat h hm with ⟨ht, hv⟩
      refine ⟨ht, ?_⟩
      rw [evalTypedSig_updateFVar_unused env M.interp ρ ν x domTy v h [] .nil .bool ht (hFresh h hm)]
      exact hv
    rcases ih ρ (updateFVar ν x domTy v) hSat' with ⟨_, hvEq⟩
    rw [evalTypedSig_mkEq hl hr, decideCl_eq_true] at hvEq
    have hLval := evalTypedSig_abstractFVar env M.interp ρ ν x domTy v l [] .nil τ hl hl'
    have hRval := evalTypedSig_abstractFVar env M.interp ρ ν x domTy v r [] .nil τ hr hr'
    exact hLval.trans (hvEq.trans hRval.symm)
  | @beta domTy codTy body arg habs harg =>
    intro ρ ν _
    have ⟨cod', hArrEq, hDom, hBody0⟩ := typeOfSig?_abs_inv habs
    injection hArrEq with _ hCodEq
    subst hCodEq
    have hL : typeOfSig? sig [] (.app (.abs domTy body) arg) = some codTy := by
      simp [typeOfSig?, hDom, hBody0, harg]
    have hR : typeOfSig? sig [] (instantiateBVar 0 arg body) = some codTy := by
      simpa using typeOfSig?_instantiateBVar sig domTy arg harg body [] codTy (by simpa using hBody0)
    refine ⟨typeOfSig?_mkEq hL hR, ?_⟩
    rw [evalTypedSig_mkEq hL hR, decideCl_eq_true]
    rw [evalTypedSig_app habs harg, evalTypedSig_abs hBody0]
    exact (evalTypedSig_instantiateBVar env M.interp ρ ν domTy arg harg body [] .nil codTy hBody0 hR).symm
  | assume _ =>
    intro ρ ν hSat
    exact hSat _ (List.mem_cons_self ..)
  | eqMp d1 d2 ih1 ih2 =>
    intro ρ ν hSat
    rcases ih1 ρ ν (fun h hm => hSat h (List.mem_append_left _ hm)) with ⟨htEq, hvEq⟩
    rcases ih2 ρ ν (fun h hm => hSat h (List.mem_append_right _ hm)) with ⟨htP, hvP⟩
    have ⟨htP', htQ⟩ := typeOfSig?_mkEq_inv htEq
    rw [evalTypedSig_mkEq htP' htQ, decideCl_eq_true] at hvEq
    refine ⟨htQ, ?_⟩
    rw [← hvEq]
    exact hvP
  | @deductAntisym Γ₁ Γ₂ p q d1 d2 ih1 ih2 =>
    intro ρ ν hSat
    have ⟨_, htp⟩ := sigDerivable_wellTyped d1
    have ⟨_, htq⟩ := sigDerivable_wellTyped d2
    refine ⟨typeOfSig?_mkEq htp htq, ?_⟩
    rw [evalTypedSig_mkEq htp htq, decideCl_eq_true]
    cases hvp : evalTypedSig env M.interp ρ ν p [] .nil .bool htp <;>
    cases hvq : evalTypedSig env M.interp ρ ν q [] .nil .bool htq
    · rfl
    · exfalso
      have hSat1 : ∀ h ∈ Γ₁, InterpSatisfiesAt env M.interp ρ ν h := by
        intro h hm
        by_cases hEq : h = q
        · subst hEq; exact ⟨htq, hvq⟩
        · apply hSat h
          apply List.mem_append_left
          exact List.mem_filter.mpr ⟨hm, bne_iff_ne.mpr hEq⟩
      rcases ih1 ρ ν hSat1 with ⟨_, hpTrue⟩
      rw [hvp] at hpTrue
      cases hpTrue
    · exfalso
      have hSat2 : ∀ h ∈ Γ₂, InterpSatisfiesAt env M.interp ρ ν h := by
        intro h hm
        by_cases hEq : h = p
        · subst hEq; exact ⟨htp, hvp⟩
        · apply hSat h
          apply List.mem_append_right
          exact List.mem_filter.mpr ⟨hm, bne_iff_ne.mpr hEq⟩
      rcases ih2 ρ ν hSat2 with ⟨_, hqTrue⟩
      rw [hvq] at hqTrue
      cases hqTrue
    · rfl
  | @instType Γ φ σ hσ d ih =>
    intro ρ ν hSat
    have ⟨hΓTy, hφTy⟩ := sigDerivable_wellTyped d
    let σfn := lookupTySubst σ
    have hσfn : ∀ v, typeValid sig (σfn v) = true := typeValid_lookupTySubst sig σ hσ
    let ρ' := substTyVal M.interp.tyOps ρ σfn
    let ν' := substFVarEnv M.interp.tyOps ρ σfn ν
    have hSat' : ∀ h ∈ Γ, InterpSatisfiesAt env M.interp ρ' ν' h := by
      intro h hm
      have hTy := hΓTy h hm
      have hTy' : typeOfSig? sig [] (substTypeTerm σfn h) = some .bool := by
        simpa [substType] using typeOfSig?_substType sig σfn hσfn h [] .bool hTy
      rcases hSat (substTypeTerm σfn h) (List.mem_map.mpr ⟨h, hm, rfl⟩) with ⟨_, hv⟩
      refine ⟨hTy, ?_⟩
      have hHeq := evalTypedSig_substType env M.interp ρ σfn hσfn ν h [] .nil .bool hTy hTy'
      exact (eq_of_heq hHeq).symm.trans hv
    rcases ih ρ' ν' hSat' with ⟨_, hφTrue⟩
    have hφTy' : typeOfSig? sig [] (substTypeTerm σfn φ) = some .bool := by
      simpa [substType] using typeOfSig?_substType sig σfn hσfn φ [] .bool hφTy
    refine ⟨hφTy', ?_⟩
    have hHeq := evalTypedSig_substType env M.interp ρ σfn hσfn ν φ [] .nil .bool hφTy hφTy'
    exact (eq_of_heq hHeq).trans hφTrue
  | @instTerm Γ φ θ hθ d ih =>
    intro ρ ν hSat
    have ⟨hΓTy, hφTy⟩ := sigDerivable_wellTyped d
    let ν' := substTermEnv env M.interp ρ ν θ hθ
    have hSat' : ∀ h ∈ Γ, InterpSatisfiesAt env M.interp ρ ν' h := by
      intro h hm
      have hTy := hΓTy h hm
      have hTy' := typeOfSig?_substFVars sig θ hθ h [] .bool hTy
      rcases hSat (substFVars θ h) (List.mem_map.mpr ⟨h, hm, rfl⟩) with ⟨_, hv⟩
      refine ⟨hTy, ?_⟩
      rw [← evalTypedSig_substFVars env M.interp ρ ν θ hθ h [] .nil .bool hTy hTy']
      exact hv
    rcases ih ρ ν' hSat' with ⟨_, hφTrue⟩
    have hφTy' := typeOfSig?_substFVars sig θ hθ φ [] .bool hφTy
    refine ⟨hφTy', ?_⟩
    rw [evalTypedSig_substFVars env M.interp ρ ν θ hθ φ [] .nil .bool hφTy hφTy']
    exact hφTrue
  | axiom_ kind =>
    intro ρ ν _
    exact axiom_valid_sig env M.interp kind ρ ν
  | defAxiom hMem _ =>
    intro ρ ν _
    exact M.axiomsValid _ hMem ρ ν (fun _ hm => by cases hm)
  | wasmEval h bs mod inp fuel hReg hDec =>
    intro ρ ν _
    have hh : typeOfSig? sig [] (.hashLit h) = some .hash := rfl
    have hi : typeOfSig? sig [] (.bytesLit inp) = some .bytes := rfl
    have hf : typeOfSig? sig [] (.u64Lit fuel) = some .u64 := rfl
    have hL : typeOfSig? sig [] (mkEvalWasm (.hashLit h) (.bytesLit inp) (.u64Lit fuel)) = some .outcome := by
      simp [mkEvalWasm, typeOfSig?, constTypeSig?]
    have hR : typeOfSig? sig [] (.outcomeLit (evalNarrowBytes mod inp fuel.toNat).outcome) = some .outcome := rfl
    refine ⟨typeOfSig?_mkEq hL hR, ?_⟩
    rw [evalTypedSig_mkEq hL hR, decideCl_eq_true, evalTypedSig_mkEvalWasm hh hi hf]
    have hRefl := (wasm_eval_reflection_sound bs inp fuel.toNat).2 mod hDec
    rcases hRefl with ⟨res, _, _, _, _, _⟩
    simp only [evalTypedSig, semEvalWasm, hReg, hDec]

/-- Standard empty-signature theory model for any module registry `env`. -/
def emptyTheoryModel (env : ModuleEnv) : TheoryModel env TheorySig.empty where
  interp := emptyTheoryInterp
  axiomsValid := fun _ hm => by cases hm

/-- Soundness of the formalized HOL-W core: every theorem derivable using the 10 HOL Light
rules, foundational axioms (`HolEta`, `HolChoice`, `HolInfinity`, `WasmAxiomKind`), and
`WasmEval` reflection is semantically valid in every standard model agreeing with `env`. -/
theorem hol_core_sound {env : ModuleEnv} {Γ : List HolTerm} {φ : HolTerm}
    (hd : Derivable env Γ φ) :
    Valid env Γ φ := by
  intro M hEnv hSat
  subst hEnv
  exact sig_hol_core_sound hd.toSig (emptyTheoryModel M.modules) M.tyVal M.fvarVal hSat

/-- Default standard model for any module registry `env`. -/
noncomputable def defaultModel (env : ModuleEnv) : Model where
  modules := env
  tyVal := fun _ => ⟨Bool, ⟨false⟩⟩
  fvarVal := defaultFVarEnv defaultTyOpInterp (fun _ => ⟨Bool, ⟨false⟩⟩)

/-- Consistency of the formalized HOL-W core: `mkFalse` is not derivable from empty hypotheses
in any module registry `env`. -/
theorem no_false_derivable (env : ModuleEnv) : ¬ Derivable env [] mkFalse := by
  intro hDer
  have hValid := hol_core_sound hDer
  rcases hValid (defaultModel env) rfl (fun _ hm => by cases hm) with ⟨hTy, hTrue⟩
  have hF := evalTypedSig_mkFalse (sig := TheorySig.empty) (env := (defaultModel env).modules)
    (I := emptyTheoryInterp) (ρ := (defaultModel env).tyVal) (ν := (defaultModel env).fvarVal)
    (bctx := []) (β := .nil) (h := hTy)
  rw [hF] at hTrue
  cases hTrue

-- ============================================================================
-- Model agreement, irrelevance, and DefConst / DefType conservativity
-- ============================================================================

/-- Pointwise heterogeneous equality of two bound-variable environments over the same context. -/
inductive BEnvHEq {tyOps₁ tyOps₂ : TyOpInterp} {ρ₁ ρ₂ : Nat → SemDom} :
    ∀ {bctx : List HolType}, BEnv tyOps₁ ρ₁ bctx → BEnv tyOps₂ ρ₂ bctx → Prop
  | nil : BEnvHEq .nil .nil
  | cons {τ : HolType} {bctx : List HolType}
      {v₁ : interpTypeSig tyOps₁ ρ₁ τ} {v₂ : interpTypeSig tyOps₂ ρ₂ τ}
      {β₁ : BEnv tyOps₁ ρ₁ bctx} {β₂ : BEnv tyOps₂ ρ₂ bctx} :
      v₁ ≍ v₂ → BEnvHEq β₁ β₂ → BEnvHEq (.cons v₁ β₁) (.cons v₂ β₂)

private theorem BEnvHEq.get {tyOps₁ tyOps₂ : TyOpInterp} {ρ₁ ρ₂ : Nat → SemDom} :
    ∀ {bctx : List HolType} {β₁ : BEnv tyOps₁ ρ₁ bctx} {β₂ : BEnv tyOps₂ ρ₂ bctx},
      BEnvHEq β₁ β₂ →
      ∀ (i : Nat) {τ : HolType} (h : bctx[i]? = some τ),
        β₁.get i h ≍ β₂.get i h
  | [], _, _, .nil, _, _, h => by simp at h
  | _ :: _, _, _, .cons hv _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact hv
  | _ :: _, _, _, .cons _ hrest, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    exact hrest.get i h

/-- Agreement between an interpretation of `sig` and an interpretation of an extended signature `sig'`. -/
structure InterpAgreesOn (sig : TheorySig) (I : TheoryInterp sig)
    (sig' : TheorySig) (I' : TheoryInterp sig') : Prop where
  ext : SigExtends sig sig'
  tyOpsAgree : ∀ id a, sig.typeArity? id = some a → ∀ doms, I'.tyOps id doms = I.tyOps id doms
  constsAgree : ∀ id d (h : sig.constDecl? id = some d) (h' : sig'.constDecl? id = some d),
    typeValid sig d.ty = true →
    ∀ (doms : List SemDom) (hlen : doms.length = d.tyArity),
      I'.constVal id d h' doms hlen ≍ I.constVal id d h doms hlen

mutual
  theorem interpTypeDom_agree {sig sig' : TheorySig} {I : TheoryInterp sig} {I' : TheoryInterp sig'}
      (hAgree : InterpAgreesOn sig I sig' I') (ρ : Nat → SemDom) :
      ∀ (τ : HolType), typeValid sig τ = true →
        interpTypeDom I'.tyOps ρ τ = interpTypeDom I.tyOps ρ τ
    | .var _, _ | .bool, _ | .bytes, _ | .hash, _ | .u64, _ | .outcome, _ | .u32, _ | .ind, _ => rfl
    | .arr a b, h => by
      simp only [typeValid, Bool.and_eq_true] at h
      apply SemDom.ext
      change ((interpTypeDom I'.tyOps ρ a).ty → (interpTypeDom I'.tyOps ρ b).ty) =
             ((interpTypeDom I.tyOps ρ a).ty → (interpTypeDom I.tyOps ρ b).ty)
      rw [congrArg SemDom.ty (interpTypeDom_agree hAgree ρ a h.1),
          congrArg SemDom.ty (interpTypeDom_agree hAgree ρ b h.2)]
    | .user id args, h => by
      simp only [typeValid] at h
      cases hAr : sig.typeArity? id with
      | none => rw [hAr] at h; cases h
      | some ar =>
        rw [hAr] at h
        simp only [Bool.and_eq_true] at h
        simp only [interpTypeDom]
        rw [interpTypeDomList_agree hAgree ρ args h.2]
        exact hAgree.tyOpsAgree id ar hAr _

  theorem interpTypeDomList_agree {sig sig' : TheorySig} {I : TheoryInterp sig} {I' : TheoryInterp sig'}
      (hAgree : InterpAgreesOn sig I sig' I') (ρ : Nat → SemDom) :
      ∀ (ts : List HolType), typeValidList sig ts = true →
        interpTypeDomList I'.tyOps ρ ts = interpTypeDomList I.tyOps ρ ts
    | [], _ => rfl
    | t :: ts, h => by
      simp only [typeValidList, Bool.and_eq_true] at h
      simp only [interpTypeDomList]
      rw [interpTypeDom_agree hAgree ρ t h.1, interpTypeDomList_agree hAgree ρ ts h.2]
end

theorem evalTypedSig_agree {sig sig' : TheorySig} {env : ModuleEnv}
    {I : TheoryInterp sig} {I' : TheoryInterp sig'}
    (hAgree : InterpAgreesOn sig I sig' I') (ρ : Nat → SemDom)
    {ν : FVarEnv I.tyOps ρ} {ν' : FVarEnv I'.tyOps ρ}
    (hν : ∀ id ty, typeValid sig ty = true → ν' id ty ≍ ν id ty) :
    ∀ (t : HolTerm) (bctx : List HolType)
      (β : BEnv I.tyOps ρ bctx) (β' : BEnv I'.tyOps ρ bctx),
      BEnvHEq β' β →
      ∀ (τ : HolType) (h : typeOfSig? sig bctx t = some τ) (h' : typeOfSig? sig' bctx t = some τ),
        evalTypedSig env I' ρ ν' t bctx β' τ h' ≍ evalTypedSig env I ρ ν t bctx β τ h
  | .bvar i ty, bctx, β, β', hβ, τ, h, h' => by
    have ⟨hGet, hEq, _⟩ := typeOfSig?_bvar_inv h
    subst hEq
    rw [evalTypedSig_bvar hGet, evalTypedSig_bvar hGet]
    exact hβ.get i hGet
  | .fvar id ty, _, _, _, _, τ, h, h' => by
    have ⟨hEq, hv⟩ := typeOfSig?_fvar_inv h
    subst hEq
    rw [evalTypedSig_fvar, evalTypedSig_fvar]
    exact hν id ty hv
  | .const c args, bctx, β, β', _, τ, h, h' => by
    cases c with
    | eq =>
      cases args with
      | cons α rest =>
        cases rest with
        | nil =>
          have hv : typeValid sig α = true := by
            simp only [typeOfSig?, constTypeSig?] at h
            split at h
            · assumption
            · cases h
          have hEq : HolType.arr α (.arr α .bool) = τ := by
            simp [typeOfSig?, constTypeSig?, hv] at h; exact h
          subst hEq
          rw [evalTypedSig_const_eq, evalTypedSig_const_eq]
          exact heq_decideEq (congrArg SemDom.ty (interpTypeDom_agree hAgree ρ α hv))
        | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
      | nil => simp [typeOfSig?, constTypeSig?] at h
    | choice =>
      cases args with
      | cons α rest =>
        cases rest with
        | nil =>
          have hv : typeValid sig α = true := by
            simp only [typeOfSig?, constTypeSig?] at h
            split at h
            · assumption
            · cases h
          have hEq : HolType.arr (.arr α .bool) α = τ := by
            simp [typeOfSig?, constTypeSig?, hv] at h; exact h
          subst hEq
          rw [evalTypedSig_const_choice, evalTypedSig_const_choice]
          exact heq_holChoice (congrArg SemDom.ty (interpTypeDom_agree hAgree ρ α hv)) _ _
        | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
      | nil => simp [typeOfSig?, constTypeSig?] at h
    | evalWasm =>
      cases args with
      | nil => have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
      | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
    | wasmDecodeOk =>
      cases args with
      | nil => have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
      | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
    | wasmStep =>
      cases args with
      | nil => have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
      | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
    | wasmIsOk =>
      cases args with
      | nil => have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
      | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
    | user id =>
      have hOrig := h
      simp only [typeOfSig?, constTypeSig?] at h
      cases hDecl : sig.constDecl? id with
      | none => rw [hDecl] at h; cases h
      | some d =>
        simp only [hDecl] at h
        have hDecl' := hAgree.ext.constsPreserved id d hDecl
        split at h
        · rename_i hCond
          have hLen : args.length = d.tyArity := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond; exact hCond.1.1.1
          have hDTyValid : typeValid sig d.ty = true := by
            simp only [Bool.and_eq_true] at hCond; exact hCond.1.2
          have hArgsValid : typeValidList sig args = true := by
            simp only [Bool.and_eq_true] at hCond; exact hCond.2
          have hDomEq : interpTypeDomList I'.tyOps ρ args = interpTypeDomList I.tyOps ρ args :=
            interpTypeDomList_agree hAgree ρ args hArgsValid
          have h1 := evalTypedSig_const_user (env := env) (I := I') (ρ := ρ) (ν := ν') (β := β') hDecl' hLen h'
          have h2 := evalTypedSig_const_user (env := env) (I := I) (ρ := ρ) (ν := ν) (β := β) hDecl hLen hOrig
          have hDomLen : (interpTypeDomList I.tyOps ρ args).length = d.tyArity := by
            rw [interpTypeDomList_length, hLen]
          have h3 := heq_constVal_congr I' id d hDecl' hDomEq (by rw [hDomEq]; exact hDomLen) hDomLen
          have h4 := hAgree.constsAgree id d hDecl hDecl' hDTyValid (interpTypeDomList I.tyOps ρ args) hDomLen
          exact h1.trans (h3.trans (h4.trans h2.symm))
        · cases h
  | .app f a, bctx, β, β', hβ, τ, h, h' => by
    have ⟨dom, hf, ha⟩ := typeOfSig?_app_inv h
    have hf' := typeOfSig?_mono hAgree.ext f bctx (.arr dom τ) hf
    have ha' := typeOfSig?_mono hAgree.ext a bctx dom ha
    have hDomValid := typeOfSig?_typeValid ha
    have hCodValid := typeOfSig?_typeValid h
    rw [evalTypedSig_app hf' ha', evalTypedSig_app hf ha]
    exact heq_app
      (congrArg SemDom.ty (interpTypeDom_agree hAgree ρ dom hDomValid))
      (congrArg SemDom.ty (interpTypeDom_agree hAgree ρ τ hCodValid))
      (evalTypedSig_agree hAgree ρ hν f bctx β β' hβ (.arr dom τ) hf hf')
      (evalTypedSig_agree hAgree ρ hν a bctx β β' hβ dom ha ha')
  | .abs domTy body, bctx, β, β', hβ, τ, h, h' => by
    have ⟨codTy, hτ, hDomValid, hb⟩ := typeOfSig?_abs_inv h
    subst hτ
    have hb' := typeOfSig?_mono hAgree.ext body (domTy :: bctx) codTy hb
    have hCodValid := typeOfSig?_typeValid hb
    rw [evalTypedSig_abs hb', evalTypedSig_abs hb]
    refine heq_fun
      (congrArg SemDom.ty (interpTypeDom_agree hAgree ρ domTy hDomValid))
      (congrArg SemDom.ty (interpTypeDom_agree hAgree ρ codTy hCodValid)) _ _ ?_
    intro x1 x2 hx
    exact evalTypedSig_agree hAgree ρ hν body (domTy :: bctx) (.cons x2 β) (.cons x1 β')
      (.cons hx hβ) codTy hb hb'
  | .hashLit _, _, _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
  | .bytesLit _, _, _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
  | .u32Lit _, _, _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
  | .u64Lit _, _, _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
  | .outcomeLit _, _, _, _, _, _, h, _ => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl

noncomputable def liftFVarEnv {sig sig' : TheorySig} {I : TheoryInterp sig} {I' : TheoryInterp sig'}
    (hAgree : InterpAgreesOn sig I sig' I') (ρ : Nat → SemDom) (ν : FVarEnv I.tyOps ρ) :
    FVarEnv I'.tyOps ρ :=
  fun id ty =>
    if h : typeValid sig ty = true then
      cast (congrArg SemDom.ty (interpTypeDom_agree hAgree ρ ty h)).symm (ν id ty)
    else
      Classical.choice (interpTypeSig_nonempty I'.tyOps ρ ty)

noncomputable def restrictFVarEnv {sig sig' : TheorySig} {I : TheoryInterp sig} {I' : TheoryInterp sig'}
    (hAgree : InterpAgreesOn sig I sig' I') (ρ : Nat → SemDom) (ν' : FVarEnv I'.tyOps ρ) :
    FVarEnv I.tyOps ρ :=
  fun id ty =>
    if h : typeValid sig ty = true then
      cast (congrArg SemDom.ty (interpTypeDom_agree hAgree ρ ty h)) (ν' id ty)
    else
      Classical.choice (interpTypeSig_nonempty I.tyOps ρ ty)

/-- Formulas in the old signature `sig` have identical truth values in `I` and any agreeing extension `I'`. -/
theorem interpValidSeq_agree_iff {sig sig' : TheorySig} {env : ModuleEnv}
    {I : TheoryInterp sig} {I' : TheoryInterp sig'}
    (hAgree : InterpAgreesOn sig I sig' I')
    {Γ : List HolTerm} {φ : HolTerm}
    (hΓ : ∀ h ∈ Γ, typeOfSig? sig [] h = some .bool)
    (hφ : typeOfSig? sig [] φ = some .bool) :
    InterpValidSeq env I' Γ φ ↔ InterpValidSeq env I Γ φ := by
  constructor
  · intro hVal' ρ ν hSat
    let ν' := liftFVarEnv hAgree ρ ν
    have hν : ∀ id ty, typeValid sig ty = true → ν' id ty ≍ ν id ty := by
      intro id ty hv
      simp only [ν', liftFVarEnv, hv, ↓reduceDIte]
      exact cast_heq _ _
    have hSat' : ∀ h ∈ Γ, InterpSatisfiesAt env I' ρ ν' h := by
      intro h hm
      rcases hSat h hm with ⟨ht, hv⟩
      have ht' := typeOfSig?_mono hAgree.ext h [] .bool ht
      refine ⟨ht', ?_⟩
      have hHeq := evalTypedSig_agree (env := env) hAgree ρ hν h [] .nil .nil .nil .bool ht ht'
      exact (eq_of_heq hHeq).trans hv
    rcases hVal' ρ ν' hSat' with ⟨hφ', hv'⟩
    refine ⟨hφ, ?_⟩
    have hHeq := evalTypedSig_agree (env := env) hAgree ρ hν φ [] .nil .nil .nil .bool hφ hφ'
    exact (eq_of_heq hHeq).symm.trans hv'
  · intro hVal ρ ν' hSat'
    let ν := restrictFVarEnv hAgree ρ ν'
    have hν : ∀ id ty, typeValid sig ty = true → ν' id ty ≍ ν id ty := by
      intro id ty hv
      simp only [ν, restrictFVarEnv, hv, ↓reduceDIte]
      exact (cast_heq _ _).symm
    have hSat : ∀ h ∈ Γ, InterpSatisfiesAt env I ρ ν h := by
      intro h hm
      have ht := hΓ h hm
      rcases hSat' h hm with ⟨ht', hv'⟩
      refine ⟨ht, ?_⟩
      have hHeq := evalTypedSig_agree (env := env) hAgree ρ hν h [] .nil .nil .nil .bool ht ht'
      exact (eq_of_heq hHeq).symm.trans hv'
    rcases hVal ρ ν hSat with ⟨_, hv⟩
    have hφ' := typeOfSig?_mono hAgree.ext φ [] .bool hφ
    refine ⟨hφ', ?_⟩
    have hHeq := evalTypedSig_agree (env := env) hAgree ρ hν φ [] .nil .nil .nil .bool hφ hφ'
    exact (eq_of_heq hHeq).trans hv

-- Type-variable and free-variable irrelevance for closed definitional RHS / predicates

mutual
  theorem interpTypeDom_tyVal_agree (tyOps : TyOpInterp) (k : Nat)
      {ρ₁ ρ₂ : Nat → SemDom} (hρ : ∀ v, v < k → ρ₁ v = ρ₂ v) :
      ∀ (τ : HolType), tyVarsUnder k τ = true →
        interpTypeDom tyOps ρ₁ τ = interpTypeDom tyOps ρ₂ τ
    | .var v, h => by
      simp only [tyVarsUnder, decide_eq_true_eq] at h
      exact hρ v h
    | .bool, _ | .bytes, _ | .hash, _ | .u64, _ | .outcome, _ | .u32, _ | .ind, _ => rfl
    | .arr a b, h => by
      simp only [tyVarsUnder, Bool.and_eq_true] at h
      apply SemDom.ext
      change ((interpTypeDom tyOps ρ₁ a).ty → (interpTypeDom tyOps ρ₁ b).ty) =
             ((interpTypeDom tyOps ρ₂ a).ty → (interpTypeDom tyOps ρ₂ b).ty)
      rw [congrArg SemDom.ty (interpTypeDom_tyVal_agree tyOps k hρ a h.1),
          congrArg SemDom.ty (interpTypeDom_tyVal_agree tyOps k hρ b h.2)]
    | .user id args, h => by
      simp only [tyVarsUnder] at h
      simp only [interpTypeDom]
      exact congrArg (tyOps id) (interpTypeDomList_tyVal_agree tyOps k hρ args h)

  theorem interpTypeDomList_tyVal_agree (tyOps : TyOpInterp) (k : Nat)
      {ρ₁ ρ₂ : Nat → SemDom} (hρ : ∀ v, v < k → ρ₁ v = ρ₂ v) :
      ∀ (ts : List HolType), tyVarsUnderList k ts = true →
        interpTypeDomList tyOps ρ₁ ts = interpTypeDomList tyOps ρ₂ ts
    | [], _ => rfl
    | t :: ts, h => by
      simp only [tyVarsUnderList, Bool.and_eq_true] at h
      simp only [interpTypeDomList]
      rw [interpTypeDom_tyVal_agree tyOps k hρ t h.1, interpTypeDomList_tyVal_agree tyOps k hρ ts h.2]
end

mutual
  theorem tyVarsUnder_substType (k : Nat) (σ : Nat → HolType) (m : Nat)
      (hσ : ∀ v, v < m → tyVarsUnder k (σ v) = true) :
      ∀ (τ : HolType), tyVarsUnder m τ = true → tyVarsUnder k (substType σ τ) = true
    | .var v, h => by
      simp only [tyVarsUnder, decide_eq_true_eq] at h
      exact hσ v h
    | .bool, _ | .bytes, _ | .hash, _ | .u64, _ | .outcome, _ | .u32, _ | .ind, _ => rfl
    | .arr a b, h => by
      simp only [substType, tyVarsUnder, Bool.and_eq_true] at h ⊢
      exact ⟨tyVarsUnder_substType k σ m hσ a h.1, tyVarsUnder_substType k σ m hσ b h.2⟩
    | .user id args, h => by
      simp only [tyVarsUnder, substType] at h ⊢
      exact tyVarsUnderList_substType k σ m hσ args h

  theorem tyVarsUnderList_substType (k : Nat) (σ : Nat → HolType) (m : Nat)
      (hσ : ∀ v, v < m → tyVarsUnder k (σ v) = true) :
      ∀ (ts : List HolType), tyVarsUnderList m ts = true → tyVarsUnderList k (substTypeList σ ts) = true
    | [], _ => rfl
    | t :: ts, h => by
      simp only [tyVarsUnderList, Bool.and_eq_true, substTypeList] at h ⊢
      exact ⟨tyVarsUnder_substType k σ m hσ t h.1, tyVarsUnderList_substType k σ m hσ ts h.2⟩
end

theorem typeOfSig?_tyVarsUnder {sig : TheorySig} (k : Nat) :
    ∀ {bctx : List HolType} {t : HolTerm} {τ : HolType},
      tyVarsUnderTerm k t = true →
      typeOfSig? sig bctx t = some τ →
      tyVarsUnder k τ = true
  | bctx, .bvar i ty, τ, ht, h => by
    have ⟨_, hEq, _⟩ := typeOfSig?_bvar_inv h
    subst hEq; exact ht
  | _, .fvar _ ty, τ, ht, h => by
    have ⟨hEq, _⟩ := typeOfSig?_fvar_inv h
    subst hEq; exact ht
  | _, .const c args, τ, ht, h => by
    cases c with
    | eq =>
      cases args with
      | cons α rest =>
        cases rest with
        | nil =>
          simp only [tyVarsUnderTerm, tyVarsUnderList, Bool.and_true] at ht
          simp only [typeOfSig?, constTypeSig?] at h
          split at h
          · injection h with hτ; subst hτ; simp [tyVarsUnder, ht]
          · cases h
        | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
      | nil => simp [typeOfSig?, constTypeSig?] at h
    | choice =>
      cases args with
      | cons α rest =>
        cases rest with
        | nil =>
          simp only [tyVarsUnderTerm, tyVarsUnderList, Bool.and_true] at ht
          simp only [typeOfSig?, constTypeSig?] at h
          split at h
          · injection h with hτ; subst hτ; simp [tyVarsUnder, ht]
          · cases h
        | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
      | nil => simp [typeOfSig?, constTypeSig?] at h
    | evalWasm | wasmDecodeOk | wasmStep | wasmIsOk =>
      cases args with
      | nil => injection h with hτ; subst hτ; rfl
      | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
    | user id =>
      simp only [tyVarsUnderTerm] at ht
      simp only [typeOfSig?, constTypeSig?] at h
      cases hDecl : sig.constDecl? id with
      | none => rw [hDecl] at h; cases h
      | some d =>
        simp only [hDecl] at h
        split at h
        · rename_i hCond
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          injection h with hτ; subst hτ
          apply tyVarsUnder_substType k (listTySubst args) d.tyArity _ d.ty hCond.1.1.2
          intro v hv
          unfold listTySubst
          have hv' : v < args.length := hCond.1.1.1.symm ▸ hv
          cases hGet : args[v]? with
          | none =>
            have hGe := List.getElem?_eq_none_iff.mp hGet
            omega
          | some a =>
            have hMem := List.mem_of_getElem? hGet
            rw [tyVarsUnderList_eq_all, List.all_eq_true] at ht
            exact ht a hMem
        · cases h
  | bctx, .app f a, τ, ht, h => by
    simp only [tyVarsUnderTerm, Bool.and_eq_true] at ht
    have ⟨dom, hf, _⟩ := typeOfSig?_app_inv h
    have hfv := typeOfSig?_tyVarsUnder k ht.1 hf
    simp only [tyVarsUnder, Bool.and_eq_true] at hfv
    exact hfv.2
  | bctx, .abs domTy body, τ, ht, h => by
    simp only [tyVarsUnderTerm, Bool.and_eq_true] at ht
    have ⟨codTy, hτ, _, hb⟩ := typeOfSig?_abs_inv h
    subst hτ
    simp only [tyVarsUnder, Bool.and_eq_true]
    exact ⟨ht.1, typeOfSig?_tyVarsUnder k ht.2 hb⟩
  | _, .hashLit _, _, _, h | _, .bytesLit _, _, _, h | _, .u32Lit _, _, _, h
  | _, .u64Lit _, _, _, h | _, .outcomeLit _, _, _, h => by
    injection h with hτ; subst hτ; rfl

/-- Closed terms (no FVars, tyvars `< k`) evaluate identically under any `ρ₁, ρ₂` agreeing below `k`. -/
theorem evalTypedSig_closed_tyVal_agree {sig : TheorySig} (env : ModuleEnv) (I : TheoryInterp sig)
    (k : Nat) {ρ₁ ρ₂ : Nat → SemDom} (hρ : ∀ v, v < k → ρ₁ v = ρ₂ v)
    (ν₁ : FVarEnv I.tyOps ρ₁) (ν₂ : FVarEnv I.tyOps ρ₂) :
    ∀ (t : HolTerm) (bctx : List HolType)
      (β₁ : BEnv I.tyOps ρ₁ bctx) (β₂ : BEnv I.tyOps ρ₂ bctx),
      BEnvHEq β₁ β₂ →
      hasFVar t = false →
      tyVarsUnderTerm k t = true →
      ∀ (τ : HolType) (h : typeOfSig? sig bctx t = some τ),
        evalTypedSig env I ρ₁ ν₁ t bctx β₁ τ h ≍ evalTypedSig env I ρ₂ ν₂ t bctx β₂ τ h
  | .bvar i ty, bctx, β₁, β₂, hβ, _, _, τ, h => by
    have ⟨hGet, hEq, _⟩ := typeOfSig?_bvar_inv h
    subst hEq
    rw [evalTypedSig_bvar hGet, evalTypedSig_bvar hGet]
    exact hβ.get i hGet
  | .fvar _ _, _, _, _, _, hClosed, _, _, _ => by simp [hasFVar] at hClosed
  | .const c args, bctx, β₁, β₂, _, _, hTyV, τ, h => by
    cases c with
    | eq =>
      cases args with
      | cons α rest =>
        cases rest with
        | nil =>
          simp only [tyVarsUnderTerm, tyVarsUnderList, Bool.and_true] at hTyV
          have hv : typeValid sig α = true := by
            simp only [typeOfSig?, constTypeSig?] at h
            split at h
            · assumption
            · cases h
          have hEq : HolType.arr α (.arr α .bool) = τ := by
            simp [typeOfSig?, constTypeSig?, hv] at h; exact h
          subst hEq
          rw [evalTypedSig_const_eq, evalTypedSig_const_eq]
          exact heq_decideEq (congrArg SemDom.ty (interpTypeDom_tyVal_agree I.tyOps k hρ α hTyV))
        | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
      | nil => simp [typeOfSig?, constTypeSig?] at h
    | choice =>
      cases args with
      | cons α rest =>
        cases rest with
        | nil =>
          simp only [tyVarsUnderTerm, tyVarsUnderList, Bool.and_true] at hTyV
          have hv : typeValid sig α = true := by
            simp only [typeOfSig?, constTypeSig?] at h
            split at h
            · assumption
            · cases h
          have hEq : HolType.arr (.arr α .bool) α = τ := by
            simp [typeOfSig?, constTypeSig?, hv] at h; exact h
          subst hEq
          rw [evalTypedSig_const_choice, evalTypedSig_const_choice]
          exact heq_holChoice (congrArg SemDom.ty (interpTypeDom_tyVal_agree I.tyOps k hρ α hTyV)) _ _
        | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
      | nil => simp [typeOfSig?, constTypeSig?] at h
    | evalWasm =>
      cases args with
      | nil => have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
      | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
    | wasmDecodeOk =>
      cases args with
      | nil => have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
      | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
    | wasmStep =>
      cases args with
      | nil => have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
      | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
    | wasmIsOk =>
      cases args with
      | nil => have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
      | cons _ _ => simp [typeOfSig?, constTypeSig?] at h
    | user id =>
      have hOrig := h
      simp only [tyVarsUnderTerm] at hTyV
      simp only [typeOfSig?, constTypeSig?] at h
      cases hDecl : sig.constDecl? id with
      | none => rw [hDecl] at h; cases h
      | some d =>
        simp only [hDecl] at h
        split at h
        · rename_i hCond
          have hLen : args.length = d.tyArity := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond; exact hCond.1.1.1
          have hDomEq : interpTypeDomList I.tyOps ρ₁ args = interpTypeDomList I.tyOps ρ₂ args :=
            interpTypeDomList_tyVal_agree I.tyOps k hρ args hTyV
          have h1 := evalTypedSig_const_user (env := env) (I := I) (ρ := ρ₁) (ν := ν₁) (β := β₁) hDecl hLen hOrig
          have h2 := evalTypedSig_const_user (env := env) (I := I) (ρ := ρ₂) (ν := ν₂) (β := β₂) hDecl hLen hOrig
          have hDomLen : (interpTypeDomList I.tyOps ρ₂ args).length = d.tyArity := by
            rw [interpTypeDomList_length, hLen]
          have h3 := heq_constVal_congr I id d hDecl hDomEq (by rw [hDomEq]; exact hDomLen) hDomLen
          exact h1.trans (h3.trans h2.symm)
        · cases h
  | .app f a, bctx, β₁, β₂, hβ, hClosed, hTyV, τ, h => by
    simp only [hasFVar, Bool.or_eq_false_iff] at hClosed
    simp only [tyVarsUnderTerm, Bool.and_eq_true] at hTyV
    have ⟨dom, hf, ha⟩ := typeOfSig?_app_inv h
    have hDomTyV := typeOfSig?_tyVarsUnder k hTyV.2 ha
    have hCodTyV := typeOfSig?_tyVarsUnder k (by simp [tyVarsUnderTerm, hTyV.1, hTyV.2]) h
    rw [evalTypedSig_app hf ha, evalTypedSig_app hf ha]
    exact heq_app
      (congrArg SemDom.ty (interpTypeDom_tyVal_agree I.tyOps k hρ dom hDomTyV))
      (congrArg SemDom.ty (interpTypeDom_tyVal_agree I.tyOps k hρ τ hCodTyV))
      (evalTypedSig_closed_tyVal_agree env I k hρ ν₁ ν₂ f bctx β₁ β₂ hβ hClosed.1 hTyV.1 (.arr dom τ) hf)
      (evalTypedSig_closed_tyVal_agree env I k hρ ν₁ ν₂ a bctx β₁ β₂ hβ hClosed.2 hTyV.2 dom ha)
  | .abs domTy body, bctx, β₁, β₂, hβ, hClosed, hTyV, τ, h => by
    simp only [hasFVar] at hClosed
    simp only [tyVarsUnderTerm, Bool.and_eq_true] at hTyV
    have ⟨codTy, hτ, _, hb⟩ := typeOfSig?_abs_inv h
    subst hτ
    have hCodTyV := typeOfSig?_tyVarsUnder k hTyV.2 hb
    rw [evalTypedSig_abs hb, evalTypedSig_abs hb]
    refine heq_fun
      (congrArg SemDom.ty (interpTypeDom_tyVal_agree I.tyOps k hρ domTy hTyV.1))
      (congrArg SemDom.ty (interpTypeDom_tyVal_agree I.tyOps k hρ codTy hCodTyV)) _ _ ?_
    intro x1 x2 hx
    exact evalTypedSig_closed_tyVal_agree env I k hρ ν₁ ν₂ body (domTy :: bctx)
      (.cons x1 β₁) (.cons x2 β₂) (.cons hx hβ) hClosed hTyV.2 codTy hb
  | .hashLit _, _, _, _, _, _, _, _, h => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
  | .bytesLit _, _, _, _, _, _, _, _, h => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
  | .u32Lit _, _, _, _, _, _, _, _, h => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
  | .u64Lit _, _, _, _, _, _, _, _, h => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl
  | .outcomeLit _, _, _, _, _, _, _, _, h => by have hEq := Option.some.inj h; subst hEq; exact HEq.rfl

private theorem domsTyVal_mkTyVarList (tyOps : TyOpInterp) (ρ : Nat → SemDom) (k v : Nat) (hv : v < k) :
    domsTyVal (interpTypeDomList tyOps ρ (mkTyVarList k)) v = ρ v := by
  unfold domsTyVal
  rw [interpTypeDomList_eq_map, List.getElem?_map, mkTyVarList_getElem? k v hv]
  rfl

private theorem interpTypeDomList_mkTyVarList_doms (tyOps : TyOpInterp) (doms : List SemDom) :
    interpTypeDomList tyOps (domsTyVal doms) (mkTyVarList doms.length) = doms := by
  rw [interpTypeDomList_eq_map]
  apply List.ext_getElem
  · simp [mkTyVarList]
  · intro i hi1 hi2
    simp only [List.getElem_map, mkTyVarList, List.getElem_range]
    simp [interpTypeDom, domsTyVal, hi2]

-- ----------------------------------------------------------------------------
-- DefConst conservativity
-- ----------------------------------------------------------------------------

theorem sigExtends_addConst {sig : TheorySig} {id tyArity : Nat} {ty : HolType} {ax : HolTerm}
    (hFresh : sig.constDecl? id = none) :
    SigExtends sig (sig.addConst id tyArity ty ax) where
  typesPreserved := fun _ _ h => h
  constsPreserved := fun cid d h => by
    have hNe : (id == cid) = false := by
      apply beq_false_of_ne
      intro hEq; subst hEq
      rw [hFresh] at h; cases h
    simp only [TheorySig.addConst, TheorySig.constDecl?, List.find?_cons_of_neg, hNe,
      Bool.false_eq_true, not_false_eq_true]
    exact h
  axiomsPreserved := fun a hm => List.mem_cons_of_mem _ hm

/-- Model-extension theorem for `DefConst`: every model of `sig` extends to a model of
`sig.addConst id tyArity rhsTy (c = rhs)` agreeing on all old symbols and validating `c = rhs`. -/
theorem defConst_model_extension {env : ModuleEnv} {sig : TheorySig}
    (id tyArity : Nat) (rhs : HolTerm) (rhsTy : HolType)
    (hFresh : sig.constDecl? id = none)
    (hRhsTy : typeOfSig? sig [] rhs = some rhsTy)
    (hClosed : hasFVar rhs = false)
    (hTyVarsRhs : tyVarsUnderTerm tyArity rhs = true)
    (hTyVarsTy : tyVarsUnder tyArity rhsTy = true)
    (M : TheoryModel env sig) :
    ∃ (M' : TheoryModel env (sig.addConst id tyArity rhsTy (mkDefConstAxiom id tyArity rhsTy rhs))),
      InterpAgreesOn sig M.interp (sig.addConst id tyArity rhsTy (mkDefConstAxiom id tyArity rhsTy rhs)) M'.interp := by
  let ax := mkDefConstAxiom id tyArity rhsTy rhs
  let sig' := sig.addConst id tyArity rhsTy ax
  have hExt : SigExtends sig sig' := sigExtends_addConst hFresh
  let I' : TheoryInterp sig' := {
    tyOps := M.interp.tyOps
    constVal := fun cid d hDecl doms hLen =>
      if hEq : cid = id then
        have hdEq : ConstDecl.mk tyArity rhsTy = d := by
          subst hEq
          simp only [sig', TheorySig.addConst, TheorySig.constDecl?, List.find?_cons_of_pos,
            beq_self_eq_true, Option.map_some, Option.some.injEq] at hDecl
          exact hDecl
        have hTyEq : d.ty = rhsTy := by rw [← hdEq]
        hTyEq ▸ evalTypedSig env M.interp (domsTyVal doms) (defaultFVarEnv M.interp.tyOps (domsTyVal doms))
          rhs [] .nil rhsTy hRhsTy
      else
        have hOld : sig.constDecl? cid = some d := by
          have hNe : (id == cid) = false := beq_false_of_ne (Ne.symm hEq)
          simpa [sig', TheorySig.addConst, TheorySig.constDecl?, hNe] using hDecl
        M.interp.constVal cid d hOld doms hLen
  }
  have hAgree : InterpAgreesOn sig M.interp sig' I' := {
    ext := hExt
    tyOpsAgree := fun _ _ _ _ => rfl
    constsAgree := fun cid d h h' _ doms hLen => by
      have hNe : cid ≠ id := by
        intro hEq; subst hEq; rw [hFresh] at h; cases h
      simp only [I', dite_eq_right hNe]
      exact HEq.rfl
  }
  have hRhsTyValid : typeValid sig rhsTy = true := typeOfSig?_typeValid hRhsTy
  have hRhsTyValid' : typeValid sig' rhsTy = true := typeValid_mono hExt rhsTy hRhsTyValid
  have hDeclNew : sig'.constDecl? id = some ⟨tyArity, rhsTy⟩ := by
    simp [sig', TheorySig.addConst, TheorySig.constDecl?]
  have hLhsTy : typeOfSig? sig' [] (.const (.user id) (mkTyVarList tyArity)) = some rhsTy := by
    simp only [typeOfSig?, constTypeSig?, hDeclNew, mkTyVarList_length, beq_self_eq_true,
      hTyVarsTy, hRhsTyValid', typeValidList_mkTyVarList, Bool.and_self, ↓reduceIte,
      substType_mkTyVarList tyArity rhsTy hTyVarsTy]
  have hRhsTy' : typeOfSig? sig' [] rhs = some rhsTy := typeOfSig?_mono hExt rhs [] rhsTy hRhsTy
  have hAxValid : InterpValidSeq env I' [] ax := by
    intro ρ ν _
    dsimp only [ax, mkDefConstAxiom]
    refine ⟨typeOfSig?_mkEq hLhsTy hRhsTy', ?_⟩
    rw [evalTypedSig_mkEq hLhsTy hRhsTy', decideCl_eq_true]
    have hLhsHeq :
        evalTypedSig env I' ρ ν (.const (.user id) (mkTyVarList tyArity)) [] .nil rhsTy hLhsTy ≍
        evalTypedSig env M.interp (domsTyVal (interpTypeDomList M.interp.tyOps ρ (mkTyVarList tyArity)))
          (defaultFVarEnv M.interp.tyOps _) rhs [] .nil rhsTy hRhsTy := by
      have h1 := evalTypedSig_const_user (env := env) (I := I') (ρ := ρ) (ν := ν) (β := .nil) hDeclNew (mkTyVarList_length tyArity) hLhsTy
      simpa [I'] using h1
    have hRhsAgree :
        evalTypedSig env I' ρ ν rhs [] .nil rhsTy hRhsTy' ≍
        evalTypedSig env M.interp ρ (restrictFVarEnv hAgree ρ ν) rhs [] .nil rhsTy hRhsTy := by
      apply evalTypedSig_agree hAgree ρ _ rhs [] .nil .nil .nil rhsTy hRhsTy hRhsTy'
      intro vid ty hv
      simp only [restrictFVarEnv, hv, ↓reduceDIte]
      exact (cast_heq _ _).symm
    have hClosedEq :
        evalTypedSig env M.interp (domsTyVal (interpTypeDomList M.interp.tyOps ρ (mkTyVarList tyArity)))
          (defaultFVarEnv M.interp.tyOps _) rhs [] .nil rhsTy hRhsTy ≍
        evalTypedSig env M.interp ρ (restrictFVarEnv hAgree ρ ν) rhs [] .nil rhsTy hRhsTy := by
      apply evalTypedSig_closed_tyVal_agree env M.interp tyArity
        (domsTyVal_mkTyVarList M.interp.tyOps ρ tyArity) _ _ rhs [] .nil .nil .nil hClosed hTyVarsRhs rhsTy hRhsTy
    exact eq_of_heq (hLhsHeq.trans (hClosedEq.trans hRhsAgree.symm))
  have hOldAx : ∀ a ∈ sig'.axioms, InterpValidSeq env I' [] a := by
    intro a hm
    simp only [sig', TheorySig.addConst, List.mem_cons] at hm
    rcases hm with rfl | hOld
    · exact hAxValid
    · have hOldValid := M.axiomsValid a hOld
      have hOldTy : typeOfSig? sig [] a = some .bool := by
        rcases hOldValid (fun _ => defaultDom) (defaultFVarEnv M.interp.tyOps _) (fun _ hm => by cases hm) with ⟨ht, _⟩
        exact ht
      exact (interpValidSeq_agree_iff hAgree (fun _ hm => by cases hm) hOldTy).mpr hOldValid
  exact ⟨⟨I', hOldAx⟩, hAgree⟩

/-- Conservativity of `DefConst`: any old-signature sequent derivable after `DefConst` is already
valid in every model of the original theory `sig`. -/
theorem defConst_conservative {env : ModuleEnv} {sig : TheorySig}
    (id tyArity : Nat) (rhs : HolTerm) (rhsTy : HolType)
    (hFresh : sig.constDecl? id = none)
    (hRhsTy : typeOfSig? sig [] rhs = some rhsTy)
    (hClosed : hasFVar rhs = false)
    (hTyVarsRhs : tyVarsUnderTerm tyArity rhs = true)
    (hTyVarsTy : tyVarsUnder tyArity rhsTy = true)
    {Γ : List HolTerm} {φ : HolTerm}
    (hΓ : ∀ h ∈ Γ, typeOfSig? sig [] h = some .bool)
    (hφ : typeOfSig? sig [] φ = some .bool)
    (hDer : SigDerivable env (sig.addConst id tyArity rhsTy (mkDefConstAxiom id tyArity rhsTy rhs)) Γ φ) :
    SigValid env sig Γ φ := by
  intro M
  rcases defConst_model_extension id tyArity rhs rhsTy hFresh hRhsTy hClosed hTyVarsRhs hTyVarsTy M with ⟨M', hAgree⟩
  have hVal' := sig_hol_core_sound hDer M'
  exact (interpValidSeq_agree_iff hAgree hΓ hφ).mp hVal'

-- ----------------------------------------------------------------------------
-- DefType conservativity (nonempty subset `{r // P r = true}` bijection model)
-- ----------------------------------------------------------------------------

theorem sigExtends_addType {sig : TheorySig} {tyId tyArity absId repId : Nat} {repTy : HolType}
    {absRepAx repAbsAx : HolTerm}
    (hTyFresh : sig.typeArity? tyId = none)
    (hAbsFresh : sig.constDecl? absId = none)
    (hRepFresh : sig.constDecl? repId = none) :
    SigExtends sig (sig.addType tyId tyArity absId repId repTy absRepAx repAbsAx) where
  typesPreserved := fun tid a h => by
    have hNe : (tyId == tid) = false := by
      apply beq_false_of_ne
      intro hEq; subst hEq; rw [hTyFresh] at h; cases h
    simp only [TheorySig.addType, TheorySig.typeArity?, List.find?_cons_of_neg, hNe,
      Bool.false_eq_true, not_false_eq_true]
    exact h
  constsPreserved := fun cid d h => by
    have hNe1 : (absId == cid) = false := by
      apply beq_false_of_ne
      intro hEq; subst hEq; rw [hAbsFresh] at h; cases h
    have hNe2 : (repId == cid) = false := by
      apply beq_false_of_ne
      intro hEq; subst hEq; rw [hRepFresh] at h; cases h
    simp only [TheorySig.addType, TheorySig.constDecl?, List.find?_cons_of_neg, hNe1, hNe2,
      Bool.false_eq_true, not_false_eq_true]
    exact h
  axiomsPreserved := fun a hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

mutual
  private theorem interpTypeDom_tyOp_update {sig : TheorySig} {tyOps : TyOpInterp} {tyId : Nat}
      (hFresh : sig.typeArity? tyId = none) (newOp : List SemDom → SemDom) (ρ : Nat → SemDom) :
      ∀ (τ : HolType), typeValid sig τ = true →
        interpTypeDom (fun id doms => if id == tyId then newOp doms else tyOps id doms) ρ τ =
        interpTypeDom tyOps ρ τ
    | .var _, _ | .bool, _ | .bytes, _ | .hash, _ | .u64, _ | .outcome, _ | .u32, _ | .ind, _ => rfl
    | .arr a b, h => by
      simp only [typeValid, Bool.and_eq_true] at h
      apply SemDom.ext
      change ((interpTypeDom (fun id doms => if id == tyId then newOp doms else tyOps id doms) ρ a).ty →
              (interpTypeDom (fun id doms => if id == tyId then newOp doms else tyOps id doms) ρ b).ty) =
             ((interpTypeDom tyOps ρ a).ty → (interpTypeDom tyOps ρ b).ty)
      rw [congrArg SemDom.ty (interpTypeDom_tyOp_update hFresh newOp ρ a h.1),
          congrArg SemDom.ty (interpTypeDom_tyOp_update hFresh newOp ρ b h.2)]
    | .user id args, h => by
      simp only [typeValid] at h
      cases hAr : sig.typeArity? id with
      | none => rw [hAr] at h; cases h
      | some ar =>
        simp only [hAr] at h
        simp only [Bool.and_eq_true] at h
        have hNe : (id == tyId) = false := by
          apply beq_false_of_ne
          intro hEq; subst hEq; rw [hFresh] at hAr; cases hAr
        simp only [interpTypeDom, hNe, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (tyOps id) (interpTypeDomList_tyOp_update hFresh newOp ρ args h.2)

  private theorem interpTypeDomList_tyOp_update {sig : TheorySig} {tyOps : TyOpInterp} {tyId : Nat}
      (hFresh : sig.typeArity? tyId = none) (newOp : List SemDom → SemDom) (ρ : Nat → SemDom) :
      ∀ (ts : List HolType), typeValidList sig ts = true →
        interpTypeDomList (fun id doms => if id == tyId then newOp doms else tyOps id doms) ρ ts =
        interpTypeDomList tyOps ρ ts
    | [], _ => rfl
    | t :: ts, h => by
      simp only [typeValidList, Bool.and_eq_true] at h
      simp only [interpTypeDomList]
      rw [interpTypeDom_tyOp_update hFresh newOp ρ t h.1, interpTypeDomList_tyOp_update hFresh newOp ρ ts h.2]
end

/-- Model-extension theorem for `DefType`: given a valid model of `sig` and a derivable
nonemptiness witness `⊢_sig P w`, extending `sig` with `DefType tyId tyArity absId repId` admits an
extended model interpreting `tyId` as `{r // P r = true}` with `abs`/`rep` bijection validating
both `(\a. abs (rep a)) = (\a. a)` and `(\r. P r) = (\r. rep (abs r) = r)` while agreeing on all
symbols of `sig`. -/
theorem defType_model_extension {env : ModuleEnv} {sig : TheorySig}
    (tyId tyArity absId repId : Nat) (pred witness : HolTerm) (repTy : HolType)
    (hTyFresh : sig.typeArity? tyId = none)
    (hAbsRepNe : absId ≠ repId)
    (hAbsFresh : sig.constDecl? absId = none)
    (hRepFresh : sig.constDecl? repId = none)
    (hWitness : SigDerivable env sig [] (.app pred witness))
    (hPredTy : typeOfSig? sig [] pred = some (.arr repTy .bool))
    (hPredClosed : hasFVar pred = false)
    (hPredTyVars : tyVarsUnderTerm tyArity pred = true)
    (hRepTyVars : tyVarsUnder tyArity repTy = true)
    (M : TheoryModel env sig) :
    let absRepAx := mkDefTypeAbsRepAxiom tyId tyArity absId repId
    let repAbsAx := mkDefTypeRepAbsAxiom tyArity absId repId repTy pred
    let sig' := sig.addType tyId tyArity absId repId repTy absRepAx repAbsAx
    ∃ (M' : TheoryModel env sig'), InterpAgreesOn sig M.interp sig' M'.interp := by
  intro absRepAx repAbsAx sig'
  have hExt : SigExtends sig sig' := sigExtends_addType hTyFresh hAbsFresh hRepFresh
  have hPredTyValid : typeValid sig (.arr repTy .bool) = true := typeOfSig?_typeValid hPredTy
  have hRepTyValid : typeValid sig repTy = true := by
    simp only [typeValid, Bool.and_eq_true] at hPredTyValid; exact hPredTyValid.1
  have hRepTyValid' : typeValid sig' repTy = true := typeValid_mono hExt repTy hRepTyValid
  -- Derive nonemptiness of `{ r // P_sem doms r = true }` for every `doms : List SemDom`
  have hWitValid : InterpValidSeq env M.interp [] (.app pred witness) := sig_hol_core_sound hWitness M
  let semP (doms : List SemDom) : interpTypeSig M.interp.tyOps (domsTyVal doms) repTy → Bool :=
    evalTypedSig env M.interp (domsTyVal doms) (defaultFVarEnv M.interp.tyOps (domsTyVal doms))
      pred [] .nil (.arr repTy .bool) hPredTy
  have hSubNonempty : ∀ doms : List SemDom,
      Nonempty { r : interpTypeSig M.interp.tyOps (domsTyVal doms) repTy // semP doms r = true } := by
    intro doms
    rcases hWitValid (domsTyVal doms) (defaultFVarEnv M.interp.tyOps (domsTyVal doms))
      (fun _ hm => by cases hm) with ⟨hAppTy, hAppTrue⟩
    have ⟨dom', hf', hw'⟩ := typeOfSig?_app_inv hAppTy
    have hDomEq : dom' = repTy := by
      have h1 := Option.some.inj (hf'.symm.trans hPredTy)
      injection h1
    subst dom'
    rw [evalTypedSig_app hPredTy hw'] at hAppTrue
    exact ⟨⟨evalTypedSig env M.interp (domsTyVal doms) (defaultFVarEnv M.interp.tyOps (domsTyVal doms))
      witness [] .nil repTy hw', hAppTrue⟩⟩
  let subDom (doms : List SemDom) : SemDom :=
    ⟨{ r : interpTypeSig M.interp.tyOps (domsTyVal doms) repTy // semP doms r = true }, hSubNonempty doms⟩
  let tyOps' : TyOpInterp := fun id doms => if id == tyId then subDom doms else M.interp.tyOps id doms
  have hTyOpsAgree : ∀ ρ τ, typeValid sig τ = true →
      interpTypeDom tyOps' ρ τ = interpTypeDom M.interp.tyOps ρ τ :=
    fun ρ τ hv => interpTypeDom_tyOp_update hTyFresh subDom ρ τ hv
  let newTy := HolType.user tyId (mkTyVarList tyArity)
  have hNewTyDom : ∀ (doms : List SemDom) (hLen : doms.length = tyArity),
      interpTypeDom tyOps' (domsTyVal doms) newTy = subDom doms := by
    intro doms hLen
    simp only [newTy, interpTypeDom, tyOps', beq_self_eq_true, ↓reduceIte]
    have hList : interpTypeDomList tyOps' (domsTyVal doms) (mkTyVarList tyArity) = doms := by
      rw [← hLen]; exact interpTypeDomList_mkTyVarList_doms tyOps' doms
    rw [hList]
  have hRepDomEq : ∀ (doms : List SemDom),
      interpTypeSig tyOps' (domsTyVal doms) repTy = interpTypeSig M.interp.tyOps (domsTyVal doms) repTy :=
    fun doms => congrArg SemDom.ty (hTyOpsAgree (domsTyVal doms) repTy hRepTyValid)
  -- Concrete abs and rep bijection maps on `subDom doms`
  let absRaw (doms : List SemDom) :
      interpTypeSig M.interp.tyOps (domsTyVal doms) repTy → (subDom doms).ty :=
    fun r => if h : semP doms r = true then ⟨r, h⟩ else Classical.choice (subDom doms).inh
  let repRaw (doms : List SemDom) :
      (subDom doms).ty → interpTypeSig M.interp.tyOps (domsTyVal doms) repTy :=
    fun a => a.val
  have hAbsTyEq : ∀ (doms : List SemDom) (hLen : doms.length = tyArity),
      ((interpTypeDom M.interp.tyOps (domsTyVal doms) repTy).ty → (subDom doms).ty) =
      interpTypeSig tyOps' (domsTyVal doms) (.arr repTy newTy) := by
    intro doms hLen
    change _ = ((interpTypeDom tyOps' (domsTyVal doms) repTy).ty → (interpTypeDom tyOps' (domsTyVal doms) newTy).ty)
    rw [congrArg SemDom.ty (hTyOpsAgree (domsTyVal doms) repTy hRepTyValid), congrArg SemDom.ty (hNewTyDom doms hLen)]
  have hRepTyEq : ∀ (doms : List SemDom) (hLen : doms.length = tyArity),
      ((subDom doms).ty → (interpTypeDom M.interp.tyOps (domsTyVal doms) repTy).ty) =
      interpTypeSig tyOps' (domsTyVal doms) (.arr newTy repTy) := by
    intro doms hLen
    change _ = ((interpTypeDom tyOps' (domsTyVal doms) newTy).ty → (interpTypeDom tyOps' (domsTyVal doms) repTy).ty)
    rw [congrArg SemDom.ty (hTyOpsAgree (domsTyVal doms) repTy hRepTyValid), congrArg SemDom.ty (hNewTyDom doms hLen)]
  let I' : TheoryInterp sig' := {
    tyOps := tyOps'
    constVal := fun cid d hDecl doms hLen =>
      if hAbs : cid = absId then
        have hdEq : ConstDecl.mk tyArity (.arr repTy newTy) = d := by
          subst hAbs
          simp only [sig', TheorySig.addType, TheorySig.constDecl?, List.find?_cons_of_pos,
            beq_self_eq_true, Option.map_some, Option.some.injEq] at hDecl
          exact hDecl
        have hTyEq : d.ty = .arr repTy newTy := by rw [← hdEq]
        have hLen' : doms.length = tyArity := by rw [hLen, ← hdEq]
        hTyEq ▸ cast (hAbsTyEq doms hLen') (absRaw doms)
      else if hRep : cid = repId then
        have hNeAR : (absId == repId) = false := beq_false_of_ne hAbsRepNe
        have hdEq : ConstDecl.mk tyArity (.arr newTy repTy) = d := by
          subst hRep
          simp only [sig', TheorySig.addType, TheorySig.constDecl?, hNeAR,
            List.find?_cons_of_neg, Bool.false_eq_true, not_false_eq_true,
            List.find?_cons_of_pos, beq_self_eq_true, Option.map_some, Option.some.injEq] at hDecl
          exact hDecl
        have hTyEq : d.ty = .arr newTy repTy := by rw [← hdEq]
        have hLen' : doms.length = tyArity := by rw [hLen, ← hdEq]
        hTyEq ▸ cast (hRepTyEq doms hLen') (repRaw doms)
      else
        have hOld : sig.constDecl? cid = some d := by
          have hNe1 : (absId == cid) = false := beq_false_of_ne (Ne.symm hAbs)
          have hNe2 : (repId == cid) = false := beq_false_of_ne (Ne.symm hRep)
          simpa [sig', TheorySig.addType, TheorySig.constDecl?, hNe1, hNe2] using hDecl
        if hDTyValid : typeValid sig d.ty = true then
          have hTyEq : interpTypeSig M.interp.tyOps (domsTyVal doms) d.ty =
              interpTypeSig tyOps' (domsTyVal doms) d.ty :=
            (congrArg SemDom.ty (hTyOpsAgree (domsTyVal doms) d.ty hDTyValid)).symm
          cast hTyEq (M.interp.constVal cid d hOld doms hLen)
        else
          Classical.choice (interpTypeSig_nonempty tyOps' (domsTyVal doms) d.ty)
  }
  have hAgree : InterpAgreesOn sig M.interp sig' I' := {
    ext := hExt
    tyOpsAgree := fun tid a hAr doms => by
      have hNe : (tid == tyId) = false := by
        apply beq_false_of_ne
        intro hEq; subst hEq; rw [hTyFresh] at hAr; cases hAr
      simp only [I', tyOps', hNe, Bool.false_eq_true, ↓reduceIte]
    constsAgree := fun cid d h h' hDTyValid doms hLen => by
      have hNe1 : cid ≠ absId := by
        intro hEq; subst hEq; rw [hAbsFresh] at h; cases h
      have hNe2 : cid ≠ repId := by
        intro hEq; subst hEq; rw [hRepFresh] at h; cases h
      simp only [I', dite_eq_right hNe1, dite_eq_right hNe2, dite_eq_left hDTyValid]
      exact cast_heq _ _
  }
  -- Well-typedness of `newTy`, `abs`, `rep`, `absRepAx`, and `repAbsAx` in `sig'`
  have hNewTyAr : sig'.typeArity? tyId = some tyArity := by
    simp [sig', TheorySig.addType, TheorySig.typeArity?]
  have hNewTyValid : typeValid sig' newTy = true := by
    simp [newTy, typeValid, hNewTyAr, mkTyVarList_length, typeValidList_mkTyVarList]
  have hNewTyVars : tyVarsUnder tyArity newTy = true := by
    simp [newTy, tyVarsUnder, tyVarsUnderList_mkTyVarList]
  have hAbsDecl : sig'.constDecl? absId = some ⟨tyArity, .arr repTy newTy⟩ := by
    simp [sig', TheorySig.addType, TheorySig.constDecl?, newTy]
  have hRepDecl : sig'.constDecl? repId = some ⟨tyArity, .arr newTy repTy⟩ := by
    have hNeAR : (absId == repId) = false := beq_false_of_ne hAbsRepNe
    simp [sig', TheorySig.addType, TheorySig.constDecl?, hNeAR, newTy]
  let tyArgs := mkTyVarList tyArity
  let absC := HolTerm.const (.user absId) tyArgs
  let repC := HolTerm.const (.user repId) tyArgs
  have hAbsCond : (tyArgs.length == tyArity && tyVarsUnder tyArity (.arr repTy newTy) &&
      typeValid sig' (.arr repTy newTy) && typeValidList sig' tyArgs) = true := by
    simp [tyArgs, mkTyVarList_length, tyVarsUnder, hRepTyVars, hNewTyVars,
      typeValid, hRepTyValid', hNewTyValid, typeValidList_mkTyVarList]
  have hRepCond : (tyArgs.length == tyArity && tyVarsUnder tyArity (.arr newTy repTy) &&
      typeValid sig' (.arr newTy repTy) && typeValidList sig' tyArgs) = true := by
    simp [tyArgs, mkTyVarList_length, tyVarsUnder, hRepTyVars, hNewTyVars,
      typeValid, hRepTyValid', hNewTyValid, typeValidList_mkTyVarList]
  have hAbsSub : substType (listTySubst tyArgs) (.arr repTy newTy) = .arr repTy newTy :=
    substType_mkTyVarList tyArity (.arr repTy newTy) (by simp [tyVarsUnder, hRepTyVars, hNewTyVars])
  have hRepSub : substType (listTySubst tyArgs) (.arr newTy repTy) = .arr newTy repTy :=
    substType_mkTyVarList tyArity (.arr newTy repTy) (by simp [tyVarsUnder, hRepTyVars, hNewTyVars])
  have hAbsTy : ∀ bctx, typeOfSig? sig' bctx absC = some (.arr repTy newTy) := fun bctx => by
    show constTypeSig? sig' (.user absId) tyArgs = some (.arr repTy newTy)
    simp only [constTypeSig?, hAbsDecl, hAbsCond, ↓reduceIte, hAbsSub]
  have hRepTy : ∀ bctx, typeOfSig? sig' bctx repC = some (.arr newTy repTy) := fun bctx => by
    show constTypeSig? sig' (.user repId) tyArgs = some (.arr newTy repTy)
    simp only [constTypeSig?, hRepDecl, hRepCond, ↓reduceIte, hRepSub]
  have hHeqEqIff : ∀ {α β : Type} (heq : α = β) {x₁ y₁ : α} {x₂ y₂ : β},
      x₁ ≍ x₂ → y₁ ≍ y₂ → (x₁ = y₁ ↔ x₂ = y₂) := by
    intro α β heq x₁ y₁ x₂ y₂ hx hy; subst heq; cases hx; cases hy; rfl
  -- Semantics of `absC` and `repC` at arbitrary `ρ`
  have hAbsEval : ∀ (ρ : Nat → SemDom) (ν : FVarEnv tyOps' ρ) (bctx : List HolType) (β : BEnv tyOps' ρ bctx),
      evalTypedSig env I' ρ ν absC bctx β (.arr repTy newTy) (hAbsTy bctx) ≍
      absRaw (interpTypeDomList tyOps' ρ tyArgs) := by
    intro ρ ν bctx β
    have h1 := evalTypedSig_const_user (env := env) (I := I') (ρ := ρ) (ν := ν) (β := β) hAbsDecl
      (mkTyVarList_length tyArity) (hAbsTy bctx)
    simp only [I', ↓reduceDIte] at h1
    exact h1.trans (cast_heq _ _)
  have hRepEval : ∀ (ρ : Nat → SemDom) (ν : FVarEnv tyOps' ρ) (bctx : List HolType) (β : BEnv tyOps' ρ bctx),
      evalTypedSig env I' ρ ν repC bctx β (.arr newTy repTy) (hRepTy bctx) ≍
      repRaw (interpTypeDomList tyOps' ρ tyArgs) := by
    intro ρ ν bctx β
    have hNeAR : repId ≠ absId := Ne.symm hAbsRepNe
    have h1 := evalTypedSig_const_user (env := env) (I := I') (ρ := ρ) (ν := ν) (β := β) hRepDecl
      (mkTyVarList_length tyArity) (hRepTy bctx)
    simp only [I', dite_eq_right hNeAR, ↓reduceDIte] at h1
    exact h1.trans (cast_heq _ _)
  -- Validity of `absRepAx`: `(\a:newTy. abs (rep a)) = (\a:newTy. a)`
  have hAbsRepValid : InterpValidSeq env I' [] absRepAx := by
    intro ρ ν _
    dsimp only [absRepAx, mkDefTypeAbsRepAxiom]
    let doms := interpTypeDomList tyOps' ρ tyArgs
    let a0 := HolTerm.bvar 0 newTy
    have ha0 : typeOfSig? sig' [newTy] a0 = some newTy := by simp [a0, typeOfSig?, hNewTyValid]
    have hRepA0 : typeOfSig? sig' [newTy] (.app repC a0) = some repTy := by
      show (match typeOfSig? sig' [newTy] repC, typeOfSig? sig' [newTy] a0 with
        | some (.arr dom cod), some aty => if dom == aty then some cod else none | _, _ => none) = _
      rw [hRepTy [newTy], ha0]; simp
    have hAbsRepA0 : typeOfSig? sig' [newTy] (.app absC (.app repC a0)) = some newTy := by
      show (match typeOfSig? sig' [newTy] absC, typeOfSig? sig' [newTy] (.app repC a0) with
        | some (.arr dom cod), some aty => if dom == aty then some cod else none | _, _ => none) = _
      rw [hAbsTy [newTy], hRepA0]; simp
    have hL : typeOfSig? sig' [] (.abs newTy (.app absC (.app repC a0))) = some (.arr newTy newTy) := by
      show (if typeValid sig' newTy then match typeOfSig? sig' [newTy] (.app absC (.app repC a0)) with
        | some c => some (HolType.arr newTy c) | none => none else none) = _
      rw [hNewTyValid, hAbsRepA0]; rfl
    have hR : typeOfSig? sig' [] (.abs newTy a0) = some (.arr newTy newTy) := by
      show (if typeValid sig' newTy then match typeOfSig? sig' [newTy] a0 with
        | some c => some (HolType.arr newTy c) | none => none else none) = _
      rw [hNewTyValid, ha0]; rfl
    refine ⟨typeOfSig?_mkEq hL hR, ?_⟩
    rw [evalTypedSig_mkEq hL hR, decideCl_eq_true, evalTypedSig_abs hAbsRepA0, evalTypedSig_abs ha0]
    funext a
    rw [evalTypedSig_app (hAbsTy [newTy]) hRepA0, evalTypedSig_app (hRepTy [newTy]) ha0,
      evalTypedSig_bvar (by simp)]
    simp only [BEnv.get]
    have hNewEq : interpTypeSig tyOps' ρ newTy = (subDom doms).ty := by
      simp [interpTypeSig, newTy, interpTypeDom, tyOps', doms, tyArgs]
    have hRepEq : interpTypeSig tyOps' ρ repTy = interpTypeSig M.interp.tyOps (domsTyVal doms) repTy := by
      have h1 := congrArg SemDom.ty (hTyOpsAgree ρ repTy hRepTyValid)
      have h2 := congrArg SemDom.ty (interpTypeDom_tyVal_agree M.interp.tyOps tyArity
        (fun v hv => (domsTyVal_mkTyVarList tyOps' ρ tyArity v hv).symm) repTy hRepTyVars)
      exact h1.trans h2
    let a0Val : (subDom doms).ty := cast hNewEq a
    have haHeq : a ≍ a0Val := (cast_heq hNewEq a).symm
    have hRepStep : evalTypedSig env I' ρ ν repC [newTy] (.cons a .nil) (.arr newTy repTy) (hRepTy [newTy]) a ≍
        repRaw doms a0Val :=
      heq_app hNewEq hRepEq (hRepEval ρ ν [newTy] (.cons a .nil)) haHeq
    have hAbsStep :
        evalTypedSig env I' ρ ν absC [newTy] (.cons a .nil) (.arr repTy newTy) (hAbsTy [newTy])
          (evalTypedSig env I' ρ ν repC [newTy] (.cons a .nil) (.arr newTy repTy) (hRepTy [newTy]) a) ≍
        absRaw doms (repRaw doms a0Val) :=
      heq_app hRepEq hNewEq (hAbsEval ρ ν [newTy] (.cons a .nil)) hRepStep
    have hCancel : absRaw doms (repRaw doms a0Val) = a0Val := by
      rcases a0Val with ⟨rv, hr⟩
      simp [absRaw, repRaw, hr]
    rw [hCancel] at hAbsStep
    exact eq_of_heq (hAbsStep.trans haHeq.symm)
  -- Validity of `repAbsAx`: `(\r:repTy. pred r) = (\r:repTy. rep (abs r) = r)`
  have hRepAbsValid : InterpValidSeq env I' [] repAbsAx := by
    intro ρ ν _
    dsimp only [repAbsAx, mkDefTypeRepAbsAxiom]
    let doms := interpTypeDomList tyOps' ρ tyArgs
    let r0 := HolTerm.bvar 0 repTy
    have hr0 : typeOfSig? sig' [repTy] r0 = some repTy := by simp [r0, typeOfSig?, hRepTyValid']
    have hPred' : typeOfSig? sig' [] pred = some (.arr repTy .bool) :=
      typeOfSig?_mono hExt pred [] (.arr repTy .bool) hPredTy
    have hPredW : typeOfSig? sig' [repTy] pred = some (.arr repTy .bool) := by
      simpa using typeOfSig?_weaken sig' [] [repTy] pred (.arr repTy .bool) hPred'
    have hPR : typeOfSig? sig' [repTy] (.app pred r0) = some .bool := by
      show (match typeOfSig? sig' [repTy] pred, typeOfSig? sig' [repTy] r0 with
        | some (.arr dom cod), some aty => if dom == aty then some cod else none | _, _ => none) = _
      rw [hPredW, hr0]; simp
    have hAbsR : typeOfSig? sig' [repTy] (.app absC r0) = some newTy := by
      show (match typeOfSig? sig' [repTy] absC, typeOfSig? sig' [repTy] r0 with
        | some (.arr dom cod), some aty => if dom == aty then some cod else none | _, _ => none) = _
      rw [hAbsTy [repTy], hr0]; simp
    have hRepAbsR : typeOfSig? sig' [repTy] (.app repC (.app absC r0)) = some repTy := by
      show (match typeOfSig? sig' [repTy] repC, typeOfSig? sig' [repTy] (.app absC r0) with
        | some (.arr dom cod), some aty => if dom == aty then some cod else none | _, _ => none) = _
      rw [hRepTy [repTy], hAbsR]; simp
    have hEqR : typeOfSig? sig' [repTy] (mkEq repTy (.app repC (.app absC r0)) r0) = some .bool :=
      typeOfSig?_mkEq hRepAbsR hr0
    have hL : typeOfSig? sig' [] (.abs repTy (.app pred r0)) = some (.arr repTy .bool) := by
      show (if typeValid sig' repTy then match typeOfSig? sig' [repTy] (.app pred r0) with
        | some c => some (HolType.arr repTy c) | none => none else none) = _
      rw [hRepTyValid', hPR]; rfl
    have hR : typeOfSig? sig' [] (.abs repTy (mkEq repTy (.app repC (.app absC r0)) r0)) = some (.arr repTy .bool) := by
      show (if typeValid sig' repTy then match typeOfSig? sig' [repTy] (mkEq repTy (.app repC (.app absC r0)) r0) with
        | some c => some (HolType.arr repTy c) | none => none else none) = _
      rw [hRepTyValid', hEqR]; rfl
    refine ⟨typeOfSig?_mkEq hL hR, ?_⟩
    rw [evalTypedSig_mkEq hL hR, decideCl_eq_true, evalTypedSig_abs hPR, evalTypedSig_abs hEqR]
    funext r
    rw [evalTypedSig_app hPredW hr0, evalTypedSig_mkEq hRepAbsR hr0,
      evalTypedSig_app (hRepTy [repTy]) hAbsR, evalTypedSig_app (hAbsTy [repTy]) hr0,
      evalTypedSig_bvar (by simp)]
    simp only [BEnv.get]
    have hNewEq : interpTypeSig tyOps' ρ newTy = (subDom doms).ty := by
      simp [interpTypeSig, newTy, interpTypeDom, tyOps', doms, tyArgs]
    have hRepEq : interpTypeSig tyOps' ρ repTy = interpTypeSig M.interp.tyOps (domsTyVal doms) repTy := by
      have h1 := congrArg SemDom.ty (hTyOpsAgree ρ repTy hRepTyValid)
      have h2 := congrArg SemDom.ty (interpTypeDom_tyVal_agree M.interp.tyOps tyArity
        (fun v hv => (domsTyVal_mkTyVarList tyOps' ρ tyArity v hv).symm) repTy hRepTyVars)
      exact h1.trans h2
    let r0Val : interpTypeSig M.interp.tyOps (domsTyVal doms) repTy := cast hRepEq r
    have hrHeq : r ≍ r0Val := (cast_heq hRepEq r).symm
    have hPredW_eq : evalTypedSig env I' ρ ν pred [repTy] (.cons r .nil) (.arr repTy .bool) hPredW =
        evalTypedSig env I' ρ ν pred [] .nil (.arr repTy .bool) hPred' :=
      evalTypedSig_weaken env I' ρ ν pred [] [repTy] .nil (.cons r .nil) (.arr repTy .bool) hPred' hPredW
    have hPredAgree : evalTypedSig env I' ρ ν pred [] .nil (.arr repTy .bool) hPred' ≍
        evalTypedSig env M.interp ρ (restrictFVarEnv hAgree ρ ν) pred [] .nil (.arr repTy .bool) hPredTy := by
      apply evalTypedSig_agree hAgree ρ _ pred [] .nil .nil .nil (.arr repTy .bool) hPredTy hPred'
      intro vid ty hv
      simp only [restrictFVarEnv, hv, ↓reduceDIte]
      exact (cast_heq _ _).symm
    have hPredClosedEq :
        evalTypedSig env M.interp ρ (restrictFVarEnv hAgree ρ ν) pred [] .nil (.arr repTy .bool) hPredTy ≍
        semP doms := by
      apply evalTypedSig_closed_tyVal_agree env M.interp tyArity
        (fun v hv => (domsTyVal_mkTyVarList tyOps' ρ tyArity v hv).symm) _ _
        pred [] .nil .nil .nil hPredClosed hPredTyVars (.arr repTy .bool) hPredTy
    have hPredHeq : evalTypedSig env I' ρ ν pred [repTy] (.cons r .nil) (.arr repTy .bool) hPredW ≍ semP doms := by
      rw [hPredW_eq]; exact hPredAgree.trans hPredClosedEq
    have hLhsEq : evalTypedSig env I' ρ ν pred [repTy] (.cons r .nil) (.arr repTy .bool) hPredW r = semP doms r0Val :=
      eq_of_heq (heq_app hRepEq rfl hPredHeq hrHeq)
    have hAbsStep : evalTypedSig env I' ρ ν absC [repTy] (.cons r .nil) (.arr repTy newTy) (hAbsTy [repTy]) r ≍
        absRaw doms r0Val :=
      heq_app hRepEq hNewEq (hAbsEval ρ ν [repTy] (.cons r .nil)) hrHeq
    have hRepStep :
        evalTypedSig env I' ρ ν repC [repTy] (.cons r .nil) (.arr newTy repTy) (hRepTy [repTy])
          (evalTypedSig env I' ρ ν absC [repTy] (.cons r .nil) (.arr repTy newTy) (hAbsTy [repTy]) r) ≍
        repRaw doms (absRaw doms r0Val) :=
      heq_app hNewEq hRepEq (hRepEval ρ ν [repTy] (.cons r .nil)) hAbsStep
    have hEqIff :
        (evalTypedSig env I' ρ ν repC [repTy] (.cons r .nil) (.arr newTy repTy) (hRepTy [repTy])
          (evalTypedSig env I' ρ ν absC [repTy] (.cons r .nil) (.arr repTy newTy) (hAbsTy [repTy]) r) = r) ↔
        (repRaw doms (absRaw doms r0Val) = r0Val) :=
      hHeqEqIff hRepEq hRepStep hrHeq
    rw [hLhsEq]
    cases hp : semP doms r0Val
    · symm
      apply decideCl_eq_false.mpr
      intro hEq
      have hRaw := hEqIff.mp hEq
      simp only [absRaw, repRaw, hp, Bool.false_eq_true, ↓reduceDIte] at hRaw
      have hDefTrue : semP doms (Classical.choice (subDom doms).inh).val = true :=
        (Classical.choice (subDom doms).inh).property
      rw [hRaw, hp] at hDefTrue
      cases hDefTrue
    · symm
      apply decideCl_eq_true.mpr
      apply hEqIff.mpr
      simp [absRaw, repRaw, hp]
  have hAllAx : ∀ a ∈ sig'.axioms, InterpValidSeq env I' [] a := by
    intro a hm
    simp only [sig', TheorySig.addType, List.mem_cons] at hm
    rcases hm with rfl | rfl | hOld
    · exact hAbsRepValid
    · exact hRepAbsValid
    · have hOldValid := M.axiomsValid a hOld
      have hOldTy : typeOfSig? sig [] a = some .bool := by
        rcases hOldValid (fun _ => defaultDom) (defaultFVarEnv M.interp.tyOps _) (fun _ hm => by cases hm) with ⟨ht, _⟩
        exact ht
      exact (interpValidSeq_agree_iff hAgree (fun _ hm => by cases hm) hOldTy).mpr hOldValid
  exact ⟨⟨I', hAllAx⟩, hAgree⟩

/-- Conservativity of `DefType`: any old-signature sequent derivable after `DefType` is already
valid in every model of the original theory `sig`. -/
theorem defType_conservative {env : ModuleEnv} {sig : TheorySig}
    (tyId tyArity absId repId : Nat) (pred witness : HolTerm) (repTy : HolType)
    (hTyFresh : sig.typeArity? tyId = none)
    (hAbsRepNe : absId ≠ repId)
    (hAbsFresh : sig.constDecl? absId = none)
    (hRepFresh : sig.constDecl? repId = none)
    (hWitness : SigDerivable env sig [] (.app pred witness))
    (hPredTy : typeOfSig? sig [] pred = some (.arr repTy .bool))
    (hPredClosed : hasFVar pred = false)
    (hPredTyVars : tyVarsUnderTerm tyArity pred = true)
    (hRepTyVars : tyVarsUnder tyArity repTy = true)
    {Γ : List HolTerm} {φ : HolTerm}
    (hΓ : ∀ h ∈ Γ, typeOfSig? sig [] h = some .bool)
    (hφ : typeOfSig? sig [] φ = some .bool)
    (hDer : SigDerivable env
      (sig.addType tyId tyArity absId repId repTy
        (mkDefTypeAbsRepAxiom tyId tyArity absId repId)
        (mkDefTypeRepAbsAxiom tyArity absId repId repTy pred))
      Γ φ) :
    SigValid env sig Γ φ := by
  intro M
  rcases defType_model_extension tyId tyArity absId repId pred witness repTy
      hTyFresh hAbsRepNe hAbsFresh hRepFresh hWitness hPredTy hPredClosed hPredTyVars hRepTyVars M with
    ⟨M', hAgree⟩
  have hVal' := sig_hol_core_sound hDer M'
  exact (interpValidSeq_agree_iff hAgree hΓ hφ).mp hVal'

-- ----------------------------------------------------------------------------
-- Multi-step stateful definitional extension soundness and consistency
-- ----------------------------------------------------------------------------

theorem interpAgreesOn_refl (sig : TheorySig) (I : TheoryInterp sig) : InterpAgreesOn sig I sig I where
  ext := ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩
  tyOpsAgree := fun _ _ _ _ => rfl
  constsAgree := fun _ _ _ _ _ _ _ => HEq.rfl

theorem interpAgreesOn_trans {sig1 sig2 sig3 : TheorySig}
    {I₁ : TheoryInterp sig1} {I₂ : TheoryInterp sig2} {I₃ : TheoryInterp sig3}
    (h12 : InterpAgreesOn sig1 I₁ sig2 I₂) (h23 : InterpAgreesOn sig2 I₂ sig3 I₃) :
    InterpAgreesOn sig1 I₁ sig3 I₃ where
  ext := {
    typesPreserved := fun id a h => h23.ext.typesPreserved id a (h12.ext.typesPreserved id a h)
    constsPreserved := fun id d h => h23.ext.constsPreserved id d (h12.ext.constsPreserved id d h)
    axiomsPreserved := fun ax h => h23.ext.axiomsPreserved ax (h12.ext.axiomsPreserved ax h)
  }
  tyOpsAgree := fun id a h doms =>
    (h23.tyOpsAgree id a (h12.ext.typesPreserved id a h) doms).trans (h12.tyOpsAgree id a h doms)
  constsAgree := fun id d h1 h3 hDTyValid doms hLen =>
    have h2 := h12.ext.constsPreserved id d h1
    have hDTyValid2 := typeValid_mono h12.ext d.ty hDTyValid
    (h23.constsAgree id d h2 h3 hDTyValid2 doms hLen).trans (h12.constsAgree id d h1 h2 hDTyValid doms hLen)

/-- Every single definitional step (`DefConst` or `DefType`) extends any model of `sig` to a model of `sig'`. -/
theorem defStep_model_extension {env : ModuleEnv} {sig sig' : TheorySig}
    (hStep : DefStep env sig sig') (M : TheoryModel env sig) :
    ∃ (M' : TheoryModel env sig'), InterpAgreesOn sig M.interp sig' M'.interp := by
  cases hStep with
  | defConst id tyArity rhs rhsTy hFresh hRhsTy hClosed hTyVarsRhs hTyVarsTy =>
    exact defConst_model_extension id tyArity rhs rhsTy hFresh hRhsTy hClosed hTyVarsRhs hTyVarsTy M
  | defType tyId tyArity absId repId pred witness repTy
      hTyFresh hAbsRepNe hAbsFresh hRepFresh hWitness hPredTy hPredClosed hPredTyVars hRepTyVars =>
    exact defType_model_extension tyId tyArity absId repId pred witness repTy
      hTyFresh hAbsRepNe hAbsFresh hRepFresh hWitness hPredTy hPredClosed hPredTyVars hRepTyVars M

/-- Every finite sequence of `DefConst` / `DefType` extensions extends any model of `sig1` to `sig2`. -/
theorem defExtension_model_extension {env : ModuleEnv} {sig1 sig2 : TheorySig}
    (hExt : DefExtension env sig1 sig2) (M : TheoryModel env sig1) :
    ∃ (M' : TheoryModel env sig2), InterpAgreesOn sig1 M.interp sig2 M'.interp := by
  induction hExt with
  | refl => exact ⟨M, interpAgreesOn_refl sig1 M.interp⟩
  | step _ hStep ih =>
    rcases ih with ⟨M₂, hAgree12⟩
    rcases defStep_model_extension hStep M₂ with ⟨M₃, hAgree23⟩
    exact ⟨M₃, interpAgreesOn_trans hAgree12 hAgree23⟩

/-- Multi-step conservativity: any sequent in `sig1` derivable after any finite sequence of
`DefConst` / `DefType` extensions is already semantically valid in `sig1`. -/
theorem defExtension_conservative {env : ModuleEnv} {sig1 sig2 : TheorySig}
    (hExt : DefExtension env sig1 sig2)
    {Γ : List HolTerm} {φ : HolTerm}
    (hΓ : ∀ h ∈ Γ, typeOfSig? sig1 [] h = some .bool)
    (hφ : typeOfSig? sig1 [] φ = some .bool)
    (hDer : SigDerivable env sig2 Γ φ) :
    SigValid env sig1 Γ φ := by
  intro M
  rcases defExtension_model_extension hExt M with ⟨M₂, hAgree⟩
  exact (interpValidSeq_agree_iff hAgree hΓ hφ).mp (sig_hol_core_sound hDer M₂)

/-- Soundness of the full stateful HOL-W kernel: after any sequence of valid `DefConst` and
`DefType` extensions from the empty signature, there exists a valid model of `sig`, every
derivable sequent is semantically valid in all models of `sig`, and every base-signature sequent
derivable in `sig` is valid in all standard base models. -/
theorem stateful_hol_sound {env : ModuleEnv} {sig : TheorySig}
    (hExt : DefExtension env TheorySig.empty sig) :
    (∃ _ : TheoryModel env sig, True) ∧
    (∀ {Γ : List HolTerm} {φ : HolTerm}, SigDerivable env sig Γ φ → SigValid env sig Γ φ) ∧
    (∀ {Γ : List HolTerm} {φ : HolTerm},
      (∀ h ∈ Γ, typeOf? [] h = some .bool) →
      typeOf? [] φ = some .bool →
      SigDerivable env sig Γ φ →
      Valid env Γ φ) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases defExtension_model_extension hExt (emptyTheoryModel env) with ⟨M, _⟩
    exact ⟨M, trivial⟩
  · intro Γ φ hd
    exact sig_hol_core_sound hd
  · intro Γ φ hΓ hφ hd M hEnv hSat
    subst hEnv
    have hSigVal := defExtension_conservative hExt hΓ hφ hd
    exact hSigVal (emptyTheoryModel M.modules) M.tyVal M.fvarVal hSat

/-- Consistency of the full stateful HOL-W kernel: no sequence of valid `DefConst` / `DefType`
extensions plus the 10 HOL Light rules, `HolEta`, `HolChoice`, `HolInfinity`, `WasmAxiomKind`,
and narrow `WasmEval` can ever derive `mkFalse` from empty hypotheses. -/
theorem stateful_no_false_derivable (env : ModuleEnv) (sig : TheorySig)
    (hExt : DefExtension env TheorySig.empty sig) :
    ¬ SigDerivable env sig [] mkFalse := by
  intro hDer
  rcases defExtension_model_extension hExt (emptyTheoryModel env) with ⟨M, _⟩
  have hVal := sig_hol_core_sound hDer M (fun _ => defaultDom) (defaultFVarEnv M.interp.tyOps _)
    (fun _ hm => by cases hm)
  rcases hVal with ⟨hTy, hTrue⟩
  rw [evalTypedSig_mkFalse] at hTrue
  cases hTrue

end Metatheory.HolCore
