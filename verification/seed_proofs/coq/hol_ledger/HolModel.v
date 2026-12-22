(* ========================================================================== *)
(* Wrela Stage 4 PR-51 Shard 7: HOL-W Standard Semantics, Conservative        *)
(* Extensions, 14-Clause Prov_HOLW Soundness, and Prefix-Free encode_pkg      *)
(*                                                                            *)
(* Matches .audit/m2_locked_abi_spec.md §§1, 3.2, 3.3, 4.3, 5.7 (c)+(d)       *)
(* and core/seed/{core.h,hol.c,ledger.c} (`f88ac19`).                         *)
(*                                                                            *)
(* Zero local axioms: uses only standard Coq (`ClassicalEpsilon`,             *)
(* `FunctionalExtensionality`) and `ProofIrrelevance`.                        *)
(* ========================================================================== *)

From Coq Require Import Bool List Arith ZArith Lia PeanoNat Eqdep_dec
                        ClassicalEpsilon FunctionalExtensionality.
From Coq Require Import ProofIrrelevance.

Import ListNotations.
Open Scope Z_scope.

Ltac split_and := match goal with |- _ /\ _ => split end.

(* -------------------------------------------------------------------------- *)
(* 1. Locked Built-in External IDs, Tags, and Axiom Bits (core.h / ABI §1)    *)
(* -------------------------------------------------------------------------- *)

Definition EXT_TY_BOOL      : Z := 0.
Definition EXT_TY_FUN       : Z := 1.
Definition EXT_TY_IND       : Z := 2.
Definition EXT_CONST_EQ     : Z := 0.
Definition EXT_CONST_CHOICE : Z := 1.

Definition TAG_TY_VAR   : Z := 0.
Definition TAG_TY_APP   : Z := 1.
Definition TAG_TM_BVAR  : Z := 16.  (* 0x10 *)
Definition TAG_TM_FVAR  : Z := 17.  (* 0x11 *)
Definition TAG_TM_CONST : Z := 18.  (* 0x12 *)
Definition TAG_TM_APP   : Z := 19.  (* 0x13 *)
Definition TAG_TM_ABS   : Z := 20.  (* 0x14 *)

Definition AX_ETA         : Z := 1.
Definition AX_CHOICE      : Z := 2.
Definition AX_INFINITY    : Z := 4.
Definition ALLOWED_AXIOMS : Z := 7.

(* -------------------------------------------------------------------------- *)
(* 2. HOL-W Types and Locally Nameless Terms (ABI §§1.1, 1.5, 3.3)            *)
(* -------------------------------------------------------------------------- *)

Inductive HTy : Type :=
| HTyVar (v : nat)
| HTyApp (ctor_ext : Z) (args : list HTy).

Lemma HTy_ind_strong :
  forall (P : HTy -> Prop),
    (forall v, P (HTyVar v)) ->
    (forall c args, Forall P args -> P (HTyApp c args)) ->
    forall t, P t.
Proof.
  intros P Hvar Happ.
  fix IH 1.
  intros [v | c args].
  - apply Hvar.
  - apply Happ. induction args as [| a tl IHtl]; constructor; [apply IH | apply IHtl].
Qed.

Fixpoint HTy_eqb (t1 t2 : HTy) : bool :=
  match t1, t2 with
  | HTyVar v1, HTyVar v2 => Nat.eqb v1 v2
  | HTyApp c1 a1, HTyApp c2 a2 =>
      Z.eqb c1 c2 &&
      (fix go l1 l2 :=
         match l1, l2 with
         | nil, nil => true
         | x :: xs, y :: ys => HTy_eqb x y && go xs ys
         | _, _ => false
         end) a1 a2
  | _, _ => false
  end.

Lemma HTy_eqb_eq : forall t1 t2, HTy_eqb t1 t2 = true <-> t1 = t2.
Proof.
  intro t1. induction t1 as [v1 | c1 args H] using HTy_ind_strong; intros [v2 | c2 a2]; simpl.
  - rewrite Nat.eqb_eq. split; intro Heq; [subst; reflexivity | inversion Heq; reflexivity].
  - split; intro Heq; discriminate.
  - split; intro Heq; discriminate.
  - rewrite andb_true_iff, Z.eqb_eq.
    split.
    + intros [Hc Ha]. subst c2. f_equal.
      revert a2 Ha. induction args as [| x xs IHxs]; intros [| y ys] Ha; simpl in *; try discriminate; try reflexivity.
      inversion H; subst. rewrite andb_true_iff in Ha. destruct Ha as [Hxy Hxys].
      f_equal; [apply H2; exact Hxy | apply IHxs; [exact H3 | exact Hxys]].
    + intro Heq. inversion Heq; subst c2 a2. clear Heq. split; [reflexivity |].
      induction args as [| x xs IHxs]; simpl; [reflexivity |].
      inversion H; subst. rewrite andb_true_iff. split; [apply H2; reflexivity | apply IHxs; exact H3].
Qed.

Lemma HTy_eq_dec : forall t1 t2 : HTy, {t1 = t2} + {t1 <> t2}.
Proof.
  intros t1 t2. destruct (HTy_eqb t1 t2) eqn:E.
  - left. apply HTy_eqb_eq. exact E.
  - right. intro H. apply HTy_eqb_eq in H. rewrite H in E. discriminate.
Qed.

Lemma inj_pair2_hty : forall (P : HTy -> Type) (t : HTy) (x y : P t),
  existT P t x = existT P t y -> x = y.
Proof. intros P t x y H. apply (inj_pair2_eq_dec HTy HTy_eq_dec P t x y H). Qed.

Lemma Some_existT_inj : forall (P : HTy -> Type) (t : HTy) (x y : P t),
  Some (existT P t x) = Some (existT P t y) -> x = y.
Proof. intros P t x y H. inversion H as [H1]. apply (inj_pair2_hty P t x y H1). Qed.

Ltac clean_dec :=
  repeat match goal with
  | |- context [HTy_eq_dec ?t ?t] =>
      let e := fresh "e" in
      destruct (HTy_eq_dec t t) as [e |]; [replace e with (@eq_refl HTy t) by apply (UIP_dec HTy_eq_dec); simpl | congruence]
  | |- context [Z.eq_dec ?z ?z] =>
      let e := fresh "e" in
      destruct (Z.eq_dec z z) as [e |]; [replace e with (@eq_refl Z z) by apply proof_irrelevance; simpl | congruence]
  end.

Definition ty_bool : HTy := HTyApp EXT_TY_BOOL nil.
Definition ty_fun (d r : HTy) : HTy := HTyApp EXT_TY_FUN (d :: r :: nil).
Definition ty_ind : HTy := HTyApp EXT_TY_IND nil.

Inductive HTm : Type :=
| HTmBVar  (idx : nat) (ty : HTy)
| HTmFVar  (id : Z) (ty : HTy)
| HTmConst (const_ext : Z) (ty_args : list HTy)
| HTmApp   (fn arg : HTm)
| HTmAbs   (dom : HTy) (body : HTm).

Fixpoint HTy_list_eqb (l1 l2 : list HTy) : bool :=
  match l1, l2 with
  | nil, nil => true
  | x :: xs, y :: ys => HTy_eqb x y && HTy_list_eqb xs ys
  | _, _ => false
  end.

Lemma HTy_list_eqb_eq : forall l1 l2, HTy_list_eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [| x xs IH]; intros [| y ys]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - rewrite andb_true_iff in H. destruct H as [H1 H2].
    apply HTy_eqb_eq in H1. apply IH in H2. subst. reflexivity.
  - inversion H; subst. rewrite andb_true_iff. split; [apply HTy_eqb_eq | apply IH]; reflexivity.
Qed.

Fixpoint HTm_eqb (t1 t2 : HTm) : bool :=
  match t1, t2 with
  | HTmBVar i1 ty1, HTmBVar i2 ty2 => Nat.eqb i1 i2 && HTy_eqb ty1 ty2
  | HTmFVar id1 ty1, HTmFVar id2 ty2 => Z.eqb id1 id2 && HTy_eqb ty1 ty2
  | HTmConst c1 a1, HTmConst c2 a2 => Z.eqb c1 c2 && HTy_list_eqb a1 a2
  | HTmApp f1 x1, HTmApp f2 x2 => HTm_eqb f1 f2 && HTm_eqb x1 x2
  | HTmAbs d1 b1, HTmAbs d2 b2 => HTy_eqb d1 d2 && HTm_eqb b1 b2
  | _, _ => false
  end.

Lemma HTm_eqb_eq : forall t1 t2, HTm_eqb t1 t2 = true <-> t1 = t2.
Proof.
  induction t1; destruct t2; simpl; split; intro H; try discriminate.
  - rewrite andb_true_iff in H; destruct H as [H1 H2]; apply Nat.eqb_eq in H1; apply HTy_eqb_eq in H2; subst; reflexivity.
  - inversion H; subst; rewrite andb_true_iff; split; [apply Nat.eqb_eq | apply HTy_eqb_eq]; reflexivity.
  - rewrite andb_true_iff in H; destruct H as [H1 H2]; apply Z.eqb_eq in H1; apply HTy_eqb_eq in H2; subst; reflexivity.
  - inversion H; subst; rewrite andb_true_iff; split; [apply Z.eqb_eq | apply HTy_eqb_eq]; reflexivity.
  - rewrite andb_true_iff in H; destruct H as [H1 H2]; apply Z.eqb_eq in H1; apply HTy_list_eqb_eq in H2; subst; reflexivity.
  - inversion H; subst; rewrite andb_true_iff; split; [apply Z.eqb_eq | apply HTy_list_eqb_eq]; reflexivity.
  - rewrite andb_true_iff in H; destruct H as [H1 H2]; apply IHt1_1 in H1; apply IHt1_2 in H2; subst; reflexivity.
  - inversion H; subst; rewrite andb_true_iff; split; [apply IHt1_1 | apply IHt1_2]; reflexivity.
  - rewrite andb_true_iff in H; destruct H as [H1 H2]; apply HTy_eqb_eq in H1; apply IHt1 in H2; subst; reflexivity.
  - inversion H; subst; rewrite andb_true_iff; split; [apply HTy_eqb_eq | apply IHt1]; reflexivity.
Qed.

Lemma HTm_eq_dec : forall t1 t2 : HTm, {t1 = t2} + {t1 <> t2}.
Proof.
  intros t1 t2. destruct (HTm_eqb t1 t2) eqn:E.
  - left. apply HTm_eqb_eq. exact E.
  - right. intro H. apply HTm_eqb_eq in H. rewrite H in E. discriminate.
Qed.

(* -------------------------------------------------------------------------- *)
(* 3. Substitutions, Abstraction, Free Variables, and Derived Connectives     *)
(* -------------------------------------------------------------------------- *)

Fixpoint ty_subst (sub : nat -> HTy) (t : HTy) : HTy :=
  match t with
  | HTyVar v => sub v
  | HTyApp c args => HTyApp c (map (ty_subst sub) args)
  end.

Definition nth_ty (args : list HTy) (v : nat) : HTy :=
  nth v args (HTyVar v).

Fixpoint list_all {A : Type} (P : A -> Prop) (l : list A) : Prop :=
  match l with
  | nil => True
  | x :: xs => P x /\ list_all P xs
  end.

Lemma list_all_Forall : forall {A} (P : A -> Prop) l,
  list_all P l <-> Forall P l.
Proof.
  intros A P l. induction l as [| x xs IH]; simpl; split; intro H.
  - constructor.
  - exact I.
  - destruct H as [Hx Hxs]. constructor; [exact Hx | apply IH; exact Hxs].
  - inversion H; subst. split; [exact H2 | apply IH; exact H3].
Qed.

Fixpoint ty_vars_lt (k : nat) (t : HTy) : Prop :=
  match t with
  | HTyVar v => (v < k)%nat
  | HTyApp _ args => list_all (ty_vars_lt k) args
  end.

Fixpoint tm_vars_lt (k : nat) (t : HTm) : Prop :=
  match t with
  | HTmBVar _ ty => ty_vars_lt k ty
  | HTmFVar _ ty => ty_vars_lt k ty
  | HTmConst _ args => Forall (ty_vars_lt k) args
  | HTmApp f a => tm_vars_lt k f /\ tm_vars_lt k a
  | HTmAbs dom bd => ty_vars_lt k dom /\ tm_vars_lt k bd
  end.

Fixpoint tm_bvar_depth (t : HTm) : nat :=
  match t with
  | HTmBVar i _ => S i
  | HTmFVar _ _ => 0%nat
  | HTmConst _ _ => 0%nat
  | HTmApp f a => Nat.max (tm_bvar_depth f) (tm_bvar_depth a)
  | HTmAbs _ bd => Nat.pred (tm_bvar_depth bd)
  end.

Fixpoint tm_has_fvar (t : HTm) : bool :=
  match t with
  | HTmBVar _ _ => false
  | HTmFVar _ _ => true
  | HTmConst _ _ => false
  | HTmApp f a => tm_has_fvar f || tm_has_fvar a
  | HTmAbs _ bd => tm_has_fvar bd
  end.

Fixpoint tm_free_in (fid : Z) (fty : HTy) (t : HTm) : bool :=
  match t with
  | HTmBVar _ _ => false
  | HTmFVar id ty => Z.eqb id fid && HTy_eqb ty fty
  | HTmConst _ _ => false
  | HTmApp f a => tm_free_in fid fty f || tm_free_in fid fty a
  | HTmAbs _ bd => tm_free_in fid fty bd
  end.

Lemma tm_has_fvar_false_free_in : forall fid fty t,
  tm_has_fvar t = false -> tm_free_in fid fty t = false.
Proof.
  intros fid fty t. induction t; simpl; intro H; try reflexivity; try discriminate.
  - rewrite orb_false_iff in H. destruct H as [H1 H2].
    rewrite IHt1, IHt2; auto.
  - apply IHt. exact H.
Qed.

Fixpoint tm_abstract (t : HTm) (fid : Z) (fty : HTy) (lvl : nat) : HTm :=
  match t with
  | HTmBVar i ty => HTmBVar i ty
  | HTmFVar id ty =>
      if Z.eqb id fid && HTy_eqb ty fty then HTmBVar lvl fty else HTmFVar id ty
  | HTmConst c args => HTmConst c args
  | HTmApp f a => HTmApp (tm_abstract f fid fty lvl) (tm_abstract a fid fty lvl)
  | HTmAbs dom bd => HTmAbs dom (tm_abstract bd fid fty (S lvl))
  end.

Fixpoint tm_inst_bvar (t : HTm) (lvl : nat) (arg : HTm) : HTm :=
  match t with
  | HTmBVar i ty =>
      if Nat.eqb i lvl then arg
      else if Nat.ltb lvl i then HTmBVar (Nat.pred i) ty
      else HTmBVar i ty
  | HTmFVar id ty => HTmFVar id ty
  | HTmConst c args => HTmConst c args
  | HTmApp f a => HTmApp (tm_inst_bvar f lvl arg) (tm_inst_bvar a lvl arg)
  | HTmAbs dom bd => HTmAbs dom (tm_inst_bvar bd (S lvl) arg)
  end.

Fixpoint tm_subst_ty (sub : nat -> HTy) (t : HTm) : HTm :=
  match t with
  | HTmBVar i ty => HTmBVar i (ty_subst sub ty)
  | HTmFVar id ty => HTmFVar id (ty_subst sub ty)
  | HTmConst c args => HTmConst c (map (ty_subst sub) args)
  | HTmApp f a => HTmApp (tm_subst_ty sub f) (tm_subst_ty sub a)
  | HTmAbs dom bd => HTmAbs (ty_subst sub dom) (tm_subst_ty sub bd)
  end.

Fixpoint tm_subst_fvar (sub : Z -> HTy -> HTm) (t : HTm) : HTm :=
  match t with
  | HTmBVar i ty => HTmBVar i ty
  | HTmFVar id ty => sub id ty
  | HTmConst c args => HTmConst c args
  | HTmApp f a => HTmApp (tm_subst_fvar sub f) (tm_subst_fvar sub a)
  | HTmAbs dom bd => HTmAbs dom (tm_subst_fvar sub bd)
  end.

(* Derived connectives (exact match to hol.c:214-230 & ABI §1.2) *)
Definition tm_eq (ty : HTy) (l r : HTm) : HTm :=
  HTmApp (HTmApp (HTmConst EXT_CONST_EQ (ty :: nil)) l) r.

Definition tm_true : HTm :=
  let id := HTmAbs ty_bool (HTmBVar 0%nat ty_bool) in
  tm_eq (ty_fun ty_bool ty_bool) id id.

Definition tm_false : HTm :=
  tm_eq (ty_fun ty_bool ty_bool)
        (HTmAbs ty_bool (HTmBVar 0%nat ty_bool))
        (HTmAbs ty_bool tm_true).

Definition tm_and (p q : HTm) : HTm :=
  let bbb := ty_fun ty_bool (ty_fun ty_bool ty_bool) in
  let f := HTmBVar 0%nat bbb in
  tm_eq (ty_fun bbb ty_bool)
        (HTmAbs bbb (HTmApp (HTmApp f p) q))
        (HTmAbs bbb (HTmApp (HTmApp f tm_true) tm_true)).

Definition tm_imp (p q : HTm) : HTm :=
  tm_eq ty_bool (tm_and p q) p.

Definition tm_forall (fid : Z) (fty : HTy) (bd : HTm) : HTm :=
  tm_eq (ty_fun fty ty_bool)
        (HTmAbs fty (tm_abstract bd fid fty 0%nat))
        (HTmAbs fty tm_true).

Definition tm_exists (fid : Z) (fty : HTy) (bd : HTm) (qid : Z) : HTm :=
  let q := HTmFVar qid ty_bool in
  tm_forall qid ty_bool (tm_imp (tm_forall fid fty (tm_imp bd q)) q).

(* Foundational axioms (exact match to hol.c:285-307 & ABI §1.3) *)
Definition ax_eta : HTm :=
  let t0 := HTyVar 0%nat in
  let t1 := HTyVar 1%nat in
  let ft := ty_fun t0 t1 in
  let f := HTmFVar 0 ft in
  let bv := HTmBVar 0%nat t0 in
  tm_eq ft (HTmAbs t0 (HTmApp f bv)) f.

Definition ax_choice : HTm :=
  let t0 := HTyVar 0%nat in
  let pb := ty_fun t0 ty_bool in
  let p := HTmFVar 0 pb in
  let x := HTmFVar 1 t0 in
  let px := HTmApp p x in
  let ch := HTmConst EXT_CONST_CHOICE (t0 :: nil) in
  let pcp := HTmApp p (HTmApp ch p) in
  tm_imp px pcp.

Definition ax_infinity : HTm :=
  let ii := ty_fun ty_ind ty_ind in
  let f := HTmFVar 0 ii in
  let x := HTmFVar 1 ty_ind in
  let y := HTmFVar 2 ty_ind in
  let fx := HTmApp f x in
  let fy := HTmApp f y in
  let inj := tm_forall 1 ty_ind (tm_forall 2 ty_ind (tm_imp (tm_eq ty_ind fx fy) (tm_eq ty_ind x y))) in
  let surj := tm_forall 2 ty_ind (tm_exists 1 ty_ind (tm_eq ty_ind fx y) 10) in
  let nsurj := tm_imp surj tm_false in
  tm_exists 0 ii (tm_and inj nsurj) 11.

(* -------------------------------------------------------------------------- *)
(* 4. Signatures and Well-Typedness (ABI §§1.1, 1.5, 3.3)                     *)
(* -------------------------------------------------------------------------- *)

Record HolSig : Type := mkHolSig {
  sig_ctors  : Z -> option nat;
  sig_consts : Z -> option (nat * HTy)
}.

Fixpoint ty_wf (sig : HolSig) (t : HTy) : Prop :=
  match t with
  | HTyVar _ => True
  | HTyApp c args =>
      sig_ctors sig c = Some (length args) /\ list_all (ty_wf sig) args
  end.

Definition sig_wf (sig : HolSig) : Prop :=
  sig_ctors sig EXT_TY_BOOL = Some 0%nat /\
  sig_ctors sig EXT_TY_FUN = Some 2%nat /\
  sig_ctors sig EXT_TY_IND = Some 0%nat /\
  sig_consts sig EXT_CONST_EQ = Some (1%nat, ty_fun (HTyVar 0%nat) (ty_fun (HTyVar 0%nat) ty_bool)) /\
  sig_consts sig EXT_CONST_CHOICE = Some (1%nat, ty_fun (ty_fun (HTyVar 0%nat) ty_bool) (HTyVar 0%nat)) /\
  (forall c ar scheme,
     sig_consts sig c = Some (ar, scheme) ->
     ty_wf sig scheme /\ ty_vars_lt ar scheme).

Definition sig_extends (sig' sig : HolSig) : Prop :=
  (forall c ar, sig_ctors sig c = Some ar -> sig_ctors sig' c = Some ar) /\
  (forall c ar ty, sig_consts sig c = Some (ar, ty) -> sig_consts sig' c = Some (ar, ty)).

Lemma sig_extends_refl : forall sig, sig_extends sig sig.
Proof. intro sig; split; auto. Qed.

Lemma sig_extends_trans : forall s3 s2 s1,
  sig_extends s3 s2 -> sig_extends s2 s1 -> sig_extends s3 s1.
Proof. intros s3 s2 s1 [Hc2 Hk2] [Hc1 Hk1]; split; auto. Qed.

Definition init_sig : HolSig := {|
  sig_ctors := fun c =>
    if Z.eqb c EXT_TY_BOOL then Some 0%nat
    else if Z.eqb c EXT_TY_FUN then Some 2%nat
    else if Z.eqb c EXT_TY_IND then Some 0%nat
    else None;
  sig_consts := fun c =>
    if Z.eqb c EXT_CONST_EQ then
      Some (1%nat, ty_fun (HTyVar 0%nat) (ty_fun (HTyVar 0%nat) ty_bool))
    else if Z.eqb c EXT_CONST_CHOICE then
      Some (1%nat, ty_fun (ty_fun (HTyVar 0%nat) ty_bool) (HTyVar 0%nat))
    else None
|}.

Lemma init_sig_wf : sig_wf init_sig.
Proof.
  unfold sig_wf. repeat split_and; try reflexivity.
  intros cid ar scheme Hc. unfold init_sig in Hc; simpl in Hc.
  destruct (Z.eqb cid EXT_CONST_EQ); [inversion Hc; subst; simpl; repeat split_and; try reflexivity; try exact I; try lia |].
  destruct (Z.eqb cid EXT_CONST_CHOICE); [inversion Hc; subst; simpl; repeat split_and; try reflexivity; try exact I; try lia | discriminate].
Qed.

Lemma ty_wf_mono : forall sig' sig t,
  sig_extends sig' sig -> ty_wf sig t -> ty_wf sig' t.
Proof.
  intros sig' sig t [Hct _].
  induction t as [v | c args H] using HTy_ind_strong; simpl; intros Hw; [exact I |].
  destruct Hw as [Hc Ha]. split; [apply Hct; exact Hc |]. clear Hc.
  induction args as [| x xs IH]; simpl in *; [exact I |].
  inversion H; subst. destruct Ha as [Hx Hxs]. split; [apply H2; exact Hx | apply IH; auto].
Qed.

Lemma ty_subst_wf : forall sig sub t,
  (forall v, ty_wf sig (sub v)) -> ty_wf sig t -> ty_wf sig (ty_subst sub t).
Proof.
  intros sig sub t Hsub.
  induction t as [v | c args H] using HTy_ind_strong; simpl; intros Hw; [apply Hsub |].
  destruct Hw as [Hc Ha]. rewrite length_map. split; [exact Hc |]. clear Hc.
  induction args as [| x xs IH]; simpl in *; [exact I |].
  inversion H; subst. destruct Ha as [Hx Hxs]. split; [apply H2; exact Hx | apply IH; auto].
Qed.

Lemma ty_subst_id : forall t, ty_subst HTyVar t = t.
Proof.
  intro t. induction t as [v | c args H] using HTy_ind_strong; simpl; [reflexivity |].
  f_equal. induction args as [| x xs IH]; inversion H; subst; simpl; [reflexivity | f_equal; auto].
Qed.

Lemma ty_subst_comp : forall s1 s2 t,
  ty_subst s1 (ty_subst s2 t) = ty_subst (fun v => ty_subst s1 (s2 v)) t.
Proof.
  intros s1 s2 t. induction t as [v | c args H] using HTy_ind_strong; simpl; [reflexivity |].
  f_equal. rewrite map_map.
  induction args as [| x xs IH]; inversion H; subst; simpl; [reflexivity | f_equal; auto].
Qed.

Lemma ty_subst_ext_lt : forall k s1 s2 t,
  ty_vars_lt k t ->
  (forall v, (v < k)%nat -> s1 v = s2 v) ->
  ty_subst s1 t = ty_subst s2 t.
Proof.
  intros k s1 s2 t. induction t as [v | c args H] using HTy_ind_strong; simpl; intros Hlt Hext.
  - apply Hext; exact Hlt.
  - f_equal. induction args as [| x xs IH]; simpl in *; [reflexivity |].
    inversion H; subst. destruct Hlt as [Hx Hxs]. f_equal; [apply H2; auto | apply IH; auto].
Qed.

(* Decidable type inference + inductive typing relation (ABI §1.5, §3.3) *)
Fixpoint type_of (sig : HolSig) (bctx : list HTy) (t : HTm) : option HTy :=
  match t with
  | HTmBVar i ty =>
      match nth_error bctx i with
      | Some ty' => if HTy_eqb ty' ty then Some ty else None
      | None => None
      end
  | HTmFVar _ ty => Some ty
  | HTmConst c args =>
      match sig_consts sig c with
      | Some (ar, scheme) =>
          if Nat.eqb (length args) ar then Some (ty_subst (nth_ty args) scheme)
          else None
      | None => None
      end
  | HTmApp f a =>
      match type_of sig bctx f, type_of sig bctx a with
      | Some (HTyApp c (d :: r :: nil)), Some ta =>
          if Z.eqb c EXT_TY_FUN && HTy_eqb ta d then Some r else None
      | _, _ => None
      end
  | HTmAbs dom bd =>
      match type_of sig (dom :: bctx) bd with
      | Some r => Some (ty_fun dom r)
      | None => None
      end
  end.

Inductive tm_has_ty (sig : HolSig) : list HTy -> HTm -> HTy -> Prop :=
| THT_BVar : forall bctx i ty,
    nth_error bctx i = Some ty ->
    ty_wf sig ty ->
    tm_has_ty sig bctx (HTmBVar i ty) ty
| THT_FVar : forall bctx id ty,
    ty_wf sig ty ->
    tm_has_ty sig bctx (HTmFVar id ty) ty
| THT_Const : forall bctx c ar scheme args,
    sig_consts sig c = Some (ar, scheme) ->
    length args = ar ->
    Forall (ty_wf sig) args ->
    tm_has_ty sig bctx (HTmConst c args) (ty_subst (nth_ty args) scheme)
| THT_App : forall bctx f a d r,
    tm_has_ty sig bctx f (ty_fun d r) ->
    tm_has_ty sig bctx a d ->
    tm_has_ty sig bctx (HTmApp f a) r
| THT_Abs : forall bctx dom bd r,
    ty_wf sig dom ->
    tm_has_ty sig (dom :: bctx) bd r ->
    tm_has_ty sig bctx (HTmAbs dom bd) (ty_fun dom r).

Lemma tm_has_ty_type_of : forall sig bctx t ty,
  tm_has_ty sig bctx t ty -> type_of sig bctx t = Some ty.
Proof.
  intros sig bctx t ty H. induction H; simpl.
  - rewrite H. destruct (HTy_eqb ty ty) eqn:E; [reflexivity |].
    exfalso. pose proof (proj2 (HTy_eqb_eq ty ty) eq_refl). congruence.
  - reflexivity.
  - rewrite H, H0, Nat.eqb_refl. reflexivity.
  - rewrite IHtm_has_ty1, IHtm_has_ty2. simpl.
    destruct (HTy_eqb d d) eqn:E; [reflexivity |].
    exfalso. pose proof (proj2 (HTy_eqb_eq d d) eq_refl). congruence.
  - rewrite IHtm_has_ty. reflexivity.
Qed.

Lemma tm_has_ty_unique : forall sig bctx t ty1 ty2,
  tm_has_ty sig bctx t ty1 -> tm_has_ty sig bctx t ty2 -> ty1 = ty2.
Proof.
  intros sig bctx t ty1 ty2 H1 H2.
  apply tm_has_ty_type_of in H1. apply tm_has_ty_type_of in H2.
  congruence.
Qed.

Lemma tm_has_ty_wf : forall sig bctx t ty,
  sig_wf sig -> tm_has_ty sig bctx t ty -> ty_wf sig ty.
Proof.
  intros sig bctx t ty Hsig H. induction H; auto.
  - destruct Hsig as (_ & _ & _ & _ & _ & Hcs).
    specialize (Hcs _ _ _ H). destruct Hcs as [Hsw Hsv].
    apply ty_subst_wf; [| exact Hsw].
    intro v. unfold nth_ty.
    destruct (lt_dec v (length args)).
    + apply Forall_nth; auto.
    + rewrite nth_overflow; [exact I | lia].
  - simpl in IHtm_has_ty1. destruct IHtm_has_ty1 as [_ [_ [Hr _]]]. exact Hr.
  - simpl. destruct Hsig as (_ & Hfun & _). split; [exact Hfun | constructor; [exact H | constructor; [exact IHtm_has_ty | constructor]]].
Qed.

Lemma tm_has_ty_mono : forall sig' sig bctx t ty,
  sig_extends sig' sig -> tm_has_ty sig bctx t ty -> tm_has_ty sig' bctx t ty.
Proof.
  intros sig' sig bctx t ty Hext H. induction H.
  - constructor; [exact H | eapply ty_wf_mono; eauto].
  - constructor; eapply ty_wf_mono; eauto.
  - econstructor; [apply (proj2 Hext); exact H | exact H0 |].
    eapply Forall_impl; [| exact H1]. intros a Ha. eapply ty_wf_mono; eauto.
  - econstructor; eauto.
  - constructor; [eapply ty_wf_mono; eauto | exact IHtm_has_ty].
Qed.

Lemma tm_has_ty_bvar_depth : forall sig bctx t ty,
  tm_has_ty sig bctx t ty -> (tm_bvar_depth t <= length bctx)%nat.
Proof.
  intros sig bctx t ty H. induction H; simpl in *; try lia.
  assert (Hi : (i < length bctx)%nat) by (apply nth_error_Some; congruence). lia.
Qed.

Lemma tm_has_ty_weaken : forall sig bctx1 bctx2 t ty,
  tm_has_ty sig bctx1 t ty -> tm_has_ty sig (bctx1 ++ bctx2) t ty.
Proof.
  intros sig bctx1 bctx2 t ty H. revert bctx2. induction H; intro bctx2.
  - constructor; [| exact H0]. rewrite nth_error_app1; [exact H | apply nth_error_Some; congruence].
  - constructor; exact H.
  - econstructor; eauto.
  - econstructor; eauto.
  - constructor; [exact H | apply (IHtm_has_ty bctx2)].
Qed.

Lemma tm_has_ty_abstract_closed : forall sig bctx t ty fid fty,
  ty_wf sig fty ->
  tm_has_ty sig bctx t ty ->
  tm_has_ty sig (bctx ++ fty :: nil) (tm_abstract t fid fty (length bctx)) ty.
Proof.
  intros sig bctx t ty fid fty Hfty H. induction H; simpl.
  - constructor; [| exact H0].
    rewrite nth_error_app1; [exact H | apply nth_error_Some; congruence].
  - destruct (Z.eqb id fid && HTy_eqb ty fty) eqn:E.
    + rewrite andb_true_iff in E. destruct E as [_ Hty]. apply HTy_eqb_eq in Hty. subst ty.
      constructor; [| exact Hfty].
      rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
    + constructor; exact H.
  - econstructor; eauto.
  - econstructor; eauto.
  - constructor; [exact H |].
    change (dom :: bctx ++ fty :: nil) with ((dom :: bctx) ++ fty :: nil).
    exact IHtm_has_ty.
Qed.

Lemma tm_has_ty_inst_bvar : forall sig bctx t ty arg dom,
  tm_has_ty sig nil arg dom ->
  tm_has_ty sig (bctx ++ dom :: nil) t ty ->
  tm_has_ty sig bctx (tm_inst_bvar t (length bctx) arg) ty.
Proof.
  intros sig bctx t ty arg dom Harg H.
  remember (bctx ++ dom :: nil) as bfull eqn:Eb.
  revert bctx Eb. induction H; intros b0 Eb; subst; simpl.
  - destruct (Nat.eqb i (length b0)) eqn:Eeq.
    + apply Nat.eqb_eq in Eeq. subst i.
      rewrite nth_error_app2 in H by lia. rewrite Nat.sub_diag in H. simpl in H.
      inversion H; subst.
      replace b0 with (nil ++ b0) by reflexivity.
      apply tm_has_ty_weaken; exact Harg.
    + apply Nat.eqb_neq in Eeq.
      destruct (Nat.ltb (length b0) i) eqn:Elt.
      * exfalso. apply Nat.ltb_lt in Elt.
        assert (Hlen : (length (b0 ++ dom :: nil) <= i)%nat) by (rewrite length_app; simpl; lia).
        apply nth_error_None in Hlen. congruence.
      * apply Nat.ltb_ge in Elt.
        constructor; [| exact H0].
        rewrite nth_error_app1 in H by lia. exact H.
  - constructor; exact H.
  - econstructor; eauto.
  - econstructor; eauto.
  - constructor; [exact H |].
    apply (IHtm_has_ty (dom0 :: b0)). reflexivity.
Qed.

Lemma nth_map_lt : forall {A B} (f : A -> B) (l : list A) (n : nat) (d1 : A) (d2 : B),
  (n < length l)%nat -> nth n (map f l) d2 = f (nth n l d1).
Proof.
  intros A B f l. induction l as [| x xs IH]; intros n d1 d2 Hlt; simpl in *; [lia |].
  destruct n as [| n']; [reflexivity | apply IH; lia].
Qed.

Lemma tm_has_ty_subst_ty : forall sig bctx t ty sub,
  sig_wf sig ->
  (forall v, ty_wf sig (sub v)) ->
  tm_has_ty sig bctx t ty ->
  tm_has_ty sig (map (ty_subst sub) bctx) (tm_subst_ty sub t) (ty_subst sub ty).
Proof.
  intros sig bctx t ty sub Hsig Hsub H. induction H; simpl.
  - constructor; [rewrite nth_error_map, H; reflexivity | apply ty_subst_wf; auto].
  - constructor; apply ty_subst_wf; auto.
  - rewrite ty_subst_comp.
    destruct Hsig as (_ & _ & _ & _ & _ & Hcs).
    specialize (Hcs _ _ _ H). destruct Hcs as [Hsw Hsv].
    assert (Hsub_eq : ty_subst (fun v => ty_subst sub (nth_ty args v)) scheme =
                      ty_subst (nth_ty (map (ty_subst sub) args)) scheme).
    { eapply ty_subst_ext_lt; [exact Hsv |].
      intros v Hv. unfold nth_ty. symmetry. apply nth_map_lt. lia. }
    rewrite Hsub_eq.
    econstructor; [exact H | rewrite length_map; exact H0 |].
    rewrite Forall_map. eapply Forall_impl; [| exact H1].
    intros a Ha. apply ty_subst_wf; [exact Hsub | exact Ha].
  - eapply THT_App; [exact IHtm_has_ty1 | exact IHtm_has_ty2].
  - apply THT_Abs; [apply ty_subst_wf; auto | exact IHtm_has_ty].
Qed.

Lemma tm_has_ty_subst_fvar : forall sig bctx t ty sub,
  (forall id ty0, ty_wf sig ty0 -> tm_has_ty sig nil (sub id ty0) ty0) ->
  tm_has_ty sig bctx t ty ->
  tm_has_ty sig bctx (tm_subst_fvar sub t) ty.
Proof.
  intros sig bctx t ty sub Hsub H. induction H; simpl.
  - constructor; auto.
  - replace bctx with (nil ++ bctx) by reflexivity.
    apply tm_has_ty_weaken. apply Hsub; exact H.
  - econstructor; eauto.
  - econstructor; eauto.
  - constructor; auto.
Qed.

(* -------------------------------------------------------------------------- *)
(* 5. Standard Set-Theoretic Model (`NE_Set`, `HolModel`, `eval_tm`)          *)
(* -------------------------------------------------------------------------- *)

Record NE_Set : Type := mkNE {
  ne_car : Set;
  ne_wit : ne_car
}.

Definition NE_bool : NE_Set := {| ne_car := bool; ne_wit := false |}.
Definition NE_ind  : NE_Set := {| ne_car := nat;  ne_wit := 0%nat |}.
Definition NE_fun (A B : NE_Set) : NE_Set := {|
  ne_car := ne_car A -> ne_car B;
  ne_wit := fun _ => ne_wit B
|}.

Definition cast_ne {A B : NE_Set} (H : A = B) (x : ne_car A) : ne_car B :=
  eq_rect A ne_car x B H.

Lemma cast_ne_refl : forall A (H : A = A) (x : ne_car A),
  cast_ne H x = x.
Proof.
  intros A H x. unfold cast_ne.
  replace H with (@eq_refl NE_Set A) by apply proof_irrelevance.
  reflexivity.
Qed.

Lemma cast_ne_trans : forall A B C (H1 : A = B) (H2 : B = C) (H3 : A = C) x,
  cast_ne H2 (cast_ne H1 x) = cast_ne H3 x.
Proof.
  intros A B C H1 H2 H3 x. subst B C.
  rewrite !cast_ne_refl. reflexivity.
Qed.

Lemma cast_ne_app : forall (A1 A2 B1 B2 : NE_Set) (Ea : A1 = A2) (Eb : B1 = B2)
  (Ef : NE_fun A1 B1 = NE_fun A2 B2) (f : ne_car A1 -> ne_car B1) (x : ne_car A1),
  (cast_ne Ef f) (cast_ne Ea x) = cast_ne Eb (f x).
Proof.
  intros A1 A2 B1 B2 Ea Eb Ef f x. subst A2 B2. rewrite !cast_ne_refl. reflexivity.
Qed.

Lemma cast_ne_lam : forall (A1 A2 B1 B2 : NE_Set) (Ea : A1 = A2) (Eb : B1 = B2)
  (Ef : NE_fun A1 B1 = NE_fun A2 B2) (f : ne_car A1 -> ne_car B1) (g : ne_car A2 -> ne_car B2),
  (forall x, f x = cast_ne (eq_sym Eb) (g (cast_ne Ea x))) ->
  f = cast_ne (eq_sym Ef) g.
Proof.
  intros A1 A2 B1 B2 Ea Eb Ef f g H. subst A2 B2. rewrite cast_ne_refl.
  extensionality x. specialize (H x). rewrite !cast_ne_refl in H. exact H.
Qed.

Lemma cast_ne_lam_fwd : forall (A1 A2 B1 B2 : NE_Set) (Ea : A1 = A2) (Eb : B1 = B2)
  (Ef : NE_fun A1 B1 = NE_fun A2 B2) (f : ne_car A1 -> ne_car B1) (g : ne_car A2 -> ne_car B2),
  (forall x, cast_ne Eb (f x) = g (cast_ne Ea x)) ->
  cast_ne Ef f = g.
Proof.
  intros A1 A2 B1 B2 Ea Eb Ef f g H. subst A2 B2. rewrite cast_ne_refl.
  extensionality x. specialize (H x). rewrite !cast_ne_refl in H. exact H.
Qed.

Definition hol_eq (A : NE_Set) (x y : ne_car A) : bool :=
  if excluded_middle_informative (x = y) then true else false.

Lemma hol_eq_true : forall A x y, hol_eq A x y = true <-> x = y.
Proof.
  intros A x y. unfold hol_eq.
  destruct (excluded_middle_informative (x = y)); split; intro H; try assumption; try reflexivity; try discriminate; contradiction.
Qed.

Lemma hol_eq_false : forall A x y, hol_eq A x y = false <-> x <> y.
Proof.
  intros A x y. unfold hol_eq.
  destruct (excluded_middle_informative (x = y)); split; intro H; try assumption; try reflexivity; try discriminate; contradiction.
Qed.

Definition hol_choice (A : NE_Set) (P : ne_car A -> bool) : ne_car A :=
  match excluded_middle_informative (exists x : ne_car A, P x = true) with
  | left Hex => proj1_sig (constructive_indefinite_description _ Hex)
  | right _  => ne_wit A
  end.

Lemma hol_choice_spec : forall A (P : ne_car A -> bool) x,
  P x = true -> P (hol_choice A P) = true.
Proof.
  intros A P x Hx. unfold hol_choice.
  destruct (excluded_middle_informative (exists y, P y = true)) as [Hex | Hno].
  - exact (proj2_sig (constructive_indefinite_description _ Hex)).
  - exfalso. apply Hno. exists x. exact Hx.
Qed.

Definition TyEnv := nat -> NE_Set.

Definition nth_tv (ts : list NE_Set) (v : nat) : NE_Set :=
  nth v ts NE_bool.

Fixpoint eval_ty (mc : Z -> list NE_Set -> NE_Set) (tv : TyEnv) (t : HTy) : NE_Set :=
  match t with
  | HTyVar v => tv v
  | HTyApp c args =>
      if Z.eqb c EXT_TY_BOOL then NE_bool
      else if Z.eqb c EXT_TY_FUN then
        match args with
        | d :: r :: nil => NE_fun (eval_ty mc tv d) (eval_ty mc tv r)
        | _ => NE_bool
        end
      else if Z.eqb c EXT_TY_IND then NE_ind
      else mc c (map (eval_ty mc tv) args)
  end.

Lemma eval_ty_bool : forall mc tv, eval_ty mc tv ty_bool = NE_bool.
Proof. reflexivity. Qed.

Lemma eval_ty_fun : forall mc tv d r,
  eval_ty mc tv (ty_fun d r) = NE_fun (eval_ty mc tv d) (eval_ty mc tv r).
Proof. reflexivity. Qed.

Lemma eval_ty_ind : forall mc tv, eval_ty mc tv ty_ind = NE_ind.
Proof. reflexivity. Qed.

Lemma eval_ty_subst : forall mc tv sub t,
  eval_ty mc tv (ty_subst sub t) = eval_ty mc (fun v => eval_ty mc tv (sub v)) t.
Proof.
  intros mc tv sub t. induction t as [v | c args H] using HTy_ind_strong; simpl; [reflexivity |].
  destruct (Z.eqb c EXT_TY_BOOL); [reflexivity |].
  destruct (Z.eqb c EXT_TY_FUN).
  - destruct args as [| d [| r [| z zs]]]; simpl; try reflexivity.
    inversion H; subst. inversion H3; subst. rewrite H2, H4. reflexivity.
  - destruct (Z.eqb c EXT_TY_IND); [reflexivity |].
    f_equal. rewrite map_map.
    induction args as [| x xs IH]; inversion H; subst; simpl; [reflexivity | f_equal; auto].
Qed.

Lemma eval_ty_ext_lt : forall mc k tv1 tv2 t,
  ty_vars_lt k t ->
  (forall v, (v < k)%nat -> tv1 v = tv2 v) ->
  eval_ty mc tv1 t = eval_ty mc tv2 t.
Proof.
  intros mc k tv1 tv2 t. induction t as [v | c args H] using HTy_ind_strong; simpl; intros Hlt Hext.
  - apply Hext; exact Hlt.
  - destruct (Z.eqb c EXT_TY_BOOL); [reflexivity |].
    destruct (Z.eqb c EXT_TY_FUN).
    + destruct args as [| d [| r [| z zs]]]; try reflexivity.
      inversion H; subst. inversion H3; subst.
      destruct Hlt as [Hd [Hr _]].
      rewrite (H2 Hd Hext), (H4 Hr Hext). reflexivity.
    + destruct (Z.eqb c EXT_TY_IND); [reflexivity |].
      f_equal. induction args as [| x xs IH]; simpl in *; [reflexivity |].
      inversion H; subst. destruct Hlt as [Hx Hxs]. f_equal; [apply H2; auto | apply IH; auto].
Qed.

Lemma eval_ty_sig_agree : forall sig mc1 mc2 tv t,
  ty_wf sig t ->
  (forall c ts, sig_ctors sig c = Some (length ts) -> mc1 c ts = mc2 c ts) ->
  eval_ty mc1 tv t = eval_ty mc2 tv t.
Proof.
  intros sig mc1 mc2 tv t. induction t as [v | c args H] using HTy_ind_strong; simpl; intros Hw Hag; [reflexivity |].
  destruct Hw as [Hc Ha].
  destruct (Z.eqb c EXT_TY_BOOL); [reflexivity |].
  destruct (Z.eqb c EXT_TY_FUN).
  - destruct args as [| d [| r [| z zs]]]; try reflexivity.
    inversion H; subst. inversion H3; subst.
    destruct Ha as [Hd [Hr _]].
    rewrite (H2 Hd Hag), (H4 Hr Hag). reflexivity.
  - destruct (Z.eqb c EXT_TY_IND); [reflexivity |].
    assert (Hmap : map (eval_ty mc1 tv) args = map (eval_ty mc2 tv) args).
    { clear Hc. induction args as [| x xs IH]; simpl in *; [reflexivity |].
      inversion H; subst. destruct Ha as [Hx Hxs]. f_equal; [apply H2; auto | apply IH; auto]. }
    rewrite Hmap. apply Hag. rewrite length_map. exact Hc.
Qed.

Definition const_carrier (mc : Z -> list NE_Set -> NE_Set) (ts : list NE_Set) (o : option (nat * HTy)) : Set :=
  match o with
  | Some p => ne_car (eval_ty mc (nth_tv ts) (snd p))
  | None => unit
  end.

Record HolModel (sig : HolSig) : Type := mkHolModel {
  m_sig_wf  : sig_wf sig;
  m_ctor    : Z -> list NE_Set -> NE_Set;
  m_const   : forall (c : Z) (ts : list NE_Set), const_carrier m_ctor ts (sig_consts sig c);
  m_eq_ok   : forall (A : NE_Set) (pf : sig_consts sig EXT_CONST_EQ =
                Some (1%nat, ty_fun (HTyVar 0%nat) (ty_fun (HTyVar 0%nat) ty_bool))),
                eq_rect (sig_consts sig EXT_CONST_EQ)
                        (const_carrier m_ctor (A :: nil))
                        (m_const EXT_CONST_EQ (A :: nil))
                        (Some (1%nat, ty_fun (HTyVar 0%nat) (ty_fun (HTyVar 0%nat) ty_bool)))
                        pf
                = hol_eq A;
  m_ch_ok   : forall (A : NE_Set) (pf : sig_consts sig EXT_CONST_CHOICE =
                Some (1%nat, ty_fun (ty_fun (HTyVar 0%nat) ty_bool) (HTyVar 0%nat))),
                eq_rect (sig_consts sig EXT_CONST_CHOICE)
                        (const_carrier m_ctor (A :: nil))
                        (m_const EXT_CONST_CHOICE (A :: nil))
                        (Some (1%nat, ty_fun (ty_fun (HTyVar 0%nat) ty_bool) (HTyVar 0%nat)))
                        pf
                = hol_choice A
}.

Arguments m_sig_wf {sig}.
Arguments m_ctor {sig}.
Arguments m_const {sig}.
Arguments m_eq_ok {sig}.
Arguments m_ch_ok {sig}.

(* Construct the concrete initial standard model M_init (proving non-vacuity!) *)
Definition M_init : HolModel init_sig.
Proof.
  refine ({|
    m_sig_wf := init_sig_wf;
    m_ctor := fun _ _ => NE_bool;
    m_const := fun c ts =>
      match c as c0 return const_carrier (fun _ _ => NE_bool) ts (sig_consts init_sig c0) with
      | 0 => hol_eq (nth_tv ts 0%nat)
      | 1 => hol_choice (nth_tv ts 0%nat)
      | _ => tt
      end
  |}).
  - intros A pf.
    replace pf with (@eq_refl (option (nat * HTy))
      (Some (1%nat, ty_fun (HTyVar 0%nat) (ty_fun (HTyVar 0%nat) ty_bool))))
      by apply proof_irrelevance.
    reflexivity.
  - intros A pf.
    replace pf with (@eq_refl (option (nat * HTy))
      (Some (1%nat, ty_fun (ty_fun (HTyVar 0%nat) ty_bool) (HTyVar 0%nat))))
      by apply proof_irrelevance.
    reflexivity.
Defined.

(* Typed semantic values and total structural term evaluator *)
Notation SVal M tv := { ty : HTy & ne_car (eval_ty (m_ctor M) tv ty) }.
Notation sv M tv := (@existT HTy (fun u : HTy => ne_car (eval_ty (m_ctor M) tv u))).

Definition FvEnv {sig} (M : HolModel sig) (tv : TyEnv) : Type :=
  forall (id : Z) (ty : HTy), ne_car (eval_ty (m_ctor M) tv ty).

Definition default_fv {sig} (M : HolModel sig) (tv : TyEnv) : FvEnv M tv :=
  fun _ ty => ne_wit (eval_ty (m_ctor M) tv ty).

Definition fv_upd {sig} {M : HolModel sig} {tv : TyEnv}
  (fv : FvEnv M tv) (fid : Z) (fty : HTy) (val : ne_car (eval_ty (m_ctor M) tv fty))
  : FvEnv M tv :=
  fun id ty =>
    if Z.eqb id fid then
      match HTy_eq_dec fty ty with
      | left eq => eq_rect fty (fun u => ne_car (eval_ty (m_ctor M) tv u)) val ty eq
      | right _ => fv id ty
      end
    else fv id ty.

Lemma fv_upd_same : forall {sig} (M : HolModel sig) tv (fv : FvEnv M tv) fid fty val,
  fv_upd fv fid fty val fid fty = val.
Proof.
  intros sig M tv fv fid fty val. unfold fv_upd.
  rewrite Z.eqb_refl. destruct (HTy_eq_dec fty fty) as [e | ne]; [| congruence].
  replace e with (@eq_refl HTy fty) by apply (UIP_dec HTy_eq_dec).
  reflexivity.
Qed.

Lemma fv_upd_other : forall {sig} (M : HolModel sig) tv (fv : FvEnv M tv) fid fty val id ty,
  (id <> fid \/ ty <> fty) ->
  fv_upd fv fid fty val id ty = fv id ty.
Proof.
  intros sig M tv fv fid fty val id ty Hneq. unfold fv_upd.
  destruct (Z.eqb id fid) eqn:Eid; [| reflexivity].
  apply Z.eqb_eq in Eid. subst id.
  destruct (HTy_eq_dec fty ty) as [e | _]; [| reflexivity].
  destruct Hneq; congruence.
Qed.

Definition const_val {sig} (M : HolModel sig) (tv : TyEnv)
  (c : Z) (ar : nat) (scheme : HTy) (args : list HTy)
  (Hc : sig_consts sig c = Some (ar, scheme))
  (Hlen : length args = ar)
  (Hlt : ty_vars_lt ar scheme)
  : ne_car (eval_ty (m_ctor M) tv (ty_subst (nth_ty args) scheme)).
Proof.
  pose (raw := eq_rect (sig_consts sig c)
                 (const_carrier (m_ctor M) (map (eval_ty (m_ctor M) tv) args))
                 (m_const M c (map (eval_ty (m_ctor M) tv) args))
                 (Some (ar, scheme)) Hc).
  assert (Heq : eval_ty (m_ctor M) (nth_tv (map (eval_ty (m_ctor M) tv) args)) scheme =
                eval_ty (m_ctor M) tv (ty_subst (nth_ty args) scheme)).
  { rewrite eval_ty_subst. eapply eval_ty_ext_lt; [exact Hlt |].
    intros v Hv. unfold nth_tv, nth_ty. apply nth_map_lt. lia. }
  exact (cast_ne Heq raw).
Defined.

Definition opt_elim {A : Type} {P : option A -> Type} (x : option A)
  (f_some : forall a, x = Some a -> P (Some a))
  (f_none : x = None -> P None) : P x :=
  match x as o return x = o -> P o with
  | Some a => fun H => f_some a H
  | None => fun H => f_none H
  end eq_refl.

Lemma opt_elim_some : forall {A : Type} {P : option A -> Type} (x : option A) (a : A)
  (Hx : x = Some a) f_some f_none,
  eq_rect x P (opt_elim x f_some f_none) (Some a) Hx = f_some a Hx.
Proof.
  intros A P x a Hx f_some f_none. subst x. reflexivity.
Qed.

Lemma opt_elim_some_const : forall {A R : Type} (x : option A) (a : A)
  (Hx : x = Some a) (f_some : forall a0, x = Some a0 -> R) (f_none : x = None -> R),
  opt_elim (P := fun _ => R) x f_some f_none = f_some a Hx.
Proof.
  intros A R x a Hx f_some f_none. subst x. reflexivity.
Qed.

Fixpoint eval_tm {sig} (M : HolModel sig) (tv : TyEnv) (fv : FvEnv M tv)
  (bv : list (SVal M tv)) (t : HTm) : option (SVal M tv) :=
  match t with
  | HTmBVar i ty =>
      match nth_error bv i with
      | Some (existT _ ty' v) =>
          match HTy_eq_dec ty' ty with
          | left eq => Some (existT _ ty (eq_rect ty' (fun u => ne_car (eval_ty (m_ctor M) tv u)) v ty eq))
          | right _ => None
          end
      | None => None
      end
  | HTmFVar id ty =>
      Some (existT _ ty (fv id ty))
  | HTmConst c args =>
      opt_elim (P := fun _ => option (SVal M tv)) (sig_consts sig c)
        (fun p Hc =>
           match Nat.eq_dec (length args) (fst p) with
           | left Hlen =>
               let Hlt := proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (m_sig_wf M))))) c (fst p) (snd p)
                            (eq_trans Hc (f_equal Some (surjective_pairing p)))) in
               Some (existT _ (ty_subst (nth_ty args) (snd p))
                      (const_val M tv c (fst p) (snd p) args
                        (eq_trans Hc (f_equal Some (surjective_pairing p))) Hlen Hlt))
           | right _ => None
           end)
        (fun _ => None)
  | HTmApp f a =>
      match eval_tm M tv fv bv f, eval_tm M tv fv bv a with
      | Some (existT _ tf vf), Some (existT _ ta va) =>
          match tf as tf0 return ne_car (eval_ty (m_ctor M) tv tf0) -> option (SVal M tv) with
          | HTyApp c (d :: r :: nil) => fun vf0 =>
              match Z.eq_dec c EXT_TY_FUN with
              | left Ec =>
                  match HTy_eq_dec ta d with
                  | left Ead =>
                      let vf1 : ne_car (NE_fun (eval_ty (m_ctor M) tv d) (eval_ty (m_ctor M) tv r)) :=
                        eq_rect c (fun c0 => ne_car (eval_ty (m_ctor M) tv (HTyApp c0 (d :: r :: nil)))) vf0 EXT_TY_FUN Ec in
                      let va1 : ne_car (eval_ty (m_ctor M) tv d) :=
                        eq_rect ta (fun u => ne_car (eval_ty (m_ctor M) tv u)) va d Ead in
                      Some (existT _ r (vf1 va1))
                  | right _ => None
                  end
              | right _ => None
              end
          | _ => fun _ => None
          end vf
      | _, _ => None
      end
  | HTmAbs dom bd =>
      match type_of sig (dom :: map (@projT1 _ _) bv) bd with
      | Some r =>
          Some (existT (fun ty => ne_car (eval_ty (m_ctor M) tv ty)) (ty_fun dom r)
            (fun x : ne_car (eval_ty (m_ctor M) tv dom) =>
               match eval_tm M tv fv (existT _ dom x :: bv) bd with
               | Some (existT _ r' vb) =>
                   match HTy_eq_dec r' r with
                   | left Er => eq_rect r' (fun u => ne_car (eval_ty (m_ctor M) tv u)) vb r Er
                   | right _ => ne_wit (eval_ty (m_ctor M) tv r)
                   end
               | None => ne_wit (eval_ty (m_ctor M) tv r)
               end))
      | None => None
      end
  end.

Lemma const_val_irrel : forall {sig} (M : HolModel sig) tv c ar scheme args
  Hc1 Hc2 Hl1 Hl2 Hlt1 Hlt2,
  const_val M tv c ar scheme args Hc1 Hl1 Hlt1 =
  const_val M tv c ar scheme args Hc2 Hl2 Hlt2.
Proof.
  intros. replace Hc1 with Hc2 by apply proof_irrelevance.
  replace Hl1 with Hl2 by apply proof_irrelevance.
  replace Hlt1 with Hlt2 by apply proof_irrelevance.
  reflexivity.
Qed.

Lemma eval_tm_const_eq : forall {sig} (M : HolModel sig) tv fv bv c ar scheme args
  (Hc : sig_consts sig c = Some (ar, scheme))
  (Hlen : length args = ar),
  eval_tm M tv fv bv (HTmConst c args) =
  Some (existT _ (ty_subst (nth_ty args) scheme)
         (const_val M tv c ar scheme args Hc Hlen
           (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (m_sig_wf M))))) c ar scheme Hc)))).
Proof.
  intros sig M tv fv bv c ar scheme args Hc Hlen. simpl.
  rewrite (opt_elim_some_const (sig_consts sig c) (ar, scheme) Hc). simpl.
  destruct (Nat.eq_dec (length args) ar) as [Hl |]; [| congruence].
  f_equal. f_equal. apply const_val_irrel.
Qed.

Lemma eval_tm_app_eq : forall {sig} (M : HolModel sig) tv fv bv f a d r vf va,
  eval_tm M tv fv bv f = Some (existT _ (ty_fun d r) vf) ->
  eval_tm M tv fv bv a = Some (existT _ d va) ->
  eval_tm M tv fv bv (HTmApp f a) = Some (existT _ r (vf va)).
Proof.
  intros sig M tv fv bv f a d r vf va Hf Ha. simpl.
  rewrite Hf, Ha. unfold ty_fun.
  destruct (Z.eq_dec EXT_TY_FUN EXT_TY_FUN) as [Ec |]; [| congruence].
  destruct (HTy_eq_dec d d) as [Ed |]; [| congruence].
  replace Ec with (@eq_refl Z EXT_TY_FUN) by apply proof_irrelevance.
  replace Ed with (@eq_refl HTy d) by apply (UIP_dec HTy_eq_dec).
  reflexivity.
Qed.

Lemma eval_tm_typed : forall {sig} (M : HolModel sig) tv fv bv t ty,
  tm_has_ty sig (map (@projT1 _ _) bv) t ty ->
  exists v : ne_car (eval_ty (m_ctor M) tv ty),
    eval_tm M tv fv bv t = Some (existT _ ty v).
Proof.
  intros sig M tv fv bv t ty H.
  remember (map (@projT1 _ _) bv) as bctx eqn:Eb.
  revert bv Eb.
  induction H as [bctx i ty H H0 | bctx id ty H | bctx c ar scheme args H H0 H1
                 | bctx f a d r Hf IH1 Ha IH2 | bctx dom bd r H H0 IH];
    intros bv Eb; subst bctx.
  - simpl. rewrite nth_error_map in H.
    destruct (nth_error bv i) as [[ty' v] |] eqn:En; simpl in H; [| discriminate].
    inversion H; subst ty'.
    exists v.
    destruct (HTy_eq_dec ty ty) as [e | ne]; [| congruence].
    replace e with (@eq_refl HTy ty) by apply (UIP_dec HTy_eq_dec). reflexivity.
  - eexists. reflexivity.
  - eexists. apply (eval_tm_const_eq M tv fv bv c ar scheme args H H0).
  - destruct (IH1 bv eq_refl) as [vf Hvf].
    destruct (IH2 bv eq_refl) as [va Hva].
    exists (vf va). eapply eval_tm_app_eq; [exact Hvf | exact Hva].
  - pose proof (tm_has_ty_type_of _ _ _ _ H0) as Hto.
    eexists. simpl. rewrite Hto. reflexivity.
Qed.

Lemma eval_tm_eq : forall {sig} (M : HolModel sig) tv fv bv l r ty vl vr,
  eval_tm M tv fv bv l = Some (existT _ ty vl) ->
  eval_tm M tv fv bv r = Some (existT _ ty vr) ->
  eval_tm M tv fv bv (tm_eq ty l r) = Some (existT _ ty_bool (hol_eq (eval_ty (m_ctor M) tv ty) vl vr)).
Proof.
  intros sig M tv fv bv l r ty vl vr Hl Hr.
  unfold tm_eq.
  pose proof (proj1 (proj2 (proj2 (proj2 (m_sig_wf M))))) as Heq_sig.
  assert (Hc : eval_tm M tv fv bv (HTmConst EXT_CONST_EQ (ty :: nil)) =
               Some (existT _ (ty_fun ty (ty_fun ty ty_bool)) (hol_eq (eval_ty (m_ctor M) tv ty)))).
  { rewrite (eval_tm_const_eq M tv fv bv EXT_CONST_EQ 1%nat _ (ty :: nil) Heq_sig eq_refl).
    f_equal. f_equal. unfold const_val. simpl.
    pose proof (m_eq_ok M (eval_ty (m_ctor M) tv ty) Heq_sig) as Hok.
    rewrite Hok, cast_ne_refl. reflexivity. }
  eapply eval_tm_app_eq; [eapply eval_tm_app_eq; [exact Hc | exact Hl] | exact Hr].
Qed.

Lemma eval_tm_abs_apply : forall {sig} (M : HolModel sig) tv fv bv dom bd r fval x vb,
  eval_tm M tv fv bv (HTmAbs dom bd) = Some (existT _ (ty_fun dom r) fval) ->
  eval_tm M tv fv (existT _ dom x :: bv) bd = Some (existT _ r vb) ->
  fval x = vb.
Proof.
  intros sig M tv fv bv dom bd r fval x vb Habs Hbd.
  simpl in Habs. destruct (type_of sig (dom :: map (@projT1 _ _) bv) bd) as [r0 |] eqn:Eto; [| discriminate].
  assert (Hr0 : r0 = r).
  { pose proof (f_equal (option_map (@projT1 _ _)) Habs) as Hty. simpl in Hty.
    unfold ty_fun in Hty. inversion Hty; reflexivity. }
  subst r0. apply Some_existT_inj in Habs. subst fval.
  rewrite Hbd. destruct (HTy_eq_dec r r) as [Er |]; [| congruence].
  replace Er with (@eq_refl HTy r) by apply (UIP_dec HTy_eq_dec).
  reflexivity.
Qed.

Lemma eval_tm_abs_eq : forall {sig} (M : HolModel sig) tv fv bv dom bd r
  (f : ne_car (eval_ty (m_ctor M) tv dom) -> ne_car (eval_ty (m_ctor M) tv r)),
  type_of sig (dom :: map (@projT1 _ _) bv) bd = Some r ->
  (forall x, eval_tm M tv fv (sv M tv dom x :: bv) bd = Some (sv M tv r (f x))) ->
  eval_tm M tv fv bv (HTmAbs dom bd) = Some (sv M tv (ty_fun dom r) f).
Proof.
  intros sig M tv fv bv dom bd r f Hto Hbody.
  change (eval_tm M tv fv bv (HTmAbs dom bd)) with
    (match type_of sig (dom :: map (@projT1 _ _) bv) bd with
     | Some r0 =>
         Some (sv M tv (ty_fun dom r0)
           (fun x => match eval_tm M tv fv (sv M tv dom x :: bv) bd with
                     | Some (existT _ r' vb) =>
                         match HTy_eq_dec r' r0 with
                         | left Er => eq_rect r' (fun u => ne_car (eval_ty (m_ctor M) tv u)) vb r0 Er
                         | right _ => ne_wit (eval_ty (m_ctor M) tv r0)
                         end
                     | None => ne_wit (eval_ty (m_ctor M) tv r0)
                     end))
     | None => None
     end).
  rewrite Hto. f_equal. f_equal. extensionality x.
  rewrite (Hbody x). clean_dec. reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)
(* 6. Semantic Validity, Entailment, Non-Vacuity (`~ holds_in M tm_false`)    *)
(* -------------------------------------------------------------------------- *)

Definition holds_in {sig} (M : HolModel sig) (t : HTm) : Prop :=
  tm_has_ty sig nil t ty_bool /\
  forall tv fv, eval_tm M tv fv nil t = Some (existT _ ty_bool true).

Definition entails {sig} (M : HolModel sig) (hyps : list HTm) (concl : HTm) : Prop :=
  Forall (fun h => tm_has_ty sig nil h ty_bool) hyps /\
  tm_has_ty sig nil concl ty_bool /\
  forall tv fv,
    Forall (fun h => eval_tm M tv fv nil h = Some (existT _ ty_bool true)) hyps ->
    eval_tm M tv fv nil concl = Some (existT _ ty_bool true).

Lemma entails_nil_holds : forall {sig} (M : HolModel sig) c,
  entails M nil c <-> holds_in M c.
Proof.
  intros sig M c. unfold entails, holds_in. split.
  - intros [_ [Ht He]]. split; [exact Ht | intros tv fv; apply He; constructor].
  - intros [Ht He]. repeat split; [constructor | exact Ht | intros tv fv _; apply He].
Qed.

Lemma eval_tm_true : forall {sig} (M : HolModel sig) tv fv bv,
  eval_tm M tv fv bv tm_true = Some (existT _ ty_bool true).
Proof.
  intros sig M tv fv bv. unfold tm_true.
  assert (Hid : eval_tm M tv fv bv (HTmAbs ty_bool (HTmBVar 0%nat ty_bool)) =
                Some (sv M tv (ty_fun ty_bool ty_bool) (fun b : bool => b))).
  { simpl. f_equal. f_equal. extensionality x. clean_dec. reflexivity. }
  erewrite eval_tm_eq; [| exact Hid | exact Hid].
  f_equal. f_equal. apply hol_eq_true. reflexivity.
Qed.

Lemma eval_tm_false : forall {sig} (M : HolModel sig) tv fv bv,
  eval_tm M tv fv bv tm_false = Some (existT _ ty_bool false).
Proof.
  intros sig M tv fv bv. unfold tm_false.
  assert (Hid : eval_tm M tv fv bv (HTmAbs ty_bool (HTmBVar 0%nat ty_bool)) =
                Some (sv M tv (ty_fun ty_bool ty_bool) (fun b : bool => b))).
  { simpl. f_equal. f_equal. extensionality x. clean_dec. reflexivity. }
  assert (Htr : eval_tm M tv fv bv (HTmAbs ty_bool tm_true) =
                Some (sv M tv (ty_fun ty_bool ty_bool) (fun _ : bool => true))).
  { assert (Hto : type_of sig (ty_bool :: map (@projT1 _ _) bv) tm_true = Some ty_bool).
    { apply tm_has_ty_type_of. unfold tm_true, tm_eq.
      destruct (m_sig_wf M) as (Hb & Hf & _ & Heq & _).
      assert (Hwfb : ty_wf sig ty_bool) by (simpl; split; [exact Hb | constructor]).
      assert (Hwfbb : ty_wf sig (ty_fun ty_bool ty_bool)) by (simpl; split; [exact Hf | constructor; [exact Hwfb | constructor; [exact Hwfb | constructor]]]).
      assert (Hid_ty : tm_has_ty sig (ty_bool :: map (@projT1 _ _) bv) (HTmAbs ty_bool (HTmBVar 0%nat ty_bool)) (ty_fun ty_bool ty_bool)).
      { constructor; [exact Hwfb | constructor; [reflexivity | exact Hwfb]]. }
      eapply THT_App; [eapply THT_App; [| exact Hid_ty] | exact Hid_ty].
      change (ty_fun (ty_fun ty_bool ty_bool) (ty_fun (ty_fun ty_bool ty_bool) ty_bool))
        with (ty_subst (nth_ty (ty_fun ty_bool ty_bool :: nil)) (ty_fun (HTyVar 0%nat) (ty_fun (HTyVar 0%nat) ty_bool))).
      econstructor; [exact Heq | reflexivity | constructor; [exact Hwfbb | constructor]]. }
    cbn [eval_tm map]. rewrite Hto. f_equal. f_equal. extensionality x.
    rewrite eval_tm_true. clean_dec. reflexivity. }
  erewrite eval_tm_eq; [| exact Hid | exact Htr].
  f_equal. f_equal. apply hol_eq_false. intro Hfun.
  pose proof (equal_f Hfun false) as Hc. discriminate.
Qed.

Theorem false_never_holds : forall {sig} (M : HolModel sig),
  ~ holds_in M tm_false.
Proof.
  intros sig M [_ He].
  specialize (He (fun _ => NE_bool) (default_fv M (fun _ => NE_bool))).
  rewrite eval_tm_false in He. apply Some_existT_inj in He. discriminate.
Qed.

(* -------------------------------------------------------------------------- *)
(* 7. Semantic Substitution, Abstraction, Weakening, and Model Agreement      *)
(* -------------------------------------------------------------------------- *)

Lemma eval_tm_fv_agree : forall {sig} (M : HolModel sig) tv (fv1 fv2 : FvEnv M tv) bv t,
  (forall id ty, tm_free_in id ty t = true -> fv1 id ty = fv2 id ty) ->
  eval_tm M tv fv1 bv t = eval_tm M tv fv2 bv t.
Proof.
  intros sig M tv fv1 fv2 bv t. revert bv. induction t; intros bv Hag; simpl.
  - reflexivity.
  - f_equal. f_equal. apply Hag. simpl. rewrite Z.eqb_refl.
    apply HTy_eqb_eq; reflexivity.
  - reflexivity.
  - rewrite (IHt1 bv), (IHt2 bv); [reflexivity | |];
      intros id ty Hf; apply Hag; simpl; rewrite Hf; [rewrite orb_true_r | rewrite orb_true_l]; reflexivity.
  - destruct (type_of sig (dom :: map (@projT1 _ _) bv) t); [| reflexivity].
    f_equal. f_equal. extensionality x.
    rewrite (IHt (existT _ dom x :: bv)); [reflexivity |].
    intros id ty Hf. apply Hag; exact Hf.
Qed.

Lemma eval_tm_bv_weaken : forall {sig} (M : HolModel sig) tv fv bv1 bv2 t ty,
  tm_has_ty sig (map (@projT1 _ _) bv1) t ty ->
  eval_tm M tv fv (bv1 ++ bv2) t = eval_tm M tv fv bv1 t.
Proof.
  intros sig M tv fv bv1 bv2 t ty H.
  remember (map (@projT1 _ _) bv1) as bctx eqn:Eb.
  revert bv1 bv2 Eb. induction H; intros bv1 bv2 Eb; subst; simpl.
  - rewrite nth_error_map in H.
    destruct (nth_error bv1 i) as [[ty' v] |] eqn:En; [| discriminate].
    rewrite nth_error_app1; [rewrite En; reflexivity | apply nth_error_Some; congruence].
  - reflexivity.
  - reflexivity.
  - rewrite (IHtm_has_ty1 bv1 bv2 eq_refl), (IHtm_has_ty2 bv1 bv2 eq_refl). reflexivity.
  - pose proof (tm_has_ty_type_of _ _ _ _ H0) as Hto1.
    assert (Hto2 : type_of sig (dom :: map (@projT1 _ _) (bv1 ++ bv2)) bd = Some r).
    { apply tm_has_ty_type_of. rewrite map_app.
      change (dom :: map (@projT1 _ _) bv1 ++ map (@projT1 _ _) bv2)
        with ((dom :: map (@projT1 _ _) bv1) ++ map (@projT1 _ _) bv2).
      apply tm_has_ty_weaken; exact H0. }
    rewrite Hto1, Hto2. f_equal. f_equal. extensionality x.
    change (existT _ dom x :: bv1 ++ bv2) with ((existT _ dom x :: bv1) ++ bv2).
    rewrite (IHtm_has_ty (existT _ dom x :: bv1) bv2 eq_refl). reflexivity.
Qed.

Lemma eval_tm_abstract : forall {sig} (M : HolModel sig) tv fv bv t ty fid fty x,
  ty_wf sig fty ->
  tm_has_ty sig (map (@projT1 _ _) bv) t ty ->
  eval_tm M tv fv (bv ++ existT _ fty x :: nil) (tm_abstract t fid fty (length bv)) =
  eval_tm M tv (fv_upd fv fid fty x) bv t.
Proof.
  intros sig M tv fv bv t ty fid fty x Hfty H.
  remember (map (@projT1 _ _) bv) as bctx eqn:Eb.
  revert bv Eb. induction H; intros bv Eb; subst; simpl.
  - rewrite nth_error_map in H.
    destruct (nth_error bv i) as [[ty' v] |] eqn:En; [| discriminate].
    rewrite nth_error_app1; [rewrite En; reflexivity | apply nth_error_Some; congruence].
  - destruct (Z.eqb id fid) eqn:Eid.
    + apply Z.eqb_eq in Eid. subst id.
      destruct (HTy_eqb ty fty) eqn:Ety; simpl.
      * apply HTy_eqb_eq in Ety. subst ty.
        rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. simpl.
        destruct (HTy_eq_dec fty fty) as [e |]; [| congruence].
        replace e with (@eq_refl HTy fty) by apply (UIP_dec HTy_eq_dec).
        rewrite fv_upd_same. reflexivity.
      * rewrite fv_upd_other; [reflexivity | right; intro Heq; subst; rewrite (proj2 (HTy_eqb_eq _ _) eq_refl) in Ety; discriminate].
    + simpl. rewrite fv_upd_other; [reflexivity | left; apply Z.eqb_neq; exact Eid].
  - reflexivity.
  - rewrite (IHtm_has_ty1 bv eq_refl), (IHtm_has_ty2 bv eq_refl). reflexivity.
  - pose proof (tm_has_ty_type_of _ _ _ _ H0) as Hto1.
    assert (Hto2 : type_of sig (dom :: map (@projT1 _ _) (bv ++ existT _ fty x :: nil))
                           (tm_abstract bd fid fty (S (length bv))) = Some r).
    { apply tm_has_ty_type_of. rewrite map_app. simpl.
      change (dom :: map (@projT1 _ _) bv ++ fty :: nil) with ((dom :: map (@projT1 _ _) bv) ++ fty :: nil).
      replace (S (length bv)) with (length (dom :: map (@projT1 _ _) bv)) by (simpl; rewrite length_map; reflexivity).
      apply tm_has_ty_abstract_closed; auto. }
    rewrite Hto1, Hto2. f_equal. f_equal. extensionality y.
    change (existT _ dom y :: bv ++ existT _ fty x :: nil) with ((existT _ dom y :: bv) ++ existT _ fty x :: nil).
    replace (S (length bv)) with (length (existT _ dom y :: bv)) by reflexivity.
    rewrite (IHtm_has_ty (existT _ dom y :: bv) eq_refl). reflexivity.
Qed.

Lemma eval_tm_inst_bvar : forall {sig} (M : HolModel sig) tv fv bv t ty arg dom va,
  tm_has_ty sig nil arg dom ->
  eval_tm M tv fv nil arg = Some (existT _ dom va) ->
  tm_has_ty sig (map (@projT1 _ _) bv ++ dom :: nil) t ty ->
  eval_tm M tv fv bv (tm_inst_bvar t (length bv) arg) =
  eval_tm M tv fv (bv ++ existT _ dom va :: nil) t.
Proof.
  intros sig M tv fv bv t ty arg dom va Harg Hva H.
  remember (map (@projT1 _ _) bv ++ dom :: nil) as bfull eqn:Eb.
  revert bv Eb. induction H; intros bv Eb; subst; simpl.
  - destruct (Nat.eqb i (length bv)) eqn:Eeq.
    + apply Nat.eqb_eq in Eeq. subst i.
      rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. simpl.
      rewrite nth_error_app2 in H by (rewrite length_map; lia).
      rewrite length_map, Nat.sub_diag in H. simpl in H. inversion H; subst ty.
      clean_dec.
      replace bv with (nil ++ bv) by reflexivity.
      rewrite eval_tm_bv_weaken with (ty := dom); [exact Hva | exact Harg].
    + apply Nat.eqb_neq in Eeq.
      destruct (Nat.ltb (length bv) i) eqn:Elt.
      * exfalso. apply Nat.ltb_lt in Elt.
        assert (Hlen : (length (map (@projT1 _ _) bv ++ dom :: nil) <= i)%nat)
          by (rewrite length_app, length_map; simpl; lia).
        apply nth_error_None in Hlen. congruence.
      * apply Nat.ltb_ge in Elt.
        rewrite nth_error_app1 by lia. reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite (IHtm_has_ty1 bv eq_refl), (IHtm_has_ty2 bv eq_refl). reflexivity.
  - assert (Hto1 : type_of sig (dom0 :: map (@projT1 _ _) bv) (tm_inst_bvar bd (S (length bv)) arg) = Some r).
    { apply tm_has_ty_type_of.
      replace (S (length bv)) with (length (dom0 :: map (@projT1 _ _) bv)) by (simpl; rewrite length_map; reflexivity).
      eapply tm_has_ty_inst_bvar; [exact Harg | exact H0]. }
    assert (Hto2 : type_of sig (dom0 :: map (@projT1 _ _) (bv ++ existT _ dom va :: nil)) bd = Some r).
    { apply tm_has_ty_type_of. rewrite map_app. exact H0. }
    rewrite Hto1, Hto2. f_equal. f_equal. extensionality y.
    change (existT _ dom0 y :: bv ++ existT _ dom va :: nil) with ((existT _ dom0 y :: bv) ++ existT _ dom va :: nil).
    replace (S (length bv)) with (length (existT _ dom0 y :: bv)) by reflexivity.
    rewrite (IHtm_has_ty (existT _ dom0 y :: bv) eq_refl). reflexivity.
Qed.

Lemma eval_tm_subst_fvar : forall {sig} (M : HolModel sig) tv fv bv t ty sub (fv' : FvEnv M tv),
  (forall id ty0, ty_wf sig ty0 -> tm_has_ty sig nil (sub id ty0) ty0) ->
  (forall id ty0, ty_wf sig ty0 -> eval_tm M tv fv nil (sub id ty0) = Some (existT _ ty0 (fv' id ty0))) ->
  tm_has_ty sig (map (@projT1 _ _) bv) t ty ->
  eval_tm M tv fv bv (tm_subst_fvar sub t) = eval_tm M tv fv' bv t.
Proof.
  intros sig M tv fv bv t ty sub fv' Hsty Hsev H.
  remember (map (@projT1 _ _) bv) as bctx eqn:Eb.
  revert bv Eb. induction H; intros bv Eb; subst; simpl.
  - reflexivity.
  - replace bv with (nil ++ bv) by reflexivity.
    rewrite eval_tm_bv_weaken with (ty := ty); [apply Hsev; exact H | apply Hsty; exact H].
  - reflexivity.
  - rewrite (IHtm_has_ty1 bv eq_refl), (IHtm_has_ty2 bv eq_refl). reflexivity.
  - pose proof (tm_has_ty_type_of _ _ _ _ H0) as Hto1.
    assert (Hto2 : type_of sig (dom :: map (@projT1 _ _) bv) (tm_subst_fvar sub bd) = Some r).
    { apply tm_has_ty_type_of. apply tm_has_ty_subst_fvar; auto. }
    rewrite Hto1, Hto2. f_equal. f_equal. extensionality y.
    rewrite (IHtm_has_ty (existT _ dom y :: bv) eq_refl). reflexivity.
Qed.

(* Type substitution semantic lemma (`INST_TYPE`) *)
Definition cast_sval {sig} (M : HolModel sig) (tv : TyEnv) (sub : nat -> HTy)
  (sv : SVal M (fun v => eval_ty (m_ctor M) tv (sub v))) : SVal M tv :=
  match sv with
  | existT _ ty v =>
      existT _ (ty_subst sub ty) (cast_ne (eq_sym (eval_ty_subst (m_ctor M) tv sub ty)) v)
  end.

Lemma map_projT1_cast_sval : forall {sig} (M : HolModel sig) tv sub bv,
  map (@projT1 _ _) (map (cast_sval M tv sub) bv) = map (ty_subst sub) (map (@projT1 _ _) bv).
Proof.
  intros sig M tv sub bv. induction bv as [| [ty v] tl IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma cast_ne_eq_of_eq : forall A B (H1 H2 : A = B) x,
  cast_ne H1 x = cast_ne H2 x.
Proof.
  intros A B H1 H2 x. replace H1 with H2 by apply proof_irrelevance. reflexivity.
Qed.

Lemma existT_cast_eq : forall {I : Type} {F : I -> NE_Set}
  (i1 i2 : I) (A : NE_Set) (x : ne_car A) (H1 : A = F i1) (H2 : A = F i2),
  i1 = i2 ->
  existT (fun i => ne_car (F i)) i1 (cast_ne H1 x) =
  existT (fun i => ne_car (F i)) i2 (cast_ne H2 x).
Proof.
  intros I F i1 i2 A x H1 H2 Hi. subst i2. f_equal. apply cast_ne_eq_of_eq.
Qed.

Lemma eval_tm_const_subst_ty : forall {sig} (M : HolModel sig) tv sub c ar scheme args
  (Hc : sig_consts sig c = Some (ar, scheme))
  (Hl1 : length (map (ty_subst sub) args) = ar)
  (Hl2 : length args = ar)
  (Hlt : ty_vars_lt ar scheme),
  let tv' := fun v => eval_ty (m_ctor M) tv (sub v) in
  existT (fun ty => ne_car (eval_ty (m_ctor M) tv ty))
    (ty_subst (nth_ty (map (ty_subst sub) args)) scheme)
    (const_val M tv c ar scheme (map (ty_subst sub) args) Hc Hl1 Hlt) =
  cast_sval M tv sub
    (existT (fun ty => ne_car (eval_ty (m_ctor M) tv' ty))
      (ty_subst (nth_ty args) scheme)
      (const_val M tv' c ar scheme args Hc Hl2 Hlt)).
Proof.
  intros sig M tv sub c ar scheme args Hc Hl1 Hl2 Hlt tv'.
  assert (Htyeq : ty_subst (nth_ty (map (ty_subst sub) args)) scheme =
                  ty_subst sub (ty_subst (nth_ty args) scheme)).
  { rewrite ty_subst_comp. eapply ty_subst_ext_lt; [exact Hlt |].
    intros v Hv. unfold nth_ty. apply nth_map_lt. lia. }
  assert (Hmap : map (eval_ty (m_ctor M) tv) (map (ty_subst sub) args) =
                 map (eval_ty (m_ctor M) tv') args).
  { rewrite map_map. apply map_ext. intro a. apply eval_ty_subst. }
  unfold cast_sval, const_val.
  match goal with
  | |- existT _ ?i1 (cast_ne ?p1 _) = existT _ ?i2 (cast_ne ?p2 (cast_ne ?p3 _)) =>
      set (P1 := p1); set (P2 := p2); set (P3 := p3)
  end.
  set (P4 := eq_trans P3 P2).
  rewrite (cast_ne_trans _ _ _ P3 P2 P4).
  clearbody P1 P4. clear P2 P3.
  revert P1 P4 Hmap.
  generalize (map (eval_ty (m_ctor M) tv) (map (ty_subst sub) args))
             (map (eval_ty (m_ctor M) tv') args).
  intros ts1 ts2 P1 P4 Hts. subst ts2.
  apply existT_cast_eq. exact Htyeq.
Qed.

Lemma eval_tm_subst_ty : forall {sig} (M : HolModel sig) tv (fv : FvEnv M tv) sub bv t ty,
  (forall v, ty_wf sig (sub v)) ->
  let tv' := fun v => eval_ty (m_ctor M) tv (sub v) in
  let fv' : FvEnv M tv' := fun id ty0 => cast_ne (eval_ty_subst (m_ctor M) tv sub ty0) (fv id (ty_subst sub ty0)) in
  tm_has_ty sig (map (@projT1 _ _) bv) t ty ->
  eval_tm M tv fv (map (cast_sval M tv sub) bv) (tm_subst_ty sub t) =
  option_map (cast_sval M tv sub) (eval_tm M tv' fv' bv t).
Proof.
  intros sig M tv fv sub bv t ty Hsub tv' fv' H.
  remember (map (@projT1 _ _) bv) as bctx eqn:Eb.
  revert bv Eb.
  induction H as [bctx i ty H H0 | bctx id ty H | bctx c ar scheme args H H0 H1
                 | bctx f a d r Hf IH1 Ha IH2 | bctx dom bd r H H0 IH];
    intros bv Eb; subst bctx.
  - simpl. rewrite nth_error_map in H.
    destruct (nth_error bv i) as [[ty' v] |] eqn:En; simpl in H; [| discriminate].
    inversion H; subst ty'.
    unfold tv' in *. rewrite nth_error_map, En. simpl.
    clean_dec. reflexivity.
  - simpl. unfold fv'. f_equal. f_equal.
    rewrite cast_ne_trans with (H3 := eq_refl). rewrite cast_ne_refl. reflexivity.
  - assert (Hl1 : length (map (ty_subst sub) args) = ar) by (rewrite length_map; exact H0).
    simpl tm_subst_ty.
    rewrite (eval_tm_const_eq M tv fv (map (cast_sval M tv sub) bv) c ar scheme (map (ty_subst sub) args) H Hl1).
    rewrite (eval_tm_const_eq M tv' fv' bv c ar scheme args H H0).
    simpl. f_equal. apply eval_tm_const_subst_ty.
  - simpl. rewrite (IH1 bv eq_refl), (IH2 bv eq_refl).
    destruct (eval_tm_typed M tv' fv' bv f (ty_fun d r) Hf) as [vf Hvf].
    destruct (eval_tm_typed M tv' fv' bv a d Ha) as [va Hva].
    rewrite Hvf, Hva. simpl. unfold ty_fun. clean_dec.
    f_equal. f_equal.
    apply (cast_ne_app _ _ _ _ (eq_sym (eval_ty_subst (m_ctor M) tv sub d))
                               (eq_sym (eval_ty_subst (m_ctor M) tv sub r))
                               (eq_sym (eval_ty_subst (m_ctor M) tv sub (ty_fun d r)))).
  - pose proof (tm_has_ty_type_of _ _ _ _ H0) as Hto1.
    assert (Hto2 : type_of sig (ty_subst sub dom :: map (@projT1 _ _) (map (cast_sval M tv sub) bv))
                           (tm_subst_ty sub bd) = Some (ty_subst sub r)).
    { apply tm_has_ty_type_of. rewrite map_projT1_cast_sval.
      change (ty_subst sub dom :: map (ty_subst sub) (map (@projT1 _ _) bv))
        with (map (ty_subst sub) (dom :: map (@projT1 _ _) bv)).
      apply tm_has_ty_subst_ty; [exact (m_sig_wf M) | exact Hsub | exact H0]. }
    simpl tm_subst_ty. cbn [eval_tm map]. unfold tv' in *. rewrite Hto1, Hto2. simpl. f_equal. f_equal.
    apply (cast_ne_lam _ _ _ _ (eval_ty_subst (m_ctor M) tv sub dom)
                               (eval_ty_subst (m_ctor M) tv sub r)
                               (eval_ty_subst (m_ctor M) tv sub (ty_fun dom r))).
    intro x. set (x' := cast_ne (eval_ty_subst (m_ctor M) tv sub dom) x).
    assert (Hx : cast_sval M tv sub (existT _ dom x') = existT _ (ty_subst sub dom) x).
    { unfold cast_sval, x'. f_equal.
      rewrite cast_ne_trans with (H3 := eq_refl). rewrite cast_ne_refl. reflexivity. }
    rewrite <- Hx.
    change (cast_sval M tv sub (existT _ dom x') :: map (cast_sval M tv sub) bv)
      with (map (cast_sval M tv sub) (existT _ dom x' :: bv)).
    rewrite (IH (existT _ dom x' :: bv) eq_refl).
    destruct (eval_tm_typed M tv' fv' (existT _ dom x' :: bv) bd r H0) as [vb Hvb].
    unfold tv' in Hvb. rewrite Hvb. simpl. clean_dec. reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)
(* 8. Semantics of Derived Connectives & Foundational Axioms (ABI §§1.2, 1.3) *)
(* -------------------------------------------------------------------------- *)

Lemma eval_tm_and : forall {sig} (M : HolModel sig) tv fv p q vp vq,
  tm_has_ty sig nil p ty_bool ->
  tm_has_ty sig nil q ty_bool ->
  eval_tm M tv fv nil p = Some (existT _ ty_bool vp) ->
  eval_tm M tv fv nil q = Some (existT _ ty_bool vq) ->
  eval_tm M tv fv nil (tm_and p q) = Some (existT _ ty_bool (andb vp vq)).
Proof.
  intros sig M tv fv p q vp vq Htp Htq Hp Hq.
  unfold tm_and.
  set (bbb := ty_fun ty_bool (ty_fun ty_bool ty_bool)).
  assert (Hwf_b : ty_wf sig ty_bool) by (simpl; split; [exact (proj1 (m_sig_wf M)) | constructor]).
  assert (Hwf_bb : ty_wf sig (ty_fun ty_bool ty_bool)) by (simpl; split; [exact (proj1 (proj2 (m_sig_wf M))) | constructor; [exact Hwf_b | constructor; [exact Hwf_b | constructor]]]).
  assert (Hwf_bbb : ty_wf sig bbb) by (simpl; split; [exact (proj1 (proj2 (m_sig_wf M))) | constructor; [exact Hwf_b | constructor; [exact Hwf_bb | constructor]]]).
  assert (Hl : eval_tm M tv fv nil (HTmAbs bbb (HTmApp (HTmApp (HTmBVar 0%nat bbb) p) q)) =
               Some (sv M tv (ty_fun bbb ty_bool) (fun f : bool -> bool -> bool => f vp vq))).
  { apply eval_tm_abs_eq.
    - simpl map. apply tm_has_ty_type_of.
      eapply THT_App; [eapply THT_App; [apply THT_BVar; [reflexivity | exact Hwf_bbb] |
        change (bbb :: nil) with (nil ++ bbb :: nil); apply tm_has_ty_weaken; exact Htp] |
        change (bbb :: nil) with (nil ++ bbb :: nil); apply tm_has_ty_weaken; exact Htq].
    - intro f.
      assert (Hpw : eval_tm M tv fv (sv M tv bbb f :: nil) p = Some (sv M tv ty_bool vp))
        by (change (sv M tv bbb f :: nil) with (nil ++ sv M tv bbb f :: nil); rewrite (eval_tm_bv_weaken M tv fv nil _ p ty_bool Htp); exact Hp).
      assert (Hqw : eval_tm M tv fv (sv M tv bbb f :: nil) q = Some (sv M tv ty_bool vq))
        by (change (sv M tv bbb f :: nil) with (nil ++ sv M tv bbb f :: nil); rewrite (eval_tm_bv_weaken M tv fv nil _ q ty_bool Htq); exact Hq).
      assert (Hfw : eval_tm M tv fv (sv M tv bbb f :: nil) (HTmBVar 0%nat bbb) = Some (sv M tv bbb f))
        by (simpl; clean_dec; reflexivity).
      eapply eval_tm_app_eq; [eapply eval_tm_app_eq; [exact Hfw | exact Hpw] | exact Hqw]. }
  assert (Hr : eval_tm M tv fv nil (HTmAbs bbb (HTmApp (HTmApp (HTmBVar 0%nat bbb) tm_true) tm_true)) =
               Some (sv M tv (ty_fun bbb ty_bool) (fun f : bool -> bool -> bool => f true true))).
  { assert (Htr : tm_has_ty sig nil tm_true ty_bool).
    { unfold tm_true, tm_eq.
      destruct (m_sig_wf M) as (_ & _ & _ & Heq & _).
      assert (Hid : tm_has_ty sig nil (HTmAbs ty_bool (HTmBVar 0%nat ty_bool)) (ty_fun ty_bool ty_bool))
        by (constructor; [exact Hwf_b | constructor; [reflexivity | exact Hwf_b]]).
      eapply THT_App; [eapply THT_App; [| exact Hid] | exact Hid].
      change (ty_fun (ty_fun ty_bool ty_bool) (ty_fun (ty_fun ty_bool ty_bool) ty_bool))
        with (ty_subst (nth_ty (ty_fun ty_bool ty_bool :: nil)) (ty_fun (HTyVar 0%nat) (ty_fun (HTyVar 0%nat) ty_bool))).
      econstructor; [exact Heq | reflexivity | constructor; [exact Hwf_bb | constructor]]. }
    apply eval_tm_abs_eq.
    - simpl map. apply tm_has_ty_type_of.
      eapply THT_App; [eapply THT_App; [apply THT_BVar; [reflexivity | exact Hwf_bbb] |
        change (bbb :: nil) with (nil ++ bbb :: nil); apply tm_has_ty_weaken; exact Htr] |
        change (bbb :: nil) with (nil ++ bbb :: nil); apply tm_has_ty_weaken; exact Htr].
    - intro f.
      assert (Hfw : eval_tm M tv fv (sv M tv bbb f :: nil) (HTmBVar 0%nat bbb) = Some (sv M tv bbb f))
        by (simpl; clean_dec; reflexivity).
      eapply eval_tm_app_eq; [eapply eval_tm_app_eq; [exact Hfw | apply eval_tm_true] | apply eval_tm_true]. }
  erewrite eval_tm_eq; [| exact Hl | exact Hr].
  f_equal. f_equal.
  destruct vp, vq; simpl.
  - apply hol_eq_true. reflexivity.
  - apply hol_eq_false. intro Hfn. pose proof (equal_f Hfn (fun _ y => y)) as Hc. discriminate.
  - apply hol_eq_false. intro Hfn. pose proof (equal_f Hfn (fun x _ => x)) as Hc. discriminate.
  - apply hol_eq_false. intro Hfn. pose proof (equal_f Hfn (fun x _ => x)) as Hc. discriminate.
Qed.

Lemma eval_tm_imp : forall {sig} (M : HolModel sig) tv fv p q vp vq,
  tm_has_ty sig nil p ty_bool ->
  tm_has_ty sig nil q ty_bool ->
  eval_tm M tv fv nil p = Some (existT _ ty_bool vp) ->
  eval_tm M tv fv nil q = Some (existT _ ty_bool vq) ->
  eval_tm M tv fv nil (tm_imp p q) = Some (existT _ ty_bool (implb vp vq)).
Proof.
  intros sig M tv fv p q vp vq Htp Htq Hp Hq.
  unfold tm_imp.
  erewrite eval_tm_eq; [| apply eval_tm_and; eauto | exact Hp].
  f_equal. f_equal.
  destruct vp, vq; simpl;
    first [apply hol_eq_true; reflexivity | apply hol_eq_false; discriminate].
Qed.

Lemma eval_tm_forall_true : forall {sig} (M : HolModel sig) tv fv fid fty bd,
  ty_wf sig fty ->
  tm_has_ty sig nil bd ty_bool ->
  (eval_tm M tv fv nil (tm_forall fid fty bd) = Some (existT _ ty_bool true) <->
   forall x : ne_car (eval_ty (m_ctor M) tv fty),
     eval_tm M tv (fv_upd fv fid fty x) nil bd = Some (existT _ ty_bool true)).
Proof.
  intros sig M tv fv fid fty bd Hfty Hbd.
  unfold tm_forall.
  assert (Hwf_b : ty_wf sig ty_bool) by (simpl; split; [exact (proj1 (m_sig_wf M)) | constructor]).
  assert (Hwf_bb : ty_wf sig (ty_fun ty_bool ty_bool)) by (simpl; split; [exact (proj1 (proj2 (m_sig_wf M))) | constructor; [exact Hwf_b | constructor; [exact Hwf_b | constructor]]]).
  assert (Htr : tm_has_ty sig nil tm_true ty_bool).
  { unfold tm_true, tm_eq.
    destruct (m_sig_wf M) as (_ & _ & _ & Heq & _).
    assert (Hid : tm_has_ty sig nil (HTmAbs ty_bool (HTmBVar 0%nat ty_bool)) (ty_fun ty_bool ty_bool))
      by (constructor; [exact Hwf_b | constructor; [reflexivity | exact Hwf_b]]).
    eapply THT_App; [eapply THT_App; [| exact Hid] | exact Hid].
    change (ty_fun (ty_fun ty_bool ty_bool) (ty_fun (ty_fun ty_bool ty_bool) ty_bool))
      with (ty_subst (nth_ty (ty_fun ty_bool ty_bool :: nil)) (ty_fun (HTyVar 0%nat) (ty_fun (HTyVar 0%nat) ty_bool))).
    econstructor; [exact Heq | reflexivity | constructor; [exact Hwf_bb | constructor]]. }
  assert (Hto_l : type_of sig (fty :: nil) (tm_abstract bd fid fty 0%nat) = Some ty_bool).
  { apply tm_has_ty_type_of.
    change (fty :: nil) with (nil ++ fty :: nil).
    apply tm_has_ty_abstract_closed; auto. }
  assert (Hto_r : type_of sig (fty :: nil) tm_true = Some ty_bool).
  { apply tm_has_ty_type_of.
    change (fty :: nil) with (nil ++ fty :: nil).
    apply tm_has_ty_weaken; exact Htr. }
  assert (Hl : eval_tm M tv fv nil (HTmAbs fty (tm_abstract bd fid fty 0%nat)) =
               Some (sv M tv (ty_fun fty ty_bool)
                 (fun x => match eval_tm M tv (fv_upd fv fid fty x) nil bd with
                           | Some (existT _ r' vb) =>
                               match HTy_eq_dec r' ty_bool with
                               | left Er => eq_rect r' (fun u => ne_car (eval_ty (m_ctor M) tv u)) vb ty_bool Er
                               | right _ => false
                               end
                           | None => false
                           end))).
  { cbn [eval_tm map]. rewrite Hto_l. f_equal. f_equal. extensionality x.
    pose proof (eval_tm_abstract M tv fv nil bd ty_bool fid fty x Hfty Hbd) as Hab.
    simpl in Hab. rewrite Hab. reflexivity. }
  assert (Hr : eval_tm M tv fv nil (HTmAbs fty tm_true) =
               Some (sv M tv (ty_fun fty ty_bool) (fun _ => true))).
  { cbn [eval_tm map]. rewrite Hto_r. f_equal. f_equal. extensionality x.
    rewrite eval_tm_true. clean_dec. reflexivity. }
  erewrite eval_tm_eq; [| exact Hl | exact Hr].
  split.
  - intro Heq. apply Some_existT_inj in Heq.
    apply (proj1 (hol_eq_true _ _ _)) in Heq. intro x.
    pose proof (equal_f Heq x) as Hx. simpl in Hx.
    destruct (eval_tm_typed M tv (fv_upd fv fid fty x) nil bd ty_bool Hbd) as [vb Hvb].
    rewrite Hvb in Hx.
    destruct (HTy_eq_dec ty_bool ty_bool) as [e |]; [| congruence].
    replace e with (@eq_refl HTy ty_bool) in Hx by apply (UIP_dec HTy_eq_dec).
    simpl in Hx. subst vb. exact Hvb.
  - intro Hall. f_equal. f_equal. apply hol_eq_true. extensionality x.
    rewrite (Hall x).
    destruct (HTy_eq_dec ty_bool ty_bool) as [e |]; [| congruence].
    replace e with (@eq_refl HTy ty_bool) by apply (UIP_dec HTy_eq_dec).
    reflexivity.
Qed.

(* Helper typing lemmas for connectives *)
Lemma tm_has_ty_eq : forall sig bctx ty l r,
  sig_wf sig ->
  tm_has_ty sig bctx l ty ->
  tm_has_ty sig bctx r ty ->
  tm_has_ty sig bctx (tm_eq ty l r) ty_bool.
Proof.
  intros sig bctx ty l r Hsig Hl Hr. unfold tm_eq.
  pose proof (tm_has_ty_wf _ _ _ _ Hsig Hl) as Hw.
  destruct Hsig as (_ & _ & _ & Heq & _).
  eapply THT_App; [eapply THT_App; [| exact Hl] | exact Hr].
  change (ty_fun ty (ty_fun ty ty_bool))
    with (ty_subst (nth_ty (ty :: nil)) (ty_fun (HTyVar 0%nat) (ty_fun (HTyVar 0%nat) ty_bool))).
  econstructor; [exact Heq | reflexivity | constructor; [exact Hw | constructor]].
Qed.

Lemma tm_has_ty_true : forall sig bctx,
  sig_wf sig -> tm_has_ty sig bctx tm_true ty_bool.
Proof.
  intros sig bctx Hsig. unfold tm_true.
  assert (Hwfb : ty_wf sig ty_bool) by (simpl; split; [exact (proj1 Hsig) | constructor]).
  apply tm_has_ty_eq; [exact Hsig | |];
    (constructor; [exact Hwfb | constructor; [reflexivity | exact Hwfb]]).
Qed.

Lemma tm_has_ty_false : forall sig bctx,
  sig_wf sig -> tm_has_ty sig bctx tm_false ty_bool.
Proof.
  intros sig bctx Hsig. unfold tm_false.
  assert (Hwfb : ty_wf sig ty_bool) by (simpl; split; [exact (proj1 Hsig) | constructor]).
  apply tm_has_ty_eq; [exact Hsig
    | constructor; [exact Hwfb | constructor; [reflexivity | exact Hwfb]]
    | constructor; [exact Hwfb | apply tm_has_ty_true; exact Hsig]].
Qed.

Lemma tm_has_ty_and : forall sig p q,
  sig_wf sig ->
  tm_has_ty sig nil p ty_bool ->
  tm_has_ty sig nil q ty_bool ->
  tm_has_ty sig nil (tm_and p q) ty_bool.
Proof.
  intros sig p q Hsig Hp Hq. unfold tm_and.
  set (bbb := ty_fun ty_bool (ty_fun ty_bool ty_bool)).
  assert (Hwfb : ty_wf sig ty_bool) by (simpl; split; [exact (proj1 Hsig) | constructor]).
  assert (Hwfbb : ty_wf sig (ty_fun ty_bool ty_bool)) by (simpl; split; [exact (proj1 (proj2 Hsig)) | constructor; [exact Hwfb | constructor; [exact Hwfb | constructor]]]).
  assert (Hwfbbb : ty_wf sig bbb) by (simpl; split; [exact (proj1 (proj2 Hsig)) | constructor; [exact Hwfb | constructor; [exact Hwfbb | constructor]]]).
  apply tm_has_ty_eq; [exact Hsig | constructor; [exact Hwfbbb |] | constructor; [exact Hwfbbb |]].
  - eapply THT_App; [eapply THT_App; [apply THT_BVar; [reflexivity | exact Hwfbbb] |
      change (bbb :: nil) with (nil ++ bbb :: nil); apply tm_has_ty_weaken; exact Hp] |
      change (bbb :: nil) with (nil ++ bbb :: nil); apply tm_has_ty_weaken; exact Hq].
  - eapply THT_App; [eapply THT_App; [apply THT_BVar; [reflexivity | exact Hwfbbb] |
      apply tm_has_ty_true; exact Hsig] | apply tm_has_ty_true; exact Hsig].
Qed.

Lemma tm_has_ty_imp : forall sig p q,
  sig_wf sig ->
  tm_has_ty sig nil p ty_bool ->
  tm_has_ty sig nil q ty_bool ->
  tm_has_ty sig nil (tm_imp p q) ty_bool.
Proof.
  intros sig p q Hsig Hp Hq. unfold tm_imp.
  apply tm_has_ty_eq; [exact Hsig | apply tm_has_ty_and; auto | exact Hp].
Qed.

Lemma tm_has_ty_forall : forall sig fid fty bd,
  sig_wf sig ->
  ty_wf sig fty ->
  tm_has_ty sig nil bd ty_bool ->
  tm_has_ty sig nil (tm_forall fid fty bd) ty_bool.
Proof.
  intros sig fid fty bd Hsig Hfty Hbd. unfold tm_forall.
  apply tm_has_ty_eq; [exact Hsig | |]; constructor; auto.
  - change (fty :: nil) with (nil ++ fty :: nil). apply tm_has_ty_abstract_closed; auto.
  - apply tm_has_ty_true; exact Hsig.
Qed.

Lemma tm_has_ty_exists : forall sig fid fty bd qid,
  sig_wf sig ->
  ty_wf sig fty ->
  tm_has_ty sig nil bd ty_bool ->
  tm_has_ty sig nil (tm_exists fid fty bd qid) ty_bool.
Proof.
  intros sig fid fty bd qid Hsig Hfty Hbd. unfold tm_exists.
  assert (Hwfb : ty_wf sig ty_bool) by (simpl; split; [exact (proj1 Hsig) | constructor]).
  apply tm_has_ty_forall; [exact Hsig | exact Hwfb |].
  apply tm_has_ty_imp; [exact Hsig | | constructor; exact Hwfb].
  apply tm_has_ty_forall; [exact Hsig | exact Hfty |].
  apply tm_has_ty_imp; [exact Hsig | exact Hbd | constructor; exact Hwfb].
Qed.

Lemma eval_tm_exists_true : forall {sig} (M : HolModel sig) tv fv fid fty bd qid,
  ty_wf sig fty ->
  tm_has_ty sig nil bd ty_bool ->
  tm_free_in qid ty_bool bd = false ->
  (qid <> fid \/ ty_bool <> fty) ->
  (eval_tm M tv fv nil (tm_exists fid fty bd qid) = Some (existT _ ty_bool true) <->
   exists x : ne_car (eval_ty (m_ctor M) tv fty),
     eval_tm M tv (fv_upd fv fid fty x) nil bd = Some (existT _ ty_bool true)).
Proof.
  intros sig M tv fv fid fty bd qid Hfty Hbd Hnf Hneq.
  pose proof (m_sig_wf M) as Hsig.
  assert (Hwfb : ty_wf sig ty_bool) by (simpl; split; [exact (proj1 Hsig) | constructor]).
  unfold tm_exists.
  rewrite eval_tm_forall_true; [| exact Hwfb | apply tm_has_ty_imp; [exact Hsig | apply tm_has_ty_forall; [exact Hsig | exact Hfty | apply tm_has_ty_imp; [exact Hsig | exact Hbd | constructor; exact Hwfb]] | constructor; exact Hwfb]].
  split.
  - intro Hall.
    specialize (Hall false).
    destruct (eval_tm_typed M tv (fv_upd fv qid ty_bool false) nil
                (tm_forall fid fty (tm_imp bd (HTmFVar qid ty_bool))) ty_bool
                (tm_has_ty_forall _ _ _ _ Hsig Hfty (tm_has_ty_imp _ _ _ Hsig Hbd (THT_FVar _ _ _ _ Hwfb))))
      as [vf Hvf].
    assert (Hqval : eval_tm M tv (fv_upd fv qid ty_bool false) nil (HTmFVar qid ty_bool) = Some (existT _ ty_bool false)).
    { simpl. rewrite fv_upd_same. reflexivity. }
    erewrite eval_tm_imp in Hall; [| apply tm_has_ty_forall; [exact Hsig | exact Hfty | apply tm_has_ty_imp; [exact Hsig | exact Hbd | constructor; exact Hwfb]] | constructor; exact Hwfb | exact Hvf | exact Hqval].
    apply Some_existT_inj in Hall.
    destruct vf; [discriminate |].
    (* vf = false, so the inner forall is not true *)
    destruct (excluded_middle_informative (exists x, eval_tm M tv (fv_upd fv fid fty x) nil bd = Some (existT _ ty_bool true)))
      as [Hex | Hno]; [exact Hex |].
    exfalso.
    assert (Hfa : eval_tm M tv (fv_upd fv qid ty_bool false) nil
                    (tm_forall fid fty (tm_imp bd (HTmFVar qid ty_bool))) = Some (existT _ ty_bool true)).
    { apply eval_tm_forall_true; [exact Hfty | apply tm_has_ty_imp; [exact Hsig | exact Hbd | constructor; exact Hwfb] |].
      intro x.
      destruct (eval_tm_typed M tv (fv_upd fv fid fty x) nil bd ty_bool Hbd) as [vb Hvb].
      assert (Hvb' : eval_tm M tv (fv_upd (fv_upd fv qid ty_bool false) fid fty x) nil bd = Some (existT _ ty_bool vb)).
      { rewrite <- Hvb. apply eval_tm_fv_agree. intros id ty Hfi.
        destruct (Z.eq_dec id fid); [destruct (HTy_eq_dec ty fty) |].
        - subst. rewrite !fv_upd_same. reflexivity.
        - rewrite (fv_upd_other M tv _ fid fty x id ty (or_intror n)).
          rewrite (fv_upd_other M tv fv fid fty x id ty (or_intror n)).
          apply fv_upd_other.
          destruct (Z.eq_dec id qid); [destruct (HTy_eq_dec ty ty_bool) |]; [subst; congruence | right; assumption | left; assumption].
        - rewrite (fv_upd_other M tv _ fid fty x id ty (or_introl n)).
          rewrite (fv_upd_other M tv fv fid fty x id ty (or_introl n)).
          apply fv_upd_other.
          destruct (Z.eq_dec id qid); [destruct (HTy_eq_dec ty ty_bool) |]; [subst; congruence | right; assumption | left; assumption]. }
      assert (Hqv' : eval_tm M tv (fv_upd (fv_upd fv qid ty_bool false) fid fty x) nil (HTmFVar qid ty_bool) = Some (existT _ ty_bool false)).
      { simpl. rewrite fv_upd_other; [rewrite fv_upd_same; reflexivity | exact Hneq]. }
      erewrite eval_tm_imp; [| exact Hbd | constructor; exact Hwfb | exact Hvb' | exact Hqv'].
      destruct vb; [exfalso; apply Hno; exists x; exact Hvb | reflexivity]. }
    rewrite Hfa in Hvf. apply Some_existT_inj in Hvf. discriminate.
  - intros [x Hx] q.
    destruct (eval_tm_typed M tv (fv_upd fv qid ty_bool q) nil
                (tm_forall fid fty (tm_imp bd (HTmFVar qid ty_bool))) ty_bool
                (tm_has_ty_forall _ _ _ _ Hsig Hfty (tm_has_ty_imp _ _ _ Hsig Hbd (THT_FVar _ _ _ _ Hwfb))))
      as [vf Hvf].
    assert (Hqval : eval_tm M tv (fv_upd fv qid ty_bool q) nil (HTmFVar qid ty_bool) = Some (existT _ ty_bool q)).
    { simpl. rewrite fv_upd_same. reflexivity. }
    erewrite eval_tm_imp; [| apply tm_has_ty_forall; [exact Hsig | exact Hfty | apply tm_has_ty_imp; [exact Hsig | exact Hbd | constructor; exact Hwfb]] | constructor; exact Hwfb | exact Hvf | exact Hqval].
    destruct vf; [| reflexivity].
    pose proof (proj1 (eval_tm_forall_true M tv (fv_upd fv qid ty_bool q) fid fty (tm_imp bd (HTmFVar qid ty_bool)) Hfty (tm_has_ty_imp _ _ _ Hsig Hbd (THT_FVar _ _ _ _ Hwfb))) Hvf) as Hvf'.
    specialize (Hvf' x).
    assert (Hvb' : eval_tm M tv (fv_upd (fv_upd fv qid ty_bool q) fid fty x) nil bd = Some (existT _ ty_bool true)).
    { rewrite <- Hx. apply eval_tm_fv_agree. intros id ty Hfi.
      destruct (Z.eq_dec id fid); [destruct (HTy_eq_dec ty fty) |].
      - subst. rewrite !fv_upd_same. reflexivity.
      - rewrite (fv_upd_other M tv _ fid fty x id ty (or_intror n)).
        rewrite (fv_upd_other M tv fv fid fty x id ty (or_intror n)).
        apply fv_upd_other.
        destruct (Z.eq_dec id qid); [destruct (HTy_eq_dec ty ty_bool) |]; [subst; congruence | right; assumption | left; assumption].
      - rewrite (fv_upd_other M tv _ fid fty x id ty (or_introl n)).
        rewrite (fv_upd_other M tv fv fid fty x id ty (or_introl n)).
        apply fv_upd_other.
        destruct (Z.eq_dec id qid); [destruct (HTy_eq_dec ty ty_bool) |]; [subst; congruence | right; assumption | left; assumption]. }
    assert (Hqv' : eval_tm M tv (fv_upd (fv_upd fv qid ty_bool q) fid fty x) nil (HTmFVar qid ty_bool) = Some (existT _ ty_bool q)).
    { simpl. rewrite fv_upd_other; [rewrite fv_upd_same; reflexivity | exact Hneq]. }
    erewrite eval_tm_imp in Hvf'; [| exact Hbd | constructor; exact Hwfb | exact Hvb' | exact Hqv'].
    apply Some_existT_inj in Hvf'. simpl in Hvf'. subst q. reflexivity.
Qed.

(* Foundational Axioms Soundness (0x07 = AX_ETA | AX_CHOICE | AX_INFINITY) *)
Lemma ax_eta_valid : forall {sig} (M : HolModel sig), holds_in M ax_eta.
Proof.
  intros sig M. pose proof (m_sig_wf M) as Hsig.
  unfold holds_in, ax_eta.
  set (t0 := HTyVar 0%nat). set (t1 := HTyVar 1%nat). set (ft := ty_fun t0 t1).
  assert (Hwf0 : ty_wf sig t0) by exact I.
  assert (Hwf1 : ty_wf sig t1) by exact I.
  assert (Hwfft : ty_wf sig ft) by (simpl; split; [exact (proj1 (proj2 Hsig)) | constructor; [exact I | constructor; [exact I | constructor]]]).
  split.
  - apply tm_has_ty_eq; [exact Hsig | | constructor; exact Hwfft].
    constructor; [exact Hwf0 |].
    eapply THT_App; [constructor; exact Hwfft | constructor; [reflexivity | exact Hwf0]].
  - intros tv fv.
    assert (Hlhs : eval_tm M tv fv nil (HTmAbs t0 (HTmApp (HTmFVar 0 ft) (HTmBVar 0%nat t0))) =
                   Some (sv M tv ft (fun x => fv 0 ft x))).
    { apply eval_tm_abs_eq.
      - simpl map. apply tm_has_ty_type_of. eapply THT_App; [constructor; exact Hwfft | constructor; [reflexivity | exact Hwf0]].
      - intro x.
        assert (Hbv : eval_tm M tv fv (sv M tv t0 x :: nil) (HTmBVar 0%nat t0) = Some (sv M tv t0 x))
          by (simpl; clean_dec; reflexivity).
        eapply eval_tm_app_eq; [reflexivity | exact Hbv]. }
    erewrite eval_tm_eq; [| exact Hlhs | reflexivity].
    f_equal. f_equal. apply hol_eq_true. extensionality x. reflexivity.
Qed.

Lemma ax_choice_valid : forall {sig} (M : HolModel sig), holds_in M ax_choice.
Proof.
  intros sig M. pose proof (m_sig_wf M) as Hsig.
  unfold holds_in, ax_choice.
  set (t0 := HTyVar 0%nat). set (pb := ty_fun t0 ty_bool).
  assert (Hwf0 : ty_wf sig t0) by exact I.
  assert (Hwfb : ty_wf sig ty_bool) by (simpl; split; [exact (proj1 Hsig) | constructor]).
  assert (Hwfpb : ty_wf sig pb) by (simpl; split; [exact (proj1 (proj2 Hsig)) | constructor; [exact I | constructor; [exact Hwfb | constructor]]]).
  assert (Hpx_ty : tm_has_ty sig nil (HTmApp (HTmFVar 0 pb) (HTmFVar 1 t0)) ty_bool)
    by (eapply THT_App; constructor; auto).
  assert (Hpcp_ty : tm_has_ty sig nil (HTmApp (HTmFVar 0 pb) (HTmApp (HTmConst EXT_CONST_CHOICE (t0 :: nil)) (HTmFVar 0 pb))) ty_bool).
  { eapply THT_App; [constructor; exact Hwfpb |].
    eapply THT_App; [| constructor; exact Hwfpb].
    change (ty_fun pb t0) with (ty_subst (nth_ty (t0 :: nil)) (ty_fun (ty_fun (HTyVar 0%nat) ty_bool) (HTyVar 0%nat))).
    econstructor; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Hsig))))) | reflexivity | constructor; [exact Hwf0 | constructor]]. }
  split; [apply tm_has_ty_imp; auto |].
  intros tv fv.
  assert (Hpx : eval_tm M tv fv nil (HTmApp (HTmFVar 0 pb) (HTmFVar 1 t0)) =
                Some (existT _ ty_bool (fv 0 pb (fv 1 t0)))).
  { eapply eval_tm_app_eq; reflexivity. }
  assert (Hch : eval_tm M tv fv nil (HTmConst EXT_CONST_CHOICE (t0 :: nil)) =
                Some (existT _ (ty_fun pb t0) (hol_choice (tv 0%nat)))).
  { pose proof (proj1 (proj2 (proj2 (proj2 (proj2 Hsig))))) as Hcs.
    rewrite (eval_tm_const_eq M tv fv nil EXT_CONST_CHOICE 1%nat _ (t0 :: nil) Hcs eq_refl).
    f_equal. f_equal. unfold const_val. simpl.
    pose proof (m_ch_ok M (tv 0%nat) Hcs) as Hok.
    rewrite Hok, cast_ne_refl. reflexivity. }
  assert (Hpcp : eval_tm M tv fv nil (HTmApp (HTmFVar 0 pb) (HTmApp (HTmConst EXT_CONST_CHOICE (t0 :: nil)) (HTmFVar 0 pb))) =
                 Some (existT _ ty_bool (fv 0 pb (hol_choice (tv 0%nat) (fv 0 pb))))).
  { eapply eval_tm_app_eq; [reflexivity |]. eapply eval_tm_app_eq; [exact Hch | reflexivity]. }
  erewrite eval_tm_imp; [| exact Hpx_ty | exact Hpcp_ty | exact Hpx | exact Hpcp].
  f_equal. f_equal.
  destruct (fv 0 pb (fv 1 t0)) eqn:E; [| reflexivity].
  simpl. apply hol_choice_spec with (x := fv 1 t0). exact E.
Qed.

Lemma ax_infinity_valid : forall {sig} (M : HolModel sig), holds_in M ax_infinity.
Proof.
  intros sig M. pose proof (m_sig_wf M) as Hsig.
  unfold holds_in, ax_infinity.
  set (ii := ty_fun ty_ind ty_ind).
  assert (Hwfi : ty_wf sig ty_ind) by (simpl; split; [exact (proj1 (proj2 (proj2 Hsig))) | constructor]).
  assert (Hwfii : ty_wf sig ii) by (simpl; split; [exact (proj1 (proj2 Hsig)) | constructor; [exact Hwfi | constructor; [exact Hwfi | constructor]]]).
  set (f := HTmFVar 0 ii). set (x := HTmFVar 1 ty_ind). set (y := HTmFVar 2 ty_ind).
  set (fx := HTmApp f x). set (fy := HTmApp f y).
  assert (Hfx_ty : tm_has_ty sig nil fx ty_ind) by (eapply THT_App; constructor; auto).
  assert (Hfy_ty : tm_has_ty sig nil fy ty_ind) by (eapply THT_App; constructor; auto).
  assert (Hinj_ty : tm_has_ty sig nil (tm_forall 1 ty_ind (tm_forall 2 ty_ind (tm_imp (tm_eq ty_ind fx fy) (tm_eq ty_ind x y)))) ty_bool).
  { apply tm_has_ty_forall; [exact Hsig | exact Hwfi |].
    apply tm_has_ty_forall; [exact Hsig | exact Hwfi |].
    apply tm_has_ty_imp; [exact Hsig | apply tm_has_ty_eq; auto | apply tm_has_ty_eq; [exact Hsig | constructor; exact Hwfi | constructor; exact Hwfi]]. }
  assert (Hsurj_ty : tm_has_ty sig nil (tm_forall 2 ty_ind (tm_exists 1 ty_ind (tm_eq ty_ind fx y) 10)) ty_bool).
  { apply tm_has_ty_forall; [exact Hsig | exact Hwfi |].
    apply tm_has_ty_exists; [exact Hsig | exact Hwfi |].
    apply tm_has_ty_eq; [exact Hsig | exact Hfx_ty | constructor; exact Hwfi]. }
  assert (Hnsurj_ty : tm_has_ty sig nil (tm_imp (tm_forall 2 ty_ind (tm_exists 1 ty_ind (tm_eq ty_ind fx y) 10)) tm_false) ty_bool)
    by (apply tm_has_ty_imp; [exact Hsig | exact Hsurj_ty | apply tm_has_ty_false; exact Hsig]).
  assert (Hboth_ty : tm_has_ty sig nil (tm_and (tm_forall 1 ty_ind (tm_forall 2 ty_ind (tm_imp (tm_eq ty_ind fx fy) (tm_eq ty_ind x y))))
                                               (tm_imp (tm_forall 2 ty_ind (tm_exists 1 ty_ind (tm_eq ty_ind fx y) 10)) tm_false)) ty_bool)
    by (apply tm_has_ty_and; auto).
  split; [apply tm_has_ty_exists; auto |].
  intros tv fv.
  rewrite eval_tm_exists_true; [| exact Hwfii | exact Hboth_ty | reflexivity | left; lia].
  (* Witness: successor S : nat -> nat *)
  exists S.
  set (fv0 := fv_upd fv 0 ii S).
  assert (Hinj_true : eval_tm M tv fv0 nil (tm_forall 1 ty_ind (tm_forall 2 ty_ind (tm_imp (tm_eq ty_ind fx fy) (tm_eq ty_ind x y)))) = Some (existT _ ty_bool true)).
  { rewrite eval_tm_forall_true; [| exact Hwfi | apply tm_has_ty_forall; [exact Hsig | exact Hwfi | apply tm_has_ty_imp; [exact Hsig | apply tm_has_ty_eq; auto | apply tm_has_ty_eq; [exact Hsig | constructor; exact Hwfi | constructor; exact Hwfi]]]].
    intro nx.
    rewrite eval_tm_forall_true; [| exact Hwfi | apply tm_has_ty_imp; [exact Hsig | apply tm_has_ty_eq; auto | apply tm_has_ty_eq; [exact Hsig | constructor; exact Hwfi | constructor; exact Hwfi]]].
    intro ny.
    set (fv2 := fv_upd (fv_upd fv0 1 ty_ind nx) 2 ty_ind ny).
    assert (Hefx : eval_tm M tv fv2 nil fx = Some (existT _ ty_ind (S nx))).
    { eapply eval_tm_app_eq; simpl; unfold fv2, fv0; [rewrite !fv_upd_other by (left; lia); rewrite fv_upd_same; reflexivity | rewrite fv_upd_other by (left; lia); rewrite fv_upd_same; reflexivity]. }
    assert (Hefy : eval_tm M tv fv2 nil fy = Some (existT _ ty_ind (S ny))).
    { eapply eval_tm_app_eq; simpl; unfold fv2, fv0; [rewrite !fv_upd_other by (left; lia); rewrite fv_upd_same; reflexivity | rewrite fv_upd_same; reflexivity]. }
    assert (Hex : eval_tm M tv fv2 nil x = Some (existT _ ty_ind nx)) by (simpl; unfold fv2; rewrite fv_upd_other by (left; lia); rewrite fv_upd_same; reflexivity).
    assert (Hey : eval_tm M tv fv2 nil y = Some (existT _ ty_ind ny)) by (simpl; unfold fv2; rewrite fv_upd_same; reflexivity).
    erewrite eval_tm_imp; [| apply tm_has_ty_eq; auto | apply tm_has_ty_eq; [exact Hsig | constructor; exact Hwfi | constructor; exact Hwfi] |
      eapply eval_tm_eq; [exact Hefx | exact Hefy] | eapply eval_tm_eq; [exact Hex | exact Hey]].
    f_equal. f_equal.
    change (eval_ty (m_ctor M) tv ty_ind) with NE_ind.
    destruct (hol_eq NE_ind (S nx) (S ny)) eqn:E1; [| reflexivity].
    apply (proj1 (hol_eq_true _ _ _)) in E1. simpl. apply hol_eq_true. lia. }
  assert (Hnsurj_true : eval_tm M tv fv0 nil (tm_imp (tm_forall 2 ty_ind (tm_exists 1 ty_ind (tm_eq ty_ind fx y) 10)) tm_false) = Some (existT _ ty_bool true)).
  { destruct (eval_tm_typed M tv fv0 nil (tm_forall 2 ty_ind (tm_exists 1 ty_ind (tm_eq ty_ind fx y) 10)) ty_bool Hsurj_ty) as [vs Hvs].
    erewrite eval_tm_imp; [| exact Hsurj_ty | apply tm_has_ty_false; exact Hsig | exact Hvs | apply eval_tm_false].
    destruct vs; [| reflexivity].
    exfalso.
    rewrite eval_tm_forall_true in Hvs; [| exact Hwfi | apply tm_has_ty_exists; [exact Hsig | exact Hwfi | apply tm_has_ty_eq; [exact Hsig | exact Hfx_ty | constructor; exact Hwfi]]].
    specialize (Hvs 0%nat).
    rewrite eval_tm_exists_true in Hvs; [| exact Hwfi | apply tm_has_ty_eq; [exact Hsig | exact Hfx_ty | constructor; exact Hwfi] | reflexivity | left; lia].
    destruct Hvs as [nx Hnx].
    set (fv2 := fv_upd (fv_upd fv0 2 ty_ind 0%nat) 1 ty_ind nx).
    assert (Hefx : eval_tm M tv fv2 nil fx = Some (existT _ ty_ind (S nx))).
    { eapply eval_tm_app_eq; simpl; unfold fv2, fv0; [rewrite !fv_upd_other by (left; lia); rewrite fv_upd_same; reflexivity | rewrite fv_upd_same; reflexivity]. }
    assert (Hey : eval_tm M tv fv2 nil y = Some (existT _ ty_ind 0%nat))
      by (simpl; unfold fv2; rewrite fv_upd_other by (left; lia); rewrite fv_upd_same; reflexivity).
    erewrite eval_tm_eq in Hnx; [| exact Hefx | exact Hey].
    apply Some_existT_inj in Hnx.
    apply (proj1 (hol_eq_true _ _ _)) in Hnx. discriminate. }
  erewrite eval_tm_and; [| exact Hinj_ty | exact Hnsurj_ty | exact Hinj_true | exact Hnsurj_true].
  reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)
(* 9. Conservative Model Extensions (DEF_CONST, DEF_TYPE, sig_extends)        *)
(* -------------------------------------------------------------------------- *)

Definition model_extends {sig' sig : HolSig} (M' : HolModel sig') (M : HolModel sig) : Prop :=
  sig_extends sig' sig /\
  (forall c ts, sig_ctors sig c = Some (length ts) -> m_ctor M' c ts = m_ctor M c ts) /\
  (forall c ar sc ts (H1 : sig_consts sig c = Some (ar, sc)) (H2 : sig_consts sig' c = Some (ar, sc)),
     length ts = ar ->
     forall (Ety : eval_ty (m_ctor M) (nth_tv ts) sc = eval_ty (m_ctor M') (nth_tv ts) sc),
       cast_ne Ety
         (eq_rect (sig_consts sig c) (const_carrier (m_ctor M) ts) (m_const M c ts) (Some (ar, sc)) H1) =
       eq_rect (sig_consts sig' c) (const_carrier (m_ctor M') ts) (m_const M' c ts) (Some (ar, sc)) H2).

Lemma model_extends_refl : forall {sig} (M : HolModel sig), model_extends M M.
Proof.
  intros sig M. split; [apply sig_extends_refl | split; [auto |]].
  intros c ar sc ts H1 H2 Hlen Ety.
  replace H1 with H2 by apply proof_irrelevance.
  rewrite cast_ne_refl. reflexivity.
Qed.

Lemma model_extends_trans : forall {s3 s2 s1} (M3 : HolModel s3) (M2 : HolModel s2) (M1 : HolModel s1),
  model_extends M3 M2 -> model_extends M2 M1 -> model_extends M3 M1.
Proof.
  intros s3 s2 s1 M3 M2 M1 [He23 [Hct23 Hcn23]] [He12 [Hct12 Hcn12]].
  split; [| split].
  - eapply sig_extends_trans; eauto.
  - intros c ts Hc. rewrite Hct23; [apply Hct12; exact Hc | apply (proj1 He12); exact Hc].
  - intros c ar sc ts H1 H3 Hlen E13.
    pose proof (proj2 He12 _ _ _ H1) as H2.
    assert (E12 : eval_ty (m_ctor M1) (nth_tv ts) sc = eval_ty (m_ctor M2) (nth_tv ts) sc).
    { eapply eval_ty_sig_agree with (sig := s1);
      [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (m_sig_wf M1))))) _ _ _ H1)) |
       intros c0 ts0 Hc0; symmetry; apply Hct12; exact Hc0]. }
    assert (E23 : eval_ty (m_ctor M2) (nth_tv ts) sc = eval_ty (m_ctor M3) (nth_tv ts) sc).
    { eapply eval_ty_sig_agree with (sig := s2);
      [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (m_sig_wf M2))))) _ _ _ H2)) |
       intros c0 ts0 Hc0; symmetry; apply Hct23; exact Hc0]. }
    rewrite <- (cast_ne_trans _ _ _ E12 E23 E13).
    rewrite (Hcn12 _ _ _ _ H1 H2 Hlen E12).
    apply (Hcn23 _ _ _ _ H2 H3 Hlen E23).
Qed.

(* Agreement of eval_tm across any conservative model extension *)
Lemma eval_tm_model_extends : forall {sig' sig} (M' : HolModel sig') (M : HolModel sig)
  tv fv fv' bv bv' t ty,
  model_extends M' M ->
  tm_has_ty sig (map (@projT1 _ _) bv) t ty ->
  (forall id ty0, ty_wf sig ty0 ->
     forall (Et : eval_ty (m_ctor M) tv ty0 = eval_ty (m_ctor M') tv ty0),
       cast_ne Et (fv id ty0) = fv' id ty0) ->
  List.Forall2 (fun sv sv' =>
    projT1 sv = projT1 sv' /\
    ty_wf sig (projT1 sv) /\
    forall (Et : eval_ty (m_ctor M) tv (projT1 sv) = eval_ty (m_ctor M') tv (projT1 sv')),
      cast_ne Et (projT2 sv) = projT2 sv') bv bv' ->
  exists v v' (Et : eval_ty (m_ctor M) tv ty = eval_ty (m_ctor M') tv ty),
    eval_tm M tv fv bv t = Some (existT _ ty v) /\
    eval_tm M' tv fv' bv' t = Some (existT _ ty v') /\
    cast_ne Et v = v'.
Proof.
  intros sig' sig M' M tv fv fv' bv bv' t ty Hm Hty Hfv Hbv.
  destruct Hm as [Hext [Hct Hcn]].
  assert (Hty_ag : forall u, ty_wf sig u -> eval_ty (m_ctor M) tv u = eval_ty (m_ctor M') tv u).
  { intros u Hu. eapply eval_ty_sig_agree; [exact Hu | intros; symmetry; apply Hct; auto]. }
  assert (Hmap_bv : forall (b1 : list (SVal M tv)) (b2 : list (SVal M' tv)),
    Forall2 (fun sv sv' =>
      projT1 sv = projT1 sv' /\
      ty_wf sig (projT1 sv) /\
      forall (Et : eval_ty (m_ctor M) tv (projT1 sv) = eval_ty (m_ctor M') tv (projT1 sv')),
        cast_ne Et (projT2 sv) = projT2 sv') b1 b2 ->
    map (@projT1 _ _) b1 = map (@projT1 _ _) b2).
  { intros b1 b2 Hb. induction Hb; simpl; [reflexivity | f_equal; [exact (proj1 H) | exact IHHb]]. }
  remember (map (@projT1 _ _) bv) as bctx eqn:Eb.
  revert bv bv' Eb Hbv. induction Hty; intros bv bv' Eb Hbv; subst; simpl.
  - rewrite nth_error_map in H.
    destruct (nth_error bv i) as [[ty1 v1] |] eqn:En1; simpl in H; [| discriminate].
    inversion H; subst ty1.
    assert (Hget : exists v2, nth_error bv' i = Some (existT _ ty v2) /\
      forall Et : eval_ty (m_ctor M) tv ty = eval_ty (m_ctor M') tv ty, cast_ne Et v1 = v2).
    { revert i En1. induction Hbv as [| x0 y l0 l'0 Hhd Htl IHH]; intros [| i'] En1; simpl in *; try discriminate.
      - inversion En1; subst. destruct y as [ty2 v2]; simpl in *.
        destruct Hhd as [Heqt [_ Hcast]]. subst ty2. exists v2. split; [reflexivity | exact Hcast].
      - apply IHH; exact En1. }
    destruct Hget as [v2 [En2 Hcast]].
    exists v1, v2, (Hty_ag ty H0). repeat split; simpl; auto.
    + try rewrite En1; clean_dec; reflexivity.
    + try rewrite En2; clean_dec; reflexivity.
  - exists (fv id ty), (fv' id ty), (Hty_ag ty H). repeat split; auto.
  - pose proof (proj2 Hext _ _ _ H) as H'.
    pose proof (tm_has_ty_wf _ _ _ _ (m_sig_wf M) (THT_Const _ nil _ _ _ _ H eq_refl H1)) as Hwf_res.
    eexists. eexists. exists (Hty_ag _ Hwf_res).
    split; [apply (eval_tm_const_eq M tv fv bv c (length args) scheme args H eq_refl) |].
    split; [apply (eval_tm_const_eq M' tv fv' bv' c (length args) scheme args H' eq_refl) |].
    unfold const_val.
    assert (Hmap_ts : map (eval_ty (m_ctor M) tv) args = map (eval_ty (m_ctor M') tv) args).
    { clear - H1 Hty_ag. induction H1; simpl; [reflexivity | f_equal; [apply Hty_ag; assumption | exact IHForall]]. }
    match goal with
    | |- cast_ne ?e0 (cast_ne ?e1 _) = cast_ne ?e2 _ =>
        set (E0 := e0); set (E1 := e1); set (E2 := e2)
    end.
    set (E3 := eq_trans E1 E0).
    rewrite (cast_ne_trans _ _ _ E1 E0 E3).
    clearbody E3 E2. clear E0 E1.
    assert (Hts_len : length (map (eval_ty (m_ctor M) tv) args) = length args) by apply length_map.
    revert E3 E2 Hmap_ts Hts_len.
    generalize (map (eval_ty (m_ctor M) tv) args) (map (eval_ty (m_ctor M') tv) args).
    intros ts1 ts2 E10 E2 Hts Hlen1. subst ts2.
    assert (Esc : eval_ty (m_ctor M) (nth_tv ts1) scheme = eval_ty (m_ctor M') (nth_tv ts1) scheme).
    { eapply eval_ty_sig_agree with (sig := sig);
      [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (m_sig_wf M))))) _ _ _ H)) |
       intros c0 ts0 Hc0; symmetry; apply Hct; exact Hc0]. }
    rewrite <- (cast_ne_trans _ _ _ Esc E2 E10). f_equal.
    apply (Hcn c (length args) scheme ts1 H H' Hlen1).
  - destruct (IHHty1 bv bv' eq_refl Hbv) as [vf [vf' [Efun [Hvf [Hvf' Hcf]]]]].
    destruct (IHHty2 bv bv' eq_refl Hbv) as [va [va' [Ed [Hva [Hva' Hca]]]]].
    pose proof (tm_has_ty_wf _ _ _ _ (m_sig_wf M) (THT_App _ _ _ _ _ _ Hty1 Hty2)) as Hwfr.
    pose proof (Hty_ag r Hwfr) as Er.
    exists (vf va), (vf' va'), Er.
    split; [eapply eval_tm_app_eq; [exact Hvf | exact Hva] |].
    split; [eapply eval_tm_app_eq; [exact Hvf' | exact Hva'] |].
    clear Hvf Hva Hvf' Hva'.
    simpl in Efun.
    rewrite <- Hcf, <- Hca.
    symmetry. apply (cast_ne_app _ _ _ _ Ed Er Efun vf va).
  - pose proof (tm_has_ty_wf _ _ _ _ (m_sig_wf M) Hty) as Hwfr.
    pose proof (Hty_ag dom H) as Ed.
    pose proof (Hty_ag r Hwfr) as Er.
    assert (Habs1 : tm_has_ty sig (map (@projT1 _ _) bv) (HTmAbs dom bd) (ty_fun dom r))
      by (constructor; assumption).
    assert (Habs2 : tm_has_ty sig' (map (@projT1 _ _) bv') (HTmAbs dom bd) (ty_fun dom r)).
    { rewrite <- (Hmap_bv bv bv' Hbv). eapply tm_has_ty_mono; [exact Hext | exact Habs1]. }
    destruct (eval_tm_typed M tv fv bv _ _ Habs1) as [vf Hvf].
    destruct (eval_tm_typed M' tv fv' bv' _ _ Habs2) as [vf' Hvf'].
    exists vf, vf', (f_equal2 NE_fun Ed Er). repeat split; [exact Hvf | exact Hvf' |].
    apply (cast_ne_lam_fwd _ _ _ _ Ed Er (f_equal2 NE_fun Ed Er) vf vf').
    intro x.
    assert (Hbv2 : Forall2 (fun sv sv' => projT1 sv = projT1 sv' /\ ty_wf sig (projT1 sv) /\
      forall Et : eval_ty (m_ctor M) tv (projT1 sv) = eval_ty (m_ctor M') tv (projT1 sv'),
        cast_ne Et (projT2 sv) = projT2 sv') (sv M tv dom x :: bv) (sv M' tv dom (cast_ne Ed x) :: bv')).
    { constructor; [repeat split; [exact H | intro Et; apply cast_ne_eq_of_eq] | exact Hbv]. }
    destruct (IHHty (sv M tv dom x :: bv) (sv M' tv dom (cast_ne Ed x) :: bv') eq_refl Hbv2)
      as [vb [vb' [Er1 [Hvb [Hvb' Hcb]]]]].
    rewrite (eval_tm_abs_apply M tv fv bv dom bd r vf x vb Hvf Hvb).
    rewrite (eval_tm_abs_apply M' tv fv' bv' dom bd r vf' (cast_ne Ed x) vb' Hvf' Hvb').
    rewrite <- Hcb. apply cast_ne_eq_of_eq.
Qed.

Lemma holds_in_model_extends : forall {sig' sig} (M' : HolModel sig') (M : HolModel sig) t,
  model_extends M' M ->
  holds_in M t ->
  holds_in M' t.
Proof.
  intros sig' sig M' M t Hm [Hty He].
  split; [eapply tm_has_ty_mono; [exact (proj1 Hm) | exact Hty] |].
  intros tv fv'.
  pose (fv := (fun id ty0 =>
    match excluded_middle_informative (ty_wf sig ty0) with
    | left Hw =>
        cast_ne (eq_sym (eval_ty_sig_agree sig (m_ctor M) (m_ctor M') tv ty0 Hw
          (fun c ts Hc => eq_sym (proj1 (proj2 Hm) c ts Hc)))) (fv' id ty0)
    | right _ => ne_wit (eval_ty (m_ctor M) tv ty0)
    end) : FvEnv M tv).
  assert (Hfv : forall id ty0, ty_wf sig ty0 ->
    forall Et : eval_ty (m_ctor M) tv ty0 = eval_ty (m_ctor M') tv ty0,
      cast_ne Et (fv id ty0) = fv' id ty0).
  { intros id ty0 Hw Et. unfold fv.
    destruct (excluded_middle_informative (ty_wf sig ty0)) as [Hw' |]; [| contradiction].
    rewrite cast_ne_trans with (H3 := eq_refl). rewrite cast_ne_refl. reflexivity. }
  destruct (eval_tm_model_extends M' M tv fv fv' nil nil t ty_bool Hm Hty Hfv (Forall2_nil _))
    as [v [v' [Et [Hv [Hv' Hcv]]]]].
  rewrite (He tv fv) in Hv. apply Some_existT_inj in Hv. subst v.
  rewrite cast_ne_refl in Hcv. subst v'. exact Hv'.
Qed.

Lemma holds_in_model_extends_rev : forall {sig' sig} (M' : HolModel sig') (M : HolModel sig) t,
  model_extends M' M ->
  tm_has_ty sig nil t ty_bool ->
  holds_in M' t ->
  holds_in M t.
Proof.
  intros sig' sig M' M t Hm Hty [_ He'].
  split; [exact Hty |].
  intros tv fv.
  pose (fv' := (fun id ty0 =>
    match excluded_middle_informative (ty_wf sig ty0) with
    | left Hw =>
        cast_ne (eval_ty_sig_agree sig (m_ctor M) (m_ctor M') tv ty0 Hw
          (fun c ts Hc => eq_sym (proj1 (proj2 Hm) c ts Hc))) (fv id ty0)
    | right _ => ne_wit (eval_ty (m_ctor M') tv ty0)
    end) : FvEnv M' tv).
  assert (Hfv : forall id ty0, ty_wf sig ty0 ->
    forall Et : eval_ty (m_ctor M) tv ty0 = eval_ty (m_ctor M') tv ty0,
      cast_ne Et (fv id ty0) = fv' id ty0).
  { intros id ty0 Hw Et. unfold fv'.
    destruct (excluded_middle_informative (ty_wf sig ty0)) as [Hw' |]; [| contradiction].
    apply cast_ne_eq_of_eq. }
  destruct (eval_tm_model_extends M' M tv fv fv' nil nil t ty_bool Hm Hty Hfv (Forall2_nil _))
    as [v [v' [Et [Hv [Hv' Hcv]]]]].
  rewrite (He' tv fv') in Hv'. apply Some_existT_inj in Hv'. subst v'.
  rewrite cast_ne_refl in Hcv. subst v. exact Hv.
Qed.

(* (A) Arbitrary conservative signature extension `sig_extends sig' sig` (for Prov_HOLW) *)
Theorem extend_model_sig : forall {sig sig' : HolSig} (M : HolModel sig),
  sig_wf sig' ->
  sig_extends sig' sig ->
  exists M' : HolModel sig', model_extends M' M.
Proof.
  intros sig sig' M Hwf' Hext.
  pose (mc' := fun c ts =>
    match sig_ctors sig c with
    | Some ar => if Nat.eqb (length ts) ar then m_ctor M c ts else NE_bool
    | None => NE_bool
    end).
  assert (Hct_ag : forall c ts, sig_ctors sig c = Some (length ts) -> mc' c ts = m_ctor M c ts).
  { intros c ts Hc. unfold mc'. rewrite Hc, Nat.eqb_refl. reflexivity. }
  assert (Hty_ag : forall tv ty, ty_wf sig ty -> eval_ty (m_ctor M) tv ty = eval_ty mc' tv ty).
  { intros tv ty Hw. eapply eval_ty_sig_agree; [exact Hw | intros; symmetry; apply Hct_ag; auto]. }
  pose (mk_const := fun c ts =>
    opt_elim (P := const_carrier mc' ts) (sig_consts sig' c)
      (fun p' Hc' =>
         opt_elim (P := fun _ => ne_car (eval_ty mc' (nth_tv ts) (snd p'))) (sig_consts sig c)
           (fun p0 Hc0 =>
              match Nat.eq_dec (fst p0) (fst p'), HTy_eq_dec (snd p0) (snd p') with
              | left Ea, left Es =>
                  let Hc0' : sig_consts sig c = Some (fst p0, snd p0) :=
                    eq_trans Hc0 (f_equal Some (surjective_pairing p0)) in
                  let Hwf_sc0 := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (m_sig_wf M))))) c (fst p0) (snd p0) Hc0') in
                  let raw : ne_car (eval_ty (m_ctor M) (nth_tv ts) (snd p0)) :=
                    eq_rect (sig_consts sig c) (const_carrier (m_ctor M) ts)
                      (m_const M c ts) (Some p0) Hc0 in
                  let raw1 : ne_car (eval_ty mc' (nth_tv ts) (snd p0)) := cast_ne (Hty_ag (nth_tv ts) (snd p0) Hwf_sc0) raw in
                  eq_rect (snd p0) (fun s => ne_car (eval_ty mc' (nth_tv ts) s)) raw1 (snd p') Es
              | _, _ => ne_wit (eval_ty mc' (nth_tv ts) (snd p'))
              end)
           (fun _ => ne_wit (eval_ty mc' (nth_tv ts) (snd p'))))
      (fun _ => tt)).
  refine (ex_intro _ {| m_sig_wf := Hwf'; m_ctor := mc'; m_const := mk_const |} _).
  Unshelve.
  2: { intros A pf. unfold mk_const.
       pose proof (proj1 (proj2 (proj2 (proj2 (m_sig_wf M))))) as Heq0.
       rewrite (opt_elim_some (sig_consts sig' EXT_CONST_EQ) _ pf).
       rewrite (opt_elim_some_const (sig_consts sig EXT_CONST_EQ) _ Heq0). simpl.
       destruct (Nat.eq_dec 1%nat 1%nat) as [e1 |]; [| congruence].
       destruct (HTy_eq_dec (ty_fun (HTyVar 0%nat) (ty_fun (HTyVar 0%nat) ty_bool))
                            (ty_fun (HTyVar 0%nat) (ty_fun (HTyVar 0%nat) ty_bool))) as [e2 |]; [| congruence].
       replace e2 with (@eq_refl HTy (ty_fun (HTyVar 0%nat) (ty_fun (HTyVar 0%nat) ty_bool))) by apply (UIP_dec HTy_eq_dec).
       simpl. rewrite cast_ne_refl. apply (m_eq_ok M A Heq0). }
  2: { intros A pf. unfold mk_const.
       pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (m_sig_wf M)))))) as Hch0.
       rewrite (opt_elim_some (sig_consts sig' EXT_CONST_CHOICE) _ pf).
       rewrite (opt_elim_some_const (sig_consts sig EXT_CONST_CHOICE) _ Hch0). simpl.
       destruct (Nat.eq_dec 1%nat 1%nat) as [e1 |]; [| congruence].
       destruct (HTy_eq_dec (ty_fun (ty_fun (HTyVar 0%nat) ty_bool) (HTyVar 0%nat))
                            (ty_fun (ty_fun (HTyVar 0%nat) ty_bool) (HTyVar 0%nat))) as [e2 |]; [| congruence].
       replace e2 with (@eq_refl HTy (ty_fun (ty_fun (HTyVar 0%nat) ty_bool) (HTyVar 0%nat))) by apply (UIP_dec HTy_eq_dec).
       simpl. rewrite cast_ne_refl. apply (m_ch_ok M A Hch0). }
  split; [exact Hext | split; [exact Hct_ag |]].
  intros c ar sc ts H1 H2 Hlen Ety.
  simpl. unfold mk_const.
  rewrite (opt_elim_some (sig_consts sig' c) (ar, sc) H2).
  rewrite (opt_elim_some_const (sig_consts sig c) (ar, sc) H1). simpl.
  destruct (Nat.eq_dec ar ar) as [e1 |]; [| congruence].
  destruct (HTy_eq_dec sc sc) as [e2 |]; [| congruence].
  replace e2 with (@eq_refl HTy sc) by apply (UIP_dec HTy_eq_dec).
  simpl. apply cast_ne_eq_of_eq.
Qed.

(* (B) Conservative DEF_CONST extension (op 10, ABI §1.6) *)
Definition sig_add_const (sig : HolSig) (ext : Z) (ar : nat) (ty : HTy) : HolSig := {|
  sig_ctors := sig_ctors sig;
  sig_consts := fun c => if Z.eqb c ext then Some (ar, ty) else sig_consts sig c
|}.

Fixpoint tvs_list (ar : nat) : list HTy :=
  match ar with
  | 0%nat => nil
  | S k => tvs_list k ++ (HTyVar k :: nil)
  end.

Lemma tvs_list_length : forall ar, length (tvs_list ar) = ar.
Proof. induction ar; simpl; [reflexivity | rewrite length_app; simpl; lia]. Qed.

Lemma tvs_list_nth : forall ar v, (v < ar)%nat -> nth v (tvs_list ar) (HTyVar v) = HTyVar v.
Proof.
  induction ar; intros v Hv; [lia |].
  simpl. destruct (lt_dec v ar).
  - rewrite app_nth1; [apply IHar; exact l | rewrite tvs_list_length; exact l].
  - assert (v = ar) by lia. subst v.
    rewrite app_nth2 by (rewrite tvs_list_length; lia).
    rewrite tvs_list_length, Nat.sub_diag. reflexivity.
Qed.

Lemma tvs_list_wf : forall sig ar, Forall (ty_wf sig) (tvs_list ar).
Proof.
  induction ar; simpl; [constructor |].
  apply Forall_app; split; [exact IHar | constructor; [exact I | constructor]].
Qed.

Lemma ty_subst_vars_lt : forall k sub t,
  (forall v, ty_vars_lt k (sub v)) ->
  ty_vars_lt k (ty_subst sub t).
Proof.
  intros k sub t Hsub. induction t as [v | c args H] using HTy_ind_strong; simpl; [apply Hsub |].
  induction args as [| x xs IH]; simpl; [exact I |].
  inversion H; subst. split; [exact H2 | apply IH; exact H3].
Qed.

Lemma ty_subst_vars_lt_bound : forall k ar sub t,
  ty_vars_lt ar t ->
  (forall v, (v < ar)%nat -> ty_vars_lt k (sub v)) ->
  ty_vars_lt k (ty_subst sub t).
Proof.
  intros k ar sub t. induction t as [v | c args H] using HTy_ind_strong; simpl; intros Hlt Hsub; [apply Hsub; exact Hlt |].
  induction args as [| x xs IH]; simpl in *; [exact I |].
  inversion H; subst. destruct Hlt as [Hx Hxs]. split; [apply H2; auto | apply IH; auto].
Qed.

Lemma tm_has_ty_vars_lt : forall sig k bctx t ty,
  sig_wf sig ->
  Forall (ty_vars_lt k) bctx ->
  tm_vars_lt k t ->
  tm_has_ty sig bctx t ty ->
  ty_vars_lt k ty.
Proof.
  intros sig k bctx t ty Hsig Hb Hlt Hty. induction Hty; simpl in *.
  - revert i H. induction Hb as [| x xs Hx Hxs IHH]; intros [| i'] En; simpl in *; try discriminate.
    + inversion En; subst; exact Hx.
    + apply (IHH i' En).
  - exact Hlt.
  - destruct Hsig as (_ & _ & _ & _ & _ & Hcs). destruct (Hcs _ _ _ H) as [_ Hsv].
    eapply ty_subst_vars_lt_bound; [exact Hsv |].
    intros v Hv. unfold nth_ty. apply Forall_nth; [exact Hlt | lia].
  - destruct Hlt as [Hl1 Hl2].
    specialize (IHHty1 Hb Hl1). simpl in IHHty1. exact (proj1 (proj2 IHHty1)).
  - destruct Hlt as [Hd Hbd]. split; [exact Hd | split; [apply IHHty; [constructor; assumption | exact Hbd] | exact I]].
Qed.

(* Standalone lemma: eval_tm depends only on tv v for v < k when tm_vars_lt k t and tm_has_fvar t = false *)
Lemma eval_tm_tv_ext_lt : forall {sig} (M : HolModel sig) k (tv1 tv2 : TyEnv)
  (fv1 : FvEnv M tv1) (fv2 : FvEnv M tv2) bv1 bv2 t ty,
  (forall v, (v < k)%nat -> tv1 v = tv2 v) ->
  tm_has_fvar t = false ->
  tm_vars_lt k t ->
  tm_has_ty sig (map (@projT1 _ _) bv1) t ty ->
  List.Forall2 (fun sv1 sv2 =>
    projT1 sv1 = projT1 sv2 /\
    ty_vars_lt k (projT1 sv1) /\
    forall Et : eval_ty (m_ctor M) tv1 (projT1 sv1) = eval_ty (m_ctor M) tv2 (projT1 sv2),
      cast_ne Et (projT2 sv1) = projT2 sv2) bv1 bv2 ->
  exists v1 v2 (Et : eval_ty (m_ctor M) tv1 ty = eval_ty (m_ctor M) tv2 ty),
    eval_tm M tv1 fv1 bv1 t = Some (existT _ ty v1) /\
    eval_tm M tv2 fv2 bv2 t = Some (existT _ ty v2) /\
    cast_ne Et v1 = v2.
Proof.
  intros sig M k tv1 tv2 fv1 fv2 bv1 bv2 t ty Htv Hnf Hlt Hty Hbv.
  assert (Hmap_bv : forall (b1 : list (SVal M tv1)) (b2 : list (SVal M tv2)),
    Forall2 (fun sv1 sv2 =>
      projT1 sv1 = projT1 sv2 /\
      ty_vars_lt k (projT1 sv1) /\
      forall Et : eval_ty (m_ctor M) tv1 (projT1 sv1) = eval_ty (m_ctor M) tv2 (projT1 sv2),
        cast_ne Et (projT2 sv1) = projT2 sv2) b1 b2 ->
    map (@projT1 _ _) b1 = map (@projT1 _ _) b2).
  { intros b1 b2 Hb. induction Hb; simpl; [reflexivity | f_equal; [exact (proj1 H) | exact IHHb]]. }
  assert (Hbv_lt : forall (b1 : list (SVal M tv1)) (b2 : list (SVal M tv2)),
    Forall2 (fun sv1 sv2 =>
      projT1 sv1 = projT1 sv2 /\
      ty_vars_lt k (projT1 sv1) /\
      forall Et : eval_ty (m_ctor M) tv1 (projT1 sv1) = eval_ty (m_ctor M) tv2 (projT1 sv2),
        cast_ne Et (projT2 sv1) = projT2 sv2) b1 b2 ->
    Forall (ty_vars_lt k) (map (@projT1 _ _) b1)).
  { intros b1 b2 Hb. induction Hb; simpl; [constructor | constructor; [exact (proj1 (proj2 H)) | exact IHHb]]. }
  remember (map (@projT1 _ _) bv1) as bctx eqn:Eb.
  revert bv1 bv2 Eb Hbv. induction Hty; intros bv1 bv2 Eb Hbv; subst; simpl in *.
  - rewrite nth_error_map in H.
    destruct (nth_error bv1 i) as [[ty1 v1] |] eqn:En1; simpl in H; [| discriminate].
    inversion H; subst ty1.
    assert (Hget : exists v2, nth_error bv2 i = Some (existT _ ty v2) /\
      forall Et : eval_ty (m_ctor M) tv1 ty = eval_ty (m_ctor M) tv2 ty, cast_ne Et v1 = v2).
    { revert i En1. induction Hbv as [| x0 y l0 l'0 Hhd Htl IHH]; intros [| i'] En1; simpl in *; try discriminate.
      - inversion En1; subst. destruct y as [ty2 v2]; simpl in *.
        destruct Hhd as [Heqt [_ Hcast]]. subst ty2. exists v2. split; [reflexivity | exact Hcast].
      - apply IHH; exact En1. }
    destruct Hget as [v2 [En2 Hcast]].
    exists v1, v2, (eval_ty_ext_lt (m_ctor M) k tv1 tv2 ty Hlt Htv). repeat split; simpl; auto.
    + try rewrite En1; clean_dec; reflexivity.
    + try rewrite En2; clean_dec; reflexivity.
  - discriminate.
  - assert (Hmap_ts : map (eval_ty (m_ctor M) tv1) args = map (eval_ty (m_ctor M) tv2) args).
    { clear - Hlt Htv. induction Hlt; simpl; [reflexivity | f_equal; [apply (eval_ty_ext_lt _ k); auto | exact IHHlt]]. }
    assert (Hty_eq : eval_ty (m_ctor M) tv1 (ty_subst (nth_ty args) scheme) =
                     eval_ty (m_ctor M) tv2 (ty_subst (nth_ty args) scheme)).
    { rewrite !eval_ty_subst.
      destruct (m_sig_wf M) as (_ & _ & _ & _ & _ & Hcs).
      destruct (Hcs _ _ _ H) as [_ Hsv].
      eapply eval_ty_ext_lt; [exact Hsv |].
      intros v Hv. unfold nth_ty.
      eapply eval_ty_ext_lt; [| exact Htv].
      apply Forall_nth; [exact Hlt | lia]. }
    eexists. eexists. exists Hty_eq.
    split; [apply (eval_tm_const_eq M tv1 fv1 bv1 c (length args) scheme args H eq_refl) |].
    split; [apply (eval_tm_const_eq M tv2 fv2 bv2 c (length args) scheme args H eq_refl) |].
    unfold const_val.
    match goal with
    | |- cast_ne ?e0 (cast_ne ?e1 _) = cast_ne ?e2 _ =>
        set (E0 := e0); set (E1 := e1); set (E2 := e2)
    end.
    set (E3 := eq_trans E1 E0).
    rewrite (cast_ne_trans _ _ _ E1 E0 E3).
    clearbody E3 E2. clear E0 E1.
    revert E3 E2 Hmap_ts.
    generalize (map (eval_ty (m_ctor M) tv1) args) (map (eval_ty (m_ctor M) tv2) args).
    intros ts1 ts2 E10 E2 Hts. subst ts2. apply cast_ne_eq_of_eq.
  - rewrite orb_false_iff in Hnf. destruct Hnf as [Hnf1 Hnf2].
    destruct Hlt as [Hlt1 Hlt2].
    destruct (IHHty1 Hnf1 Hlt1 bv1 bv2 eq_refl Hbv) as [vf1 [vf2 [Ef [Hvf1 [Hvf2 Hcf]]]]].
    destruct (IHHty2 Hnf2 Hlt2 bv1 bv2 eq_refl Hbv) as [va1 [va2 [Ed [Hva1 [Hva2 Hca]]]]].
    assert (Hlty_r : ty_vars_lt k r).
    { pose proof (tm_has_ty_vars_lt sig k _ f (ty_fun d r) (m_sig_wf M) (Hbv_lt bv1 bv2 Hbv) Hlt1 Hty1) as Hf_lt.
      simpl in Hf_lt. exact (proj1 (proj2 Hf_lt)). }
    pose proof (eval_ty_ext_lt (m_ctor M) k tv1 tv2 r Hlty_r Htv) as Er.
    exists (vf1 va1), (vf2 va2), Er.
    split; [eapply eval_tm_app_eq; [exact Hvf1 | exact Hva1] |].
    split; [eapply eval_tm_app_eq; [exact Hvf2 | exact Hva2] |].
    clear Hvf1 Hvf2 Hva1 Hva2.
    simpl in Ef.
    rewrite <- Hcf, <- Hca.
    symmetry. apply (cast_ne_app _ _ _ _ Ed Er Ef vf1 va1).
  - destruct Hlt as [Hltd Hltb].
    pose proof (eval_ty_ext_lt (m_ctor M) k tv1 tv2 dom Hltd Htv) as Ed.
    assert (Hr_eq : eval_ty (m_ctor M) tv1 r = eval_ty (m_ctor M) tv2 r).
    { apply (eval_ty_ext_lt (m_ctor M) k tv1 tv2 r); [| exact Htv].
      eapply tm_has_ty_vars_lt; [exact (m_sig_wf M) | constructor; [exact Hltd | exact (Hbv_lt bv1 bv2 Hbv)] | exact Hltb | exact Hty]. }
    assert (Habs1 : tm_has_ty sig (map (@projT1 _ _) bv1) (HTmAbs dom bd) (ty_fun dom r))
      by (constructor; assumption).
    assert (Habs2 : tm_has_ty sig (map (@projT1 _ _) bv2) (HTmAbs dom bd) (ty_fun dom r))
      by (rewrite <- (Hmap_bv bv1 bv2 Hbv); exact Habs1).
    destruct (eval_tm_typed M tv1 fv1 bv1 _ _ Habs1) as [vf1 Hvf1].
    destruct (eval_tm_typed M tv2 fv2 bv2 _ _ Habs2) as [vf2 Hvf2].
    exists vf1, vf2, (f_equal2 NE_fun Ed Hr_eq). repeat split; [exact Hvf1 | exact Hvf2 |].
    apply (cast_ne_lam_fwd _ _ _ _ Ed Hr_eq (f_equal2 NE_fun Ed Hr_eq) vf1 vf2).
    intro x.
    assert (Hbv2 : Forall2 (fun sv1 sv2 => projT1 sv1 = projT1 sv2 /\ ty_vars_lt k (projT1 sv1) /\
      forall Et : eval_ty (m_ctor M) tv1 (projT1 sv1) = eval_ty (m_ctor M) tv2 (projT1 sv2),
        cast_ne Et (projT2 sv1) = projT2 sv2) (sv M tv1 dom x :: bv1) (sv M tv2 dom (cast_ne Ed x) :: bv2)).
    { constructor; [repeat split; [exact Hltd | intro Et; apply cast_ne_eq_of_eq] | exact Hbv]. }
    destruct (IHHty Hnf Hltb (sv M tv1 dom x :: bv1) (sv M tv2 dom (cast_ne Ed x) :: bv2) eq_refl Hbv2) as [vb1 [vb2 [Er0 [Hvb1 [Hvb2 Hcb]]]]].
    rewrite (eval_tm_abs_apply M tv1 fv1 bv1 dom bd r vf1 x vb1 Hvf1 Hvb1).
    rewrite (eval_tm_abs_apply M tv2 fv2 bv2 dom bd r vf2 (cast_ne Ed x) vb2 Hvf2 Hvb2).
    rewrite <- Hcb. apply cast_ne_eq_of_eq.
Qed.

Theorem extend_model_const : forall {sig : HolSig} (M : HolModel sig) (ext : Z) (ar : nat) (rhs : HTm) (rty : HTy),
  sig_consts sig ext = None ->
  tm_has_ty sig nil rhs rty ->
  tm_has_fvar rhs = false ->
  tm_vars_lt ar rhs ->
  ty_vars_lt ar rty ->
  let sig' := sig_add_const sig ext ar rty in
  exists M' : HolModel sig',
    model_extends M' M /\
    holds_in M' (tm_eq rty (HTmConst ext (tvs_list ar)) rhs).
Proof.
  intros sig M ext ar rhs rty Hfresh Hrhs Hnofv Hlt_tm Hlt_ty sig'.
  pose proof (m_sig_wf M) as Hsig.
  assert (Hneq_eq : EXT_CONST_EQ <> ext).
  { intro He. subst. destruct Hsig as (_ & _ & _ & Heq & _). congruence. }
  assert (Hneq_ch : EXT_CONST_CHOICE <> ext).
  { intro He. subst. destruct Hsig as (_ & _ & _ & _ & Hch & _). congruence. }
  assert (Hext_sig : sig_extends sig' sig).
  { split; [intros; exact H |].
    intros c a t Hc. unfold sig', sig_add_const; simpl.
    destruct (Z.eqb c ext) eqn:E; [apply Z.eqb_eq in E; subst; congruence | exact Hc]. }
  assert (Hwf_rty : ty_wf sig rty) by (eapply tm_has_ty_wf; eauto).
  assert (Hwf' : sig_wf sig').
  { destruct Hsig as (Hb & Hf & Hi & Heq & Hch & Hcs).
    unfold sig_wf. repeat split_and; auto; unfold sig', sig_add_const; cbn [sig_ctors sig_consts].
    - destruct (Z.eqb EXT_CONST_EQ ext) eqn:E; [apply Z.eqb_eq in E; congruence | exact Heq].
    - destruct (Z.eqb EXT_CONST_CHOICE ext) eqn:E; [apply Z.eqb_eq in E; congruence | exact Hch].
    - intros c a sc Hc. destruct (Z.eqb c ext) eqn:E.
      + inversion Hc; subst. split; [eapply ty_wf_mono; [exact Hext_sig | exact Hwf_rty] | exact Hlt_ty].
      + destruct (Hcs _ _ _ Hc) as [H1 H2]. split; [eapply ty_wf_mono; [exact Hext_sig | exact H1] | exact H2]. }
  assert (Hrhs_val : forall tv, { v : ne_car (eval_ty (m_ctor M) tv rty) |
    eval_tm M tv (default_fv M tv) nil rhs = Some (existT _ rty v) }).
  { intro tv. apply constructive_indefinite_description.
    apply (eval_tm_typed M tv (default_fv M tv) nil rhs rty Hrhs). }
  pose (mk_c := fun c ts =>
    match Z.eqb c ext as b return
      const_carrier (m_ctor M) ts (if b then Some (ar, rty) else sig_consts sig c)
    with
    | true => proj1_sig (Hrhs_val (nth_tv ts))
    | false => m_const M c ts
    end).
  assert (Heq_ok : forall (A : NE_Set) (pf : sig_consts sig' EXT_CONST_EQ =
    Some (1%nat, ty_fun (HTyVar 0%nat) (ty_fun (HTyVar 0%nat) ty_bool))),
    eq_rect (sig_consts sig' EXT_CONST_EQ) (const_carrier (m_ctor M) (A :: nil))
      (mk_c EXT_CONST_EQ (A :: nil)) _ pf = hol_eq A).
  { intros A pf. unfold mk_c.
    pose proof (proj2 (Z.eqb_neq EXT_CONST_EQ ext) Hneq_eq) as Hb.
    revert pf. unfold sig', sig_add_const. cbn [sig_consts]. rewrite Hb. intro pf'.
    apply (m_eq_ok M A pf'). }
  assert (Hch_ok : forall (A : NE_Set) (pf : sig_consts sig' EXT_CONST_CHOICE =
    Some (1%nat, ty_fun (ty_fun (HTyVar 0%nat) ty_bool) (HTyVar 0%nat))),
    eq_rect (sig_consts sig' EXT_CONST_CHOICE) (const_carrier (m_ctor M) (A :: nil))
      (mk_c EXT_CONST_CHOICE (A :: nil)) _ pf = hol_choice A).
  { intros A pf. unfold mk_c.
    pose proof (proj2 (Z.eqb_neq EXT_CONST_CHOICE ext) Hneq_ch) as Hb.
    revert pf. unfold sig', sig_add_const. cbn [sig_consts]. rewrite Hb. intro pf'.
    apply (m_ch_ok M A pf'). }
  pose (M' := {| m_sig_wf := Hwf'; m_ctor := m_ctor M; m_const := mk_c; m_eq_ok := Heq_ok; m_ch_ok := Hch_ok |}).
  assert (Hm_ext : model_extends M' M).
  { split; [exact Hext_sig | split; [intros; reflexivity |]].
    intros c a sc ts H1 H2 Hlen Ety.
    rewrite cast_ne_refl.
    assert (Hne : c <> ext) by (intro He; subst; congruence).
    pose proof (proj2 (Z.eqb_neq c ext) Hne) as Hb.
    unfold M', mk_c; cbn [m_const m_ctor sig' sig_add_const sig_consts] in *.
    revert H2. rewrite Hb. intro H2'.
    replace H2' with H1 by apply proof_irrelevance. reflexivity. }
  exists M'. split; [exact Hm_ext |].
  assert (Hsub_id : ty_subst (nth_ty (tvs_list ar)) rty = rty).
  { rewrite <- (ty_subst_id rty) at 2. eapply ty_subst_ext_lt; [exact Hlt_ty |].
    intros v Hv. unfold nth_ty. apply tvs_list_nth; exact Hv. }
  assert (Hrhs' : tm_has_ty sig' nil rhs rty) by (eapply tm_has_ty_mono; eauto).
  assert (Hlhs' : tm_has_ty sig' nil (HTmConst ext (tvs_list ar)) rty).
  { rewrite <- Hsub_id.
    econstructor; [unfold sig', sig_add_const; simpl; rewrite Z.eqb_refl; reflexivity | apply tvs_list_length | apply tvs_list_wf]. }
  split; [apply tm_has_ty_eq; auto |].
  intros tv fv.
  set (tv_ts := nth_tv (map (eval_ty (m_ctor M) tv) (tvs_list ar))).
  assert (Htv_ag : forall v, (v < ar)%nat -> tv_ts v = tv v).
  { intros v Hv. unfold tv_ts, nth_tv.
    rewrite nth_map_lt with (d1 := HTyVar v) by (rewrite tvs_list_length; exact Hv).
    rewrite tvs_list_nth by exact Hv. reflexivity. }
  destruct (eval_tm_tv_ext_lt M ar tv_ts tv (default_fv M tv_ts) fv nil nil rhs rty Htv_ag Hnofv Hlt_tm Hrhs (Forall2_nil _))
    as [v1 [v2 [Et [Hv1 [Hv2 Hcast]]]]].
  assert (Hrhs_M' : eval_tm M' tv fv nil rhs = Some (existT _ rty v2)).
  { destruct (eval_tm_model_extends M' M tv fv fv nil nil rhs rty Hm_ext Hrhs
                (fun id ty0 _ E0 => cast_ne_refl _ _ _) (Forall2_nil _))
      as [u1 [u2 [E0 [Hu1 [Hu2 Hcu]]]]].
    rewrite Hv2 in Hu1. apply Some_existT_inj in Hu1. subst u1.
    rewrite cast_ne_refl in Hcu. subst u2. exact Hu2. }
  assert (Hlhs_M' : eval_tm M' tv fv nil (HTmConst ext (tvs_list ar)) = Some (existT _ rty v2)).
  { assert (Hc : sig_consts sig' ext = Some (ar, rty)) by (unfold sig', sig_add_const; simpl; rewrite Z.eqb_refl; reflexivity).
    rewrite (eval_tm_const_eq M' tv fv nil ext ar rty (tvs_list ar) Hc (tvs_list_length ar)).
    f_equal.
    assert (Hv1_eq : proj1_sig (Hrhs_val tv_ts) = v1).
    { pose proof (eq_trans (eq_sym (proj2_sig (Hrhs_val tv_ts))) Hv1) as Hs.
      apply Some_existT_inj in Hs. exact Hs. }
    assert (Hraw : eq_rect (sig_consts sig' ext)
                     (const_carrier (m_ctor M') (map (eval_ty (m_ctor M') tv) (tvs_list ar)))
                     (m_const M' ext (map (eval_ty (m_ctor M') tv) (tvs_list ar)))
                     (Some (ar, rty)) Hc = v1).
    { unfold M', mk_c; cbn [m_const m_ctor sig' sig_add_const sig_consts] in *.
      revert Hc. rewrite Z.eqb_refl. intro Hc'.
      replace Hc' with (@eq_refl (option (nat * HTy)) (Some (ar, rty))) by apply proof_irrelevance.
      exact Hv1_eq. }
    unfold const_val.
    rewrite Hraw.
    rewrite <- Hcast.
    apply existT_cast_eq. exact Hsub_id. }
  erewrite eval_tm_eq; [| exact Hlhs_M' | exact Hrhs_M'].
  f_equal. f_equal. apply hol_eq_true. reflexivity.
Qed.

(* (C) Conservative DEF_TYPE extension (op 11, ABI §1.6) *)
Definition NE_sub (R : NE_Set) (P : ne_car R -> bool) (w : ne_car R) (Hw : P w = true) : NE_Set := {|
  ne_car := { x : ne_car R | P x = true };
  ne_wit := exist (fun x => P x = true) w Hw
|}.

Definition abs_sub (R : NE_Set) (P : ne_car R -> bool) (w : ne_car R) (Hw : P w = true)
  (x : ne_car R) : ne_car (NE_sub R P w Hw) :=
  match Bool.bool_dec (P x) true with
  | left Hx => exist (fun z => P z = true) x Hx
  | right _ => exist (fun z => P z = true) w Hw
  end.

Definition rep_sub (R : NE_Set) (P : ne_car R -> bool) (w : ne_car R) (Hw : P w = true)
  (a : ne_car (NE_sub R P w Hw)) : ne_car R :=
  proj1_sig a.

Lemma abs_rep_sub : forall R P w Hw a,
  abs_sub R P w Hw (rep_sub R P w Hw a) = a.
Proof.
  intros R P w Hw [x Hx]. unfold abs_sub, rep_sub; simpl.
  destruct (Bool.bool_dec (P x) true) as [e | ne]; [| congruence].
  f_equal. apply (UIP_dec Bool.bool_dec).
Qed.

Lemma rep_abs_sub : forall R P w Hw r,
  P r = hol_eq R (rep_sub R P w Hw (abs_sub R P w Hw r)) r.
Proof.
  intros R P w Hw r. unfold abs_sub, rep_sub.
  destruct (Bool.bool_dec (P r) true) as [Hr | Hnr]; simpl.
  - rewrite Hr. symmetry. apply hol_eq_true. reflexivity.
  - destruct (P r) eqn:E; [congruence |].
    symmetry. apply hol_eq_false. intro Heq. subst w. congruence.
Qed.

Definition sig_add_type (sig : HolSig) (ty_ext : Z) (ar : nat) (abs_ext rep_ext : Z) (R : HTy) : HolSig :=
  let Tn := HTyApp ty_ext (tvs_list ar) in
  {|
    sig_ctors := fun c => if Z.eqb c ty_ext then Some ar else sig_ctors sig c;
    sig_consts := fun c =>
      if Z.eqb c abs_ext then Some (ar, ty_fun R Tn)
      else if Z.eqb c rep_ext then Some (ar, ty_fun Tn R)
      else sig_consts sig c
  |}.

Definition deftype_abs_rep_thm (ty_ext : Z) (ar : nat) (abs_ext rep_ext : Z) : HTm :=
  let tvs := tvs_list ar in
  let Tn := HTyApp ty_ext tvs in
  let ac := HTmConst abs_ext tvs in
  let rc := HTmConst rep_ext tvs in
  let bvt := HTmBVar 0%nat Tn in
  tm_eq (ty_fun Tn Tn)
        (HTmAbs Tn (HTmApp ac (HTmApp rc bvt)))
        (HTmAbs Tn bvt).

Definition deftype_rep_abs_thm (ty_ext : Z) (ar : nat) (abs_ext rep_ext : Z) (P : HTm) (R : HTy) : HTm :=
  let tvs := tvs_list ar in
  let ac := HTmConst abs_ext tvs in
  let rc := HTmConst rep_ext tvs in
  let bvr := HTmBVar 0%nat R in
  tm_eq (ty_fun R ty_bool)
        (HTmAbs R (HTmApp P bvr))
        (HTmAbs R (tm_eq R (HTmApp rc (HTmApp ac bvr)) bvr)).

(* Clean function cast helper *)
Lemma cast_ne_fun_bool : forall A B (H : A = B) (Hf : NE_fun A NE_bool = NE_fun B NE_bool) (f : ne_car A -> bool),
  cast_ne Hf f = fun x : ne_car B => f (cast_ne (eq_sym H) x).
Proof.
  intros A B H Hf f. subst B. rewrite cast_ne_refl. extensionality x. rewrite cast_ne_refl. reflexivity.
Qed.

Lemma hol_eq_cast : forall A B (H : A = B) (x y : ne_car A),
  hol_eq B (cast_ne H x) (cast_ne H y) = hol_eq A x y.
Proof.
  intros A B H x y. subst B. rewrite !cast_ne_refl. reflexivity.
Qed.

Theorem extend_model_type : forall {sig : HolSig} (M : HolModel sig)
  (ty_ext : Z) (ar : nat) (abs_ext rep_ext : Z) (P w : HTm) (R : HTy),
  abs_ext <> rep_ext ->
  sig_ctors sig ty_ext = None ->
  sig_consts sig abs_ext = None ->
  sig_consts sig rep_ext = None ->
  holds_in M (HTmApp P w) ->
  tm_has_ty sig nil P (ty_fun R ty_bool) ->
  tm_has_fvar P = false ->
  tm_vars_lt ar P ->
  ty_vars_lt ar R ->
  let sig' := sig_add_type sig ty_ext ar abs_ext rep_ext R in
  exists M' : HolModel sig',
    model_extends M' M /\
    holds_in M' (deftype_abs_rep_thm ty_ext ar abs_ext rep_ext) /\
    holds_in M' (deftype_rep_abs_thm ty_ext ar abs_ext rep_ext P R).
Proof.
  intros sig M ty_ext ar abs_ext rep_ext P w R Hne_ar Hft Hfa Hfr Hwit HP Hnofv HltP HltR sig'.
  pose proof (m_sig_wf M) as Hsig.
  assert (HwfR : ty_wf sig R).
  { pose proof (tm_has_ty_wf _ _ _ _ Hsig HP) as HwfP. simpl in HwfP.
    destruct HwfP as [_ [HR _]]. exact HR. }
  assert (Hext_sig : sig_extends sig' sig).
  { split.
    - intros c a Hc. unfold sig', sig_add_type; simpl.
      destruct (Z.eqb c ty_ext) eqn:E; [apply Z.eqb_eq in E; subst; congruence | exact Hc].
    - intros c a t Hc. unfold sig', sig_add_type; simpl.
      destruct (Z.eqb c abs_ext) eqn:Ea; [apply Z.eqb_eq in Ea; subst; congruence |].
      destruct (Z.eqb c rep_ext) eqn:Er; [apply Z.eqb_eq in Er; subst; congruence | exact Hc]. }
  assert (Hne_ty0 : ty_ext <> EXT_TY_BOOL) by (intro; subst; destruct Hsig as [H _]; congruence).
  assert (Hne_ty1 : ty_ext <> EXT_TY_FUN) by (intro; subst; destruct Hsig as [_ [H _]]; congruence).
  assert (Hne_ty2 : ty_ext <> EXT_TY_IND) by (intro; subst; destruct Hsig as [_ [_ [H _]]]; congruence).
  assert (Hne_a0 : EXT_CONST_EQ <> abs_ext) by (intro; subst; destruct Hsig as (_ & _ & _ & H & _); congruence).
  assert (Hne_r0 : EXT_CONST_EQ <> rep_ext) by (intro; subst; destruct Hsig as (_ & _ & _ & H & _); congruence).
  assert (Hne_a1 : EXT_CONST_CHOICE <> abs_ext) by (intro; subst; destruct Hsig as (_ & _ & _ & _ & H & _); congruence).
  assert (Hne_r1 : EXT_CONST_CHOICE <> rep_ext) by (intro; subst; destruct Hsig as (_ & _ & _ & _ & H & _); congruence).
  assert (Hwf_Tn : ty_wf sig' (HTyApp ty_ext (tvs_list ar))).
  { simpl. rewrite tvs_list_length, Z.eqb_refl. split; [reflexivity | apply list_all_Forall, tvs_list_wf]. }
  assert (Hlt_Tn : ty_vars_lt ar (HTyApp ty_ext (tvs_list ar))).
  { simpl. apply list_all_Forall.
    assert (Htvs : forall k, Forall (fun t => exists v, t = HTyVar v /\ (v < k)%nat) (tvs_list k)).
    { induction k; simpl; [constructor |].
      apply Forall_app; split;
        [eapply Forall_impl; [| exact IHk]; intros t [v [Hv Hl]]; exists v; split; [exact Hv | lia] |
         constructor; [exists k; split; [reflexivity | lia] | constructor]]. }
    eapply Forall_impl; [| apply Htvs]. intros t [v [Hv Hl]]; subst t; simpl; exact Hl. }
  assert (Hwf' : sig_wf sig').
  { destruct Hsig as (Hb & Hf & Hi & Heq & Hch & Hcs).
    unfold sig_wf. repeat split_and; unfold sig', sig_add_type; cbn [sig_ctors sig_consts].
    - destruct (Z.eqb EXT_TY_BOOL ty_ext) eqn:E; [apply Z.eqb_eq in E; congruence | exact Hb].
    - destruct (Z.eqb EXT_TY_FUN ty_ext) eqn:E; [apply Z.eqb_eq in E; congruence | exact Hf].
    - destruct (Z.eqb EXT_TY_IND ty_ext) eqn:E; [apply Z.eqb_eq in E; congruence | exact Hi].
    - destruct (Z.eqb EXT_CONST_EQ abs_ext) eqn:Ea; [apply Z.eqb_eq in Ea; congruence |].
      destruct (Z.eqb EXT_CONST_EQ rep_ext) eqn:Er; [apply Z.eqb_eq in Er; congruence | exact Heq].
    - destruct (Z.eqb EXT_CONST_CHOICE abs_ext) eqn:Ea; [apply Z.eqb_eq in Ea; congruence |].
      destruct (Z.eqb EXT_CONST_CHOICE rep_ext) eqn:Er; [apply Z.eqb_eq in Er; congruence | exact Hch].
    - intros c a sc Hc.
      assert (Hfun' : sig_ctors sig' EXT_TY_FUN = Some 2%nat).
      { unfold sig', sig_add_type; cbn [sig_ctors]. destruct (Z.eqb EXT_TY_FUN ty_ext) eqn:E; [apply Z.eqb_eq in E; congruence | exact Hf]. }
      destruct (Z.eqb c abs_ext) eqn:Ea.
      + inversion Hc; subst. split; [simpl; split; [exact Hfun' | constructor; [eapply ty_wf_mono; eauto | constructor; [exact Hwf_Tn | constructor]]] | simpl; constructor; [exact HltR | constructor; [exact Hlt_Tn | constructor]]].
      + destruct (Z.eqb c rep_ext) eqn:Er.
        * inversion Hc; subst. split; [simpl; split; [exact Hfun' | constructor; [exact Hwf_Tn | constructor; [eapply ty_wf_mono; eauto | constructor]]] | simpl; constructor; [exact Hlt_Tn | constructor; [exact HltR | constructor]]].
        * destruct (Hcs _ _ _ Hc) as [H1 H2]. split; [eapply ty_wf_mono; eauto | exact H2]. }
  assert (HP_wit : forall tv,
    { pw : (ne_car (eval_ty (m_ctor M) tv R) -> bool) * ne_car (eval_ty (m_ctor M) tv R) |
      eval_tm M tv (default_fv M tv) nil P = Some (existT _ (ty_fun R ty_bool) (fst pw)) /\
      fst pw (snd pw) = true }).
  { intro tv. apply constructive_indefinite_description.
    destruct Hwit as [Hpw_ty Hpw_ev].
    inversion Hpw_ty; subst.
    pose proof (tm_has_ty_unique _ _ _ _ _ H2 HP) as Hfd. inversion Hfd; subst d.
    destruct (eval_tm_typed M tv (default_fv M tv) nil P (ty_fun R ty_bool) HP) as [vp Hvp].
    destruct (eval_tm_typed M tv (default_fv M tv) nil w R H4) as [vw Hvw].
    exists (vp, vw). simpl. split; [exact Hvp |].
    specialize (Hpw_ev tv (default_fv M tv)).
    erewrite eval_tm_app_eq in Hpw_ev; [| exact Hvp | exact Hvw].
    apply Some_existT_inj in Hpw_ev. exact Hpw_ev. }
  pose (P_of := fun ts => fst (proj1_sig (HP_wit (nth_tv ts)))).
  pose (w_of := fun ts => snd (proj1_sig (HP_wit (nth_tv ts)))).
  pose (Hw_of := fun ts => proj2 (proj2_sig (HP_wit (nth_tv ts)))).
  pose (mc' := fun c ts =>
    if Z.eqb c ty_ext then NE_sub (eval_ty (m_ctor M) (nth_tv ts) R) (P_of ts) (w_of ts) (Hw_of ts)
    else m_ctor M c ts).
  assert (Hct_ag : forall c ts, sig_ctors sig c = Some (length ts) -> mc' c ts = m_ctor M c ts).
  { intros c ts Hc. unfold mc'. destruct (Z.eqb c ty_ext) eqn:E; [apply Z.eqb_eq in E; subst; congruence | reflexivity]. }
  assert (Hty_ag : forall tv ty, ty_wf sig ty -> eval_ty (m_ctor M) tv ty = eval_ty mc' tv ty).
  { intros tv ty Hw. eapply eval_ty_sig_agree; [exact Hw | intros; symmetry; apply Hct_ag; auto]. }
  assert (HTn_eval : forall tv,
    eval_ty mc' tv (HTyApp ty_ext (tvs_list ar)) =
    NE_sub (eval_ty (m_ctor M) (nth_tv (map (eval_ty mc' tv) (tvs_list ar))) R)
           (P_of (map (eval_ty mc' tv) (tvs_list ar)))
           (w_of (map (eval_ty mc' tv) (tvs_list ar)))
           (Hw_of (map (eval_ty mc' tv) (tvs_list ar)))).
  { intro tv. simpl.
    destruct (Z.eqb ty_ext EXT_TY_BOOL) eqn:E0; [apply Z.eqb_eq in E0; congruence |].
    destruct (Z.eqb ty_ext EXT_TY_FUN) eqn:E1; [apply Z.eqb_eq in E1; congruence |].
    destruct (Z.eqb ty_ext EXT_TY_IND) eqn:E2; [apply Z.eqb_eq in E2; congruence |].
    unfold mc'. rewrite Z.eqb_refl. reflexivity. }
  assert (HR_ts_eq : forall tv,
    eval_ty (m_ctor M) (nth_tv (map (eval_ty mc' tv) (tvs_list ar))) R = eval_ty mc' tv R).
  { intro tv. rewrite <- (Hty_ag tv R HwfR). eapply eval_ty_ext_lt; [exact HltR |].
    intros v Hv. unfold nth_tv.
    rewrite nth_map_lt with (d1 := HTyVar v) by (rewrite tvs_list_length; exact Hv).
    rewrite tvs_list_nth by exact Hv. reflexivity. }
  pose (Tn := HTyApp ty_ext (tvs_list ar)).
  pose (mk_c := fun c ts =>
    match Z.eqb c abs_ext as ba return
      const_carrier mc' ts
        (if ba then Some (ar, ty_fun R Tn)
         else if Z.eqb c rep_ext then Some (ar, ty_fun Tn R)
         else sig_consts sig c)
    with
    | true =>
        fun x : ne_car (eval_ty mc' (nth_tv ts) R) =>
          cast_ne (eq_sym (HTn_eval (nth_tv ts)))
            (abs_sub _ (P_of _) (w_of _) (Hw_of _) (cast_ne (eq_sym (HR_ts_eq (nth_tv ts))) x))
    | false =>
        match Z.eqb c rep_ext as br return
          const_carrier mc' ts (if br then Some (ar, ty_fun Tn R) else sig_consts sig c)
        with
        | true =>
            fun a : ne_car (eval_ty mc' (nth_tv ts) Tn) =>
              cast_ne (HR_ts_eq (nth_tv ts))
                (rep_sub _ (P_of _) (w_of _) (Hw_of _) (cast_ne (HTn_eval (nth_tv ts)) a))
        | false =>
            opt_elim (P := const_carrier mc' ts) (sig_consts sig c)
              (fun p0 Hc0 =>
                 let Hc0' : sig_consts sig c = Some (fst p0, snd p0) :=
                   eq_trans Hc0 (f_equal Some (surjective_pairing p0)) in
                 cast_ne (Hty_ag (nth_tv ts) (snd p0) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hsig)))) c (fst p0) (snd p0) Hc0')))
                   (eq_rect (sig_consts sig c) (const_carrier (m_ctor M) ts)
                      (m_const M c ts) (Some p0) Hc0))
              (fun _ => tt)
        end
    end).
  assert (Heq_ok : forall (A : NE_Set) (pf : sig_consts sig' EXT_CONST_EQ =
    Some (1%nat, ty_fun (HTyVar 0%nat) (ty_fun (HTyVar 0%nat) ty_bool))),
    eq_rect (sig_consts sig' EXT_CONST_EQ) (const_carrier mc' (A :: nil))
      (mk_c EXT_CONST_EQ (A :: nil)) _ pf = hol_eq A).
  { intros A pf. unfold mk_c.
    pose proof (proj2 (Z.eqb_neq EXT_CONST_EQ abs_ext) Hne_a0) as Hba.
    pose proof (proj2 (Z.eqb_neq EXT_CONST_EQ rep_ext) Hne_r0) as Hbr.
    revert pf. unfold sig', sig_add_type. cbn [sig_consts]. rewrite Hba, Hbr. intro pf'.
    rewrite (opt_elim_some (sig_consts sig EXT_CONST_EQ) _ pf').
    simpl. rewrite cast_ne_refl. apply (m_eq_ok M A pf'). }
  assert (Hch_ok : forall (A : NE_Set) (pf : sig_consts sig' EXT_CONST_CHOICE =
    Some (1%nat, ty_fun (ty_fun (HTyVar 0%nat) ty_bool) (HTyVar 0%nat))),
    eq_rect (sig_consts sig' EXT_CONST_CHOICE) (const_carrier mc' (A :: nil))
      (mk_c EXT_CONST_CHOICE (A :: nil)) _ pf = hol_choice A).
  { intros A pf. unfold mk_c.
    pose proof (proj2 (Z.eqb_neq EXT_CONST_CHOICE abs_ext) Hne_a1) as Hba.
    pose proof (proj2 (Z.eqb_neq EXT_CONST_CHOICE rep_ext) Hne_r1) as Hbr.
    revert pf. unfold sig', sig_add_type. cbn [sig_consts]. rewrite Hba, Hbr. intro pf'.
    rewrite (opt_elim_some (sig_consts sig EXT_CONST_CHOICE) _ pf').
    simpl. rewrite cast_ne_refl. apply (m_ch_ok M A pf'). }
  pose (M' := {| m_sig_wf := Hwf'; m_ctor := mc'; m_const := mk_c; m_eq_ok := Heq_ok; m_ch_ok := Hch_ok |}).
  assert (Hm_ext : model_extends M' M).
  { split; [exact Hext_sig | split; [exact Hct_ag |]].
    intros c a sc ts H1 H2 Hlen Ety.
    assert (Hna : c <> abs_ext) by (intro; subst; congruence).
    assert (Hnr : c <> rep_ext) by (intro; subst; congruence).
    pose proof (proj2 (Z.eqb_neq c abs_ext) Hna) as Hba.
    pose proof (proj2 (Z.eqb_neq c rep_ext) Hnr) as Hbr.
    unfold M', mk_c; cbn [m_const m_ctor sig' sig_add_type sig_consts] in *.
    revert H2. rewrite Hba, Hbr. intro H2'.
    rewrite (opt_elim_some (sig_consts sig c) (a, sc) H2').
    simpl. replace H2' with H1 by apply proof_irrelevance.
    apply cast_ne_eq_of_eq. }
  assert (Hsub_R : ty_subst (nth_ty (tvs_list ar)) R = R).
  { rewrite <- (ty_subst_id R) at 2. eapply ty_subst_ext_lt; [exact HltR |].
    intros v Hv. unfold nth_ty. apply tvs_list_nth; exact Hv. }
  assert (Hsub_Tn : ty_subst (nth_ty (tvs_list ar)) Tn = Tn).
  { rewrite <- (ty_subst_id Tn) at 2. eapply ty_subst_ext_lt; [exact Hlt_Tn |].
    intros v Hv. unfold nth_ty. apply tvs_list_nth; exact Hv. }
  assert (Habs_eval : forall tv fv bv,
    eval_tm M' tv fv bv (HTmConst abs_ext (tvs_list ar)) =
    Some (sv M' tv (ty_fun R Tn)
      (fun x : ne_car (eval_ty mc' tv R) =>
         cast_ne (eq_sym (HTn_eval tv))
           (abs_sub _ (P_of (map (eval_ty mc' tv) (tvs_list ar)))
                      (w_of (map (eval_ty mc' tv) (tvs_list ar)))
                      (Hw_of (map (eval_ty mc' tv) (tvs_list ar)))
                      (cast_ne (eq_sym (HR_ts_eq tv)) x))))).
  { intros tv fv bv.
    assert (Hc : sig_consts sig' abs_ext = Some (ar, ty_fun R Tn))
      by (unfold sig', sig_add_type; simpl; rewrite Z.eqb_refl; reflexivity).
    rewrite (eval_tm_const_eq M' tv fv bv abs_ext ar (ty_fun R Tn) (tvs_list ar) Hc (tvs_list_length ar)).
    f_equal.
    assert (Htyeq : ty_subst (nth_ty (tvs_list ar)) (ty_fun R Tn) = ty_fun R Tn)
      by (unfold ty_fun; cbn [ty_subst map]; rewrite Hsub_R, Hsub_Tn; reflexivity).
    unfold const_val.
    assert (Hraw_eq :
      eq_rect (sig_consts sig' abs_ext)
        (const_carrier (m_ctor M') (map (eval_ty (m_ctor M') tv) (tvs_list ar)))
        (m_const M' abs_ext (map (eval_ty (m_ctor M') tv) (tvs_list ar)))
        (Some (ar, ty_fun R Tn)) Hc =
      (fun x => cast_ne (eq_sym (HTn_eval (nth_tv (map (eval_ty mc' tv) (tvs_list ar)))))
                  (abs_sub _ (P_of _) (w_of _) (Hw_of _)
                    (cast_ne (eq_sym (HR_ts_eq (nth_tv (map (eval_ty mc' tv) (tvs_list ar))))) x)))).
    { unfold M', mk_c; cbn [m_const m_ctor sig' sig_add_type sig_consts] in *.
      revert Hc. rewrite Z.eqb_refl. intro Hc'.
      replace Hc' with (@eq_refl (option (nat * HTy)) (Some (ar, ty_fun R Tn))) by apply proof_irrelevance.
      reflexivity. }
    rewrite Hraw_eq.
    assert (Hmap_idem : map (eval_ty mc' (nth_tv (map (eval_ty mc' tv) (tvs_list ar)))) (tvs_list ar) =
                        map (eval_ty mc' tv) (tvs_list ar)).
    { apply nth_ext with (d := NE_bool) (d' := NE_bool); [rewrite !length_map; reflexivity |].
      intros i Hi. rewrite length_map, tvs_list_length in Hi.
      rewrite !nth_map_lt with (d1 := HTyVar i) by (rewrite tvs_list_length; exact Hi).
      rewrite tvs_list_nth by exact Hi. simpl. unfold nth_tv.
      rewrite nth_map_lt with (d1 := HTyVar i) by (rewrite tvs_list_length; exact Hi).
      rewrite tvs_list_nth by exact Hi. reflexivity. }
    assert (Htv_agree_ar : forall v, (v < ar)%nat -> nth_tv (map (eval_ty mc' tv) (tvs_list ar)) v = tv v).
    { intros v Hv. unfold nth_tv.
      rewrite nth_map_lt with (d1 := HTyVar v) by (rewrite tvs_list_length; exact Hv).
      rewrite tvs_list_nth by exact Hv. reflexivity. }
    assert (HR_eq : eval_ty mc' (nth_tv (map (eval_ty mc' tv) (tvs_list ar))) R = eval_ty mc' tv R)
      by (eapply eval_ty_ext_lt; [exact HltR | exact Htv_agree_ar]).
    assert (HTn_eq : eval_ty mc' (nth_tv (map (eval_ty mc' tv) (tvs_list ar))) Tn = eval_ty mc' tv Tn)
      by (eapply eval_ty_ext_lt; [exact Hlt_Tn | exact Htv_agree_ar]).
    set (tv1 := nth_tv (map (eval_ty mc' tv) (tvs_list ar))).
    assert (Hfn :
      cast_ne (f_equal2 NE_fun HR_eq HTn_eq)
        (fun x : ne_car (eval_ty mc' tv1 R) =>
           cast_ne (eq_sym (HTn_eval tv1))
             (abs_sub _ (P_of (map (eval_ty mc' tv1) (tvs_list ar)))
                        (w_of (map (eval_ty mc' tv1) (tvs_list ar)))
                        (Hw_of (map (eval_ty mc' tv1) (tvs_list ar)))
                        (cast_ne (eq_sym (HR_ts_eq tv1)) x))) =
      (fun x : ne_car (eval_ty mc' tv R) =>
         cast_ne (eq_sym (HTn_eval tv))
           (abs_sub _ (P_of (map (eval_ty mc' tv) (tvs_list ar)))
                      (w_of (map (eval_ty mc' tv) (tvs_list ar)))
                      (Hw_of (map (eval_ty mc' tv) (tvs_list ar)))
                      (cast_ne (eq_sym (HR_ts_eq tv)) x)))).
    { generalize (HTn_eval tv1) (HR_ts_eq tv1).
      fold tv1 in Hmap_idem. rewrite Hmap_idem.
      intros Etn1 Er1.
      apply (cast_ne_lam_fwd _ _ _ _ HR_eq HTn_eq (f_equal2 NE_fun HR_eq HTn_eq)).
      intro x.
      rewrite (cast_ne_trans _ _ _ (eq_sym Etn1) HTn_eq (eq_sym (HTn_eval tv))).
      f_equal. f_equal.
      rewrite (cast_ne_trans _ _ _ HR_eq (eq_sym (HR_ts_eq tv)) (eq_sym Er1)).
      reflexivity. }
    unfold tv1 in Hfn.
    transitivity (sv M' tv (ty_fun R Tn)
      (cast_ne (f_equal2 NE_fun HR_eq HTn_eq)
        (fun x : ne_car (eval_ty mc' (nth_tv (map (eval_ty mc' tv) (tvs_list ar))) R) =>
           cast_ne (eq_sym (HTn_eval (nth_tv (map (eval_ty mc' tv) (tvs_list ar)))))
             (abs_sub _ (P_of (map (eval_ty mc' (nth_tv (map (eval_ty mc' tv) (tvs_list ar)))) (tvs_list ar)))
                        (w_of (map (eval_ty mc' (nth_tv (map (eval_ty mc' tv) (tvs_list ar)))) (tvs_list ar)))
                        (Hw_of (map (eval_ty mc' (nth_tv (map (eval_ty mc' tv) (tvs_list ar)))) (tvs_list ar)))
                        (cast_ne (eq_sym (HR_ts_eq (nth_tv (map (eval_ty mc' tv) (tvs_list ar))))) x)))));
      [apply (existT_cast_eq (F := fun ty => eval_ty (m_ctor M') tv ty)); exact Htyeq | f_equal; exact Hfn]. }
  assert (Hrep_eval : forall tv fv bv,
    eval_tm M' tv fv bv (HTmConst rep_ext (tvs_list ar)) =
    Some (sv M' tv (ty_fun Tn R)
      (fun a : ne_car (eval_ty mc' tv Tn) =>
         cast_ne (HR_ts_eq tv)
           (rep_sub _ (P_of (map (eval_ty mc' tv) (tvs_list ar)))
                      (w_of (map (eval_ty mc' tv) (tvs_list ar)))
                      (Hw_of (map (eval_ty mc' tv) (tvs_list ar)))
                      (cast_ne (HTn_eval tv) a))))).
  { intros tv fv bv.
    assert (Hc : sig_consts sig' rep_ext = Some (ar, ty_fun Tn R)).
    { unfold sig', sig_add_type; simpl.
      destruct (Z.eqb rep_ext abs_ext) eqn:E; [apply Z.eqb_eq in E; congruence | rewrite Z.eqb_refl; reflexivity]. }
    rewrite (eval_tm_const_eq M' tv fv bv rep_ext ar (ty_fun Tn R) (tvs_list ar) Hc (tvs_list_length ar)).
    f_equal.
    assert (Htyeq : ty_subst (nth_ty (tvs_list ar)) (ty_fun Tn R) = ty_fun Tn R)
      by (unfold ty_fun; cbn [ty_subst map]; rewrite Hsub_R, Hsub_Tn; reflexivity).
    unfold const_val.
    assert (Hraw_eq :
      eq_rect (sig_consts sig' rep_ext)
        (const_carrier (m_ctor M') (map (eval_ty (m_ctor M') tv) (tvs_list ar)))
        (m_const M' rep_ext (map (eval_ty (m_ctor M') tv) (tvs_list ar)))
        (Some (ar, ty_fun Tn R)) Hc =
      (fun a => cast_ne (HR_ts_eq (nth_tv (map (eval_ty mc' tv) (tvs_list ar))))
                  (rep_sub _ (P_of _) (w_of _) (Hw_of _)
                    (cast_ne (HTn_eval (nth_tv (map (eval_ty mc' tv) (tvs_list ar)))) a)))).
    { unfold M', mk_c; cbn [m_const m_ctor sig' sig_add_type sig_consts] in *.
      assert (Hba : Z.eqb rep_ext abs_ext = false) by (apply Z.eqb_neq; auto).
      revert Hc. rewrite Hba, Z.eqb_refl. intro Hc'.
      replace Hc' with (@eq_refl (option (nat * HTy)) (Some (ar, ty_fun Tn R))) by apply proof_irrelevance.
      reflexivity. }
    rewrite Hraw_eq.
    assert (Hmap_idem : map (eval_ty mc' (nth_tv (map (eval_ty mc' tv) (tvs_list ar)))) (tvs_list ar) =
                        map (eval_ty mc' tv) (tvs_list ar)).
    { apply nth_ext with (d := NE_bool) (d' := NE_bool); [rewrite !length_map; reflexivity |].
      intros i Hi. rewrite length_map, tvs_list_length in Hi.
      rewrite !nth_map_lt with (d1 := HTyVar i) by (rewrite tvs_list_length; exact Hi).
      rewrite tvs_list_nth by exact Hi. simpl. unfold nth_tv.
      rewrite nth_map_lt with (d1 := HTyVar i) by (rewrite tvs_list_length; exact Hi).
      rewrite tvs_list_nth by exact Hi. reflexivity. }
    assert (Htv_agree_ar : forall v, (v < ar)%nat -> nth_tv (map (eval_ty mc' tv) (tvs_list ar)) v = tv v).
    { intros v Hv. unfold nth_tv.
      rewrite nth_map_lt with (d1 := HTyVar v) by (rewrite tvs_list_length; exact Hv).
      rewrite tvs_list_nth by exact Hv. reflexivity. }
    assert (HR_eq : eval_ty mc' (nth_tv (map (eval_ty mc' tv) (tvs_list ar))) R = eval_ty mc' tv R)
      by (eapply eval_ty_ext_lt; [exact HltR | exact Htv_agree_ar]).
    assert (HTn_eq : eval_ty mc' (nth_tv (map (eval_ty mc' tv) (tvs_list ar))) Tn = eval_ty mc' tv Tn)
      by (eapply eval_ty_ext_lt; [exact Hlt_Tn | exact Htv_agree_ar]).
    set (tv1 := nth_tv (map (eval_ty mc' tv) (tvs_list ar))).
    assert (Hfn :
      cast_ne (f_equal2 NE_fun HTn_eq HR_eq)
        (fun a : ne_car (eval_ty mc' tv1 Tn) =>
           cast_ne (HR_ts_eq tv1)
             (rep_sub _ (P_of (map (eval_ty mc' tv1) (tvs_list ar)))
                        (w_of (map (eval_ty mc' tv1) (tvs_list ar)))
                        (Hw_of (map (eval_ty mc' tv1) (tvs_list ar)))
                        (cast_ne (HTn_eval tv1) a))) =
      (fun a : ne_car (eval_ty mc' tv Tn) =>
         cast_ne (HR_ts_eq tv)
           (rep_sub _ (P_of (map (eval_ty mc' tv) (tvs_list ar)))
                      (w_of (map (eval_ty mc' tv) (tvs_list ar)))
                      (Hw_of (map (eval_ty mc' tv) (tvs_list ar)))
                      (cast_ne (HTn_eval tv) a)))).
    { generalize (HTn_eval tv1) (HR_ts_eq tv1).
      fold tv1 in Hmap_idem. rewrite Hmap_idem.
      intros Etn1 Er1.
      apply (cast_ne_lam_fwd _ _ _ _ HTn_eq HR_eq (f_equal2 NE_fun HTn_eq HR_eq)).
      intro a.
      rewrite (cast_ne_trans _ _ _ Er1 HR_eq (HR_ts_eq tv)).
      f_equal. f_equal.
      rewrite (cast_ne_trans _ _ _ HTn_eq (HTn_eval tv) Etn1).
      reflexivity. }
    unfold tv1 in Hfn.
    transitivity (sv M' tv (ty_fun Tn R)
      (cast_ne (f_equal2 NE_fun HTn_eq HR_eq)
        (fun a : ne_car (eval_ty mc' (nth_tv (map (eval_ty mc' tv) (tvs_list ar))) Tn) =>
           cast_ne (HR_ts_eq (nth_tv (map (eval_ty mc' tv) (tvs_list ar))))
             (rep_sub _ (P_of (map (eval_ty mc' (nth_tv (map (eval_ty mc' tv) (tvs_list ar)))) (tvs_list ar)))
                        (w_of (map (eval_ty mc' (nth_tv (map (eval_ty mc' tv) (tvs_list ar)))) (tvs_list ar)))
                        (Hw_of (map (eval_ty mc' (nth_tv (map (eval_ty mc' tv) (tvs_list ar)))) (tvs_list ar)))
                        (cast_ne (HTn_eval (nth_tv (map (eval_ty mc' tv) (tvs_list ar)))) a)))));
      [apply (existT_cast_eq (F := fun ty => eval_ty (m_ctor M') tv ty)); exact Htyeq | f_equal; exact Hfn]. }
  assert (Habs_ty : forall bctx, tm_has_ty sig' bctx (HTmConst abs_ext (tvs_list ar)) (ty_fun R Tn)).
  { intro bctx. replace (ty_fun R Tn) with (ty_subst (nth_ty (tvs_list ar)) (ty_fun R Tn)) by (unfold ty_fun; cbn [ty_subst map]; rewrite Hsub_R, Hsub_Tn; reflexivity).
    econstructor; [unfold sig', sig_add_type; simpl; rewrite Z.eqb_refl; reflexivity | apply tvs_list_length | apply tvs_list_wf]. }
  assert (Hrep_ty : forall bctx, tm_has_ty sig' bctx (HTmConst rep_ext (tvs_list ar)) (ty_fun Tn R)).
  { intro bctx. replace (ty_fun Tn R) with (ty_subst (nth_ty (tvs_list ar)) (ty_fun Tn R)) by (unfold ty_fun; cbn [ty_subst map]; rewrite Hsub_R, Hsub_Tn; reflexivity).
    econstructor; [unfold sig', sig_add_type; simpl; destruct (Z.eqb rep_ext abs_ext) eqn:E; [apply Z.eqb_eq in E; congruence | rewrite Z.eqb_refl; reflexivity] | apply tvs_list_length | apply tvs_list_wf]. }
  assert (HwfR' : ty_wf sig' R) by (eapply ty_wf_mono; eauto).
  exists M'. split; [exact Hm_ext | split; [split | split]].
  - unfold deftype_abs_rep_thm. apply tm_has_ty_eq; [exact Hwf' | |].
    + constructor; [exact Hwf_Tn | eapply THT_App; [apply Habs_ty | eapply THT_App; [apply Hrep_ty | constructor; [reflexivity | exact Hwf_Tn]]]].
    + constructor; [exact Hwf_Tn | constructor; [reflexivity | exact Hwf_Tn]].
  - intros tv fv. unfold deftype_abs_rep_thm.
    assert (Hto_l : type_of sig' (Tn :: nil) (HTmApp (HTmConst abs_ext (tvs_list ar)) (HTmApp (HTmConst rep_ext (tvs_list ar)) (HTmBVar 0%nat Tn))) = Some Tn).
    { apply tm_has_ty_type_of. eapply THT_App; [apply Habs_ty | eapply THT_App; [apply Hrep_ty | constructor; [reflexivity | exact Hwf_Tn]]]. }
    assert (Hto_r : type_of sig' (Tn :: nil) (HTmBVar 0%nat Tn) = Some Tn).
    { apply tm_has_ty_type_of. constructor; [reflexivity | exact Hwf_Tn]. }
    assert (Hl : eval_tm M' tv fv nil (HTmAbs Tn (HTmApp (HTmConst abs_ext (tvs_list ar)) (HTmApp (HTmConst rep_ext (tvs_list ar)) (HTmBVar 0%nat Tn)))) =
                 Some (sv M' tv (ty_fun Tn Tn) (fun a => a))).
    { apply eval_tm_abs_eq; [exact Hto_l |]. intro a.
      assert (Hbv : eval_tm M' tv fv (sv M' tv Tn a :: nil) (HTmBVar 0%nat Tn) = Some (sv M' tv Tn a))
        by (simpl; clean_dec; reflexivity).
      pose proof (eval_tm_app_eq M' tv fv (sv M' tv Tn a :: nil) _ _ _ _ _ _ (Hrep_eval tv fv _) Hbv) as Hra.
      pose proof (eval_tm_app_eq M' tv fv (sv M' tv Tn a :: nil) _ _ _ _ _ _ (Habs_eval tv fv _) Hra) as Hara.
      rewrite Hara. f_equal. f_equal.
      rewrite cast_ne_trans with (H3 := eq_refl), cast_ne_refl.
      rewrite abs_rep_sub.
      rewrite cast_ne_trans with (H3 := eq_refl), cast_ne_refl. reflexivity. }
    assert (Hr : eval_tm M' tv fv nil (HTmAbs Tn (HTmBVar 0%nat Tn)) =
                 Some (sv M' tv (ty_fun Tn Tn) (fun a => a))).
    { apply eval_tm_abs_eq; [exact Hto_r |]. intro a.
      simpl; clean_dec; reflexivity. }
    erewrite eval_tm_eq; [| exact Hl | exact Hr].
    f_equal. f_equal. apply hol_eq_true. reflexivity.
  - unfold deftype_rep_abs_thm.
    assert (HP' : tm_has_ty sig' (R :: nil) P (ty_fun R ty_bool)).
    { change (R :: nil) with (nil ++ R :: nil). apply tm_has_ty_weaken. eapply tm_has_ty_mono; eauto. }
    apply tm_has_ty_eq; [exact Hwf' | |].
    + constructor; [exact HwfR' | eapply THT_App; [exact HP' | constructor; [reflexivity | exact HwfR']]].
    + constructor; [exact HwfR' | apply tm_has_ty_eq; [exact Hwf' | eapply THT_App; [apply Hrep_ty | eapply THT_App; [apply Habs_ty | constructor; [reflexivity | exact HwfR']]] | constructor; [reflexivity | exact HwfR']]].
  - intros tv fv. unfold deftype_rep_abs_thm.
    assert (HP'0 : tm_has_ty sig' nil P (ty_fun R ty_bool)) by (eapply tm_has_ty_mono; eauto).
    assert (HP' : tm_has_ty sig' (R :: nil) P (ty_fun R ty_bool))
      by (change (R :: nil) with (nil ++ R :: nil); apply tm_has_ty_weaken; exact HP'0).
    assert (Hto_l : type_of sig' (R :: nil) (HTmApp P (HTmBVar 0%nat R)) = Some ty_bool)
      by (apply tm_has_ty_type_of; eapply THT_App; [exact HP' | constructor; [reflexivity | exact HwfR']]).
    assert (Hto_r : type_of sig' (R :: nil) (tm_eq R (HTmApp (HTmConst rep_ext (tvs_list ar)) (HTmApp (HTmConst abs_ext (tvs_list ar)) (HTmBVar 0%nat R))) (HTmBVar 0%nat R)) = Some ty_bool).
    { apply tm_has_ty_type_of. apply tm_has_ty_eq; [exact Hwf' | eapply THT_App; [apply Hrep_ty | eapply THT_App; [apply Habs_ty | constructor; [reflexivity | exact HwfR']]] | constructor; [reflexivity | exact HwfR']]. }
    set (ts := map (eval_ty mc' tv) (tvs_list ar)).
    assert (HP_eval : eval_tm M' tv fv nil P =
      Some (sv M' tv (ty_fun R ty_bool)
        (fun r : ne_car (eval_ty mc' tv R) => P_of ts (cast_ne (eq_sym (HR_ts_eq tv)) r)))).
    { assert (Htv_ag : forall v, (v < ar)%nat -> nth_tv ts v = tv v).
      { intros v Hv. unfold ts, nth_tv.
        rewrite nth_map_lt with (d1 := HTyVar v) by (rewrite tvs_list_length; exact Hv).
        rewrite tvs_list_nth by exact Hv. reflexivity. }
      destruct (eval_tm_tv_ext_lt M ar (nth_tv ts) tv (default_fv M (nth_tv ts)) (default_fv M tv) nil nil P (ty_fun R ty_bool) Htv_ag Hnofv HltP HP (Forall2_nil _))
        as [vp1 [vp2 [E12 [Hvp1 [Hvp2 Hc12]]]]].
      assert (Hvp1_eq : vp1 = P_of ts).
      { unfold P_of. pose proof (eq_trans (eq_sym Hvp1) (proj1 (proj2_sig (HP_wit (nth_tv ts))))) as Hs.
        apply Some_existT_inj in Hs. exact Hs. }
      subst vp1.
      pose (fv0 := (fun id ty0 =>
        match excluded_middle_informative (ty_wf sig ty0) with
        | left Hw => cast_ne (eq_sym (Hty_ag tv ty0 Hw)) (fv id ty0)
        | right _ => ne_wit (eval_ty (m_ctor M) tv ty0)
        end) : FvEnv M tv).
      assert (Hfv0 : forall id ty0, ty_wf sig ty0 ->
        forall Et : eval_ty (m_ctor M) tv ty0 = eval_ty mc' tv ty0,
          cast_ne Et (fv0 id ty0) = fv id ty0).
      { intros id ty0 Hw Et. unfold fv0.
        destruct (excluded_middle_informative (ty_wf sig ty0)); [| contradiction].
        rewrite cast_ne_trans with (H3 := eq_refl), cast_ne_refl. reflexivity. }
      destruct (eval_tm_model_extends M' M tv fv0 fv nil nil P (ty_fun R ty_bool) Hm_ext HP Hfv0 (Forall2_nil _))
        as [vp2' [vp' [E23 [Hvp2' [Hvp' Hc23]]]]].
      assert (Hvp2_eq : vp2' = vp2).
      { assert (Hfv_eq : eval_tm M tv fv0 nil P = eval_tm M tv (default_fv M tv) nil P).
        { apply eval_tm_fv_agree. intros id ty0 Hfi.
          pose proof (tm_has_fvar_false_free_in id ty0 P Hnofv). congruence. }
        rewrite Hfv_eq, Hvp2 in Hvp2'. apply Some_existT_inj in Hvp2'. symmetry; exact Hvp2'. }
      subst vp2'. rewrite Hvp'. f_equal. f_equal.
      rewrite <- Hc23, <- Hc12.
      rewrite (cast_ne_trans _ _ _ E12 E23 (eq_trans E12 E23)).
      apply (cast_ne_fun_bool _ _ (HR_ts_eq tv) (eq_trans E12 E23) (P_of ts)). }
    assert (Hl : eval_tm M' tv fv nil (HTmAbs R (HTmApp P (HTmBVar 0%nat R))) =
                 Some (sv M' tv (ty_fun R ty_bool)
                   (fun r => P_of ts (cast_ne (eq_sym (HR_ts_eq tv)) r)))).
    { apply eval_tm_abs_eq; [exact Hto_l |]. intro r.
      assert (HP_w : eval_tm M' tv fv (sv M' tv R r :: nil) P = eval_tm M' tv fv nil P)
        by (change (sv M' tv R r :: nil) with (nil ++ sv M' tv R r :: nil); eapply eval_tm_bv_weaken; exact HP'0).
      assert (Hbv : eval_tm M' tv fv (sv M' tv R r :: nil) (HTmBVar 0%nat R) = Some (sv M' tv R r))
        by (simpl; clean_dec; reflexivity).
      exact (eval_tm_app_eq M' tv fv (sv M' tv R r :: nil) P (HTmBVar 0%nat R) R ty_bool _ r (eq_trans HP_w HP_eval) Hbv). }
    assert (Hr : eval_tm M' tv fv nil (HTmAbs R (tm_eq R (HTmApp (HTmConst rep_ext (tvs_list ar)) (HTmApp (HTmConst abs_ext (tvs_list ar)) (HTmBVar 0%nat R))) (HTmBVar 0%nat R))) =
                 Some (sv M' tv (ty_fun R ty_bool)
                   (fun r => P_of ts (cast_ne (eq_sym (HR_ts_eq tv)) r)))).
    { apply eval_tm_abs_eq; [exact Hto_r |]. intro r.
      assert (Hbv : eval_tm M' tv fv (sv M' tv R r :: nil) (HTmBVar 0%nat R) = Some (sv M' tv R r))
        by (simpl; clean_dec; reflexivity).
      pose proof (eval_tm_app_eq M' tv fv (sv M' tv R r :: nil) _ _ _ _ _ _ (Habs_eval tv fv _) Hbv) as Har.
      pose proof (eval_tm_app_eq M' tv fv (sv M' tv R r :: nil) _ _ _ _ _ _ (Hrep_eval tv fv _) Har) as Hrar.
      pose proof (eval_tm_eq M' tv fv (sv M' tv R r :: nil) _ _ _ _ _ Hrar Hbv) as Heqr.
      rewrite Heqr. f_equal. f_equal.
      rewrite cast_ne_trans with (H3 := eq_refl), cast_ne_refl.
      change (hol_eq (eval_ty mc' tv R)
        (cast_ne (HR_ts_eq tv) (rep_sub _ (P_of ts) (w_of ts) (Hw_of ts)
          (abs_sub _ (P_of ts) (w_of ts) (Hw_of ts) (cast_ne (eq_sym (HR_ts_eq tv)) r))))
        r = P_of ts (cast_ne (eq_sym (HR_ts_eq tv)) r)).
      set (r0 := cast_ne (eq_sym (HR_ts_eq tv)) r).
      replace r with (cast_ne (HR_ts_eq tv) r0) by (unfold r0; rewrite cast_ne_trans with (H3 := eq_refl), cast_ne_refl; reflexivity).
      rewrite hol_eq_cast. symmetry. apply rep_abs_sub. }
    erewrite eval_tm_eq; [| exact Hl | exact Hr].
    f_equal. f_equal. apply hol_eq_true. reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)
(* 10. 14-Clause HolDerivable (Prov_HOLW Core) and Soundness (Obligation (c)) *)
(* -------------------------------------------------------------------------- *)

Definition filter_neq_tm (x : HTm) (l : list HTm) : list HTm :=
  filter (fun y => negb (HTm_eqb y x)) l.

Inductive HolDerivable (sig : HolSig) (ctx : list HTm) : list HTm -> HTm -> Prop :=
| HD_Refl : forall t ty,
    tm_has_ty sig nil t ty ->
    HolDerivable sig ctx nil (tm_eq ty t t)
| HD_Trans : forall g1 g2 ty a b c,
    HolDerivable sig ctx g1 (tm_eq ty a b) ->
    HolDerivable sig ctx g2 (tm_eq ty b c) ->
    HolDerivable sig ctx (g1 ++ g2) (tm_eq ty a c)
| HD_MkComb : forall g1 g2 d r f g x y,
    HolDerivable sig ctx g1 (tm_eq (ty_fun d r) f g) ->
    HolDerivable sig ctx g2 (tm_eq d x y) ->
    HolDerivable sig ctx (g1 ++ g2) (tm_eq r (HTmApp f x) (HTmApp g y))
| HD_Abs : forall g fid fty r l1 l2,
    ty_wf sig fty ->
    HolDerivable sig ctx g (tm_eq r l1 l2) ->
    Forall (fun h => tm_free_in fid fty h = false) g ->
    HolDerivable sig ctx g (tm_eq (ty_fun fty r)
      (HTmAbs fty (tm_abstract l1 fid fty 0%nat))
      (HTmAbs fty (tm_abstract l2 fid fty 0%nat)))
| HD_Beta : forall dom r body arg,
    tm_has_ty sig nil (HTmAbs dom body) (ty_fun dom r) ->
    tm_has_ty sig nil arg dom ->
    HolDerivable sig ctx nil (tm_eq r (HTmApp (HTmAbs dom body) arg) (tm_inst_bvar body 0%nat arg))
| HD_Assume : forall p,
    tm_has_ty sig nil p ty_bool ->
    HolDerivable sig ctx (p :: nil) p
| HD_EqMp : forall g1 g2 p q,
    HolDerivable sig ctx g1 (tm_eq ty_bool p q) ->
    HolDerivable sig ctx g2 p ->
    HolDerivable sig ctx (g1 ++ g2) q
| HD_DeductAntisym : forall g1 g2 p q,
    HolDerivable sig ctx g1 p ->
    HolDerivable sig ctx g2 q ->
    HolDerivable sig ctx (filter_neq_tm q g1 ++ filter_neq_tm p g2) (tm_eq ty_bool p q)
| HD_InstType : forall sub g c,
    (forall v, ty_wf sig (sub v)) ->
    HolDerivable sig ctx g c ->
    HolDerivable sig ctx (map (tm_subst_ty sub) g) (tm_subst_ty sub c)
| HD_InstTerm : forall sub g c,
    (forall id ty, ty_wf sig ty -> tm_has_ty sig nil (sub id ty) ty) ->
    HolDerivable sig ctx g c ->
    HolDerivable sig ctx (map (tm_subst_fvar sub) g) (tm_subst_fvar sub c)
| HD_AxEta :
    HolDerivable sig ctx nil ax_eta
| HD_AxChoice :
    HolDerivable sig ctx nil ax_choice
| HD_AxInfinity :
    HolDerivable sig ctx nil ax_infinity
| HD_RefCtx : forall a,
    In a ctx ->
    tm_has_ty sig nil a ty_bool ->
    HolDerivable sig ctx nil a.

(* Semantic rule-preservation lemmas (reused by both HolDerivable_sound and hol.c ops 0..9) *)
Lemma inv_tm_has_ty_eq : forall sig bctx ty l r,
  sig_wf sig ->
  tm_has_ty sig bctx (tm_eq ty l r) ty_bool ->
  tm_has_ty sig bctx l ty /\ tm_has_ty sig bctx r ty.
Proof.
  intros sig bctx ty l r Hsig H.
  unfold tm_eq in H.
  inversion H as [| | | ? ? ? d1 ? Hf1 Hr |]; subst.
  inversion Hf1 as [| | | ? ? ? d2 ? Hc Hl |]; subst.
  inversion Hc as [| | ? ? ar sc args Hsc Hlen Hwf | |]; subst.
  destruct Hsig as (_ & _ & _ & Heq & _). rewrite Heq in Hsc. inversion Hsc; subst.
  simpl in *. unfold ty_fun in *.
  match goal with
  | E : HTyApp EXT_TY_FUN (_ :: _ :: nil) = HTyApp EXT_TY_FUN (_ :: _ :: nil) |- _ =>
      inversion E; subst
  end.
  split; assumption.
Qed.

Lemma entails_hyp_subset : forall {sig} (M : HolModel sig) g1 g2 c,
  Forall (fun h => tm_has_ty sig nil h ty_bool) g2 ->
  (forall h, In h g1 -> In h g2) ->
  entails M g1 c ->
  entails M g2 c.
Proof.
  intros sig M g1 g2 c Hw2 Hsub [_ [Hc He]].
  repeat split; [exact Hw2 | exact Hc |].
  intros tv fv Hg2. apply He.
  apply Forall_forall. intros h Hin.
  eapply Forall_forall in Hg2; [exact Hg2 | apply Hsub; exact Hin].
Qed.

Lemma entails_refl : forall {sig} (M : HolModel sig) t ty,
  tm_has_ty sig nil t ty ->
  entails M nil (tm_eq ty t t).
Proof.
  intros sig M t ty Ht. repeat split; [constructor | apply tm_has_ty_eq; [exact (m_sig_wf M) | exact Ht | exact Ht] |].
  intros tv fv _.
  destruct (eval_tm_typed M tv fv nil t ty Ht) as [v Hv].
  erewrite eval_tm_eq; [| exact Hv | exact Hv].
  f_equal. f_equal. apply hol_eq_true. reflexivity.
Qed.

Lemma entails_trans : forall {sig} (M : HolModel sig) g1 g2 ty a b c,
  entails M g1 (tm_eq ty a b) ->
  entails M g2 (tm_eq ty b c) ->
  entails M (g1 ++ g2) (tm_eq ty a c).
Proof.
  intros sig M g1 g2 ty a b c [Hg1 [H1 He1]] [Hg2 [H2 He2]].
  pose proof (inv_tm_has_ty_eq _ _ _ _ _ (m_sig_wf M) H1) as [Ha Hb].
  pose proof (inv_tm_has_ty_eq _ _ _ _ _ (m_sig_wf M) H2) as [_ Hc].
  repeat split; [apply Forall_app; auto | apply tm_has_ty_eq; [exact (m_sig_wf M) | exact Ha | exact Hc] |].
  intros tv fv Hg. apply Forall_app in Hg. destruct Hg as [Hga Hgb].
  specialize (He1 tv fv Hga). specialize (He2 tv fv Hgb).
  destruct (eval_tm_typed M tv fv nil a ty Ha) as [va Hva].
  destruct (eval_tm_typed M tv fv nil b ty Hb) as [vb Hvb].
  destruct (eval_tm_typed M tv fv nil c ty Hc) as [vc Hvc].
  erewrite eval_tm_eq in He1; [| exact Hva | exact Hvb].
  erewrite eval_tm_eq in He2; [| exact Hvb | exact Hvc].
  apply Some_existT_inj in He1. apply (proj1 (hol_eq_true _ _ _)) in He1.
  apply Some_existT_inj in He2. apply (proj1 (hol_eq_true _ _ _)) in He2.
  subst. erewrite eval_tm_eq; [| exact Hva | exact Hvc].
  f_equal. f_equal. apply hol_eq_true. reflexivity.
Qed.

Lemma entails_mk_comb : forall {sig} (M : HolModel sig) g1 g2 d r f g x y,
  entails M g1 (tm_eq (ty_fun d r) f g) ->
  entails M g2 (tm_eq d x y) ->
  entails M (g1 ++ g2) (tm_eq r (HTmApp f x) (HTmApp g y)).
Proof.
  intros sig M g1 g2 d r f g x y [Hg1 [H1 He1]] [Hg2 [H2 He2]].
  pose proof (inv_tm_has_ty_eq _ _ _ _ _ (m_sig_wf M) H1) as [Hf Hg_ty].
  pose proof (inv_tm_has_ty_eq _ _ _ _ _ (m_sig_wf M) H2) as [Hx Hy].
  repeat split; [apply Forall_app; auto | apply tm_has_ty_eq; [exact (m_sig_wf M) | econstructor; eauto | econstructor; eauto] |].
  intros tv fv Hg. apply Forall_app in Hg. destruct Hg as [Hga Hgb].
  specialize (He1 tv fv Hga). specialize (He2 tv fv Hgb).
  destruct (eval_tm_typed M tv fv nil f (ty_fun d r) Hf) as [vf Hvf].
  destruct (eval_tm_typed M tv fv nil g (ty_fun d r) Hg_ty) as [vg Hvg].
  destruct (eval_tm_typed M tv fv nil x d Hx) as [vx Hvx].
  destruct (eval_tm_typed M tv fv nil y d Hy) as [vy Hvy].
  erewrite eval_tm_eq in He1; [| exact Hvf | exact Hvg].
  erewrite eval_tm_eq in He2; [| exact Hvx | exact Hvy].
  apply Some_existT_inj in He1. apply (proj1 (hol_eq_true _ _ _)) in He1.
  apply Some_existT_inj in He2. apply (proj1 (hol_eq_true _ _ _)) in He2.
  subst.
  erewrite eval_tm_eq; [| eapply eval_tm_app_eq; [exact Hvf | exact Hvx] | eapply eval_tm_app_eq; [exact Hvg | exact Hvy]].
  f_equal. f_equal. apply hol_eq_true. reflexivity.
Qed.

Lemma entails_abs : forall {sig} (M : HolModel sig) g fid fty r l1 l2,
  ty_wf sig fty ->
  entails M g (tm_eq r l1 l2) ->
  Forall (fun h => tm_free_in fid fty h = false) g ->
  entails M g (tm_eq (ty_fun fty r)
    (HTmAbs fty (tm_abstract l1 fid fty 0%nat))
    (HTmAbs fty (tm_abstract l2 fid fty 0%nat))).
Proof.
  intros sig M g fid fty r l1 l2 Hfty [Hg [H1 He1]] Hnf.
  pose proof (inv_tm_has_ty_eq _ _ _ _ _ (m_sig_wf M) H1) as [Hl1 Hl2].
  assert (Ha1 : tm_has_ty sig (fty :: nil) (tm_abstract l1 fid fty 0%nat) r)
    by (change (fty :: nil) with (nil ++ fty :: nil); apply tm_has_ty_abstract_closed; auto).
  assert (Ha2 : tm_has_ty sig (fty :: nil) (tm_abstract l2 fid fty 0%nat) r)
    by (change (fty :: nil) with (nil ++ fty :: nil); apply tm_has_ty_abstract_closed; auto).
  repeat split; [exact Hg | apply tm_has_ty_eq; [exact (m_sig_wf M) | constructor; auto | constructor; auto] |].
  intros tv fv Hgs.
  destruct (eval_tm_typed M tv fv nil (HTmAbs fty (tm_abstract l1 fid fty 0%nat)) (ty_fun fty r) (THT_Abs _ _ _ _ _ Hfty Ha1)) as [vf1 Hvf1].
  destruct (eval_tm_typed M tv fv nil (HTmAbs fty (tm_abstract l2 fid fty 0%nat)) (ty_fun fty r) (THT_Abs _ _ _ _ _ Hfty Ha2)) as [vf2 Hvf2].
  erewrite eval_tm_eq; [| exact Hvf1 | exact Hvf2].
  f_equal. f_equal. apply hol_eq_true. extensionality x.
  assert (Hgs' : Forall (fun h => eval_tm M tv (fv_upd fv fid fty x) nil h = Some (existT _ ty_bool true)) g).
  { apply Forall_forall. intros h Hin.
    pose proof (proj1 (Forall_forall _ g) Hgs h Hin) as Hh.
    pose proof (proj1 (Forall_forall _ g) Hnf h Hin) as Hfh.
    rewrite <- Hh. apply eval_tm_fv_agree. intros id ty0 Hfi.
    apply fv_upd_other.
    destruct (Z.eq_dec id fid); [destruct (HTy_eq_dec ty0 fty) |]; [subst; congruence | right; assumption | left; assumption]. }
  specialize (He1 tv (fv_upd fv fid fty x) Hgs').
  destruct (eval_tm_typed M tv (fv_upd fv fid fty x) nil l1 r Hl1) as [v1 Hv1].
  destruct (eval_tm_typed M tv (fv_upd fv fid fty x) nil l2 r Hl2) as [v2 Hv2].
  erewrite eval_tm_eq in He1; [| exact Hv1 | exact Hv2].
  apply Some_existT_inj in He1. apply (proj1 (hol_eq_true _ _ _)) in He1. subst v2.
  pose proof (eval_tm_abstract M tv fv nil l1 r fid fty x Hfty Hl1) as Hab1.
  pose proof (eval_tm_abstract M tv fv nil l2 r fid fty x Hfty Hl2) as Hab2.
  simpl in Hab1, Hab2. rewrite Hv1 in Hab1. rewrite Hv2 in Hab2.
  rewrite (eval_tm_abs_apply M tv fv nil fty _ r vf1 x v1 Hvf1 Hab1).
  rewrite (eval_tm_abs_apply M tv fv nil fty _ r vf2 x v1 Hvf2 Hab2).
  reflexivity.
Qed.

Lemma entails_beta : forall {sig} (M : HolModel sig) dom r body arg,
  tm_has_ty sig nil (HTmAbs dom body) (ty_fun dom r) ->
  tm_has_ty sig nil arg dom ->
  entails M nil (tm_eq r (HTmApp (HTmAbs dom body) arg) (tm_inst_bvar body 0%nat arg)).
Proof.
  intros sig M dom r body arg Habs Harg.
  inversion Habs as [| | | | ? ? ? ? Hdom Hbd]; subst.
  assert (Hinst_ty : tm_has_ty sig nil (tm_inst_bvar body 0%nat arg) r).
  { replace 0%nat with (length (@nil HTy)) by reflexivity.
    eapply tm_has_ty_inst_bvar; [exact Harg | exact Hbd]. }
  repeat split; [constructor | apply tm_has_ty_eq; [exact (m_sig_wf M) | econstructor; eauto | exact Hinst_ty] |].
  intros tv fv _.
  destruct (eval_tm_typed M tv fv nil (HTmAbs dom body) (ty_fun dom r) Habs) as [vf Hvf].
  destruct (eval_tm_typed M tv fv nil arg dom Harg) as [va Hva].
  destruct (eval_tm_typed M tv fv nil (tm_inst_bvar body 0%nat arg) r Hinst_ty) as [vr Hvr].
  pose proof (eval_tm_inst_bvar M tv fv nil body r arg dom va Harg Hva Hbd) as Hib.
  simpl in Hib. rewrite Hvr in Hib. symmetry in Hib.
  pose proof (eval_tm_abs_apply M tv fv nil dom body r vf va vr Hvf Hib) as Happly.
  erewrite eval_tm_eq; [| eapply eval_tm_app_eq; [exact Hvf | exact Hva] | exact Hvr].
  f_equal. f_equal. apply hol_eq_true. exact Happly.
Qed.

Lemma entails_assume : forall {sig} (M : HolModel sig) p,
  tm_has_ty sig nil p ty_bool ->
  entails M (p :: nil) p.
Proof.
  intros sig M p Hp. repeat split; [constructor; [exact Hp | constructor] | exact Hp |].
  intros tv fv H. inversion H as [| ? ? Hp0 _]; exact Hp0.
Qed.

Lemma entails_eq_mp : forall {sig} (M : HolModel sig) g1 g2 p q,
  entails M g1 (tm_eq ty_bool p q) ->
  entails M g2 p ->
  entails M (g1 ++ g2) q.
Proof.
  intros sig M g1 g2 p q [Hg1 [H1 He1]] [Hg2 [H2 He2]].
  pose proof (inv_tm_has_ty_eq _ _ _ _ _ (m_sig_wf M) H1) as [Hp Hq].
  repeat split; [apply Forall_app; auto | exact Hq |].
  intros tv fv Hg. apply Forall_app in Hg. destruct Hg as [Hga Hgb].
  specialize (He1 tv fv Hga). specialize (He2 tv fv Hgb).
  destruct (eval_tm_typed M tv fv nil q ty_bool Hq) as [vq Hvq].
  erewrite eval_tm_eq in He1; [| exact He2 | exact Hvq].
  apply Some_existT_inj in He1. apply (proj1 (hol_eq_true _ _ _)) in He1.
  subst vq. exact Hvq.
Qed.

Lemma entails_deduct_antisym : forall {sig} (M : HolModel sig) g1 g2 p q,
  entails M g1 p ->
  entails M g2 q ->
  entails M (filter_neq_tm q g1 ++ filter_neq_tm p g2) (tm_eq ty_bool p q).
Proof.
  intros sig M g1 g2 p q [Hg1 [Hp He1]] [Hg2 [Hq He2]].
  assert (Hwf_f : forall x g, Forall (fun h => tm_has_ty sig nil h ty_bool) g ->
                               Forall (fun h => tm_has_ty sig nil h ty_bool) (filter_neq_tm x g)).
  { intros x g Hg. apply Forall_forall. intros h Hin.
    unfold filter_neq_tm in Hin. apply filter_In in Hin.
    eapply Forall_forall in Hg; [exact Hg | exact (proj1 Hin)]. }
  repeat split; [apply Forall_app; split; apply Hwf_f; auto | apply tm_has_ty_eq; [exact (m_sig_wf M) | exact Hp | exact Hq] |].
  intros tv fv Hg. apply Forall_app in Hg. destruct Hg as [Hga Hgb].
  destruct (eval_tm_typed M tv fv nil p ty_bool Hp) as [vp Hvp].
  destruct (eval_tm_typed M tv fv nil q ty_bool Hq) as [vq Hvq].
  erewrite eval_tm_eq; [| exact Hvp | exact Hvq].
  f_equal. f_equal. apply hol_eq_true.
  destruct vp, vq; try reflexivity.
  - (* vp = true, vq = false: all of g2 hold -> q = true, contradiction *)
    assert (Hg2_ok : Forall (fun h => eval_tm M tv fv nil h = Some (existT _ ty_bool true)) g2).
    { apply Forall_forall. intros h Hin.
      destruct (HTm_eq_dec h p) as [Heqp | Hneqp]; [subst h; exact Hvp |].
      eapply Forall_forall in Hgb; [exact Hgb |].
      unfold filter_neq_tm. apply filter_In. split; [exact Hin |].
      destruct (HTm_eqb h p) eqn:E; [apply HTm_eqb_eq in E; congruence | reflexivity]. }
    specialize (He2 tv fv Hg2_ok). rewrite Hvq in He2.
    apply Some_existT_inj in He2. discriminate.
  - (* vp = false, vq = true: all of g1 hold -> p = true, contradiction *)
    assert (Hg1_ok : Forall (fun h => eval_tm M tv fv nil h = Some (existT _ ty_bool true)) g1).
    { apply Forall_forall. intros h Hin.
      destruct (HTm_eq_dec h q) as [Heqq | Hneqq]; [subst h; exact Hvq |].
      eapply Forall_forall in Hga; [exact Hga |].
      unfold filter_neq_tm. apply filter_In. split; [exact Hin |].
      destruct (HTm_eqb h q) eqn:E; [apply HTm_eqb_eq in E; congruence | reflexivity]. }
    specialize (He1 tv fv Hg1_ok). rewrite Hvp in He1.
    apply Some_existT_inj in He1. discriminate.
Qed.

Lemma entails_inst_type : forall {sig} (M : HolModel sig) sub g c,
  (forall v, ty_wf sig (sub v)) ->
  entails M g c ->
  entails M (map (tm_subst_ty sub) g) (tm_subst_ty sub c).
Proof.
  intros sig M sub g c Hsub [Hg [Hc He]].
  repeat split.
  - rewrite Forall_map. eapply Forall_impl; [| exact Hg].
    intros h Hh. change ty_bool with (ty_subst sub ty_bool).
    change (@nil HTy) with (map (ty_subst sub) nil).
    apply tm_has_ty_subst_ty; [exact (m_sig_wf M) | exact Hsub | exact Hh].
  - change ty_bool with (ty_subst sub ty_bool).
    change (@nil HTy) with (map (ty_subst sub) nil).
    apply tm_has_ty_subst_ty; [exact (m_sig_wf M) | exact Hsub | exact Hc].
  - intros tv fv Hgs.
    set (tv' := fun v => eval_ty (m_ctor M) tv (sub v)).
    set (fv' := (fun id ty0 => cast_ne (eval_ty_subst (m_ctor M) tv sub ty0) (fv id (ty_subst sub ty0))) : FvEnv M tv').
    assert (Hgs' : Forall (fun h => eval_tm M tv' fv' nil h = Some (existT _ ty_bool true)) g).
    { rewrite Forall_map in Hgs. apply Forall_forall. intros h Hin.
      pose proof (proj1 (Forall_forall _ g) Hg h Hin) as Hht.
      pose proof (proj1 (Forall_forall _ g) Hgs h Hin) as Hhs.
      cbv beta in Hhs.
      pose proof (eval_tm_subst_ty M tv fv sub nil h ty_bool Hsub Hht) as Hst.
      simpl map in Hst. rewrite Hst in Hhs.
      destruct (eval_tm_typed M tv' fv' nil h ty_bool Hht) as [vh Hvh].
      unfold tv', fv' in Hvh. rewrite Hvh in Hhs. simpl in Hhs.
      apply Some_existT_inj in Hhs.
      rewrite cast_ne_refl in Hhs. subst vh. exact Hvh. }
    specialize (He tv' fv' Hgs').
    pose proof (eval_tm_subst_ty M tv fv sub nil c ty_bool Hsub Hc) as Hsc.
    simpl map in Hsc. unfold tv', fv' in He. rewrite Hsc, He. simpl. rewrite cast_ne_refl. reflexivity.
Qed.

Lemma entails_inst_term : forall {sig} (M : HolModel sig) sub g c,
  (forall id ty, ty_wf sig ty -> tm_has_ty sig nil (sub id ty) ty) ->
  entails M g c ->
  entails M (map (tm_subst_fvar sub) g) (tm_subst_fvar sub c).
Proof.
  intros sig M sub g c Hsub [Hg [Hc He]].
  repeat split.
  - rewrite Forall_map. eapply Forall_impl; [| exact Hg].
    intros h Hh. apply tm_has_ty_subst_fvar; auto.
  - apply tm_has_ty_subst_fvar; auto.
  - intros tv fv Hgs.
    assert (Hsub_val : forall id ty, ty_wf sig ty ->
      { v : ne_car (eval_ty (m_ctor M) tv ty) | eval_tm M tv fv nil (sub id ty) = Some (existT _ ty v) }).
    { intros id ty Hw. apply constructive_indefinite_description.
      apply eval_tm_typed. apply Hsub; exact Hw. }
    pose (fv' := (fun id ty =>
      match excluded_middle_informative (ty_wf sig ty) with
      | left Hw => proj1_sig (Hsub_val id ty Hw)
      | right _ => fv id ty
      end) : FvEnv M tv).
    assert (Hfv' : forall id ty, ty_wf sig ty -> eval_tm M tv fv nil (sub id ty) = Some (existT _ ty (fv' id ty))).
    { intros id ty Hw. unfold fv'.
      destruct (excluded_middle_informative (ty_wf sig ty)) as [Hw' |]; [| contradiction].
      exact (proj2_sig (Hsub_val id ty Hw')). }
    assert (Hgs' : Forall (fun h => eval_tm M tv fv' nil h = Some (existT _ ty_bool true)) g).
    { rewrite Forall_map in Hgs. apply Forall_forall. intros h Hin.
      pose proof (proj1 (Forall_forall _ g) Hg h Hin) as Hht.
      pose proof (proj1 (Forall_forall _ g) Hgs h Hin) as Hhs.
      cbv beta in Hhs.
      rewrite <- Hhs. symmetry. exact (eval_tm_subst_fvar M tv fv nil h ty_bool sub fv' Hsub Hfv' Hht). }
    specialize (He tv fv' Hgs').
    rewrite <- He. exact (eval_tm_subst_fvar M tv fv nil c ty_bool sub fv' Hsub Hfv' Hc).
Qed.

Theorem HolDerivable_sound : forall {sig} (M : HolModel sig) ctx g c,
  Forall (holds_in M) ctx ->
  HolDerivable sig ctx g c ->
  entails M g c.
Proof.
  intros sig M ctx g c Hctx H. induction H.
  - apply entails_refl with (ty := ty); exact H.
  - eapply entails_trans; eauto.
  - eapply entails_mk_comb; eauto.
  - eapply entails_abs; eauto.
  - eapply entails_beta; eauto.
  - apply entails_assume; exact H.
  - eapply entails_eq_mp; eauto.
  - eapply entails_deduct_antisym; eauto.
  - apply entails_inst_type; auto.
  - apply entails_inst_term; auto.
  - apply (proj2 (entails_nil_holds M ax_eta)), ax_eta_valid.
  - apply (proj2 (entails_nil_holds M ax_choice)), ax_choice_valid.
  - apply (proj2 (entails_nil_holds M ax_infinity)), ax_infinity_valid.
  - apply (proj2 (entails_nil_holds M a)). eapply Forall_forall in Hctx; eauto.
Qed.

(* -------------------------------------------------------------------------- *)
(* 11. Prefix-Free Canonical Encoding & encode_pkg Injectivity (ABI §§3.2,4.3)*)
(* -------------------------------------------------------------------------- *)

Definition le16_bytes (n : Z) : list Z :=
  (n mod 256) :: ((n / 256) mod 256) :: nil.

Definition le32_bytes (n : Z) : list Z :=
  (n mod 256) ::
  ((n / 256) mod 256) ::
  ((n / 65536) mod 256) ::
  ((n / 16777216) mod 256) :: nil.

Arguments le16_bytes n : simpl never.
Arguments le32_bytes n : simpl never.

Lemma le16_bytes_inj : forall a b,
  0 <= a < 65536 -> 0 <= b < 65536 ->
  le16_bytes a = le16_bytes b -> a = b.
Proof.
  intros a b Ha Hb Heq. unfold le16_bytes in Heq.
  injection Heq as H0 H1.
  assert (Ha0 : a = 256 * (a / 256) + a mod 256) by (apply Z.div_mod; lia).
  assert (Hb0 : b = 256 * (b / 256) + b mod 256) by (apply Z.div_mod; lia).
  assert (Ha1 : (a / 256) mod 256 = a / 256) by (apply Z.mod_small; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (Hb1 : (b / 256) mod 256 = b / 256) by (apply Z.mod_small; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  lia.
Qed.

Lemma le32_bytes_inj : forall a b,
  0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  le32_bytes a = le32_bytes b -> a = b.
Proof.
  intros a b Ha Hb Heq. unfold le32_bytes in Heq.
  injection Heq as H0 H1 H2 H3.
  assert (Ha0 : a = 256 * (a / 256) + a mod 256) by (apply Z.div_mod; lia).
  assert (Hb0 : b = 256 * (b / 256) + b mod 256) by (apply Z.div_mod; lia).
  assert (Ha1 : a / 256 = 256 * (a / 65536) + (a / 256) mod 256).
  { change 65536 with (256 * 256). rewrite <- (Z.div_div a 256 256) by lia. apply Z.div_mod; lia. }
  assert (Hb1 : b / 256 = 256 * (b / 65536) + (b / 256) mod 256).
  { change 65536 with (256 * 256). rewrite <- (Z.div_div b 256 256) by lia. apply Z.div_mod; lia. }
  assert (Ha2 : a / 65536 = 256 * (a / 16777216) + (a / 65536) mod 256).
  { change 16777216 with (65536 * 256). rewrite <- (Z.div_div a 65536 256) by lia. apply Z.div_mod; lia. }
  assert (Hb2 : b / 65536 = 256 * (b / 16777216) + (b / 65536) mod 256).
  { change 16777216 with (65536 * 256). rewrite <- (Z.div_div b 65536 256) by lia. apply Z.div_mod; lia. }
  assert (Ha3 : (a / 16777216) mod 256 = a / 16777216)
    by (apply Z.mod_small; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (Hb3 : (b / 16777216) mod 256 = b / 16777216)
    by (apply Z.mod_small; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  lia.
Qed.

Lemma cons_eq_tl : forall {A} (x y : A) (l1 l2 : list A),
  x :: l1 = y :: l2 -> l1 = l2.
Proof. intros A x y l1 l2 H. injection H; auto. Qed.

Lemma app_eq_prefix_len : forall {A} (l1 l2 r1 r2 : list A),
  length l1 = length l2 -> l1 ++ r1 = l2 ++ r2 -> l1 = l2 /\ r1 = r2.
Proof.
  intros A l1. induction l1 as [| x xs IH]; intros [| y ys] r1 r2 Hlen Heq; simpl in *; try lia; try auto.
  inversion Heq; subst. destruct (IH ys r1 r2 ltac:(lia) H1) as [Hxs Hr]. subst. auto.
Qed.

Fixpoint ty_in_range (t : HTy) : Prop :=
  match t with
  | HTyVar v => 0 <= Z.of_nat v < 65536
  | HTyApp c args =>
      0 <= c < 4294967296 /\
      0 <= Z.of_nat (length args) < 65536 /\
      list_all ty_in_range args
  end.

Fixpoint tm_in_range (t : HTm) : Prop :=
  match t with
  | HTmBVar i ty => 0 <= Z.of_nat i < 4294967296 /\ ty_in_range ty
  | HTmFVar id ty => 0 <= id < 4294967296 /\ ty_in_range ty
  | HTmConst c args =>
      0 <= c < 4294967296 /\
      0 <= Z.of_nat (length args) < 65536 /\
      Forall ty_in_range args
  | HTmApp f a => tm_in_range f /\ tm_in_range a
  | HTmAbs d b => ty_in_range d /\ tm_in_range b
  end.

Fixpoint canon_type (t : HTy) : list Z :=
  match t with
  | HTyVar v => TAG_TY_VAR :: le16_bytes (Z.of_nat v)
  | HTyApp c args =>
      TAG_TY_APP :: le32_bytes c ++ le16_bytes (Z.of_nat (length args)) ++
      flat_map canon_type args
  end.

Fixpoint canon_term (t : HTm) : list Z :=
  match t with
  | HTmBVar i ty => TAG_TM_BVAR :: le32_bytes (Z.of_nat i) ++ canon_type ty
  | HTmFVar id ty => TAG_TM_FVAR :: le32_bytes id ++ canon_type ty
  | HTmConst c args =>
      TAG_TM_CONST :: le32_bytes c ++ le16_bytes (Z.of_nat (length args)) ++
      flat_map canon_type args
  | HTmApp f a => TAG_TM_APP :: canon_term f ++ canon_term a
  | HTmAbs d b => TAG_TM_ABS :: canon_type d ++ canon_term b
  end.

Lemma flat_map_prefix_free : forall {A} (P : A -> Prop) (f : A -> list Z),
  (forall x y r1 r2, P x -> P y -> f x ++ r1 = f y ++ r2 -> x = y /\ r1 = r2) ->
  forall l1 l2 r1 r2,
    length l1 = length l2 ->
    Forall P l1 -> Forall P l2 ->
    flat_map f l1 ++ r1 = flat_map f l2 ++ r2 ->
    l1 = l2 /\ r1 = r2.
Proof.
  intros A P f Hpf l1.
  induction l1 as [| x xs IH]; intros [| y ys] r1 r2 Hlen Hp1 Hp2 Heq; simpl in *; try lia; [auto |].
  inversion Hp1 as [| ? ? Hpx Hpxs]; inversion Hp2 as [| ? ? Hpy Hpys]; subst.
  rewrite <- !app_assoc in Heq.
  apply Hpf in Heq; auto. destruct Heq as [Hxy Hrest]. subst y.
  destruct (IH ys r1 r2 ltac:(lia) Hpxs Hpys Hrest) as [Hxs Hr]. subst. auto.
Qed.

Lemma canon_type_prefix_free : forall t1 t2 r1 r2,
  ty_in_range t1 -> ty_in_range t2 ->
  canon_type t1 ++ r1 = canon_type t2 ++ r2 ->
  t1 = t2 /\ r1 = r2.
Proof.
  intro t1. induction t1 as [v1 | c1 args H] using HTy_ind_strong; intros [v2 | c2 a2] r1 r2 Hr1 Hr2 Heq;
    cbn [canon_type ty_in_range app] in *; try discriminate.
  - apply cons_eq_tl in Heq; rename Heq into Hrest.
    apply app_eq_prefix_len in Hrest; [| reflexivity].
    destruct Hrest as [Hv Hr]. apply le16_bytes_inj in Hv; [| exact Hr1 | exact Hr2].
    split; [f_equal; lia | exact Hr].
  - destruct Hr1 as [Hc1 [Hl1 Ha1]]. destruct Hr2 as [Hc2 [Hl2 Ha2]].
    apply cons_eq_tl in Heq; rename Heq into Hrest.
    rewrite <- !app_assoc in Hrest.
    apply app_eq_prefix_len in Hrest; [| reflexivity].
    destruct Hrest as [Hc Hrest1]. apply le32_bytes_inj in Hc; auto. subst c2.
    apply app_eq_prefix_len in Hrest1; [| reflexivity].
    destruct Hrest1 as [Hl Hrest2]. apply le16_bytes_inj in Hl; auto.
    assert (Hlen : length args = length a2) by lia.
    assert (Hpf : forall l1 l2 s1 s2, length l1 = length l2 ->
      Forall (fun x => forall y r1 r2, ty_in_range x -> ty_in_range y -> canon_type x ++ r1 = canon_type y ++ r2 -> x = y /\ r1 = r2) l1 ->
      Forall ty_in_range l1 -> Forall ty_in_range l2 ->
      flat_map canon_type l1 ++ s1 = flat_map canon_type l2 ++ s2 -> l1 = l2 /\ s1 = s2).
    { induction l1 as [| x xs IHxs]; intros [| y ys] s1 s2 Hll Hih Hx1 Hx2 Hfm; simpl in *; try lia; [auto |].
      inversion Hih as [| ? ? Hhd Htl]; inversion Hx1 as [| ? ? Hr_x Hr_xs]; inversion Hx2 as [| ? ? Hr_y Hr_ys]; subst.
      rewrite <- !app_assoc in Hfm. destruct (Hhd y _ _ Hr_x Hr_y Hfm) as [Hxy Hrst]. subst y.
      destruct (IHxs ys s1 s2 ltac:(lia) Htl Hr_xs Hr_ys Hrst) as [Hxs' Hs']. subst. auto. }
    apply list_all_Forall in Ha1. apply list_all_Forall in Ha2.
    destruct (Hpf args a2 r1 r2 Hlen H Ha1 Ha2 Hrest2) as [Ha Hr]. subst. auto.
Qed.

Lemma canon_term_prefix_free : forall t1 t2 r1 r2,
  tm_in_range t1 -> tm_in_range t2 ->
  canon_term t1 ++ r1 = canon_term t2 ++ r2 ->
  t1 = t2 /\ r1 = r2.
Proof.
  induction t1; intros t2 r1 r2 Hr1 Hr2 Heq; destruct t2; cbn [canon_term tm_in_range app] in *; try discriminate.
  - destruct Hr1 as [Hi1 Ht1]. destruct Hr2 as [Hi2 Ht2].
    apply cons_eq_tl in Heq; rename Heq into Hrest. rewrite <- !app_assoc in Hrest.
    apply app_eq_prefix_len in Hrest; [| reflexivity].
    destruct Hrest as [Hi Hrest1]. apply le32_bytes_inj in Hi; auto.
    apply canon_type_prefix_free in Hrest1; auto. destruct Hrest1 as [Ht Hr].
    subst. split; [f_equal; lia | reflexivity].
  - destruct Hr1 as [Hi1 Ht1]. destruct Hr2 as [Hi2 Ht2].
    apply cons_eq_tl in Heq; rename Heq into Hrest. rewrite <- !app_assoc in Hrest.
    apply app_eq_prefix_len in Hrest; [| reflexivity].
    destruct Hrest as [Hi Hrest1]. apply le32_bytes_inj in Hi; auto. subst id0.
    apply canon_type_prefix_free in Hrest1; auto. destruct Hrest1 as [Ht Hr].
    subst. auto.
  - destruct Hr1 as [Hc1 [Hl1 Ha1]]. destruct Hr2 as [Hc2 [Hl2 Ha2]].
    apply cons_eq_tl in Heq; rename Heq into Hrest. rewrite <- !app_assoc in Hrest.
    apply app_eq_prefix_len in Hrest; [| reflexivity].
    destruct Hrest as [Hc Hrest1]. apply le32_bytes_inj in Hc; auto. subst const_ext0.
    apply app_eq_prefix_len in Hrest1; [| reflexivity].
    destruct Hrest1 as [Hl Hrest2]. apply le16_bytes_inj in Hl; auto.
    destruct (flat_map_prefix_free ty_in_range canon_type canon_type_prefix_free
                ty_args ty_args0 r1 r2 ltac:(lia) Ha1 Ha2 Hrest2) as [Ha Hr].
    subst. auto.
  - destruct Hr1 as [Hf1 Ha1]. destruct Hr2 as [Hf2 Ha2].
    apply cons_eq_tl in Heq; rename Heq into Hrest. rewrite <- !app_assoc in Hrest.
    destruct (IHt1_1 t2_1 _ _ Hf1 Hf2 Hrest) as [Hf Hrest1]. subst t2_1.
    destruct (IHt1_2 t2_2 _ _ Ha1 Ha2 Hrest1) as [Ha Hr]. subst. auto.
  - destruct Hr1 as [Hd1 Hb1]. destruct Hr2 as [Hd2 Hb2].
    apply cons_eq_tl in Heq; rename Heq into Hrest. rewrite <- !app_assoc in Hrest.
    destruct (canon_type_prefix_free dom dom0 _ _ Hd1 Hd2 Hrest) as [Hd Hrest1]. subst dom0.
    destruct (IHt1 t2 _ _ Hb1 Hb2 Hrest1) as [Hb Hr]. subst. auto.
Qed.

(* ClaimPackage encoding (exact match to ledger.c:encode_pkg_mem & ABI §3.2) *)
Record ClaimPkg : Type := mkClaimPkg {
  pkg_ctors  : list (Z * nat);         (* sorted non-builtin (ext_id, arity) *)
  pkg_consts : list (Z * nat * HTy);   (* sorted non-builtin (ext_id, arity, ty) *)
  pkg_ctx    : list HTm;               (* positional context conclusions *)
  pkg_claim  : HTm                     (* target claim *)
}.

Definition ctor_entry_in_range (e : Z * nat) : Prop :=
  0 <= fst e < 4294967296 /\ 0 <= Z.of_nat (snd e) < 65536.

Definition const_entry_in_range (e : Z * nat * HTy) : Prop :=
  0 <= fst (fst e) < 4294967296 /\
  0 <= Z.of_nat (snd (fst e)) < 65536 /\
  ty_in_range (snd e).

Definition pkg_in_range (p : ClaimPkg) : Prop :=
  0 <= Z.of_nat (length (pkg_ctors p)) < 4294967296 /\
  Forall ctor_entry_in_range (pkg_ctors p) /\
  0 <= Z.of_nat (length (pkg_consts p)) < 4294967296 /\
  Forall const_entry_in_range (pkg_consts p) /\
  0 <= Z.of_nat (length (pkg_ctx p)) < 4294967296 /\
  Forall tm_in_range (pkg_ctx p) /\
  tm_in_range (pkg_claim p).

Definition enc_ctor_entry (e : Z * nat) : list Z :=
  le32_bytes (fst e) ++ le16_bytes (Z.of_nat (snd e)).

Definition enc_const_entry (e : Z * nat * HTy) : list Z :=
  le32_bytes (fst (fst e)) ++ le16_bytes (Z.of_nat (snd (fst e))) ++ canon_type (snd e).

Definition encode_pkg (p : ClaimPkg) : list Z :=
  le32_bytes (Z.of_nat (length (pkg_ctors p))) ++
  flat_map enc_ctor_entry (pkg_ctors p) ++
  le32_bytes (Z.of_nat (length (pkg_consts p))) ++
  flat_map enc_const_entry (pkg_consts p) ++
  le32_bytes (Z.of_nat (length (pkg_ctx p))) ++
  flat_map canon_term (pkg_ctx p) ++
  canon_term (pkg_claim p).

Lemma enc_ctor_entry_pf : forall x y r1 r2,
  ctor_entry_in_range x -> ctor_entry_in_range y ->
  enc_ctor_entry x ++ r1 = enc_ctor_entry y ++ r2 -> x = y /\ r1 = r2.
Proof.
  intros [c1 a1] [c2 a2] r1 r2 [Hc1 Ha1] [Hc2 Ha2] Heq.
  unfold enc_ctor_entry in Heq; cbn [fst snd] in *.
  rewrite <- !app_assoc in Heq.
  apply app_eq_prefix_len in Heq; [| reflexivity].
  destruct Heq as [Hc Hr1]. apply le32_bytes_inj in Hc; auto. subst c2.
  apply app_eq_prefix_len in Hr1; [| reflexivity].
  destruct Hr1 as [Ha Hr2]. apply le16_bytes_inj in Ha; auto.
  split; [f_equal; lia | exact Hr2].
Qed.

Lemma enc_const_entry_pf : forall x y r1 r2,
  const_entry_in_range x -> const_entry_in_range y ->
  enc_const_entry x ++ r1 = enc_const_entry y ++ r2 -> x = y /\ r1 = r2.
Proof.
  intros [[c1 a1] t1] [[c2 a2] t2] r1 r2 [Hc1 [Ha1 Ht1]] [Hc2 [Ha2 Ht2]] Heq.
  unfold enc_const_entry in Heq; cbn [fst snd] in *.
  rewrite <- !app_assoc in Heq.
  apply app_eq_prefix_len in Heq; [| reflexivity].
  destruct Heq as [Hc Hr1]. apply le32_bytes_inj in Hc; auto. subst c2.
  apply app_eq_prefix_len in Hr1; [| reflexivity].
  destruct Hr1 as [Ha Hr2]. apply le16_bytes_inj in Ha; auto.
  apply canon_type_prefix_free in Hr2; auto. destruct Hr2 as [Ht Hr3].
  subst. split; [f_equal; f_equal; lia | reflexivity].
Qed.

Theorem encode_pkg_injective : forall p1 p2,
  pkg_in_range p1 -> pkg_in_range p2 ->
  encode_pkg p1 = encode_pkg p2 ->
  p1 = p2.
Proof.
  intros [ct1 cn1 cx1 cl1] [ct2 cn2 cx2 cl2]
         [Hlct1 [Hct1 [Hlcn1 [Hcn1 [Hlcx1 [Hcx1 Hcl1]]]]]]
         [Hlct2 [Hct2 [Hlcn2 [Hcn2 [Hlcx2 [Hcx2 Hcl2]]]]]] Heq.
  unfold encode_pkg in Heq; cbn [pkg_ctors pkg_consts pkg_ctx pkg_claim] in *.
  apply app_eq_prefix_len in Heq; [| reflexivity].
  destruct Heq as [Hlen_ct Hr1]. apply le32_bytes_inj in Hlen_ct; auto.
  destruct (flat_map_prefix_free _ _ enc_ctor_entry_pf ct1 ct2 _ _ ltac:(lia) Hct1 Hct2 Hr1)
    as [Hct Hr2]. subst ct2.
  apply app_eq_prefix_len in Hr2; [| reflexivity].
  destruct Hr2 as [Hlen_cn Hr3]. apply le32_bytes_inj in Hlen_cn; auto.
  destruct (flat_map_prefix_free _ _ enc_const_entry_pf cn1 cn2 _ _ ltac:(lia) Hcn1 Hcn2 Hr3)
    as [Hcn Hr4]. subst cn2.
  apply app_eq_prefix_len in Hr4; [| reflexivity].
  destruct Hr4 as [Hlen_cx Hr5]. apply le32_bytes_inj in Hlen_cx; auto.
  destruct (flat_map_prefix_free _ _ canon_term_prefix_free cx1 cx2 _ _ ltac:(lia) Hcx1 Hcx2 Hr5)
    as [Hcx Hr6]. subst cx2.
  rewrite <- (app_nil_r (canon_term cl1)), <- (app_nil_r (canon_term cl2)) in Hr6.
  destruct (canon_term_prefix_free cl1 cl2 nil nil Hcl1 Hcl2 Hr6) as [Hcl _].
  subst. reflexivity.
Qed.

(* Signature extracted from a ClaimPkg (builtin 5 + listed non-builtins) *)
Fixpoint lookup_ctor_list (l : list (Z * nat)) (c : Z) : option nat :=
  match l with
  | nil => None
  | (e, ar) :: tl => if Z.eqb e c then Some ar else lookup_ctor_list tl c
  end.

Fixpoint lookup_const_list (l : list (Z * nat * HTy)) (c : Z) : option (nat * HTy) :=
  match l with
  | nil => None
  | (e, ar, ty) :: tl => if Z.eqb e c then Some (ar, ty) else lookup_const_list tl c
  end.

Definition pkg_sig (p : ClaimPkg) : HolSig := {|
  sig_ctors := fun c =>
    match sig_ctors init_sig c with
    | Some ar => Some ar
    | None => lookup_ctor_list (pkg_ctors p) c
    end;
  sig_consts := fun c =>
    match sig_consts init_sig c with
    | Some a => Some a
    | None => lookup_const_list (pkg_consts p) c
    end
|}.

(* Semantic Prov_HOLW predicate (ABI §3.3, §5.7 (c)) *)
Definition C_PROV_HOLW_sem (pkg_bytes : list Z) : Prop :=
  exists p sig',
    pkg_in_range p /\
    encode_pkg p = pkg_bytes /\
    sig_wf (pkg_sig p) /\
    sig_wf sig' /\
    sig_extends sig' (pkg_sig p) /\
    Forall (fun a => tm_has_ty (pkg_sig p) nil a ty_bool) (pkg_ctx p) /\
    tm_has_ty (pkg_sig p) nil (pkg_claim p) ty_bool /\
    HolDerivable sig' (pkg_ctx p) nil (pkg_claim p).

(* Obligation (c) -> Reflection soundness bridge:
   If C_PROV_HOLW_sem(encode_pkg p) holds, and sig_k extends pkg_sig p,
   and every ctx theorem holds in M : HolModel sig_k, then pkg_claim p holds in M! *)
Theorem C_PROV_HOLW_sem_sound :
  forall (sig_k : HolSig) (M : HolModel sig_k) (p : ClaimPkg),
    pkg_in_range p ->
    sig_extends sig_k (pkg_sig p) ->
    Forall (holds_in M) (pkg_ctx p) ->
    C_PROV_HOLW_sem (encode_pkg p) ->
    holds_in M (pkg_claim p).
Proof.
  intros sig_k M p Hrng Hext_k Hctx [p0 [sig' [Hrng0 [Henc [Hwf0 [Hwf' [Hext' [Hctx_ty [Hcl_ty Hder]]]]]]]]].
  (* By encode_pkg_injective, p0 = p! *)
  pose proof (encode_pkg_injective p0 p Hrng0 Hrng Henc) as Hp_eq.
  subst p0.
  (* Restrict M : HolModel sig_k to M0 : HolModel (pkg_sig p) *)
  assert (Hres : exists M0 : HolModel (pkg_sig p), model_extends M M0).
  { (* Build M0 by restricting m_ctor M and m_const M to pkg_sig p *)
    pose (mk_c0 := fun c ts =>
      opt_elim (P := const_carrier (m_ctor M) ts) (sig_consts (pkg_sig p) c)
        (fun p0 Hc =>
           let Hc' : sig_consts (pkg_sig p) c = Some (fst p0, snd p0) :=
             eq_trans Hc (f_equal Some (surjective_pairing p0)) in
           eq_rect (sig_consts sig_k c) (const_carrier (m_ctor M) ts)
             (m_const M c ts) (Some p0)
             (eq_trans (proj2 Hext_k c (fst p0) (snd p0) Hc') (f_equal Some (eq_sym (surjective_pairing p0)))))
        (fun _ => tt)).
    refine (ex_intro _ {| m_sig_wf := Hwf0; m_ctor := m_ctor M; m_const := mk_c0 |} _).
    Unshelve.
    2: { intros A pf. unfold mk_c0.
         rewrite (opt_elim_some (sig_consts (pkg_sig p) EXT_CONST_EQ) _ pf).
         simpl. apply (m_eq_ok M A _). }
    2: { intros A pf. unfold mk_c0.
         rewrite (opt_elim_some (sig_consts (pkg_sig p) EXT_CONST_CHOICE) _ pf).
         simpl. apply (m_ch_ok M A _). }
    split; [exact Hext_k | split; [intros; reflexivity |]].
    intros c ar sc ts H1 H2 Hlen Ety. rewrite cast_ne_refl.
    simpl. unfold mk_c0.
    rewrite (opt_elim_some (sig_consts (pkg_sig p) c) (ar, sc) H1).
    simpl.
    f_equal. apply proof_irrelevance. }
  destruct Hres as [M0 HM_M0].
  (* Extend M0 conservatively to M' : HolModel sig' *)
  destruct (extend_model_sig M0 Hwf' Hext') as [M' HM'_M0].
  (* Every ctx theorem holds in M0, hence in M' *)
  assert (Hctx_M0 : Forall (holds_in M0) (pkg_ctx p)).
  { apply Forall_forall. intros a Hin.
    eapply holds_in_model_extends_rev; [exact HM_M0 | eapply Forall_forall in Hctx_ty; eauto | eapply Forall_forall in Hctx; eauto]. }
  assert (Hctx_M' : Forall (holds_in M') (pkg_ctx p)).
  { eapply Forall_impl; [| exact Hctx_M0]. intros a Ha. eapply holds_in_model_extends; eauto. }
  (* Apply Obligation (c) HolDerivable_sound in M' *)
  pose proof (HolDerivable_sound M' (pkg_ctx p) nil (pkg_claim p) Hctx_M' Hder) as Hent.
  apply (proj1 (entails_nil_holds M' (pkg_claim p))) in Hent.
  (* Pull back from M' to M0, then push forward to M *)
  assert (Hcl_M0 : holds_in M0 (pkg_claim p))
    by (eapply holds_in_model_extends_rev; eauto).
  eapply holds_in_model_extends; eauto.
Qed.
