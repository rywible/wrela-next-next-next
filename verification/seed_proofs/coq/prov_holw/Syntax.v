(** * HOL-W v2 Flat de Bruijn Syntax, Signatures, and Substitutions
    Exact Coq formalization matching Lock 1 ABI Spec (§1.1, §1.2, §1.3, §3.2, §3.3)
    and [archive/theories/src/prov_holw_v2.rs]. *)

From Coq Require Import List NArith PeanoNat Bool Lia.
Import ListNotations.

(** ** Locked Constants and Built-in External IDs (Lock 1 §1.1, §1.4) *)

Definition TY_BOOL : N := 0%N.
Definition TY_FUN  : N := 1%N.
Definition TY_IND  : N := 2%N.

Definition CONST_EQ     : N := 0%N.
Definition CONST_CHOICE : N := 1%N.

Definition MAX_TY_ARITY : nat := 64.
Definition POW2_16 : N := 65536%N.
Definition POW2_32 : N := 4294967296%N.

(** ** HOL-W Types and Terms (Lock 1 §1.1, §3.3) *)

Inductive HTy : Type :=
| HTyVar : nat -> HTy
| HTyApp : N -> list HTy -> HTy.

Inductive HTm : Type :=
| HTmBVar  : nat -> HTy -> HTm
| HTmFVar  : N -> HTy -> HTm
| HTmConst : N -> list HTy -> HTm
| HTmApp   : HTm -> HTm -> HTm
| HTmAbs   : HTy -> HTm -> HTm.

(** Strong induction principle for nested inductive [HTy]. *)
Section HTyIndStrong.
  Variable P : HTy -> Prop.
  Hypothesis HVar : forall v, P (HTyVar v).
  Hypothesis HApp : forall c args, Forall P args -> P (HTyApp c args).

  Fixpoint HTy_ind_strong (t : HTy) : P t :=
    match t with
    | HTyVar v => HVar v
    | HTyApp c args =>
        HApp c args
          ((fix go (l : list HTy) : Forall P l :=
              match l with
              | [] => Forall_nil P
              | a :: l' => Forall_cons a (HTy_ind_strong a) (go l')
              end) args)
    end.
End HTyIndStrong.

(** ** Decidable Equality for [HTy], [HTm], and Free-Variable Keys *)

Fixpoint HTy_eq_dec (t1 t2 : HTy) : {t1 = t2} + {t1 <> t2}.
Proof.
  destruct t1 as [v1 | c1 args1], t2 as [v2 | c2 args2].
  - destruct (Nat.eq_dec v1 v2) as [-> | Hneq].
    + left; reflexivity.
    + right; congruence.
  - right; congruence.
  - right; congruence.
  - destruct (N.eq_dec c1 c2) as [-> | Hc].
    + assert (Hlist : {args1 = args2} + {args1 <> args2}).
      { generalize dependent args2.
        induction args1 as [| a1 l1 IH]; intros [| a2 l2].
        - left; reflexivity.
        - right; congruence.
        - right; congruence.
        - destruct (HTy_eq_dec a1 a2) as [-> | Ha].
          + destruct (IH l2) as [-> | Hl].
            * left; reflexivity.
            * right; congruence.
          + right; congruence. }
      destruct Hlist as [-> | Hl].
      * left; reflexivity.
      * right; congruence.
    + right; congruence.
Defined.

Definition HTy_eqb (t1 t2 : HTy) : bool :=
  if HTy_eq_dec t1 t2 then true else false.

Lemma HTy_eqb_eq : forall t1 t2, HTy_eqb t1 t2 = true <-> t1 = t2.
Proof.
  intros t1 t2; unfold HTy_eqb; destruct (HTy_eq_dec t1 t2); split; congruence.
Qed.

Lemma HTy_eqb_refl : forall t, HTy_eqb t t = true.
Proof.
  intro t; apply HTy_eqb_eq; reflexivity.
Qed.

Fixpoint HTm_eq_dec (t1 t2 : HTm) : {t1 = t2} + {t1 <> t2}.
Proof.
  destruct t1 as [i1 ty1 | id1 ty1 | c1 tys1 | f1 x1 | d1 b1],
           t2 as [i2 ty2 | id2 ty2 | c2 tys2 | f2 x2 | d2 b2];
    try (right; congruence).
  - destruct (Nat.eq_dec i1 i2) as [-> |]; [| right; congruence].
    destruct (HTy_eq_dec ty1 ty2) as [-> |]; [left; reflexivity | right; congruence].
  - destruct (N.eq_dec id1 id2) as [-> |]; [| right; congruence].
    destruct (HTy_eq_dec ty1 ty2) as [-> |]; [left; reflexivity | right; congruence].
  - destruct (N.eq_dec c1 c2) as [-> |]; [| right; congruence].
    destruct (list_eq_dec HTy_eq_dec tys1 tys2) as [-> |]; [left; reflexivity | right; congruence].
  - destruct (HTm_eq_dec f1 f2) as [-> |]; [| right; congruence].
    destruct (HTm_eq_dec x1 x2) as [-> |]; [left; reflexivity | right; congruence].
  - destruct (HTy_eq_dec d1 d2) as [-> |]; [| right; congruence].
    destruct (HTm_eq_dec b1 b2) as [-> |]; [left; reflexivity | right; congruence].
Defined.

Definition HTm_eqb (t1 t2 : HTm) : bool :=
  if HTm_eq_dec t1 t2 then true else false.

Lemma HTm_eqb_eq : forall t1 t2, HTm_eqb t1 t2 = true <-> t1 = t2.
Proof.
  intros t1 t2; unfold HTm_eqb; destruct (HTm_eq_dec t1 t2); split; congruence.
Qed.

Definition fkey_eq_dec (k1 k2 : N * HTy) : {k1 = k2} + {k1 <> k2}.
Proof.
  destruct k1 as [id1 ty1], k2 as [id2 ty2].
  destruct (N.eq_dec id1 id2) as [-> |]; [| right; congruence].
  destruct (HTy_eq_dec ty1 ty2) as [-> |]; [left; reflexivity | right; congruence].
Defined.

Definition fkey_eqb (k1 k2 : N * HTy) : bool :=
  if fkey_eq_dec k1 k2 then true else false.

Lemma fkey_eqb_eq : forall k1 k2, fkey_eqb k1 k2 = true <-> k1 = k2.
Proof.
  intros k1 k2; unfold fkey_eqb; destruct (fkey_eq_dec k1 k2); split; congruence.
Qed.

(** ** Built-in Type Constructors and Constant Signatures *)

Definition HTyBool : HTy := HTyApp TY_BOOL [].
Definition HTyFun (d r : HTy) : HTy := HTyApp TY_FUN [d; r].
Definition HTyInd : HTy := HTyApp TY_IND [].

Definition ty_eq_sig : HTy :=
  HTyFun (HTyVar 0) (HTyFun (HTyVar 0) HTyBool).

Definition ty_choice_sig : HTy :=
  HTyFun (HTyFun (HTyVar 0) HTyBool) (HTyVar 0).

(** ** Signatures and Association List Lookup *)

Record Sig : Type := mkSig {
  sig_tycs   : list (N * nat);
  sig_consts : list (N * (nat * HTy))
}.

Fixpoint list_lookup {K V : Type} (eqb : K -> K -> bool) (k : K) (l : list (K * V)) : option V :=
  match l with
  | [] => None
  | (k0, v0) :: tl => if eqb k k0 then Some v0 else list_lookup eqb k tl
  end.

Lemma list_lookup_some_in :
  forall (K V : Type) (eqb : K -> K -> bool)
    (Heqb : forall x y, eqb x y = true <-> x = y) k (v : V) l,
    list_lookup eqb k l = Some v -> In (k, v) l.
Proof.
  intros K V eqb Heqb k v l.
  induction l as [| [k0 v0] tl IH]; simpl; intros H.
  - discriminate.
  - destruct (eqb k k0) eqn:E.
    + apply Heqb in E; subst; inversion H; subst; left; reflexivity.
    + right; apply IH; exact H.
Qed.

Lemma list_lookup_in_nodup :
  forall (K V : Type) (eqb : K -> K -> bool)
    (Heqb : forall x y, eqb x y = true <-> x = y) k (v : V) l,
    NoDup (map fst l) -> In (k, v) l -> list_lookup eqb k l = Some v.
Proof.
  intros K V eqb Heqb k v l.
  induction l as [| [k0 v0] tl IH]; simpl; intros Hnd Hin.
  - contradiction.
  - inversion Hnd as [| ? ? Hnotin Hnd']; subst.
    destruct Hin as [Heq | Hin'].
    + inversion Heq; subst.
      destruct (eqb k k) eqn:E; [reflexivity |].
      exfalso; assert (Htr : eqb k k = true) by (apply Heqb; reflexivity); congruence.
    + destruct (eqb k k0) eqn:E.
      * apply Heqb in E; subst.
        exfalso; apply Hnotin; apply in_map with (f := fst) in Hin'; exact Hin'.
      * apply IH; assumption.
Qed.

Lemma list_lookup_none_notin :
  forall (K V : Type) (eqb : K -> K -> bool)
    (Heqb : forall x y, eqb x y = true <-> x = y) k (v : V) l,
    list_lookup eqb k l = None -> ~ In (k, v) l.
Proof.
  intros K V eqb Heqb k v l.
  induction l as [| [k0 v0] tl IH]; simpl; intros H Hin.
  - exact Hin.
  - destruct (eqb k k0) eqn:E; [discriminate |].
    destruct Hin as [Heq | Hin'].
    + inversion Heq; subst.
      assert (Htr : eqb k k = true) by (apply Heqb; reflexivity); congruence.
    + exact (IH H Hin').
Qed.

Fixpoint strict_asc_keys {A : Type} (l : list (N * A)) : Prop :=
  match l with
  | [] => True
  | (k, _) :: tl =>
      (match tl with
       | [] => True
       | (k2, _) :: _ => (k < k2)%N
       end) /\ strict_asc_keys tl
  end.

Lemma strict_asc_keys_head_lt :
  forall (A : Type) k (v : A) l,
    strict_asc_keys ((k, v) :: l) ->
    Forall (fun e => (k < fst e)%N) l.
Proof.
  intros A k v l.
  revert k v.
  induction l as [| [k2 v2] tl IH]; intros k v Hasc.
  - constructor.
  - simpl in Hasc; destruct Hasc as [Hlt Hasc2].
    constructor; [exact Hlt |].
    eapply Forall_impl; [| exact (IH k2 v2 Hasc2)].
    intros [k3 v3] Hlt2; simpl in *; lia.
Qed.

Lemma strict_asc_keys_nodup :
  forall (A : Type) (l : list (N * A)),
    strict_asc_keys l -> NoDup (map fst l).
Proof.
  intros A l.
  induction l as [| [k v] tl IH]; intros Hasc; simpl.
  - constructor.
  - constructor.
    + intro Hin.
      apply in_map_iff in Hin; destruct Hin as [[k' v'] [Heq Hin]]; simpl in Heq; subst.
      pose proof (strict_asc_keys_head_lt _ _ _ _ Hasc) as Hall.
      rewrite Forall_forall in Hall.
      specialize (Hall _ Hin); simpl in Hall; lia.
    + apply IH; destruct Hasc; exact H0.
Qed.

Definition sig_ctor_arity (s : Sig) (c : N) : option nat :=
  if (c =? TY_BOOL)%N then Some 0
  else if (c =? TY_FUN)%N then Some 2
  else if (c =? TY_IND)%N then Some 0
  else list_lookup N.eqb c (sig_tycs s).

Definition sig_const_sig (s : Sig) (c : N) : option (nat * HTy) :=
  if (c =? CONST_EQ)%N then Some (1, ty_eq_sig)
  else if (c =? CONST_CHOICE)%N then Some (1, ty_choice_sig)
  else list_lookup N.eqb c (sig_consts s).

(** ** Simultaneous Type and Term Substitutions, Abstraction, and Free Variables *)

Fixpoint ty_subst_fn (f : nat -> HTy) (t : HTy) : HTy :=
  match t with
  | HTyVar v => f v
  | HTyApp c args => HTyApp c (map (ty_subst_fn f) args)
  end.

Definition nth_ty (ts : list HTy) (v : nat) : HTy :=
  match nth_error ts v with
  | Some t => t
  | None => HTyVar v
  end.

Definition ty_subst_list (ts : list HTy) (t : HTy) : HTy :=
  ty_subst_fn (nth_ty ts) t.

Definition ty_subst_map_fn (sub : list (nat * HTy)) (v : nat) : HTy :=
  match list_lookup Nat.eqb v sub with
  | Some t => t
  | None => HTyVar v
  end.

Definition ty_subst_map (sub : list (nat * HTy)) (t : HTy) : HTy :=
  ty_subst_fn (ty_subst_map_fn sub) t.

Inductive ty_max_var_lt (ar : nat) : HTy -> Prop :=
| tmv_var : forall v, v < ar -> ty_max_var_lt ar (HTyVar v)
| tmv_app : forall c args,
    Forall (ty_max_var_lt ar) args ->
    ty_max_var_lt ar (HTyApp c args).

Lemma ty_subst_fn_ext :
  forall f1 f2 t,
    (forall v, ty_subst_fn f1 (HTyVar v) = ty_subst_fn f2 (HTyVar v)) ->
    ty_subst_fn f1 t = ty_subst_fn f2 t.
Proof.
  intros f1 f2 t Hext.
  induction t using HTy_ind_strong.
  - apply Hext.
  - simpl; f_equal; apply map_ext_in.
    intros a Ha; rewrite Forall_forall in H; exact (H a Ha).
Qed.

Lemma ty_subst_fn_ext_lt :
  forall ar f1 f2 t,
    ty_max_var_lt ar t ->
    (forall v, v < ar -> f1 v = f2 v) ->
    ty_subst_fn f1 t = ty_subst_fn f2 t.
Proof.
  intros ar f1 f2 t Hlt Hext.
  induction t using HTy_ind_strong; inversion Hlt as [? Hv | ? ? Hall]; subst; simpl.
  - apply Hext; exact Hv.
  - f_equal; apply map_ext_in; intros a Ha.
    rewrite Forall_forall in H, Hall.
    exact (H a Ha (Hall a Ha)).
Qed.

Lemma ty_subst_fn_comp :
  forall g f t,
    ty_subst_fn g (ty_subst_fn f t) = ty_subst_fn (fun v => ty_subst_fn g (f v)) t.
Proof.
  intros g f t.
  induction t using HTy_ind_strong; simpl.
  - reflexivity.
  - f_equal; rewrite map_map; apply map_ext_in.
    intros a Ha; rewrite Forall_forall in H; exact (H a Ha).
Qed.

Lemma nth_ty_map_lt :
  forall f ts v,
    v < length ts ->
    nth_ty (map f ts) v = f (nth_ty ts v).
Proof.
  intros f ts v Hlt.
  unfold nth_ty.
  rewrite nth_error_map.
  destruct (nth_error ts v) eqn:E; [reflexivity |].
  apply nth_error_None in E; lia.
Qed.

Lemma ty_subst_fn_subst_list :
  forall g ts t,
    ty_max_var_lt (length ts) t ->
    ty_subst_fn g (ty_subst_list ts t) = ty_subst_list (map (ty_subst_fn g) ts) t.
Proof.
  intros g ts t Hlt.
  unfold ty_subst_list.
  rewrite ty_subst_fn_comp.
  eapply ty_subst_fn_ext_lt; [exact Hlt |].
  intros v Hv; symmetry; apply nth_ty_map_lt; exact Hv.
Qed.

Lemma ty_subst_fn_bool : forall f, ty_subst_fn f HTyBool = HTyBool.
Proof. reflexivity. Qed.

Lemma ty_subst_fn_fun : forall f d r,
    ty_subst_fn f (HTyFun d r) = HTyFun (ty_subst_fn f d) (ty_subst_fn f r).
Proof. reflexivity. Qed.

Lemma ty_subst_fn_ind : forall f, ty_subst_fn f HTyInd = HTyInd.
Proof. reflexivity. Qed.

(** Free variable occurrence predicate with [(id, ty)] variable identity (Lock 1 §1.5). *)
Fixpoint tm_free_in (id : N) (ty : HTy) (t : HTm) : bool :=
  match t with
  | HTmBVar _ _ => false
  | HTmFVar n ty2 => (n =? id)%N && HTy_eqb ty2 ty
  | HTmConst _ _ => false
  | HTmApp f x => tm_free_in id ty f || tm_free_in id ty x
  | HTmAbs _ body => tm_free_in id ty body
  end.

(** Abstract free variable [(id, ty)] into [HTmBVar d ty] at binder depth [d]. *)
Fixpoint tm_abstract (id : N) (ty : HTy) (d : nat) (t : HTm) : HTm :=
  match t with
  | HTmBVar n ty2 => HTmBVar n ty2
  | HTmFVar n ty2 =>
      if (n =? id)%N && HTy_eqb ty2 ty then HTmBVar d ty2 else HTmFVar n ty2
  | HTmConst c tys => HTmConst c tys
  | HTmApp f x => HTmApp (tm_abstract id ty d f) (tm_abstract id ty d x)
  | HTmAbs dom body => HTmAbs dom (tm_abstract id ty (S d) body)
  end.

(** Instantiate bound variable [d] with locally closed [arg], decrementing [> d] (Lock 1 §1.6). *)
Fixpoint tm_inst_bvar (d : nat) (arg : HTm) (t : HTm) : HTm :=
  match t with
  | HTmBVar n ty2 =>
      if n =? d then arg
      else if d <? n then HTmBVar (pred n) ty2
      else HTmBVar n ty2
  | HTmFVar n ty2 => HTmFVar n ty2
  | HTmConst c tys => HTmConst c tys
  | HTmApp f x => HTmApp (tm_inst_bvar d arg f) (tm_inst_bvar d arg x)
  | HTmAbs dom body => HTmAbs dom (tm_inst_bvar (S d) arg body)
  end.

(** Simultaneous type substitution in a term. *)
Fixpoint tm_subst_ty_fn (f : nat -> HTy) (t : HTm) : HTm :=
  match t with
  | HTmBVar n ty => HTmBVar n (ty_subst_fn f ty)
  | HTmFVar n ty => HTmFVar n (ty_subst_fn f ty)
  | HTmConst c tys => HTmConst c (map (ty_subst_fn f) tys)
  | HTmApp g x => HTmApp (tm_subst_ty_fn f g) (tm_subst_ty_fn f x)
  | HTmAbs dom body => HTmAbs (ty_subst_fn f dom) (tm_subst_ty_fn f body)
  end.

Definition tm_subst_ty (sub : list (nat * HTy)) (t : HTm) : HTm :=
  tm_subst_ty_fn (ty_subst_map_fn sub) t.

(** Simultaneous free-variable substitution with [(id, ty)] identity. *)
Fixpoint tm_subst_fvar (sub : list ((N * HTy) * HTm)) (t : HTm) : HTm :=
  match t with
  | HTmBVar n ty => HTmBVar n ty
  | HTmFVar n ty =>
      match list_lookup fkey_eqb (n, ty) sub with
      | Some r => r
      | None => HTmFVar n ty
      end
  | HTmConst c tys => HTmConst c tys
  | HTmApp f x => HTmApp (tm_subst_fvar sub f) (tm_subst_fvar sub x)
  | HTmAbs dom body => HTmAbs dom (tm_subst_fvar sub body)
  end.

Definition filter_neq_tm (x : HTm) (l : list HTm) : list HTm :=
  filter (fun y => negb (HTm_eqb y x)) l.

Lemma filter_neq_tm_in : forall x y l,
    In y (filter_neq_tm x l) <-> In y l /\ y <> x.
Proof.
  intros x y l; unfold filter_neq_tm; rewrite filter_In, negb_true_iff.
  split; intros [Hin Hneq]; split; try assumption.
  - intro Heq; subst; rewrite (proj2 (HTm_eqb_eq x x) eq_refl) in Hneq; discriminate.
  - destruct (HTm_eqb y x) eqn:E; [apply HTm_eqb_eq in E; contradiction | reflexivity].
Qed.

(** ** Derived Connectives and 3 Foundational `0x07` Rules (Lock 1 §1.2, §1.3) *)

Definition mk_eq (ty : HTy) (l r : HTm) : HTm :=
  HTmApp (HTmApp (HTmConst CONST_EQ [ty]) l) r.

Definition mk_true : HTm :=
  let id_b := HTmAbs HTyBool (HTmBVar 0 HTyBool) in
  mk_eq (HTyFun HTyBool HTyBool) id_b id_b.

Definition mk_false : HTm :=
  let lhs := HTmAbs HTyBool (HTmBVar 0 HTyBool) in
  let rhs := HTmAbs HTyBool mk_true in
  mk_eq (HTyFun HTyBool HTyBool) lhs rhs.

Definition mk_and (p q : HTm) : HTm :=
  let bb := HTyFun HTyBool HTyBool in
  let bbb := HTyFun HTyBool bb in
  let bbb_b := HTyFun bbb HTyBool in
  let f := HTmBVar 0 bbb in
  let lhs := HTmAbs bbb (HTmApp (HTmApp f p) q) in
  let rhs := HTmAbs bbb (HTmApp (HTmApp f mk_true) mk_true) in
  mk_eq bbb_b lhs rhs.

Definition mk_imp (p q : HTm) : HTm :=
  mk_eq HTyBool (mk_and p q) p.

Definition mk_not (p : HTm) : HTm :=
  mk_imp p mk_false.

Definition mk_forall (id : N) (ty : HTy) (body : HTm) : HTm :=
  let lhs := HTmAbs ty (tm_abstract id ty 0 body) in
  let rhs := HTmAbs ty mk_true in
  mk_eq (HTyFun ty HTyBool) lhs rhs.

Definition mk_exists (id : N) (ty : HTy) (body : HTm) (q_id : N) : HTm :=
  let q := HTmFVar q_id HTyBool in
  let inner := mk_forall id ty (mk_imp body q) in
  mk_forall q_id HTyBool (mk_imp inner q).

(** Exact 3 foundational `0x07` axioms matching Lock 1 §1.3 & [prov_holw_v2.rs]. *)

Definition htm_ax_eta : HTm :=
  let t0 := HTyVar 0 in
  let t1 := HTyVar 1 in
  let fty := HTyFun t0 t1 in
  let f := HTmFVar 0%N fty in
  let x := HTmBVar 0 t0 in
  mk_eq fty (HTmAbs t0 (HTmApp f x)) f.

Definition htm_ax_choice : HTm :=
  let t0 := HTyVar 0 in
  let pty := HTyFun t0 HTyBool in
  let vp := HTmFVar 0%N pty in
  let vx := HTmFVar 1%N t0 in
  let ch := HTmConst CONST_CHOICE [t0] in
  mk_imp (HTmApp vp vx) (HTmApp vp (HTmApp ch vp)).

Definition htm_ax_infinity : HTm :=
  let ind_fn := HTyFun HTyInd HTyInd in
  let f := HTmFVar 0%N ind_fn in
  let x := HTmFVar 1%N HTyInd in
  let y := HTmFVar 2%N HTyInd in
  let fx := HTmApp f x in
  let fy := HTmApp f y in
  let inj_body := mk_imp (mk_eq HTyInd fx fy) (mk_eq HTyInd x y) in
  let inj := mk_forall 1%N HTyInd (mk_forall 2%N HTyInd inj_body) in
  let ex_x := mk_exists 1%N HTyInd (mk_eq HTyInd fx y) 10%N in
  let surj := mk_forall 2%N HTyInd ex_x in
  let both := mk_and inj (mk_not surj) in
  mk_exists 0%N ind_fn both 11%N.

(** ** Wire-Width Range Predicates (Lock 1 §3.2, §4.3) *)

Inductive ty_in_range : HTy -> Prop :=
| tir_var : forall v,
    (N.of_nat v < POW2_16)%N ->
    ty_in_range (HTyVar v)
| tir_app : forall c args,
    (c < POW2_32)%N ->
    (N.of_nat (length args) < POW2_16)%N ->
    Forall ty_in_range args ->
    ty_in_range (HTyApp c args).

Fixpoint tm_in_range (t : HTm) : Prop :=
  match t with
  | HTmBVar idx ty => (N.of_nat idx < POW2_32)%N /\ ty_in_range ty
  | HTmFVar id ty  => (id < POW2_32)%N /\ ty_in_range ty
  | HTmConst c tys =>
      (c < POW2_32)%N /\ (N.of_nat (length tys) < POW2_16)%N /\ Forall ty_in_range tys
  | HTmApp f x => tm_in_range f /\ tm_in_range x
  | HTmAbs dom body => ty_in_range dom /\ tm_in_range body
  end.
