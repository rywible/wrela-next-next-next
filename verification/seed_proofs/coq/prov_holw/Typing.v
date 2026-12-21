(** * HOL-W v2 Inductive Well-Typedness, Well-Formed Signatures, and Typing Metatheory
    Exact Coq formalization matching Lock 1 ABI Spec (§1.5, §3.2, §3.3)
    and [archive/theories/src/prov_holw_v2.rs]. *)

From Coq Require Import List NArith PeanoNat Bool Lia.
Import ListNotations.
From ProvHolw Require Import Syntax.

(** ** Type Well-Formedness *)

Inductive ty_wf (sig : Sig) : HTy -> Prop :=
| ty_wf_var : forall v, ty_wf sig (HTyVar v)
| ty_wf_app : forall c args ar,
    sig_ctor_arity sig c = Some ar ->
    length args = ar ->
    Forall (ty_wf sig) args ->
    ty_wf sig (HTyApp c args).

Lemma ty_wf_bool : forall sig, ty_wf sig HTyBool.
Proof. intro sig; eapply ty_wf_app; [reflexivity | reflexivity | constructor]. Qed.

Lemma ty_wf_ty_ind : forall sig, ty_wf sig HTyInd.
Proof. intro sig; eapply ty_wf_app; [reflexivity | reflexivity | constructor]. Qed.

Lemma ty_wf_fun : forall sig d r,
    ty_wf sig d -> ty_wf sig r -> ty_wf sig (HTyFun d r).
Proof.
  intros sig d r Hd Hr.
  eapply ty_wf_app; [reflexivity | reflexivity |].
  constructor; [exact Hd | constructor; [exact Hr | constructor]].
Qed.

Lemma ty_wf_fun_inv : forall sig d r,
    ty_wf sig (HTyFun d r) -> ty_wf sig d /\ ty_wf sig r.
Proof.
  intros sig d r H; inversion H as [| ? ? ? _ _ Hall]; subst.
  inversion Hall as [| ? ? Hd Hall2]; subst; inversion Hall2 as [| ? ? Hr _]; subst.
  split; assumption.
Qed.

Lemma ty_wf_subst_fn : forall sig f t,
    (forall v, ty_wf sig (f v)) ->
    ty_wf sig t ->
    ty_wf sig (ty_subst_fn f t).
Proof.
  intros sig f t Hf Hwf.
  induction t using HTy_ind_strong; simpl.
  - apply Hf.
  - inversion Hwf as [| ? ? ar Hc Hlen Hall]; subst.
    eapply ty_wf_app; [exact Hc | rewrite length_map; reflexivity |].
    apply Forall_map.
    rewrite Forall_forall in *; intros a Ha.
    apply H; [exact Ha | apply Hall; exact Ha].
Qed.

Lemma ty_wf_subst_list : forall sig ts t,
    Forall (ty_wf sig) ts ->
    ty_wf sig t ->
    ty_wf sig (ty_subst_list ts t).
Proof.
  intros sig ts t Hts Hwf.
  apply ty_wf_subst_fn; [| exact Hwf].
  intro v; unfold nth_ty.
  destruct (nth_error ts v) eqn:E; [| constructor].
  rewrite Forall_forall in Hts; apply Hts; eapply nth_error_In; exact E.
Qed.

(** ** Well-Formed Signatures, Signature Extension, and Package Well-Formedness *)

Definition tyc_entry_wf (e : N * nat) : Prop :=
  (2 < fst e)%N /\ (fst e < POW2_32)%N /\ snd e <= MAX_TY_ARITY.

Definition const_entry_wf (sig : Sig) (e : N * (nat * HTy)) : Prop :=
  let ext := fst e in
  let ar := fst (snd e) in
  let ty := snd (snd e) in
  (1 < ext)%N /\ (ext < POW2_32)%N /\ ar <= MAX_TY_ARITY /\
  ty_wf sig ty /\ ty_in_range ty /\ ty_max_var_lt ar ty.

Definition sig_wf (sig : Sig) : Prop :=
  (N.of_nat (length (sig_tycs sig)) < POW2_32)%N /\
  (N.of_nat (length (sig_consts sig)) < POW2_32)%N /\
  strict_asc_keys (sig_tycs sig) /\
  strict_asc_keys (sig_consts sig) /\
  Forall tyc_entry_wf (sig_tycs sig) /\
  Forall (const_entry_wf sig) (sig_consts sig).

Definition sig_extends (sig sig' : Sig) : Prop :=
  sig_wf sig' /\
  (forall e, In e (sig_tycs sig) -> In e (sig_tycs sig')) /\
  (forall e, In e (sig_consts sig) -> In e (sig_consts sig')).

Definition pkg_wf (sig : Sig) (ctx : list HTm) (claim : HTm) : Prop :=
  sig_wf sig /\
  (N.of_nat (length ctx) < POW2_32)%N /\
  Forall tm_in_range ctx /\
  tm_in_range claim.

Lemma sig_wf_const_props :
  forall sig c ar ty,
    sig_wf sig ->
    sig_const_sig sig c = Some (ar, ty) ->
    ty_wf sig ty /\ ty_max_var_lt ar ty.
Proof.
  intros sig c ar ty Hswf Hcs.
  unfold sig_const_sig in Hcs.
  destruct (c =? CONST_EQ)%N eqn:E0.
  - inversion Hcs; subst; split.
    + apply ty_wf_fun; [constructor | apply ty_wf_fun; [constructor | apply ty_wf_bool]].
    + unfold ty_eq_sig, HTyFun, HTyBool; repeat constructor; lia.
  - destruct (c =? CONST_CHOICE)%N eqn:E1.
    + inversion Hcs; subst; split.
      * apply ty_wf_fun; [apply ty_wf_fun; [constructor | apply ty_wf_bool] | constructor].
      * unfold ty_choice_sig, HTyFun, HTyBool; repeat constructor; lia.
    + apply list_lookup_some_in in Hcs; [| exact N.eqb_eq].
      destruct Hswf as (_ & _ & _ & _ & _ & Hcwf).
      rewrite Forall_forall in Hcwf.
      specialize (Hcwf _ Hcs); destruct Hcwf as (_ & _ & _ & Htywf & _ & Hmax).
      split; assumption.
Qed.

Lemma sig_extends_refl : forall sig, sig_wf sig -> sig_extends sig sig.
Proof.
  intros sig Hwf; split; [exact Hwf | split; auto].
Qed.

Lemma sig_extends_ctor : forall sig sig' c ar,
    sig_extends sig sig' ->
    sig_ctor_arity sig c = Some ar ->
    sig_ctor_arity sig' c = Some ar.
Proof.
  intros sig sig' c ar [Hwf' [Hsub_t _]] Hc.
  unfold sig_ctor_arity in *.
  destruct (c =? TY_BOOL)%N; [exact Hc |].
  destruct (c =? TY_FUN)%N; [exact Hc |].
  destruct (c =? TY_IND)%N; [exact Hc |].
  apply list_lookup_some_in in Hc; [| exact N.eqb_eq].
  apply Hsub_t in Hc.
  apply list_lookup_in_nodup; [exact N.eqb_eq | | exact Hc].
  apply strict_asc_keys_nodup; destruct Hwf' as (_ & _ & Hasc & _); exact Hasc.
Qed.

Lemma sig_extends_const : forall sig sig' c p,
    sig_extends sig sig' ->
    sig_const_sig sig c = Some p ->
    sig_const_sig sig' c = Some p.
Proof.
  intros sig sig' c p [Hwf' [_ Hsub_c]] Hc.
  unfold sig_const_sig in *.
  destruct (c =? CONST_EQ)%N; [exact Hc |].
  destruct (c =? CONST_CHOICE)%N; [exact Hc |].
  apply list_lookup_some_in in Hc; [| exact N.eqb_eq].
  apply Hsub_c in Hc.
  apply list_lookup_in_nodup; [exact N.eqb_eq | | exact Hc].
  apply strict_asc_keys_nodup; destruct Hwf' as (_ & _ & _ & Hasc & _); exact Hasc.
Qed.

Lemma sig_extends_ty_wf : forall sig sig' t,
    sig_extends sig sig' -> ty_wf sig t -> ty_wf sig' t.
Proof.
  intros sig sig' t Hext Hwf.
  induction t using HTy_ind_strong; inversion Hwf as [| ? ? ar Hc Hlen Hall]; subst.
  - constructor.
  - eapply ty_wf_app; [eapply sig_extends_ctor; eassumption | reflexivity |].
    rewrite Forall_forall in *; intros a Ha; apply H; [exact Ha | apply Hall; exact Ha].
Qed.

(** ** Inductive Term Typing Relation (Lock 1 §1.5, §3.3) *)

Inductive tm_has_ty (sig : Sig) : list HTy -> HTm -> HTy -> Prop :=
| ty_bvar : forall env i ty,
    ty_wf sig ty ->
    nth_error env i = Some ty ->
    tm_has_ty sig env (HTmBVar i ty) ty
| ty_fvar : forall env id ty,
    ty_wf sig ty ->
    tm_has_ty sig env (HTmFVar id ty) ty
| ty_const : forall env c tys ar sig_ty,
    sig_const_sig sig c = Some (ar, sig_ty) ->
    length tys = ar ->
    Forall (ty_wf sig) tys ->
    tm_has_ty sig env (HTmConst c tys) (ty_subst_list tys sig_ty)
| ty_app : forall env f x dom cod,
    tm_has_ty sig env f (HTyFun dom cod) ->
    tm_has_ty sig env x dom ->
    tm_has_ty sig env (HTmApp f x) cod
| ty_abs : forall env dom body cod,
    ty_wf sig dom ->
    tm_has_ty sig (dom :: env) body cod ->
    tm_has_ty sig env (HTmAbs dom body) (HTyFun dom cod).

(** ** Computable Type Checker and Reflection *)

Fixpoint ty_wf_b (sig : Sig) (t : HTy) : bool :=
  match t with
  | HTyVar _ => true
  | HTyApp c args =>
      match sig_ctor_arity sig c with
      | Some ar => (length args =? ar) && forallb (ty_wf_b sig) args
      | None => false
      end
  end.

Lemma ty_wf_b_iff : forall sig t, ty_wf_b sig t = true <-> ty_wf sig t.
Proof.
  intros sig t.
  induction t using HTy_ind_strong; simpl.
  - split; [intros _; constructor | intros _; reflexivity].
  - destruct (sig_ctor_arity sig c) as [ar |] eqn:E.
    + rewrite andb_true_iff, Nat.eqb_eq, forallb_forall.
      split.
      * intros [Hlen Hall].
        eapply ty_wf_app; [exact E | exact Hlen |].
        rewrite Forall_forall in *; intros a Ha.
        apply (H a Ha); apply Hall; exact Ha.
      * intros Hwf; inversion Hwf as [| ? ? ar' Hc Hlen Hall]; subst.
        rewrite E in Hc; inversion Hc; subst.
        split; [reflexivity |].
        intros a Ha; rewrite Forall_forall in H, Hall.
        apply (H a Ha); apply Hall; exact Ha.
    + split; [discriminate |].
      intros Hwf; inversion Hwf; subst; congruence.
Qed.

Fixpoint type_of (sig : Sig) (env : list HTy) (t : HTm) : option HTy :=
  match t with
  | HTmBVar i ty =>
      if ty_wf_b sig ty then
        match nth_error env i with
        | Some ty' => if HTy_eqb ty' ty then Some ty else None
        | None => None
        end
      else None
  | HTmFVar _ ty =>
      if ty_wf_b sig ty then Some ty else None
  | HTmConst c tys =>
      match sig_const_sig sig c with
      | Some (ar, sig_ty) =>
          if (length tys =? ar) && forallb (ty_wf_b sig) tys
          then Some (ty_subst_list tys sig_ty)
          else None
      | None => None
      end
  | HTmApp f x =>
      match type_of sig env f, type_of sig env x with
      | Some (HTyApp c [dom; cod]), Some dom' =>
          if (c =? TY_FUN)%N && HTy_eqb dom' dom then Some cod else None
      | _, _ => None
      end
  | HTmAbs dom body =>
      if ty_wf_b sig dom then
        match type_of sig (dom :: env) body with
        | Some cod => Some (HTyFun dom cod)
        | None => None
        end
      else None
  end.

Lemma tm_has_ty_iff_type_of : forall sig env t ty,
    tm_has_ty sig env t ty <-> type_of sig env t = Some ty.
Proof.
  intros sig env t; revert env.
  induction t as [i bty | id fty | c tys | f IHf x IHx | dom body IH]; intros env ty; simpl.
  - split.
    + intros H; inversion H as [? ? ? Hwf Hnth | | | |]; subst.
      rewrite (proj2 (ty_wf_b_iff sig ty) Hwf), Hnth, HTy_eqb_refl; reflexivity.
    + destruct (ty_wf_b sig bty) eqn:Ew; [| discriminate].
      destruct (nth_error env i) as [ty' |] eqn:En; [| discriminate].
      destruct (HTy_eqb ty' bty) eqn:Eq; [| discriminate].
      intros H; inversion H; subst.
      apply HTy_eqb_eq in Eq; subst.
      apply ty_bvar; [apply ty_wf_b_iff; exact Ew | exact En].
  - split.
    + intros H; inversion H as [| ? ? ? Hwf | | |]; subst.
      rewrite (proj2 (ty_wf_b_iff sig ty) Hwf); reflexivity.
    + destruct (ty_wf_b sig fty) eqn:Ew; [| discriminate].
      intros H; inversion H; subst.
      apply ty_fvar; apply ty_wf_b_iff; exact Ew.
  - split.
    + intros H; inversion H as [| | ? ? ? ar sig_ty Hcs Hlen Hall | |]; subst.
      rewrite Hcs, Nat.eqb_refl; simpl.
      assert (Hallb : forallb (ty_wf_b sig) tys = true).
      { rewrite forallb_forall; intros a Ha; apply ty_wf_b_iff.
        rewrite Forall_forall in Hall; apply Hall; exact Ha. }
      rewrite Hallb; reflexivity.
    + destruct (sig_const_sig sig c) as [[ar sig_ty] |] eqn:Ec; [| discriminate].
      destruct ((length tys =? ar) && forallb (ty_wf_b sig) tys) eqn:Eok; [| discriminate].
      intros H; inversion H; subst.
      rewrite andb_true_iff, Nat.eqb_eq, forallb_forall in Eok; destruct Eok as [Hlen Hall].
      eapply ty_const; [exact Ec | exact Hlen |].
      rewrite Forall_forall; intros a Ha; apply ty_wf_b_iff; apply Hall; exact Ha.
  - split.
    + intros H; inversion H as [| | | ? ? ? dom ? Hf Hx |]; subst.
      rewrite (proj1 (IHf env (HTyFun dom ty)) Hf).
      rewrite (proj1 (IHx env dom) Hx).
      unfold HTyFun; simpl; rewrite HTy_eqb_refl; reflexivity.
    + destruct (type_of sig env f) as [[| c [| dom [| cod [|]]]] |] eqn:Ef;
        try discriminate.
      destruct (type_of sig env x) as [dom' |] eqn:Ex; [| discriminate].
      destruct ((c =? TY_FUN)%N && HTy_eqb dom' dom) eqn:Eok; [| discriminate].
      intros H; inversion H; subst.
      rewrite andb_true_iff, N.eqb_eq, HTy_eqb_eq in Eok; destruct Eok as [-> ->].
      eapply ty_app; [apply IHf; exact Ef | apply IHx; exact Ex].
  - split.
    + intros H; inversion H as [| | | | ? ? ? cod Hdom Hbody]; subst.
      rewrite (proj2 (ty_wf_b_iff sig dom) Hdom).
      rewrite (proj1 (IH (dom :: env) cod) Hbody); reflexivity.
    + destruct (ty_wf_b sig dom) eqn:Ew; [| discriminate].
      destruct (type_of sig (dom :: env) body) as [cod |] eqn:Eb; [| discriminate].
      intros H; inversion H; subst.
      apply ty_abs; [apply ty_wf_b_iff; exact Ew | apply IH; exact Eb].
Qed.

Lemma tm_has_ty_unique : forall sig env t ty1 ty2,
    tm_has_ty sig env t ty1 -> tm_has_ty sig env t ty2 -> ty1 = ty2.
Proof.
  intros sig env t ty1 ty2 H1 H2.
  apply tm_has_ty_iff_type_of in H1; apply tm_has_ty_iff_type_of in H2; congruence.
Qed.

Lemma tm_has_ty_ty_wf : forall sig env t ty,
    sig_wf sig -> tm_has_ty sig env t ty -> ty_wf sig ty.
Proof.
  intros sig env t ty Hswf Hty.
  induction Hty.
  - exact H.
  - exact H.
  - destruct (sig_wf_const_props sig c ar sig_ty Hswf H) as [Htywf _].
    apply ty_wf_subst_list; assumption.
  - apply ty_wf_fun_inv in IHHty1; destruct IHHty1; assumption.
  - apply ty_wf_fun; assumption.
Qed.

(** ** Structural Typing Lemmas (Weakening, Abstract, InstBVar, SubstTy, SubstFVar) *)

Lemma sig_extends_tm_has_ty : forall sig sig' env t ty,
    sig_extends sig sig' -> tm_has_ty sig env t ty -> tm_has_ty sig' env t ty.
Proof.
  intros sig sig' env t ty Hext Hty.
  induction Hty.
  - apply ty_bvar; [eapply sig_extends_ty_wf; eassumption | exact H0].
  - apply ty_fvar; eapply sig_extends_ty_wf; eassumption.
  - eapply ty_const; [eapply sig_extends_const; eassumption | exact H0 |].
    eapply Forall_impl; [| exact H1]; intros a Ha; eapply sig_extends_ty_wf; eassumption.
  - eapply ty_app; eassumption.
  - apply ty_abs; [eapply sig_extends_ty_wf; eassumption | exact IHHty].
Qed.

Lemma tm_has_ty_weaken_app : forall sig env1 env2 t ty,
    tm_has_ty sig env1 t ty -> tm_has_ty sig (env1 ++ env2) t ty.
Proof.
  intros sig env1 env2 t ty Hty.
  induction Hty.
  - apply ty_bvar; [exact H |].
    assert (Hi : i < length env) by (apply nth_error_Some; congruence).
    rewrite nth_error_app1; assumption.
  - apply ty_fvar; exact H.
  - eapply ty_const; try eassumption; reflexivity.
  - eapply ty_app; eassumption.
  - apply ty_abs; [exact H | exact IHHty].
Qed.

Lemma tm_has_ty_weaken_closed : forall sig env t ty,
    tm_has_ty sig [] t ty -> tm_has_ty sig env t ty.
Proof.
  intros sig env t ty H; change env with ([] ++ env); apply tm_has_ty_weaken_app; exact H.
Qed.

Lemma tm_abstract_has_ty : forall sig id vty env t ty,
    ty_wf sig vty ->
    tm_has_ty sig env t ty ->
    tm_has_ty sig (env ++ [vty]) (tm_abstract id vty (length env) t) ty.
Proof.
  intros sig id vty env t ty Hvty Hty.
  induction Hty; simpl.
  - apply ty_bvar; [exact H |].
    assert (Hi : i < length env) by (apply nth_error_Some; congruence).
    rewrite nth_error_app1; assumption.
  - destruct ((id0 =? id)%N && HTy_eqb ty vty) eqn:E.
    + rewrite andb_true_iff, N.eqb_eq, HTy_eqb_eq in E; destruct E as [-> ->].
      apply ty_bvar; [exact Hvty |].
      rewrite nth_error_app2; [| lia].
      rewrite Nat.sub_diag; reflexivity.
    + apply ty_fvar; exact H.
  - eapply ty_const; try eassumption; reflexivity.
  - eapply ty_app; eassumption.
  - apply ty_abs; [exact H | exact IHHty].
Qed.

Lemma tm_inst_bvar_has_ty : forall sig arg ty1 env1 env2 t ty,
    tm_has_ty sig [] arg ty1 ->
    tm_has_ty sig (env1 ++ ty1 :: env2) t ty ->
    tm_has_ty sig (env1 ++ env2) (tm_inst_bvar (length env1) arg t) ty.
Proof.
  intros sig arg ty1 env1 env2 t ty Harg Hty.
  remember (env1 ++ ty1 :: env2) as env eqn:Eenv.
  revert env1 Eenv.
  induction Hty; intros env1 Eenv; subst; simpl.
  - destruct (Nat.eqb_spec i (length env1)) as [-> | Hneq].
    + rewrite nth_error_app2 in H0; [| lia].
      rewrite Nat.sub_diag in H0; simpl in H0; inversion H0; subst.
      apply tm_has_ty_weaken_closed; exact Harg.
    + destruct (Nat.ltb_spec (length env1) i) as [Hgt | Hle].
      * apply ty_bvar; [exact H |].
        destruct i as [| i']; [lia | simpl].
        rewrite nth_error_app2 in H0; [| lia].
        assert (Hsub : S i' - length env1 = S (i' - length env1)) by lia.
        rewrite Hsub in H0; simpl in H0.
        rewrite nth_error_app2; [exact H0 | lia].
      * apply ty_bvar; [exact H |].
        assert (Hlt : i < length env1) by lia.
        rewrite nth_error_app1 in H0; [| exact Hlt].
        rewrite nth_error_app1; [exact H0 | exact Hlt].
  - apply ty_fvar; exact H.
  - eapply ty_const; try eassumption; reflexivity.
  - eapply ty_app; [exact (IHHty1 env1 eq_refl) | exact (IHHty2 env1 eq_refl)].
  - apply ty_abs; [exact H |].
    exact (IHHty (dom :: env1) eq_refl).
Qed.

Lemma tm_has_ty_subst_ty_fn : forall sig f env t ty,
    sig_wf sig ->
    (forall v, ty_wf sig (f v)) ->
    tm_has_ty sig env t ty ->
    tm_has_ty sig (map (ty_subst_fn f) env) (tm_subst_ty_fn f t) (ty_subst_fn f ty).
Proof.
  intros sig f env t ty Hswf Hf Hty.
  induction Hty; simpl.
  - apply ty_bvar.
    + apply ty_wf_subst_fn; assumption.
    + rewrite nth_error_map, H0; reflexivity.
  - apply ty_fvar; apply ty_wf_subst_fn; assumption.
  - destruct (sig_wf_const_props sig c ar sig_ty Hswf H) as [_ Hmax].
    rewrite ty_subst_fn_subst_list; [| rewrite H0; exact Hmax].
    eapply ty_const; [exact H | rewrite length_map; exact H0 |].
    apply Forall_map; eapply Forall_impl; [| exact H1].
    intros a Ha; apply ty_wf_subst_fn; assumption.
  - eapply ty_app; [exact IHHty1 | exact IHHty2].
  - apply ty_abs; [apply ty_wf_subst_fn; assumption | exact IHHty].
Qed.

Lemma tm_has_ty_subst_ty : forall sig tsub env t ty,
    sig_wf sig ->
    Forall (fun e => ty_wf sig (snd e)) tsub ->
    tm_has_ty sig env t ty ->
    tm_has_ty sig (map (ty_subst_map tsub) env) (tm_subst_ty tsub t) (ty_subst_map tsub ty).
Proof.
  intros sig tsub env t ty Hswf Htsub Hty.
  apply tm_has_ty_subst_ty_fn; [exact Hswf | | exact Hty].
  intro v; unfold ty_subst_map_fn.
  destruct (list_lookup Nat.eqb v tsub) as [u |] eqn:E; [| constructor].
  apply list_lookup_some_in in E; [| exact Nat.eqb_eq].
  rewrite Forall_forall in Htsub; exact (Htsub _ E).
Qed.

Lemma tm_has_ty_subst_fvar : forall sig fsub env t ty,
    Forall (fun e => tm_has_ty sig [] (snd e) (snd (fst e))) fsub ->
    tm_has_ty sig env t ty ->
    tm_has_ty sig env (tm_subst_fvar fsub t) ty.
Proof.
  intros sig fsub env t ty Hfsub Hty.
  induction Hty; simpl.
  - apply ty_bvar; assumption.
  - destruct (list_lookup fkey_eqb (id, ty) fsub) as [r |] eqn:E.
    + apply list_lookup_some_in in E; [| exact fkey_eqb_eq].
      rewrite Forall_forall in Hfsub.
      specialize (Hfsub _ E); simpl in Hfsub.
      apply tm_has_ty_weaken_closed; exact Hfsub.
    + apply ty_fvar; exact H.
  - eapply ty_const; try eassumption; reflexivity.
  - eapply ty_app; eassumption.
  - apply ty_abs; assumption.
Qed.

(** ** Typing Lemmas for Derived Connectives and Foundational `0x07` Rules *)

Lemma mk_eq_has_ty : forall sig env ty l r,
    sig_wf sig ->
    tm_has_ty sig env l ty ->
    tm_has_ty sig env r ty ->
    tm_has_ty sig env (mk_eq ty l r) HTyBool.
Proof.
  intros sig env ty l r Hswf Hl Hr.
  pose proof (tm_has_ty_ty_wf _ _ _ _ Hswf Hl) as Htywf.
  unfold mk_eq.
  eapply ty_app; [| exact Hr].
  eapply ty_app; [| exact Hl].
  change (HTyFun ty (HTyFun ty HTyBool)) with (ty_subst_list [ty] ty_eq_sig).
  eapply ty_const; [reflexivity | reflexivity |].
  constructor; [exact Htywf | constructor].
Qed.

Lemma mk_eq_has_ty_inv : forall sig env ty l r,
    tm_has_ty sig env (mk_eq ty l r) HTyBool ->
    ty_wf sig ty /\ tm_has_ty sig env l ty /\ tm_has_ty sig env r ty.
Proof.
  intros sig env ty l r H.
  unfold mk_eq in H.
  inversion H as [| | | ? ? ? dom_r ? Happ Hr |]; subst.
  inversion Happ as [| | | ? ? ? dom_l ? Hc Hl |]; subst.
  inversion Hc as [| | ? ? ? ar sig_ty Hcs Hlen Hall | |]; subst.
  unfold sig_const_sig in Hcs; simpl in Hcs; inversion Hcs; subst.
  match goal with
  | Heq : ty_subst_list _ _ = _ |- _ =>
      unfold ty_subst_list in Heq; simpl in Heq; inversion Heq; subst
  end.
  inversion Hall as [| ? ? Htywf _]; subst.
  repeat split; assumption.
Qed.

Lemma mk_true_has_ty : forall sig env,
    sig_wf sig -> tm_has_ty sig env mk_true HTyBool.
Proof.
  intros sig env Hswf; unfold mk_true.
  apply mk_eq_has_ty; [exact Hswf | |];
    (apply ty_abs; [apply ty_wf_bool | apply ty_bvar; [apply ty_wf_bool | reflexivity]]).
Qed.

Lemma mk_false_has_ty : forall sig env,
    sig_wf sig -> tm_has_ty sig env mk_false HTyBool.
Proof.
  intros sig env Hswf; unfold mk_false.
  apply mk_eq_has_ty; try exact Hswf.
  - apply ty_abs; [apply ty_wf_bool | apply ty_bvar; [apply ty_wf_bool | reflexivity]].
  - apply ty_abs; [apply ty_wf_bool | apply mk_true_has_ty; exact Hswf].
Qed.

Lemma mk_and_has_ty : forall sig p q,
    sig_wf sig ->
    tm_has_ty sig [] p HTyBool ->
    tm_has_ty sig [] q HTyBool ->
    tm_has_ty sig [] (mk_and p q) HTyBool.
Proof.
  intros sig p q Hswf Hp Hq; unfold mk_and.
  set (bb := HTyFun HTyBool HTyBool).
  set (bbb := HTyFun HTyBool bb).
  assert (Hbbb : ty_wf sig bbb) by (apply ty_wf_fun; [apply ty_wf_bool | apply ty_wf_fun; apply ty_wf_bool]).
  apply mk_eq_has_ty; try exact Hswf.
  - apply ty_abs; [exact Hbbb |].
    eapply ty_app; [eapply ty_app |].
    + apply ty_bvar; [exact Hbbb | reflexivity].
    + apply tm_has_ty_weaken_closed; exact Hp.
    + apply tm_has_ty_weaken_closed; exact Hq.
  - apply ty_abs; [exact Hbbb |].
    eapply ty_app; [eapply ty_app |].
    + apply ty_bvar; [exact Hbbb | reflexivity].
    + apply mk_true_has_ty; exact Hswf.
    + apply mk_true_has_ty; exact Hswf.
Qed.

Lemma mk_imp_has_ty : forall sig p q,
    sig_wf sig ->
    tm_has_ty sig [] p HTyBool ->
    tm_has_ty sig [] q HTyBool ->
    tm_has_ty sig [] (mk_imp p q) HTyBool.
Proof.
  intros sig p q Hswf Hp Hq; unfold mk_imp.
  apply mk_eq_has_ty; [exact Hswf | apply mk_and_has_ty; assumption | exact Hp].
Qed.

Lemma mk_not_has_ty : forall sig p,
    sig_wf sig -> tm_has_ty sig [] p HTyBool -> tm_has_ty sig [] (mk_not p) HTyBool.
Proof.
  intros sig p Hswf Hp; unfold mk_not.
  apply mk_imp_has_ty; [exact Hswf | exact Hp | apply mk_false_has_ty; exact Hswf].
Qed.

Lemma mk_forall_has_ty : forall sig id ty body,
    sig_wf sig ->
    ty_wf sig ty ->
    tm_has_ty sig [] body HTyBool ->
    tm_has_ty sig [] (mk_forall id ty body) HTyBool.
Proof.
  intros sig id ty body Hswf Hty Hbody; unfold mk_forall.
  apply mk_eq_has_ty; [exact Hswf | |].
  - apply ty_abs; [exact Hty |].
    exact (tm_abstract_has_ty sig id ty [] body HTyBool Hty Hbody).
  - apply ty_abs; [exact Hty | apply mk_true_has_ty; exact Hswf].
Qed.

Lemma mk_exists_has_ty : forall sig id ty body q_id,
    sig_wf sig ->
    ty_wf sig ty ->
    tm_has_ty sig [] body HTyBool ->
    tm_has_ty sig [] (mk_exists id ty body q_id) HTyBool.
Proof.
  intros sig id ty body q_id Hswf Hty Hbody; unfold mk_exists.
  apply mk_forall_has_ty; [exact Hswf | apply ty_wf_bool |].
  apply mk_imp_has_ty; [exact Hswf | | apply ty_fvar; apply ty_wf_bool].
  apply mk_forall_has_ty; [exact Hswf | exact Hty |].
  apply mk_imp_has_ty; [exact Hswf | exact Hbody | apply ty_fvar; apply ty_wf_bool].
Qed.

Lemma htm_ax_eta_has_ty : forall sig,
    sig_wf sig -> tm_has_ty sig [] htm_ax_eta HTyBool.
Proof.
  intros sig Hswf; unfold htm_ax_eta.
  apply mk_eq_has_ty; [exact Hswf | |].
  - apply ty_abs; [constructor |].
    eapply ty_app.
    + apply ty_fvar; apply ty_wf_fun; constructor.
    + apply ty_bvar; [constructor | reflexivity].
  - apply ty_fvar; apply ty_wf_fun; constructor.
Qed.

Lemma htm_ax_choice_has_ty : forall sig,
    sig_wf sig -> tm_has_ty sig [] htm_ax_choice HTyBool.
Proof.
  intros sig Hswf; unfold htm_ax_choice.
  apply mk_imp_has_ty; [exact Hswf | |].
  - eapply ty_app; [apply ty_fvar; apply ty_wf_fun; [constructor | apply ty_wf_bool] | apply ty_fvar; constructor].
  - eapply ty_app; [apply ty_fvar; apply ty_wf_fun; [constructor | apply ty_wf_bool] |].
    eapply ty_app with (dom := HTyFun (HTyVar 0) HTyBool).
    + change (HTyFun (HTyFun (HTyVar 0) HTyBool) (HTyVar 0))
        with (ty_subst_list [HTyVar 0] ty_choice_sig).
      eapply ty_const; [reflexivity | reflexivity | repeat constructor].
    + apply ty_fvar; apply ty_wf_fun; [constructor | apply ty_wf_bool].
Qed.

Lemma htm_ax_infinity_has_ty : forall sig,
    sig_wf sig -> tm_has_ty sig [] htm_ax_infinity HTyBool.
Proof.
  intros sig Hswf; unfold htm_ax_infinity.
  assert (Hind : ty_wf sig HTyInd) by apply ty_wf_ty_ind.
  assert (Hfn : ty_wf sig (HTyFun HTyInd HTyInd)) by (apply ty_wf_fun; exact Hind).
  apply mk_exists_has_ty; [exact Hswf | exact Hfn |].
  apply mk_and_has_ty; [exact Hswf | |].
  - apply mk_forall_has_ty; [exact Hswf | exact Hind |].
    apply mk_forall_has_ty; [exact Hswf | exact Hind |].
    apply mk_imp_has_ty; [exact Hswf | |].
    + apply mk_eq_has_ty; [exact Hswf | |];
        eapply ty_app; apply ty_fvar; assumption.
    + apply mk_eq_has_ty; [exact Hswf | apply ty_fvar; exact Hind | apply ty_fvar; exact Hind].
  - apply mk_not_has_ty; [exact Hswf |].
    apply mk_forall_has_ty; [exact Hswf | exact Hind |].
    apply mk_exists_has_ty; [exact Hswf | exact Hind |].
    apply mk_eq_has_ty; [exact Hswf | eapply ty_app; apply ty_fvar; assumption | apply ty_fvar; exact Hind].
Qed.
