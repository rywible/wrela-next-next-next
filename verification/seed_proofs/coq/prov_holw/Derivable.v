(** * 14-Clause Inductive [HolDerivable] and [Prov_HOLW]
    Exact Coq formalization matching Lock 1 ABI Spec (§3.3) and
    [archive/theories/src/prov_holw_v2.rs]:
    - 10 primitive HOL-W rules ([REFL], [TRANS], [MK_COMB], [ABS], [BETA],
      [ASSUME], [EQ_MP], [DEDUCT_ANTISYM], [INST_TYPE], [INST_TERM])
    - 3 foundational `0x07` axioms ([HOL_ETA], [HOL_CHOICE], [HOL_INFINITY])
    - [REF_CTX] (citing [c ∈ ctx])
    - ZERO [DefConst] / [DefType] clauses (Lock 1 Rule 3.3). *)

From Coq Require Import List NArith PeanoNat Bool Lia Strings.Byte.
Import ListNotations.
From ProvHolw Require Import Syntax Typing Encode.

Inductive HolDerivable (sig : Sig) (ctx : list HTm) : list HTm -> HTm -> Prop :=
(** 1. REFL *)
| HD_Refl : forall t ty,
    tm_has_ty sig [] t ty ->
    HolDerivable sig ctx [] (mk_eq ty t t)

(** 2. TRANS *)
| HD_Trans : forall g1 g2 ty t1 t2 t3,
    HolDerivable sig ctx g1 (mk_eq ty t1 t2) ->
    HolDerivable sig ctx g2 (mk_eq ty t2 t3) ->
    HolDerivable sig ctx (g1 ++ g2) (mk_eq ty t1 t3)

(** 3. MK_COMB *)
| HD_MkComb : forall g1 g2 ty1 ty2 f1 f2 x1 x2,
    HolDerivable sig ctx g1 (mk_eq (HTyFun ty1 ty2) f1 f2) ->
    HolDerivable sig ctx g2 (mk_eq ty1 x1 x2) ->
    HolDerivable sig ctx (g1 ++ g2) (mk_eq ty2 (HTmApp f1 x1) (HTmApp f2 x2))

(** 4. ABS *)
| HD_Abs : forall g id ty1 ty2 t1 t2,
    ty_wf sig ty1 ->
    HolDerivable sig ctx g (mk_eq ty2 t1 t2) ->
    Forall (fun h => tm_free_in id ty1 h = false) g ->
    HolDerivable sig ctx g
      (mk_eq (HTyFun ty1 ty2)
        (HTmAbs ty1 (tm_abstract id ty1 0 t1))
        (HTmAbs ty1 (tm_abstract id ty1 0 t2)))

(** 5. BETA *)
| HD_Beta : forall ty1 ty2 body arg,
    tm_has_ty sig [ty1] body ty2 ->
    tm_has_ty sig [] arg ty1 ->
    HolDerivable sig ctx []
      (mk_eq ty2 (HTmApp (HTmAbs ty1 body) arg) (tm_inst_bvar 0 arg body))

(** 6. ASSUME *)
| HD_Assume : forall p,
    tm_has_ty sig [] p HTyBool ->
    HolDerivable sig ctx [p] p

(** 7. EQ_MP *)
| HD_EqMp : forall g1 g2 p q,
    HolDerivable sig ctx g1 (mk_eq HTyBool p q) ->
    HolDerivable sig ctx g2 p ->
    HolDerivable sig ctx (g1 ++ g2) q

(** 8. DEDUCT_ANTISYM *)
| HD_DeductAntisym : forall g1 g2 p q,
    HolDerivable sig ctx g1 p ->
    HolDerivable sig ctx g2 q ->
    HolDerivable sig ctx (filter_neq_tm q g1 ++ filter_neq_tm p g2) (mk_eq HTyBool p q)

(** 9. INST_TYPE *)
| HD_InstType : forall g c tsub,
    NoDup (map fst tsub) ->
    Forall (fun e => ty_wf sig (snd e)) tsub ->
    HolDerivable sig ctx g c ->
    HolDerivable sig ctx (map (tm_subst_ty tsub) g) (tm_subst_ty tsub c)

(** 10. INST_TERM *)
| HD_InstTerm : forall g c fsub,
    NoDup (map fst fsub) ->
    Forall (fun e => tm_has_ty sig [] (snd e) (snd (fst e))) fsub ->
    HolDerivable sig ctx g c ->
    HolDerivable sig ctx (map (tm_subst_fvar fsub) g) (tm_subst_fvar fsub c)

(** 11. HOL_ETA (0x07 foundational axiom 0) *)
| HD_AxEta :
    HolDerivable sig ctx [] htm_ax_eta

(** 12. HOL_CHOICE (0x07 foundational axiom 1) *)
| HD_AxChoice :
    HolDerivable sig ctx [] htm_ax_choice

(** 13. HOL_INFINITY (0x07 foundational axiom 2) *)
| HD_AxInfinity :
    HolDerivable sig ctx [] htm_ax_infinity

(** 14. REF_CTX *)
| HD_RefCtx : forall c,
    In c ctx ->
    tm_has_ty sig [] c HTyBool ->
    HolDerivable sig ctx [] c.

(** ** Well-Typedness Preservation Across All 14 Clauses *)

Lemma Forall_filter : forall (A : Type) (P : A -> Prop) f l,
    Forall P l -> Forall P (filter f l).
Proof.
  intros A P f l H; induction H; simpl; [constructor |].
  destruct (f x); [constructor; assumption | exact IHForall].
Qed.

Theorem hol_derivable_well_typed :
  forall sig ctx hyps c,
    sig_wf sig ->
    HolDerivable sig ctx hyps c ->
    Forall (fun h => tm_has_ty sig [] h HTyBool) hyps /\
    tm_has_ty sig [] c HTyBool.
Proof.
  intros sig ctx hyps c Hswf Hder.
  induction Hder.
  - (* 1. REFL *)
    split; [constructor | apply mk_eq_has_ty; assumption].
  - (* 2. TRANS *)
    destruct IHHder1 as [Hg1 Hc1]; destruct IHHder2 as [Hg2 Hc2].
    apply mk_eq_has_ty_inv in Hc1; destruct Hc1 as [_ [Ht1 _]].
    apply mk_eq_has_ty_inv in Hc2; destruct Hc2 as [_ [_ Ht3]].
    split; [apply Forall_app; split; assumption | apply mk_eq_has_ty; assumption].
  - (* 3. MK_COMB *)
    destruct IHHder1 as [Hg1 Hc1]; destruct IHHder2 as [Hg2 Hc2].
    apply mk_eq_has_ty_inv in Hc1; destruct Hc1 as [_ [Hf1 Hf2]].
    apply mk_eq_has_ty_inv in Hc2; destruct Hc2 as [_ [Hx1 Hx2]].
    split; [apply Forall_app; split; assumption |].
    apply mk_eq_has_ty; [exact Hswf | eapply ty_app; eassumption | eapply ty_app; eassumption].
  - (* 4. ABS *)
    destruct IHHder as [Hg Hc].
    apply mk_eq_has_ty_inv in Hc; destruct Hc as [_ [Ht1 Ht2]].
    split; [exact Hg |].
    apply mk_eq_has_ty; [exact Hswf | |].
    + apply ty_abs; [exact H | exact (tm_abstract_has_ty sig id ty1 [] t1 ty2 H Ht1)].
    + apply ty_abs; [exact H | exact (tm_abstract_has_ty sig id ty1 [] t2 ty2 H Ht2)].
  - (* 5. BETA *)
    split; [constructor |].
    apply mk_eq_has_ty; [exact Hswf | |].
    + eapply ty_app; [apply ty_abs; [eapply tm_has_ty_ty_wf; eassumption | exact H] | exact H0].
    + exact (tm_inst_bvar_has_ty sig arg ty1 [] [] body ty2 H0 H).
  - (* 6. ASSUME *)
    split; [constructor; [exact H | constructor] | exact H].
  - (* 7. EQ_MP *)
    destruct IHHder1 as [Hg1 Hc1]; destruct IHHder2 as [Hg2 Hc2].
    apply mk_eq_has_ty_inv in Hc1; destruct Hc1 as [_ [_ Hq]].
    split; [apply Forall_app; split; assumption | exact Hq].
  - (* 8. DEDUCT_ANTISYM *)
    destruct IHHder1 as [Hg1 Hp]; destruct IHHder2 as [Hg2 Hq].
    split.
    + apply Forall_app; split; apply Forall_filter; assumption.
    + apply mk_eq_has_ty; assumption.
  - (* 9. INST_TYPE *)
    destruct IHHder as [Hg Hc].
    split.
    + apply Forall_map; eapply Forall_impl; [| exact Hg].
      intros h Hh; exact (tm_has_ty_subst_ty sig tsub [] h HTyBool Hswf H0 Hh).
    + exact (tm_has_ty_subst_ty sig tsub [] c HTyBool Hswf H0 Hc).
  - (* 10. INST_TERM *)
    destruct IHHder as [Hg Hc].
    split.
    + apply Forall_map; eapply Forall_impl; [| exact Hg].
      intros h Hh; exact (tm_has_ty_subst_fvar sig fsub [] h HTyBool H0 Hh).
    + exact (tm_has_ty_subst_fvar sig fsub [] c HTyBool H0 Hc).
  - (* 11. HOL_ETA *)
    split; [constructor | apply htm_ax_eta_has_ty; exact Hswf].
  - (* 12. HOL_CHOICE *)
    split; [constructor | apply htm_ax_choice_has_ty; exact Hswf].
  - (* 13. HOL_INFINITY *)
    split; [constructor | apply htm_ax_infinity_has_ty; exact Hswf].
  - (* 14. REF_CTX *)
    split; [constructor | exact H0].
Qed.

(** ** [Prov_HOLW] Predicate (Lock 1 §3.3 & [prov_holw_v2.rs]) *)

Definition Prov_HOLW (pkg : list byte) : Prop :=
  exists sig ctx concl sig',
    encode_pkg sig ctx concl = pkg /\
    pkg_wf sig ctx concl /\
    sig_extends sig sig' /\
    Forall (fun a => tm_has_ty sig [] a HTyBool) ctx /\
    tm_has_ty sig [] concl HTyBool /\
    HolDerivable sig' ctx [] concl.
