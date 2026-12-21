(** * Soundness of 14-Clause [HolDerivable] and Top-Level [Prov_HOLW]
    Exact Coq formalization matching Lock 1 ABI Spec (§3.3, §5.7 Obligation (c1)):
    - Proves semantic soundness of ALL 14 clauses of [HolDerivable]
      (10 primitive HOL-W rules + 3 `0x07` axioms + [REF_CTX], zero [DefConst]/[DefType]).
    - Combines [encode_pkg_injective] (Obligation (c2)), conservative model extension
      ([extend_model]), and [hol_derivable_sound_closed] to prove full [Prov_HOLW] soundness. *)

From Coq Require Import List NArith PeanoNat Bool Lia Strings.Byte.
From Coq Require Import FunctionalExtensionality.
Import ListNotations.
From ProvHolw Require Import Syntax Typing Encode Derivable Semantics.

(** ** Valuation-Local Soundness of All 14 Clauses of [HolDerivable] *)

Theorem hol_derivable_sound_val :
  forall sig' ctx hyps c M,
    valid_model M sig' ->
    (forall h, In h ctx -> satisfies M sig' h) ->
    HolDerivable sig' ctx hyps c ->
    forall tyenv fenv,
      (forall h, In h hyps -> holds_in M sig' tyenv fenv h) ->
      holds_in M sig' tyenv fenv c.
Proof.
  intros sig' ctx hyps c M Hvm Hctx Hder.
  destruct Hvm as [Hswf Hinf].
  assert (Hvm' : valid_model M sig') by (split; assumption).
  induction Hder; intros tyenv fenv Hhyps; unfold holds_in in *.
  - (* 1. REFL *)
    rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ H H); apply eq_bool_refl.
  - (* 2. TRANS *)
    destruct (hol_derivable_well_typed sig' ctx g1 _ Hswf Hder1) as [_ Hc1].
    destruct (hol_derivable_well_typed sig' ctx g2 _ Hswf Hder2) as [_ Hc2].
    apply mk_eq_has_ty_inv in Hc1; destruct Hc1 as [_ [Ht1 Ht2]].
    apply mk_eq_has_ty_inv in Hc2; destruct Hc2 as [_ [_ Ht3]].
    assert (H1 : holds_in M sig' tyenv fenv (mk_eq ty t1 t2)).
    { apply IHHder1; intros h Hh; apply Hhyps; apply in_or_app; left; exact Hh. }
    assert (H2 : holds_in M sig' tyenv fenv (mk_eq ty t2 t3)).
    { apply IHHder2; intros h Hh; apply Hhyps; apply in_or_app; right; exact Hh. }
    unfold holds_in in H1, H2.
    rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Ht1 Ht2), eq_bool_true_iff in H1.
    rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Ht2 Ht3), eq_bool_true_iff in H2.
    rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Ht1 Ht3), eq_bool_true_iff.
    congruence.
  - (* 3. MK_COMB *)
    destruct (hol_derivable_well_typed sig' ctx g1 _ Hswf Hder1) as [_ Hc1].
    destruct (hol_derivable_well_typed sig' ctx g2 _ Hswf Hder2) as [_ Hc2].
    apply mk_eq_has_ty_inv in Hc1; destruct Hc1 as [_ [Hf1 Hf2]].
    apply mk_eq_has_ty_inv in Hc2; destruct Hc2 as [_ [Hx1 Hx2]].
    assert (H1 : holds_in M sig' tyenv fenv (mk_eq (HTyFun ty1 ty2) f1 f2)).
    { apply IHHder1; intros h Hh; apply Hhyps; apply in_or_app; left; exact Hh. }
    assert (H2 : holds_in M sig' tyenv fenv (mk_eq ty1 x1 x2)).
    { apply IHHder2; intros h Hh; apply Hhyps; apply in_or_app; right; exact Hh. }
    unfold holds_in in H1, H2.
    rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Hf1 Hf2), eq_bool_true_iff in H1.
    rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Hx1 Hx2), eq_bool_true_iff in H2.
    assert (Ha1 : tm_has_ty sig' [] (HTmApp f1 x1) ty2) by (eapply ty_app; eassumption).
    assert (Ha2 : tm_has_ty sig' [] (HTmApp f2 x2) ty2) by (eapply ty_app; eassumption).
    rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Ha1 Ha2), eq_bool_true_iff.
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ ty1 ty2 Hx1).
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ ty1 ty2 Hx2).
    rewrite H1, H2; reflexivity.
  - (* 4. ABS *)
    destruct (hol_derivable_well_typed sig' ctx g _ Hswf Hder) as [Hg_ty Hc].
    apply mk_eq_has_ty_inv in Hc; destruct Hc as [_ [Ht1 Ht2]].
    assert (Ha1 : tm_has_ty sig' [] (HTmAbs ty1 (tm_abstract id ty1 0 t1)) (HTyFun ty1 ty2)).
    { apply ty_abs; [exact H | exact (tm_abstract_has_ty sig' id ty1 [] t1 ty2 H Ht1)]. }
    assert (Ha2 : tm_has_ty sig' [] (HTmAbs ty1 (tm_abstract id ty1 0 t2)) (HTyFun ty1 ty2)).
    { apply ty_abs; [exact H | exact (tm_abstract_has_ty sig' id ty1 [] t2 ty2 H Ht2)]. }
    rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Ha1 Ha2), eq_bool_true_iff.
    rewrite !eval_tm_abs_eq; extensionality v.
    rewrite (eval_tm_abstract_0 M sig' tyenv id ty1 v fenv t1 ty2 H Ht1).
    rewrite (eval_tm_abstract_0 M sig' tyenv id ty1 v fenv t2 ty2 H Ht2).
    assert (Heq_v : holds_in M sig' tyenv (@fenv_upd M tyenv fenv id ty1 v) (mk_eq ty2 t1 t2)).
    { apply IHHder; intros h Hh; unfold holds_in.
      rewrite Forall_forall in Hg_ty, H0.
      rewrite (eval_tm_fenv_upd_irrel M sig' tyenv [] hnil fenv id ty1 v h HTyBool
                 (Hg_ty h Hh) (H0 h Hh)).
      exact (Hhyps h Hh). }
    unfold holds_in in Heq_v.
    rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Ht1 Ht2), eq_bool_true_iff in Heq_v.
    exact Heq_v.
  - (* 5. BETA *)
    assert (Hty1 : ty_wf sig' ty1) by (eapply tm_has_ty_ty_wf; eassumption).
    assert (Hl : tm_has_ty sig' [] (HTmApp (HTmAbs ty1 body) arg) ty2).
    { eapply ty_app; [apply ty_abs; assumption | exact H0]. }
    assert (Hr : tm_has_ty sig' [] (tm_inst_bvar 0 arg body) ty2).
    { exact (tm_inst_bvar_has_ty sig' arg ty1 [] [] body ty2 H0 H). }
    rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Hl Hr), eq_bool_true_iff.
    rewrite (eval_tm_app_eq _ _ _ _ _ _ _ _ ty1 ty2 H0), eval_tm_abs_eq.
    symmetry.
    exact (eval_tm_inst_bvar_0 M sig' tyenv arg ty1 fenv body ty2 H0 H).
  - (* 6. ASSUME *)
    apply Hhyps; left; reflexivity.
  - (* 7. EQ_MP *)
    destruct (hol_derivable_well_typed sig' ctx g1 _ Hswf Hder1) as [_ Hc1].
    apply mk_eq_has_ty_inv in Hc1; destruct Hc1 as [_ [Hp Hq]].
    assert (H1 : holds_in M sig' tyenv fenv (mk_eq HTyBool p q)).
    { apply IHHder1; intros h Hh; apply Hhyps; apply in_or_app; left; exact Hh. }
    assert (H2 : holds_in M sig' tyenv fenv p).
    { apply IHHder2; intros h Hh; apply Hhyps; apply in_or_app; right; exact Hh. }
    unfold holds_in in H1, H2.
    rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Hp Hq), eq_bool_true_iff in H1.
    congruence.
  - (* 8. DEDUCT_ANTISYM *)
    destruct (hol_derivable_well_typed sig' ctx g1 _ Hswf Hder1) as [_ Hp].
    destruct (hol_derivable_well_typed sig' ctx g2 _ Hswf Hder2) as [_ Hq].
    rewrite (eval_tm_mk_eq _ _ _ _ _ _ _ _ _ Hp Hq), eq_bool_true_iff.
    destruct (eval_tm M sig' tyenv [] hnil fenv p HTyBool) eqn:Ep,
             (eval_tm M sig' tyenv [] hnil fenv q HTyBool) eqn:Eq.
    + reflexivity.
    + exfalso.
      assert (Hq_true : eval_tm M sig' tyenv [] hnil fenv q HTyBool = true).
      { apply IHHder2; intros h Hh; unfold holds_in.
        destruct (HTm_eq_dec h p) as [-> | Hneq]; [exact Ep |].
        apply Hhyps; apply in_or_app; right; apply filter_neq_tm_in; split; assumption. }
      congruence.
    + exfalso.
      assert (Hp_true : eval_tm M sig' tyenv [] hnil fenv p HTyBool = true).
      { apply IHHder1; intros h Hh; unfold holds_in.
        destruct (HTm_eq_dec h q) as [-> | Hneq]; [exact Eq |].
        apply Hhyps; apply in_or_app; left; apply filter_neq_tm_in; split; assumption. }
      congruence.
    + reflexivity.
  - (* 9. INST_TYPE *)
    destruct (hol_derivable_well_typed sig' ctx g _ Hswf Hder) as [Hg_ty Hc_ty].
    assert (Htsub_wf : forall v, ty_wf sig' (ty_subst_map_fn tsub v)).
    { intro v; unfold ty_subst_map_fn.
      destruct (list_lookup Nat.eqb v tsub) as [u |] eqn:E; [| constructor].
      apply list_lookup_some_in in E; [| exact Nat.eqb_eq].
      rewrite Forall_forall in H0; exact (H0 _ E). }
    set (tyenv' := fun v => eval_ty M tyenv (ty_subst_map_fn tsub v)).
    set (fenv' := fun id u =>
           cast_dom (eval_ty_subst_pf (m_ti M) tyenv (ty_subst_map_fn tsub) u)
                    (fenv id (ty_subst_fn (ty_subst_map_fn tsub) u))).
    pose proof (eval_tm_subst_ty_fn M sig' tyenv (ty_subst_map_fn tsub) [] hnil fenv c HTyBool
                  Hswf Htsub_wf Hc_ty) as Hc_eq.
    rewrite eval_ty_subst_pf_bool, cast_dom_refl in Hc_eq.
    cbn [map hlist_map_ty hlist_cast_subst] in Hc_eq.
    change (ty_subst_fn (ty_subst_map_fn tsub) HTyBool) with HTyBool in Hc_eq.
    unfold tm_subst_ty; rewrite Hc_eq.
    apply (IHHder tyenv' fenv'); intros h Hh; unfold holds_in.
    rewrite Forall_forall in Hg_ty.
    pose proof (eval_tm_subst_ty_fn M sig' tyenv (ty_subst_map_fn tsub) [] hnil fenv h HTyBool
                  Hswf Htsub_wf (Hg_ty h Hh)) as Hh_eq.
    rewrite eval_ty_subst_pf_bool, cast_dom_refl in Hh_eq.
    cbn [map hlist_map_ty hlist_cast_subst] in Hh_eq.
    change (ty_subst_fn (ty_subst_map_fn tsub) HTyBool) with HTyBool in Hh_eq.
    unfold tyenv', fenv'; rewrite <- Hh_eq.
    apply Hhyps; apply in_map; exact Hh.
  - (* 10. INST_TERM *)
    destruct (hol_derivable_well_typed sig' ctx g _ Hswf Hder) as [Hg_ty Hc_ty].
    rewrite (eval_tm_subst_fvar M sig' tyenv fsub [] hnil fenv c HTyBool H0 Hc_ty).
    apply IHHder; intros h Hh; unfold holds_in.
    rewrite Forall_forall in Hg_ty.
    rewrite <- (eval_tm_subst_fvar M sig' tyenv fsub [] hnil fenv h HTyBool H0 (Hg_ty h Hh)).
    apply Hhyps; apply in_map; exact Hh.
  - (* 11. HOL_ETA *)
    exact (htm_ax_eta_sound M sig' Hvm' tyenv fenv).
  - (* 12. HOL_CHOICE *)
    exact (htm_ax_choice_sound M sig' Hvm' tyenv fenv).
  - (* 13. HOL_INFINITY *)
    exact (htm_ax_infinity_sound M sig' Hvm' tyenv fenv).
  - (* 14. REF_CTX *)
    exact (Hctx c H tyenv fenv).
Qed.

(** ** Obligation (c1): Soundness of 14-Clause [HolDerivable] *)

Theorem hol_derivable_sound :
  forall sig sig' ctx hyps c M,
    sig_extends sig sig' ->
    valid_model M sig' ->
    (forall h, In h ctx -> satisfies M sig' h) ->
    (forall h, In h hyps -> satisfies M sig' h) ->
    HolDerivable sig' ctx hyps c ->
    satisfies M sig' c.
Proof.
  intros sig sig' ctx hyps c M _ Hvm Hctx Hhyps Hder tyenv fenv.
  eapply hol_derivable_sound_val; [exact Hvm | exact Hctx | exact Hder |].
  intros h Hh; exact (Hhyps h Hh tyenv fenv).
Qed.

(** ** Empty-Hypotheses Corollary *)

Theorem hol_derivable_sound_closed :
  forall sig sig' ctx c M,
    sig_extends sig sig' ->
    valid_model M sig' ->
    (forall h, In h ctx -> satisfies M sig' h) ->
    HolDerivable sig' ctx [] c ->
    satisfies M sig' c.
Proof.
  intros sig sig' ctx c M Hext Hvm Hctx Hder.
  eapply hol_derivable_sound; [exact Hext | exact Hvm | exact Hctx | | exact Hder].
  intros h Hh; inversion Hh.
Qed.

(** ** Top-Level [Prov_HOLW] Soundness (Lock 1 §3.3 & §5.7 Obligation (c))
    Combines Obligation (c2) ([encode_pkg_injective]), conservative model extension
    ([extend_model]), and Obligation (c1) ([hol_derivable_sound_closed]). *)

Theorem prov_holw_sound :
  forall sig ctx claim M,
    pkg_wf sig ctx claim ->
    valid_model M sig ->
    Forall (fun a => tm_has_ty sig [] a HTyBool) ctx ->
    tm_has_ty sig [] claim HTyBool ->
    (forall h, In h ctx -> satisfies M sig h) ->
    Prov_HOLW (encode_pkg sig ctx claim) ->
    satisfies M sig claim.
Proof.
  intros sig ctx claim M Hpwf Hvm Hctx_ty Hcl_ty Hctx_sat Hprov.
  destruct Hprov as [sig1 [ctx1 [concl1 [sig' [Henc [Hpwf1 [Hext [_ [_ Hder]]]]]]]]].
  destruct (encode_pkg_injective sig1 ctx1 concl1 sig ctx claim Hpwf1 Hpwf Henc) as [-> [-> ->]].
  apply (extend_model_satisfies_iff M sig sig' claim Hvm Hext Hcl_ty).
  eapply hol_derivable_sound_closed; [exact Hext | exact (extend_model_valid M sig sig' Hvm Hext) | | exact Hder].
  intros h Hh.
  rewrite Forall_forall in Hctx_ty.
  apply (extend_model_satisfies_iff M sig sig' h Hvm Hext (Hctx_ty h Hh)).
  exact (Hctx_sat h Hh).
Qed.
