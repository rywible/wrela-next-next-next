(** * Prefix-Free Canonical Binary Encoding and [encode_pkg] Injectivity
    Exact Coq formalization matching Lock 1 ABI Spec (§3.2, §4.3, §5.7 Obligation (c2)),
    [core/seed/ledger.c], and [archive/theories/src/prov_holw_v2.rs].
    Completely constructive: zero axioms ([Closed under the global context]). *)

From Coq Require Import List NArith PeanoNat Bool Lia Strings.Byte.
Import ListNotations.
From ProvHolw Require Import Syntax Typing.

(** ** Byte Conversion and Little-Endian Fixed-Width Encoders *)

Definition byte_of_N (n : N) : byte :=
  match Byte.of_N (n mod 256) with
  | Some b => b
  | None => Byte.x00
  end.

Lemma byte_to_N_of_N : forall n,
    Byte.to_N (byte_of_N n) = (n mod 256)%N.
Proof.
  intro n; unfold byte_of_N.
  destruct (Byte.of_N (n mod 256)) as [b |] eqn:E.
  - apply Byte.to_of_N; exact E.
  - exfalso.
    apply Byte.of_N_None_iff in E.
    pose proof (N.mod_lt n 256%N ltac:(lia)) as Hlt.
    lia.
Qed.

Lemma byte_of_N_inj : forall a b,
    (a < 256)%N -> (b < 256)%N ->
    byte_of_N a = byte_of_N b -> a = b.
Proof.
  intros a b Ha Hb Heq.
  apply (f_equal Byte.to_N) in Heq.
  rewrite !byte_to_N_of_N in Heq.
  rewrite !N.mod_small in Heq by lia.
  exact Heq.
Qed.

Definition enc_le16 (n : N) : list byte :=
  [ byte_of_N (n mod 256);
    byte_of_N ((n / 256) mod 256) ].

Definition enc_le32 (n : N) : list byte :=
  [ byte_of_N (n mod 256);
    byte_of_N ((n / 256) mod 256);
    byte_of_N ((n / 65536) mod 256);
    byte_of_N ((n / 16777216) mod 256) ].

Lemma enc_le16_prefix_free : forall a b r1 r2,
    (a < POW2_16)%N -> (b < POW2_16)%N ->
    enc_le16 a ++ r1 = enc_le16 b ++ r2 ->
    a = b /\ r1 = r2.
Proof.
  intros a b r1 r2 Ha Hb Heq.
  unfold enc_le16, POW2_16 in *; simpl in *.
  inversion Heq as [[H0 H1 Hr]]; subst.
  apply byte_of_N_inj in H0; try (apply N.mod_lt; lia).
  apply byte_of_N_inj in H1; try (apply N.mod_lt; lia).
  rewrite !N.mod_small in H1 by (apply N.Div0.div_lt_upper_bound; lia).
  split; [| reflexivity].
  pose proof (N.div_mod a 256%N ltac:(lia)).
  pose proof (N.div_mod b 256%N ltac:(lia)).
  lia.
Qed.

Lemma enc_le32_prefix_free : forall a b r1 r2,
    (a < POW2_32)%N -> (b < POW2_32)%N ->
    enc_le32 a ++ r1 = enc_le32 b ++ r2 ->
    a = b /\ r1 = r2.
Proof.
  intros a b r1 r2 Ha Hb Heq.
  unfold enc_le32, POW2_32 in *; simpl in *.
  inversion Heq as [[H0 H1 H2 H3 Hr]]; subst.
  apply byte_of_N_inj in H0; try (apply N.mod_lt; lia).
  apply byte_of_N_inj in H1; try (apply N.mod_lt; lia).
  apply byte_of_N_inj in H2; try (apply N.mod_lt; lia).
  apply byte_of_N_inj in H3; try (apply N.mod_lt; lia).
  rewrite !N.mod_small in H3 by (apply N.Div0.div_lt_upper_bound; lia).
  split; [| reflexivity].
  assert (Hdecomp : forall x,
      (x < 4294967296)%N ->
      x = (x mod 256 +
           256 * ((x / 256) mod 256 +
                  256 * ((x / 65536) mod 256 +
                         256 * (x / 16777216))))%N).
  { intros x Hx.
    pose proof (N.div_mod x 256%N ltac:(lia)) as E1.
    pose proof (N.div_mod (x / 256) 256%N ltac:(lia)) as E2.
    pose proof (N.div_mod (x / 65536) 256%N ltac:(lia)) as E3.
    rewrite N.Div0.div_div in E2.
    rewrite N.Div0.div_div in E3.
    change (256 * 256)%N with 65536%N in E2.
    change (65536 * 256)%N with 16777216%N in E3.
    lia. }
  rewrite (Hdecomp a Ha), (Hdecomp b Hb).
  congruence.
Qed.

(** ** Generic Fixed-Count List Prefix-Freeness *)

Lemma flat_map_prefix_free :
  forall (A : Type) (P : A -> Prop) (enc : A -> list byte)
    (Hpf : forall x y r1 r2, P x -> P y -> enc x ++ r1 = enc y ++ r2 -> x = y /\ r1 = r2)
    (l1 l2 : list A) (r1 r2 : list byte),
    length l1 = length l2 ->
    Forall P l1 -> Forall P l2 ->
    flat_map enc l1 ++ r1 = flat_map enc l2 ++ r2 ->
    l1 = l2 /\ r1 = r2.
Proof.
  intros A P enc Hpf l1.
  induction l1 as [| x1 t1 IH]; intros [| x2 t2] r1 r2 Hlen Hp1 Hp2 Heq; simpl in *; try discriminate.
  - split; [reflexivity | exact Heq].
  - inversion Hlen as [Hlen'].
    inversion Hp1 as [| ? ? Hx1 Ht1]; subst.
    inversion Hp2 as [| ? ? Hx2 Ht2]; subst.
    rewrite <- !app_assoc in Heq.
    destruct (Hpf x1 x2 _ _ Hx1 Hx2 Heq) as [-> Hrest].
    destruct (IH t2 r1 r2 Hlen' Ht1 Ht2 Hrest) as [-> ->].
    split; reflexivity.
Qed.

(** ** Canonical Type, Term, and ClaimPackage Encoders (Lock 1 §3.2, §4.3) *)

Fixpoint canon_type (t : HTy) : list byte :=
  match t with
  | HTyVar v =>
      Byte.x00 :: enc_le16 (N.of_nat v)
  | HTyApp c args =>
      Byte.x01 :: enc_le32 c ++ enc_le16 (N.of_nat (length args)) ++ flat_map canon_type args
  end.

Fixpoint canon_term (t : HTm) : list byte :=
  match t with
  | HTmBVar idx ty =>
      Byte.x10 :: enc_le32 (N.of_nat idx) ++ canon_type ty
  | HTmFVar id ty =>
      Byte.x11 :: enc_le32 id ++ canon_type ty
  | HTmConst c tys =>
      Byte.x12 :: enc_le32 c ++ enc_le16 (N.of_nat (length tys)) ++ flat_map canon_type tys
  | HTmApp f x =>
      Byte.x13 :: canon_term f ++ canon_term x
  | HTmAbs dom body =>
      Byte.x14 :: canon_type dom ++ canon_term body
  end.

Definition enc_tyc_entry (e : N * nat) : list byte :=
  enc_le32 (fst e) ++ enc_le16 (N.of_nat (snd e)).

Definition enc_const_entry (e : N * (nat * HTy)) : list byte :=
  enc_le32 (fst e) ++ enc_le16 (N.of_nat (fst (snd e))) ++ canon_type (snd (snd e)).

Definition encode_pkg (sig : Sig) (ctx : list HTm) (claim : HTm) : list byte :=
  enc_le32 (N.of_nat (length (sig_tycs sig))) ++ flat_map enc_tyc_entry (sig_tycs sig) ++
  enc_le32 (N.of_nat (length (sig_consts sig))) ++ flat_map enc_const_entry (sig_consts sig) ++
  enc_le32 (N.of_nat (length ctx)) ++ flat_map canon_term ctx ++
  canon_term claim.

(** ** Prefix-Freeness of [canon_type] and [canon_term] *)

Lemma cons_inj_tl : forall (A : Type) (x : A) l1 l2,
    x :: l1 = x :: l2 -> l1 = l2.
Proof. intros A x l1 l2 H; inversion H; reflexivity. Qed.

Lemma canon_type_prefix_free : forall t1 t2 r1 r2,
    ty_in_range t1 -> ty_in_range t2 ->
    canon_type t1 ++ r1 = canon_type t2 ++ r2 ->
    t1 = t2 /\ r1 = r2.
Proof.
  intros t1.
  induction t1 using HTy_ind_strong; intros [v2 | c2 args2] r1 r2 Hr1 Hr2 Heq;
    cbn [canon_type app] in Heq.
  - inversion Hr1 as [? Hv1 |]; subst; inversion Hr2 as [? Hv2 |]; subst.
    apply cons_inj_tl in Heq.
    destruct (enc_le16_prefix_free _ _ _ _ Hv1 Hv2 Heq) as [Hv Hr].
    apply Nat2N.inj in Hv; subst; split; reflexivity.
  - discriminate.
  - discriminate.
  - inversion Hr1 as [| ? ? Hc1 Hlen1 Hall1]; subst.
    inversion Hr2 as [| ? ? Hc2 Hlen2 Hall2]; subst.
    apply cons_inj_tl in Heq.
    rewrite <- !app_assoc in Heq.
    destruct (enc_le32_prefix_free _ _ _ _ Hc1 Hc2 Heq) as [-> Heq2].
    destruct (enc_le16_prefix_free _ _ _ _ Hlen1 Hlen2 Heq2) as [Hlen_eq Heq3].
    apply Nat2N.inj in Hlen_eq.
    assert (Hargs : args = args2 /\ r1 = r2).
    { clear Hr1 Hr2 Hc1 Hc2 Hlen1 Hlen2 Heq Heq2.
      revert args2 Hlen_eq Hall2 Heq3.
      induction args as [| a1 l1 IHl]; intros [| a2 l2] Hlen_eq Hall2 Heq3;
        cbn [flat_map length app] in *; try discriminate.
      - split; [reflexivity | exact Heq3].
      - inversion Hlen_eq as [Hlen_eq'].
        inversion H as [| ? ? HIHa HIHl]; subst.
        inversion Hall1 as [| ? ? Ha1 Hl1]; subst.
        inversion Hall2 as [| ? ? Ha2 Hl2]; subst.
        rewrite <- !app_assoc in Heq3.
        destruct (HIHa a2 _ _ Ha1 Ha2 Heq3) as [-> Heq4].
        destruct (IHl HIHl Hl1 l2 Hlen_eq' Hl2 Heq4) as [-> ->].
        split; reflexivity. }
    destruct Hargs as [-> ->]; split; reflexivity.
Qed.

Lemma canon_term_prefix_free : forall t1 t2 r1 r2,
    tm_in_range t1 -> tm_in_range t2 ->
    canon_term t1 ++ r1 = canon_term t2 ++ r2 ->
    t1 = t2 /\ r1 = r2.
Proof.
  intros t1.
  induction t1 as [i1 ty1 | id1 ty1 | c1 tys1 | f1 IHf x1 IHx | d1 b1 IHb];
    intros [i2 ty2 | id2 ty2 | c2 tys2 | f2 x2 | d2 b2] r1 r2 Hr1 Hr2 Heq;
    cbn [canon_term app tm_in_range] in *; try discriminate.
  - destruct Hr1 as [Hi1 Hty1]; destruct Hr2 as [Hi2 Hty2].
    apply cons_inj_tl in Heq; rewrite <- !app_assoc in Heq.
    destruct (enc_le32_prefix_free _ _ _ _ Hi1 Hi2 Heq) as [Hi Heq2].
    apply Nat2N.inj in Hi; subst.
    destruct (canon_type_prefix_free _ _ _ _ Hty1 Hty2 Heq2) as [-> ->].
    split; reflexivity.
  - destruct Hr1 as [Hid1 Hty1]; destruct Hr2 as [Hid2 Hty2].
    apply cons_inj_tl in Heq; rewrite <- !app_assoc in Heq.
    destruct (enc_le32_prefix_free _ _ _ _ Hid1 Hid2 Heq) as [-> Heq2].
    destruct (canon_type_prefix_free _ _ _ _ Hty1 Hty2 Heq2) as [-> ->].
    split; reflexivity.
  - destruct Hr1 as [Hc1 [Hl1 Ha1]]; destruct Hr2 as [Hc2 [Hl2 Ha2]].
    apply cons_inj_tl in Heq; rewrite <- !app_assoc in Heq.
    destruct (enc_le32_prefix_free _ _ _ _ Hc1 Hc2 Heq) as [-> Heq2].
    destruct (enc_le16_prefix_free _ _ _ _ Hl1 Hl2 Heq2) as [Hlen Heq3].
    apply Nat2N.inj in Hlen.
    destruct (flat_map_prefix_free HTy ty_in_range canon_type canon_type_prefix_free
                tys1 tys2 r1 r2 Hlen Ha1 Ha2 Heq3) as [-> ->].
    split; reflexivity.
  - destruct Hr1 as [Hf1 Hx1]; destruct Hr2 as [Hf2 Hx2].
    apply cons_inj_tl in Heq; rewrite <- !app_assoc in Heq.
    destruct (IHf f2 _ _ Hf1 Hf2 Heq) as [-> Heq2].
    destruct (IHx x2 _ _ Hx1 Hx2 Heq2) as [-> ->].
    split; reflexivity.
  - destruct Hr1 as [Hd1 Hb1]; destruct Hr2 as [Hd2 Hb2].
    apply cons_inj_tl in Heq; rewrite <- !app_assoc in Heq.
    destruct (canon_type_prefix_free _ _ _ _ Hd1 Hd2 Heq) as [-> Heq2].
    destruct (IHb b2 _ _ Hb1 Hb2 Heq2) as [-> ->].
    split; reflexivity.
Qed.

(** ** Entry Encoders and [encode_pkg] Injectivity (Lock 1 §5.7 Obligation (c2)) *)

Lemma enc_tyc_entry_prefix_free : forall e1 e2 r1 r2,
    tyc_entry_wf e1 -> tyc_entry_wf e2 ->
    enc_tyc_entry e1 ++ r1 = enc_tyc_entry e2 ++ r2 ->
    e1 = e2 /\ r1 = r2.
Proof.
  intros [c1 a1] [c2 a2] r1 r2 H1 H2 Heq.
  unfold enc_tyc_entry, tyc_entry_wf, MAX_TY_ARITY in *; cbn [fst snd] in *.
  destruct H1 as [_ [Hc1 Ha1]]; destruct H2 as [_ [Hc2 Ha2]].
  rewrite <- !app_assoc in Heq.
  destruct (enc_le32_prefix_free _ _ _ _ Hc1 Hc2 Heq) as [-> Heq2].
  destruct (enc_le16_prefix_free (N.of_nat a1) (N.of_nat a2) _ _ ltac:(unfold POW2_16; lia) ltac:(unfold POW2_16; lia) Heq2) as [Ha ->].
  apply Nat2N.inj in Ha; subst; split; reflexivity.
Qed.

Lemma enc_const_entry_prefix_free : forall sig1 sig2 e1 e2 r1 r2,
    const_entry_wf sig1 e1 -> const_entry_wf sig2 e2 ->
    enc_const_entry e1 ++ r1 = enc_const_entry e2 ++ r2 ->
    e1 = e2 /\ r1 = r2.
Proof.
  intros sig1 sig2 [c1 [a1 ty1]] [c2 [a2 ty2]] r1 r2 H1 H2 Heq.
  unfold enc_const_entry, const_entry_wf, MAX_TY_ARITY in *; cbn [fst snd] in *.
  destruct H1 as [_ [Hc1 [Ha1 [_ [Hr1 _]]]]].
  destruct H2 as [_ [Hc2 [Ha2 [_ [Hr2 _]]]]].
  rewrite <- !app_assoc in Heq.
  destruct (enc_le32_prefix_free _ _ _ _ Hc1 Hc2 Heq) as [-> Heq2].
  destruct (enc_le16_prefix_free (N.of_nat a1) (N.of_nat a2) _ _ ltac:(unfold POW2_16; lia) ltac:(unfold POW2_16; lia) Heq2) as [Ha Heq3].
  apply Nat2N.inj in Ha; subst.
  destruct (canon_type_prefix_free _ _ _ _ Hr1 Hr2 Heq3) as [-> ->].
  split; reflexivity.
Qed.

Lemma enc_const_list_prefix_free : forall sig1 sig2 l1 l2 r1 r2,
    length l1 = length l2 ->
    Forall (const_entry_wf sig1) l1 ->
    Forall (const_entry_wf sig2) l2 ->
    flat_map enc_const_entry l1 ++ r1 = flat_map enc_const_entry l2 ++ r2 ->
    l1 = l2 /\ r1 = r2.
Proof.
  intros sig1 sig2 l1.
  induction l1 as [| e1 t1 IH]; intros [| e2 t2] r1 r2 Hlen H1 H2 Heq;
    cbn [flat_map length app] in *; try discriminate.
  - split; [reflexivity | exact Heq].
  - inversion Hlen as [Hlen'].
    inversion H1 as [| ? ? He1 Ht1]; subst.
    inversion H2 as [| ? ? He2 Ht2]; subst.
    rewrite <- !app_assoc in Heq.
    destruct (enc_const_entry_prefix_free sig1 sig2 e1 e2 _ _ He1 He2 Heq) as [-> Heq2].
    destruct (IH t2 r1 r2 Hlen' Ht1 Ht2 Heq2) as [-> ->].
    split; reflexivity.
Qed.

Theorem encode_pkg_prefix_free : forall sig1 ctx1 c1 sig2 ctx2 c2 r1 r2,
    pkg_wf sig1 ctx1 c1 ->
    pkg_wf sig2 ctx2 c2 ->
    encode_pkg sig1 ctx1 c1 ++ r1 = encode_pkg sig2 ctx2 c2 ++ r2 ->
    sig1 = sig2 /\ ctx1 = ctx2 /\ c1 = c2 /\ r1 = r2.
Proof.
  intros [tycs1 consts1] ctx1 c1 [tycs2 consts2] ctx2 c2 r1 r2 Hwf1 Hwf2 Heq.
  destruct Hwf1 as [[Htlen1 [Hclen1 [_ [_ [Htyc1 Hconst1]]]]] [Hctxlen1 [Hctxr1 Hcr1]]].
  destruct Hwf2 as [[Htlen2 [Hclen2 [_ [_ [Htyc2 Hconst2]]]]] [Hctxlen2 [Hctxr2 Hcr2]]].
  unfold encode_pkg in Heq; cbn [sig_tycs sig_consts] in *.
  rewrite <- !app_assoc in Heq.
  destruct (enc_le32_prefix_free _ _ _ _ Htlen1 Htlen2 Heq) as [Htl Heq2].
  apply Nat2N.inj in Htl.
  destruct (flat_map_prefix_free (N * nat) tyc_entry_wf enc_tyc_entry enc_tyc_entry_prefix_free
              tycs1 tycs2 _ _ Htl Htyc1 Htyc2 Heq2) as [-> Heq3].
  destruct (enc_le32_prefix_free _ _ _ _ Hclen1 Hclen2 Heq3) as [Hcl Heq4].
  apply Nat2N.inj in Hcl.
  destruct (enc_const_list_prefix_free _ _ consts1 consts2 _ _ Hcl Hconst1 Hconst2 Heq4) as [-> Heq5].
  destruct (enc_le32_prefix_free _ _ _ _ Hctxlen1 Hctxlen2 Heq5) as [Hctxl Heq6].
  apply Nat2N.inj in Hctxl.
  destruct (flat_map_prefix_free HTm tm_in_range canon_term canon_term_prefix_free
              ctx1 ctx2 _ _ Hctxl Hctxr1 Hctxr2 Heq6) as [-> Heq7].
  destruct (canon_term_prefix_free _ _ _ _ Hcr1 Hcr2 Heq7) as [-> ->].
  repeat split; reflexivity.
Qed.

(** ** Obligation (c2): Exact Injectivity of [encode_pkg] *)

Theorem encode_pkg_injective : forall sig1 ctx1 c1 sig2 ctx2 c2,
    pkg_wf sig1 ctx1 c1 ->
    pkg_wf sig2 ctx2 c2 ->
    encode_pkg sig1 ctx1 c1 = encode_pkg sig2 ctx2 c2 ->
    sig1 = sig2 /\ ctx1 = ctx2 /\ c1 = c2.
Proof.
  intros sig1 ctx1 c1 sig2 ctx2 c2 Hwf1 Hwf2 Heq.
  assert (Heq' : encode_pkg sig1 ctx1 c1 ++ [] = encode_pkg sig2 ctx2 c2 ++ [])
    by (rewrite !app_nil_r; exact Heq).
  destruct (encode_pkg_prefix_free _ _ _ _ _ _ [] [] Hwf1 Hwf2 Heq') as [-> [-> [-> _]]].
  repeat split; reflexivity.
Qed.

(** ** Concrete Wire-Format Conformance Spot-Checks (Lock 1 §3.2, §4.3) *)

Example canon_type_bool_exact :
  canon_type HTyBool = [Byte.x01; Byte.x00; Byte.x00; Byte.x00; Byte.x00; Byte.x00; Byte.x00].
Proof. reflexivity. Qed.

Example canon_type_var_0x0102 :
  canon_type (HTyVar 258) = [Byte.x00; Byte.x02; Byte.x01].
Proof. reflexivity. Qed.

Example canon_term_bvar_bool :
  canon_term (HTmBVar 0 HTyBool) =
  [Byte.x10; Byte.x00; Byte.x00; Byte.x00; Byte.x00;
   Byte.x01; Byte.x00; Byte.x00; Byte.x00; Byte.x00; Byte.x00; Byte.x00].
Proof. reflexivity. Qed.

Example canon_term_fvar_bool :
  canon_term (HTmFVar 1%N HTyBool) =
  [Byte.x11; Byte.x01; Byte.x00; Byte.x00; Byte.x00;
   Byte.x01; Byte.x00; Byte.x00; Byte.x00; Byte.x00; Byte.x00; Byte.x00].
Proof. reflexivity. Qed.

Example encode_pkg_sample_exact :
  let sig := mkSig [(3%N, 1)] [(2%N, (1, HTyApp 3%N [HTyVar 0]))] in
  let claim := HTmFVar 0%N HTyBool in
  encode_pkg sig [] claim =
  [ (* n_tyc = 1 *)
    Byte.x01; Byte.x00; Byte.x00; Byte.x00;
    (* tyc[0]: ext=3, ar=1 *)
    Byte.x03; Byte.x00; Byte.x00; Byte.x00; Byte.x01; Byte.x00;
    (* n_const = 1 *)
    Byte.x01; Byte.x00; Byte.x00; Byte.x00;
    (* const[0]: ext=2, ar=1, ty=TY_APP(3, 1, [TY_VAR(0)]) *)
    Byte.x02; Byte.x00; Byte.x00; Byte.x00; Byte.x01; Byte.x00;
    Byte.x01; Byte.x03; Byte.x00; Byte.x00; Byte.x00; Byte.x01; Byte.x00;
    Byte.x00; Byte.x00; Byte.x00;
    (* n_ctx = 0 *)
    Byte.x00; Byte.x00; Byte.x00; Byte.x00;
    (* claim: FVAR(0, TY_APP(0, 0, [])) *)
    Byte.x11; Byte.x00; Byte.x00; Byte.x00; Byte.x00;
    Byte.x01; Byte.x00; Byte.x00; Byte.x00; Byte.x00; Byte.x00; Byte.x00 ].
Proof. reflexivity. Qed.
