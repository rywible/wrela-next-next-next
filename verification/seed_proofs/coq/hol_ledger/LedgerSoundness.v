(* ========================================================================== *)
(* Wrela Stage 4 PR-51 Shard 7: Ledger Transactional Commit/Rollback, Replay, *)
(* All 4 §4.6 Collision Guards, and End-to-End Trace Soundness                *)
(* (core/seed/ledger.c, ABI §§4.1-4.6, 5.7 (d))                               *)
(*                                                                            *)
(* Zero local axioms: uses only standard Coq (`ClassicalEpsilon`,             *)
(* `FunctionalExtensionality`) and `ProofIrrelevance`.                        *)
(* ========================================================================== *)

From Coq Require Import Bool List Arith ZArith Lia PeanoNat.
From WrelaHolLedger Require Import HolModel HolSoundness.

Import ListNotations.
Open Scope Z_scope.

(* -------------------------------------------------------------------------- *)
(* 1. Interleaved .holb Proof Execution & apply_kind (ledger.c:104-127)       *)
(* -------------------------------------------------------------------------- *)

Definition reset_steps (st : KernelState) : KernelState := {|
  ks_ctors     := ks_ctors st;
  ks_consts    := ks_consts st;
  ks_thms      := ks_thms st;
  ks_checkers  := ks_checkers st;
  ks_steps     := nil;
  ks_tip       := ks_tip st;
  ks_n_entries := ks_n_entries st
|}.

Lemma reset_steps_preserves_invariant :
  forall HO VO st M,
    KernelInvariant HO VO st M ->
    KernelInvariant HO VO (reset_steps st) M /\ state_prefix st (reset_steps st).
Proof.
  intros HO VO st M (Hwf & Hext & Hthms & _ & Hchks).
  split.
  - split_inv; simpl; auto.
  - split_pref; simpl; try (exists nil; rewrite app_nil_r; reflexivity); reflexivity.
Qed.

Fixpoint exec_holb_ops (HO : HashOracle) (st : KernelState) (ops : list HolOp)
    : Z * KernelState :=
  match ops with
  | nil => (OK, st)
  | op :: rest =>
      if Z.ltb MAX_PROOF_OPS (Z.of_nat (length (ks_steps st))) then (ERR_LIMIT, st)
      else match hol_exec_op HO st op with
           | (rc, st1) =>
               if Z.eqb rc OK then exec_holb_ops HO st1 rest
               else (rc, st1)
           end
  end.

Lemma exec_holb_ops_preserves_invariant :
  forall HO VO ops st M rc st',
    KernelInvariant HO VO st M ->
    exec_holb_ops HO st ops = (rc, st') ->
    exists (M' : HolModel (ks_sig st')),
      model_extends M' M /\
      KernelInvariant HO VO st' M' /\
      state_prefix st st'.
Proof.
  intros HO VO ops. induction ops as [| op rest IH]; intros st M rc st' Hinv Hexec; simpl in Hexec.
  - inversion Hexec; subst. exists M; split; [apply model_extends_refl | split; [exact Hinv | apply state_prefix_refl]].
  - destruct (Z.ltb MAX_PROOF_OPS (Z.of_nat (length (ks_steps st)))) eqn:Elim.
    + inversion Hexec; subst. exists M; split; [apply model_extends_refl | split; [exact Hinv | apply state_prefix_refl]].
    + destruct (hol_exec_op HO st op) as [rc1 st1] eqn:Hop.
      pose proof (hol_exec_op_preserves_invariant HO VO st M op rc1 st1 Hinv Hop)
        as [M1 [HM1_ext [Hinv1 Hpref1]]].
      destruct (Z.eqb rc1 OK) eqn:Erc1.
      * pose proof (IH st1 M1 rc st' Hinv1 Hexec) as [M2 [HM2_ext [Hinv2 Hpref2]]].
        exists M2; split; [eapply model_extends_trans; eauto | split; [exact Hinv2 | eapply state_prefix_trans; eauto]].
      * inversion Hexec; subst.
        exists M1; split; [exact HM1_ext | split; [exact Hinv1 | exact Hpref1]].
Qed.

(* Decoded transaction payloads for the 3 kernel record kinds (ABI §4.2) *)
Inductive BlobPayload : Type :=
| PayloadHolb (ops : list HolOp) (raw_bytes : list Z)
| PayloadReg  (code : list Z) (ni : nat) (sthm : Digest128)
              (wf : Z) (wu : list Digest128) (wcl : HTm) (wpkg : ClaimPkg) (wc : list Z)
              (raw_bytes : list Z)
| PayloadChk  (ch : Digest128) (fuel : Z) (used : list Digest128)
              (claim : HTm) (pkg : ClaimPkg) (cert : list Z)
              (raw_bytes : list Z).

Definition payload_bytes (p : BlobPayload) : list Z :=
  match p with
  | PayloadHolb _ b => b
  | PayloadReg _ _ _ _ _ _ _ _ b => b
  | PayloadChk _ _ _ _ _ _ b => b
  end.

(* Side condition ensuring PayloadChk's encoded package matches kernel state *)
Definition payload_pkg_ok (st : KernelState) (p : BlobPayload) : Prop :=
  match p with
  | PayloadChk _ _ used claim pkg _ _ =>
      forall ctx, resolve_used_thms st used = Some ctx -> pkg_matches_state st ctx claim pkg
  | _ => True
  end.

(* Exact mirror of ledger.c:104-127 apply_kind() *)
Definition apply_kind (HO : HashOracle) (VO : VmOracle) (st : KernelState)
    (kind : Z) (payload : BlobPayload) : Z * KernelState * Digest128 :=
  if Z.ltb MAX_HOLB_BYTES (Z.of_nat (length (payload_bytes payload))) then
    (ERR_LIMIT, st, ZERO_DIGEST128)
  else match payload with
  | PayloadHolb ops _ =>
      if negb (Z.eqb kind 1) then (ERR_DECODE, st, ZERO_DIGEST128) else
      let st0 := reset_steps st in
      match exec_holb_ops HO st0 ops with
      | (rc, st1) =>
          if negb (Z.eqb rc OK) then (rc, st1, ZERO_DIGEST128)
          else match rev (ks_steps st1) with
               | nil => (ERR_DECODE, st1, ZERO_DIGEST128)
               | last :: _ =>
                   match st_hyps last with
                   | nil =>
                       if axioms_allowed (st_axioms last) then
                         match hol_insert_thm HO st1 (st_concl last) (st_axioms last) with
                         | (rc2, st2, d, _) => (rc2, st2, d)
                         end
                       else (ERR_AXIOM, st1, ZERO_DIGEST128)
                   | _ :: _ => (ERR_RULE, st1, ZERO_DIGEST128)
                   end
               end
      end
  | PayloadReg code ni sthm wf wu wcl wpkg wc _ =>
      if negb (Z.eqb kind 2) then (ERR_DECODE, st, ZERO_DIGEST128) else
      hol_reg_chk_body HO VO st code ni sthm wf wu wcl wpkg wc
  | PayloadChk ch fuel used claim pkg cert _ =>
      if negb (Z.eqb kind 3) then (ERR_DECODE, st, ZERO_DIGEST128) else
      hol_admit_chk_body HO VO st ch fuel used claim pkg cert
  end.

Lemma apply_kind_preserves_invariant :
  forall HO VO st M kind payload rc st' d_out,
    PinnedReflectSpec HO VO ->
    KernelInvariant HO VO st M ->
    payload_pkg_ok st payload ->
    apply_kind HO VO st kind payload = (rc, st', d_out) ->
    exists (M' : HolModel (ks_sig st')),
      model_extends M' M /\
      KernelInvariant HO VO st' M' /\
      state_prefix st st'.
Proof.
  intros HO VO st M kind payload rc st' d_out Hpin Hinv Hpkg Happ.
  unfold apply_kind in Happ.
  destruct (Z.ltb MAX_HOLB_BYTES (Z.of_nat (length (payload_bytes payload)))) eqn:Elim.
  - inversion Happ; subst. exists M; split; [apply model_extends_refl | split; [exact Hinv | apply state_prefix_refl]].
  - destruct payload.
    + (* PayloadHolb *)
      destruct (negb (Z.eqb kind 1)) eqn:Ek; [inversion Happ; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv | apply state_prefix_refl]] |].
      pose proof (reset_steps_preserves_invariant HO VO st M Hinv) as [Hinv0 Hpref0].
        destruct (exec_holb_ops HO (reset_steps st) ops) as [rc1 st1] eqn:Hops.
        pose proof (exec_holb_ops_preserves_invariant HO VO ops (reset_steps st) M rc1 st1 Hinv0 Hops)
          as [M1 [HM1_ext [Hinv1 Hpref1]]].
        assert (Hpref01 : state_prefix st st1) by (eapply state_prefix_trans; [exact Hpref0 | exact Hpref1]).
        destruct (negb (Z.eqb rc1 OK)) eqn:Erc1.
        -- inversion Happ; subst. exists M1; split; [exact HM1_ext | split; [exact Hinv1 | exact Hpref01]].
        -- destruct (rev (ks_steps st1)) as [| last rest] eqn:Erev.
           ++ inversion Happ; subst. exists M1; split; [exact HM1_ext | split; [exact Hinv1 | exact Hpref01]].
           ++ destruct (st_hyps last) eqn:Ehyps;
                [| inversion Happ; subst; exists M1; split; [exact HM1_ext | split; [exact Hinv1 | exact Hpref01]]].
              destruct (axioms_allowed (st_axioms last)) eqn:Eax;
                [| inversion Happ; subst; exists M1; split; [exact HM1_ext | split; [exact Hinv1 | exact Hpref01]]].
              assert (Hin_last : In last (ks_steps st1)).
              { apply (proj2 (in_rev (ks_steps st1) last)). rewrite Erev. left; reflexivity. }
              destruct Hinv1 as (Hwf1 & Hext1 & Hthms1 & Hsteps1 & Hchks1).
              assert (Hinv1_full : KernelInvariant HO VO st1 M1) by (split_inv; auto).
              rewrite Forall_forall in Hsteps1.
              pose proof (Hsteps1 last Hin_last) as (_ & Hcl_ty & Hcl_bv & _ & Hent).
              rewrite Ehyps in Hent.
              apply (proj1 (entails_nil_holds M1 _)) in Hent.
              destruct (hol_insert_thm HO st1 (st_concl last) (st_axioms last))
                as [[[rc2 st2] d2] idx2] eqn:Hins.
              inversion Happ; subst rc st' d_out.
              pose proof (hol_insert_thm_preserves_invariant HO VO st1 M1 (st_concl last) (st_axioms last)
                            rc2 st2 d2 idx2 Hinv1_full Hcl_ty Hcl_bv Eax Hent Hins)
                as [Esig2 [Hinv2 Hpref2]].
              exists (eq_rect_r HolModel M1 Esig2).
              split; [apply eq_rect_r_model_extends; exact HM1_ext |].
              split; [exact Hinv2 | eapply state_prefix_trans; eauto].
    + (* PayloadReg *)
      destruct (negb (Z.eqb kind 2)) eqn:Ek; [inversion Happ; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv | apply state_prefix_refl]] |].
      pose proof (hol_reg_chk_body_preserves_invariant HO VO st M code ni sthm wf wu wcl wpkg wc
                      rc st' d_out Hpin Hinv Happ) as [Esig [Hinv' Hpref']].
        exists (eq_rect_r HolModel M Esig).
        split; [apply eq_rect_r_model_extends, model_extends_refl | split; auto].
    + (* PayloadChk *)
      destruct (negb (Z.eqb kind 3)) eqn:Ek; [inversion Happ; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv | apply state_prefix_refl]] |].
      simpl in Hpkg.
        pose proof (hol_admit_chk_body_preserves_invariant HO VO st M ch fuel used claim pkg cert
                      rc st' d_out Hinv Hpkg Happ) as [Esig [Hinv' Hpref']].
        exists (eq_rect_r HolModel M Esig).
        split; [apply eq_rect_r_model_extends, model_extends_refl | split; auto].
Qed.

(* Unconditional version for kind = 1 (.holb) — does NOT require PinnedReflectSpec! *)
Lemma apply_kind_holb_unconditional :
  forall HO VO st M ops raw rc st' d_out,
    KernelInvariant HO VO st M ->
    apply_kind HO VO st 1 (PayloadHolb ops raw) = (rc, st', d_out) ->
    exists (M' : HolModel (ks_sig st')),
      model_extends M' M /\
      KernelInvariant HO VO st' M' /\
      state_prefix st st'.
Proof.
  intros HO VO st M ops raw rc st' d_out Hinv Happ.
  unfold apply_kind in Happ; cbn [payload_bytes negb Z.eqb] in Happ.
  destruct (Z.ltb MAX_HOLB_BYTES (Z.of_nat (length raw))) eqn:Elim.
  - inversion Happ; subst. exists M; split; [apply model_extends_refl | split; [exact Hinv | apply state_prefix_refl]].
  - pose proof (reset_steps_preserves_invariant HO VO st M Hinv) as [Hinv0 Hpref0].
    destruct (exec_holb_ops HO (reset_steps st) ops) as [rc1 st1] eqn:Hops.
    pose proof (exec_holb_ops_preserves_invariant HO VO ops (reset_steps st) M rc1 st1 Hinv0 Hops)
      as [M1 [HM1_ext [Hinv1 Hpref1]]].
    assert (Hpref01 : state_prefix st st1) by (eapply state_prefix_trans; [exact Hpref0 | exact Hpref1]).
    destruct (negb (Z.eqb rc1 OK)) eqn:Erc1.
    + inversion Happ; subst. exists M1; split; [exact HM1_ext | split; [exact Hinv1 | exact Hpref01]].
    + destruct (rev (ks_steps st1)) as [| last rest] eqn:Erev.
      * inversion Happ; subst. exists M1; split; [exact HM1_ext | split; [exact Hinv1 | exact Hpref01]].
      * destruct (st_hyps last) eqn:Ehyps;
          [| inversion Happ; subst; exists M1; split; [exact HM1_ext | split; [exact Hinv1 | exact Hpref01]]].
        destruct (axioms_allowed (st_axioms last)) eqn:Eax;
          [| inversion Happ; subst; exists M1; split; [exact HM1_ext | split; [exact Hinv1 | exact Hpref01]]].
        assert (Hin_last : In last (ks_steps st1)).
        { apply (proj2 (in_rev (ks_steps st1) last)). rewrite Erev. left; reflexivity. }
        destruct Hinv1 as (Hwf1 & Hext1 & Hthms1 & Hsteps1 & Hchks1).
        assert (Hinv1_full : KernelInvariant HO VO st1 M1) by (split_inv; auto).
        rewrite Forall_forall in Hsteps1.
        pose proof (Hsteps1 last Hin_last) as (_ & Hcl_ty & Hcl_bv & _ & Hent).
        rewrite Ehyps in Hent.
        apply (proj1 (entails_nil_holds M1 _)) in Hent.
        destruct (hol_insert_thm HO st1 (st_concl last) (st_axioms last))
          as [[[rc2 st2] d2] idx2] eqn:Hins.
        inversion Happ; subst rc st' d_out.
        pose proof (hol_insert_thm_preserves_invariant HO VO st1 M1 (st_concl last) (st_axioms last)
                      rc2 st2 d2 idx2 Hinv1_full Hcl_ty Hcl_bv Eax Hent Hins)
          as [Esig2 [Hinv2 Hpref2]].
        exists (eq_rect_r HolModel M1 Esig2).
        split; [apply eq_rect_r_model_extends; exact HM1_ext |].
        split; [exact Hinv2 | eapply state_prefix_trans; eauto].
Qed.

(* -------------------------------------------------------------------------- *)
(* 2. 272-byte "LDG2" Records, commit_tx, core_c_admit, register, replay      *)
(*    (core/seed/ledger.c:128-146)                                            *)
(* -------------------------------------------------------------------------- *)

Definition MAGIC_LDG2 : list Z := [76; 68; 71; 50]. (* "LDG2" *)

Record LedgerRecord : Type := mkLedgerRecord {
  lr_magic     : list Z;      (* 4 bytes: "LDG2" *)
  lr_seq       : nat;         (* 8 bytes: little-endian u64 *)
  lr_kind      : Z;           (* 1 byte: 1=HOLB, 2=REG, 3=CHK *)
  lr_reserved  : list Z;      (* 3 bytes: [0; 0; 0] *)
  lr_blob_hash : Digest128;   (* 128 bytes *)
  lr_res_hash  : Digest128    (* 128 bytes *)
}.

Definition le64_bytes (n : Z) : list Z :=
  le32_bytes (Z.land n 4294967295) ++ le32_bytes (Z.shiftr n 32).

Definition encode_ledger_record (r : LedgerRecord) : list Z :=
  lr_magic r ++
  le64_bytes (Z.of_nat (lr_seq r)) ++
  [lr_kind r] ++
  lr_reserved r ++
  lr_blob_hash r ++
  lr_res_hash r.

Lemma encode_ledger_record_length : forall r,
  length (lr_magic r) = 4%nat ->
  length (lr_reserved r) = 3%nat ->
  length (lr_blob_hash r) = 128%nat ->
  length (lr_res_hash r) = 128%nat ->
  length (encode_ledger_record r) = 272%nat.
Proof.
  intros r Hm Hr Hb Hres. unfold encode_ledger_record, le64_bytes, le32_bytes.
  rewrite !length_app. simpl. rewrite Hm, Hr, Hb, Hres. reflexivity.
Qed.

Definition advance_tip (HO : HashOracle) (st : KernelState) (r : LedgerRecord) : KernelState := {|
  ks_ctors     := ks_ctors st;
  ks_consts    := ks_consts st;
  ks_thms      := ks_thms st;
  ks_checkers  := ks_checkers st;
  ks_steps     := ks_steps st;
  ks_tip       := HO.(ho_ledger) (ks_tip st) (encode_ledger_record r);
  ks_n_entries := S (ks_n_entries st)
|}.

Lemma advance_tip_preserves_invariant :
  forall HO VO st M r,
    KernelInvariant HO VO st M ->
    KernelInvariant HO VO (advance_tip HO st r) M.
Proof.
  intros HO VO st M r (Hwf & Hext & Hthms & Hsteps & Hchks).
  split_inv; simpl; auto.
Qed.

Definition commit_tx (HO : HashOracle) (VO : VmOracle) (st : KernelState)
    (kind : Z) (payload : BlobPayload) : Z * KernelState * Digest128 * option LedgerRecord :=
  let mk := hol_mark st in
  match apply_kind HO VO st kind payload with
  | (rc, st1, res) =>
      if negb (Z.eqb rc OK) then (rc, hol_rollback st1 mk, ZERO_DIGEST128, None)
      else
        let rec := mkLedgerRecord MAGIC_LDG2 (ks_n_entries st1) kind [0; 0; 0]
                     (HO.(ho_blob) kind (payload_bytes payload)) res in
        (OK, advance_tip HO st1 rec, res, Some rec)
  end.

Definition core_c_admit (HO : HashOracle) (VO : VmOracle) (st : KernelState)
    (kind : Z) (payload : BlobPayload) : Z * KernelState * Digest128 * option LedgerRecord :=
  if Z.eqb kind 1 || Z.eqb kind 3 then commit_tx HO VO st kind payload
  else (ERR_DECODE, st, ZERO_DIGEST128, None).

Definition core_c_register_checker (HO : HashOracle) (VO : VmOracle) (st : KernelState)
    (payload : BlobPayload) : Z * KernelState * Digest128 * option LedgerRecord :=
  commit_tx HO VO st 2 payload.

Definition core_c_replay (HO : HashOracle) (VO : VmOracle) (st : KernelState)
    (rec : LedgerRecord) (payload : BlobPayload) : Z * KernelState :=
  let kind := lr_kind rec in
  if negb (Zlist_eqb (lr_magic rec) MAGIC_LDG2) ||
     negb (Zlist_eqb (lr_reserved rec) [0; 0; 0]) ||
     Z.ltb kind 1 || Z.ltb 3 kind ||
     negb (Nat.eqb (lr_seq rec) (ks_n_entries st))
  then (ERR_LEDGER, st)
  else if Z.ltb MAX_HOLB_BYTES (Z.of_nat (length (payload_bytes payload)))
  then (ERR_LIMIT, st)
  else if negb (Zlist_eqb (HO.(ho_blob) kind (payload_bytes payload)) (lr_blob_hash rec))
  then (ERR_LEDGER, st)
  else
    let mk := hol_mark st in
    match apply_kind HO VO st kind payload with
    | (rc, st1, res) =>
        if negb (Z.eqb rc OK) then (rc, hol_rollback st1 mk)
        else if negb (Zlist_eqb res (lr_res_hash rec)) then (ERR_LEDGER, hol_rollback st1 mk)
        else (OK, advance_tip HO st1 rec)
    end.

(* Exact transactional rollback theorem for commit_tx (ledger.c:130-133) *)
Theorem commit_tx_rollback_exact :
  forall HO VO st M kind payload rc st' d rec_opt,
    PinnedReflectSpec HO VO ->
    KernelInvariant HO VO st M ->
    payload_pkg_ok st payload ->
    commit_tx HO VO st kind payload = (rc, st', d, rec_opt) ->
    rc <> OK ->
    ks_ctors st' = ks_ctors st /\
    ks_consts st' = ks_consts st /\
    ks_thms st' = ks_thms st /\
    ks_checkers st' = ks_checkers st /\
    ks_tip st' = ks_tip st /\
    ks_n_entries st' = ks_n_entries st /\
    rec_opt = None.
Proof.
  intros HO VO st M kind payload rc st' d rec_opt Hpin Hinv Hpkg Htx Hne.
  unfold commit_tx in Htx.
  destruct (apply_kind HO VO st kind payload) as [[rc1 st1] res] eqn:Happ.
  pose proof (apply_kind_preserves_invariant HO VO st M kind payload rc1 st1 res Hpin Hinv Hpkg Happ)
    as [_ [_ [_ Hpref]]].
  destruct (negb (Z.eqb rc1 OK)) eqn:Erc.
  - inversion Htx; subst.
    pose proof (hol_rollback_exact st st1 Hpref) as (H1 & H2 & H3 & H4 & H5 & H6).
    repeat split; auto.
  - inversion Htx; subst. contradiction.
Qed.

(* commit_tx preserves KernelInvariant on BOTH success and rolled-back failure! *)
Theorem commit_tx_preserves_invariant :
  forall HO VO st M kind payload rc st' d rec_opt,
    PinnedReflectSpec HO VO ->
    KernelInvariant HO VO st M ->
    payload_pkg_ok st payload ->
    commit_tx HO VO st kind payload = (rc, st', d, rec_opt) ->
    exists (M' : HolModel (ks_sig st')),
      model_extends M' M /\
      KernelInvariant HO VO st' M'.
Proof.
  intros HO VO st M kind payload rc st' d rec_opt Hpin Hinv Hpkg Htx.
  unfold commit_tx in Htx.
  destruct (apply_kind HO VO st kind payload) as [[rc1 st1] res] eqn:Happ.
  pose proof (apply_kind_preserves_invariant HO VO st M kind payload rc1 st1 res Hpin Hinv Hpkg Happ)
    as [M1 [HM1_ext [Hinv1 Hpref1]]].
  destruct (negb (Z.eqb rc1 OK)) eqn:Erc.
  - inversion Htx; subst.
    pose proof (hol_rollback_preserves_invariant HO VO st st1 M Hinv Hpref1) as [Erb Hinv_rb].
    exists (eq_rect_r HolModel M Erb).
    split; [apply eq_rect_r_model_extends, model_extends_refl | exact Hinv_rb].
  - inversion Htx; subst.
    exists M1; split; [exact HM1_ext | apply advance_tip_preserves_invariant; exact Hinv1].
Qed.

Theorem core_c_admit_preserves_invariant :
  forall HO VO st M kind payload rc st' d rec_opt,
    PinnedReflectSpec HO VO ->
    KernelInvariant HO VO st M ->
    payload_pkg_ok st payload ->
    core_c_admit HO VO st kind payload = (rc, st', d, rec_opt) ->
    exists (M' : HolModel (ks_sig st')),
      model_extends M' M /\
      KernelInvariant HO VO st' M'.
Proof.
  intros HO VO st M kind payload rc st' d rec_opt Hpin Hinv Hpkg Hadm.
  unfold core_c_admit in Hadm.
  destruct (Z.eqb kind 1 || Z.eqb kind 3).
  - eapply commit_tx_preserves_invariant; eauto.
  - inversion Hadm; subst. exists M; split; [apply model_extends_refl | exact Hinv].
Qed.

Theorem core_c_register_checker_preserves_invariant :
  forall HO VO st M payload rc st' d rec_opt,
    PinnedReflectSpec HO VO ->
    KernelInvariant HO VO st M ->
    payload_pkg_ok st payload ->
    core_c_register_checker HO VO st payload = (rc, st', d, rec_opt) ->
    exists (M' : HolModel (ks_sig st')),
      model_extends M' M /\
      KernelInvariant HO VO st' M'.
Proof.
  intros HO VO st M payload rc st' d rec_opt Hpin Hinv Hpkg Hreg.
  eapply commit_tx_preserves_invariant; eauto.
Qed.

Theorem core_c_replay_preserves_invariant :
  forall HO VO st M rec payload rc st',
    PinnedReflectSpec HO VO ->
    KernelInvariant HO VO st M ->
    payload_pkg_ok st payload ->
    core_c_replay HO VO st rec payload = (rc, st') ->
    exists (M' : HolModel (ks_sig st')),
      model_extends M' M /\
      KernelInvariant HO VO st' M'.
Proof.
  intros HO VO st M rec payload rc st' Hpin Hinv Hpkg Hrep.
  unfold core_c_replay in Hrep.
  destruct (negb (Zlist_eqb (lr_magic rec) MAGIC_LDG2) ||
            negb (Zlist_eqb (lr_reserved rec) [0; 0; 0]) ||
            Z.ltb (lr_kind rec) 1 || Z.ltb 3 (lr_kind rec) ||
            negb (Nat.eqb (lr_seq rec) (ks_n_entries st)));
    [inversion Hrep; subst; exists M; split; [apply model_extends_refl | exact Hinv] |].
  destruct (Z.ltb MAX_HOLB_BYTES (Z.of_nat (length (payload_bytes payload))));
    [inversion Hrep; subst; exists M; split; [apply model_extends_refl | exact Hinv] |].
  destruct (negb (Zlist_eqb (ho_blob HO (lr_kind rec) (payload_bytes payload)) (lr_blob_hash rec)));
    [inversion Hrep; subst; exists M; split; [apply model_extends_refl | exact Hinv] |].
  destruct (apply_kind HO VO st (lr_kind rec) payload) as [[rc1 st1] res] eqn:Happ.
  pose proof (apply_kind_preserves_invariant HO VO st M (lr_kind rec) payload rc1 st1 res Hpin Hinv Hpkg Happ)
    as [M1 [HM1_ext [Hinv1 Hpref1]]].
  destruct (negb (Z.eqb rc1 OK)).
  - inversion Hrep; subst.
    pose proof (hol_rollback_preserves_invariant HO VO st st1 M Hinv Hpref1) as [Erb Hinv_rb].
    exists (eq_rect_r HolModel M Erb).
    split; [apply eq_rect_r_model_extends, model_extends_refl | exact Hinv_rb].
  - destruct (negb (Zlist_eqb res (lr_res_hash rec))).
    + inversion Hrep; subst.
      pose proof (hol_rollback_preserves_invariant HO VO st st1 M Hinv Hpref1) as [Erb Hinv_rb].
      exists (eq_rect_r HolModel M Erb).
      split; [apply eq_rect_r_model_extends, model_extends_refl | exact Hinv_rb].
    + inversion Hrep; subst.
      exists M1; split; [exact HM1_ext | apply advance_tip_preserves_invariant; exact Hinv1].
Qed.

(* §4.6 Collision Guard #3: Ledger replay digest mismatch ALWAYS rolls back & returns ERR_LEDGER! *)
Theorem core_c_replay_collision_guard :
  forall HO VO st M rec payload st1 res,
    PinnedReflectSpec HO VO ->
    KernelInvariant HO VO st M ->
    payload_pkg_ok st payload ->
    lr_magic rec = MAGIC_LDG2 ->
    lr_reserved rec = [0; 0; 0] ->
    1 <= lr_kind rec <= 3 ->
    lr_seq rec = ks_n_entries st ->
    Z.of_nat (length (payload_bytes payload)) <= MAX_HOLB_BYTES ->
    HO.(ho_blob) (lr_kind rec) (payload_bytes payload) = lr_blob_hash rec ->
    apply_kind HO VO st (lr_kind rec) payload = (OK, st1, res) ->
    res <> lr_res_hash rec ->
    exists st',
      core_c_replay HO VO st rec payload = (ERR_LEDGER, st') /\
      ks_ctors st' = ks_ctors st /\
      ks_consts st' = ks_consts st /\
      ks_thms st' = ks_thms st /\
      ks_checkers st' = ks_checkers st /\
      ks_tip st' = ks_tip st /\
      ks_n_entries st' = ks_n_entries st.
Proof.
  intros HO VO st M rec payload st1 res Hpin Hinv Hpkg
         Hmag Hresv Hk Hseq Hlen Hbh Happ Hne.
  pose proof (apply_kind_preserves_invariant HO VO st M (lr_kind rec) payload OK st1 res Hpin Hinv Hpkg Happ)
    as [_ [_ [_ Hpref]]].
  exists (hol_rollback st1 (hol_mark st)).
  split.
  - unfold core_c_replay.
    rewrite Hmag, Hresv, Hseq, Hbh.
    assert (Em : Zlist_eqb MAGIC_LDG2 MAGIC_LDG2 = true) by reflexivity.
    assert (Er : Zlist_eqb [0; 0; 0] [0; 0; 0] = true) by reflexivity.
    assert (Eb : Zlist_eqb (lr_blob_hash rec) (lr_blob_hash rec) = true)
      by (apply Zlist_eqb_eq; reflexivity).
    rewrite Em, Er, Nat.eqb_refl, Eb.
    destruct (Z.ltb (lr_kind rec) 1) eqn:Ek1; [apply Z.ltb_lt in Ek1; lia |].
    destruct (Z.ltb 3 (lr_kind rec)) eqn:Ek3; [apply Z.ltb_lt in Ek3; lia |].
    destruct (Z.ltb MAX_HOLB_BYTES (Z.of_nat (length (payload_bytes payload)))) eqn:El;
      [apply Z.ltb_lt in El; lia |].
    simpl. rewrite Happ. simpl.
    destruct (Zlist_eqb res (lr_res_hash rec)) eqn:Eres.
    + apply Zlist_eqb_eq in Eres; contradiction.
    + reflexivity.
  - pose proof (hol_rollback_exact st st1 Hpref) as (H1 & H2 & H3 & H4 & H5 & H6).
    repeat split; auto.
Qed.

(* -------------------------------------------------------------------------- *)
(* 3. Sharded CAS Collision Guard #4 (core/seed/main.c, ABI §4.6)             *)
(* -------------------------------------------------------------------------- *)

Definition CasStore : Type := list (Z * Digest128 * list Z).

Fixpoint cas_lookup (cas : CasStore) (kind : Z) (d : Digest128) : option (list Z) :=
  match cas with
  | nil => None
  | (k, dig, bytes) :: tl =>
      if Z.eqb k kind && Zlist_eqb dig d then Some bytes else cas_lookup tl kind d
  end.

Definition cas_put_checked (HO : HashOracle) (cas : CasStore) (kind : Z) (blob : list Z)
    : Z * CasStore * Digest128 :=
  let d := HO.(ho_blob) kind blob in
  match cas_lookup cas kind d with
  | Some existing =>
      if Zlist_eqb existing blob then (OK, cas, d)
      else (ERR_HASH_COLLISION, cas, ZERO_DIGEST128)
  | None => (OK, (kind, d, blob) :: cas, d)
  end.

Definition cas_read_checked (HO : HashOracle) (cas : CasStore) (kind : Z) (want : Digest128)
    : Z * option (list Z) :=
  match cas_lookup cas kind want with
  | None => (ERR_UNKNOWN, None)
  | Some blob =>
      if Zlist_eqb (HO.(ho_blob) kind blob) want then (OK, Some blob)
      else (ERR_HASH_COLLISION, None)
  end.

(* §4.6 Collision Guard #4a: CAS put rejects distinct blobs sharing a digest *)
Theorem cas_put_collision_guard :
  forall HO cas kind blob existing,
    cas_lookup cas kind (HO.(ho_blob) kind blob) = Some existing ->
    existing <> blob ->
    cas_put_checked HO cas kind blob = (ERR_HASH_COLLISION, cas, ZERO_DIGEST128).
Proof.
  intros HO cas kind blob existing Hlu Hne.
  unfold cas_put_checked. rewrite Hlu.
  destruct (Zlist_eqb existing blob) eqn:E.
  - apply Zlist_eqb_eq in E; contradiction.
  - reflexivity.
Qed.

(* §4.6 Collision Guard #4b: CAS read rejects corrupted blob failing re-hash check *)
Theorem cas_read_collision_guard :
  forall HO cas kind want blob,
    cas_lookup cas kind want = Some blob ->
    HO.(ho_blob) kind blob <> want ->
    cas_read_checked HO cas kind want = (ERR_HASH_COLLISION, None).
Proof.
  intros HO cas kind want blob Hlu Hne.
  unfold cas_read_checked. rewrite Hlu.
  destruct (Zlist_eqb (ho_blob HO kind blob) want) eqn:E.
  - apply Zlist_eqb_eq in E; contradiction.
  - reflexivity.
Qed.

(* Combined summary theorem packaging ALL 4 §4.6 collision guards! *)
Theorem all_four_collision_guards :
  (forall HO st concl axioms hit e,
     hol_find_thm st (HO.(ho_thm) (canon_term concl)) = Some hit ->
     nth_error (ks_thms st) hit = Some e ->
     te_concl e <> concl ->
     hol_insert_thm HO st concl axioms = (ERR_HASH_COLLISION, st, ZERO_DIGEST128, 0%nat)) /\
  (forall HO VO st code ni sthm wf wu wcl wpkg wc hit ce,
     (0 < ni)%nat -> Z.of_nat ni <= MAX_CHK_INSTRS -> length code = (4 * ni)%nat ->
     hol_find_chk st (HO.(ho_prog) ni code) = Some hit ->
     nth_error (ks_checkers st) hit = Some ce ->
     (cke_n_instrs ce <> ni \/ cke_code ce <> code) ->
     hol_reg_chk_body HO VO st code ni sthm wf wu wcl wpkg wc = (ERR_HASH_COLLISION, st, ZERO_DIGEST128)) /\
  (forall HO VO st M rec payload st1 res,
     PinnedReflectSpec HO VO -> KernelInvariant HO VO st M -> payload_pkg_ok st payload ->
     lr_magic rec = MAGIC_LDG2 -> lr_reserved rec = [0; 0; 0] -> 1 <= lr_kind rec <= 3 ->
     lr_seq rec = ks_n_entries st -> Z.of_nat (length (payload_bytes payload)) <= MAX_HOLB_BYTES ->
     HO.(ho_blob) (lr_kind rec) (payload_bytes payload) = lr_blob_hash rec ->
     apply_kind HO VO st (lr_kind rec) payload = (OK, st1, res) ->
     res <> lr_res_hash rec ->
     exists st', core_c_replay HO VO st rec payload = (ERR_LEDGER, st') /\
       ks_thms st' = ks_thms st /\ ks_checkers st' = ks_checkers st) /\
  (forall HO cas kind blob existing,
     cas_lookup cas kind (HO.(ho_blob) kind blob) = Some existing ->
     existing <> blob ->
     cas_put_checked HO cas kind blob = (ERR_HASH_COLLISION, cas, ZERO_DIGEST128)).
Proof.
  split; [exact hol_insert_thm_collision_guard |].
  split; [exact hol_reg_chk_body_collision_guard |].
  split.
  - intros HO VO st M rec payload st1 res Hpin Hinv Hpkg H1 H2 H3 H4 H5 H6 H7 H8.
    destruct (core_c_replay_collision_guard HO VO st M rec payload st1 res
                Hpin Hinv Hpkg H1 H2 H3 H4 H5 H6 H7 H8) as [st' [Hrep (_ & _ & Hth & Hck & _)]].
    exists st'; auto.
  - exact cas_put_collision_guard.
Qed.

(* Adversarial all-zero hash oracle sanity check: collision guards STILL fire! *)
Definition adversarial_zero_oracle : HashOracle := {|
  ho_thm      := fun _ => ZERO_DIGEST128;
  ho_prog     := fun _ _ => ZERO_DIGEST128;
  ho_defgraph := fun _ => ZERO_DIGEST128;
  ho_blob     := fun _ _ => ZERO_DIGEST128;
  ho_ledger   := fun _ _ => ZERO_DIGEST128
|}.

Theorem adversarial_zero_oracle_collision_guards :
  (let '(_, st1, _, _) := hol_insert_thm adversarial_zero_oracle core_c_new tm_true 0 in
   fst (fst (fst (hol_insert_thm adversarial_zero_oracle st1 tm_false 0))) = ERR_HASH_COLLISION) /\
  (let '(_, cas1, _) := cas_put_checked adversarial_zero_oracle nil 1 [1; 2; 3] in
   fst (fst (cas_put_checked adversarial_zero_oracle cas1 1 [4; 5; 6])) = ERR_HASH_COLLISION).
Proof.
  split; reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)
(* 4. End-to-End Kernel Trace Soundness (Lock 1 §5.7 Obligation (d))          *)
(* -------------------------------------------------------------------------- *)

Inductive KernelAction : Type :=
| KA_New
| KA_AdmitHolb       (ops : list HolOp) (raw : list Z)
| KA_RegisterChecker (code : list Z) (ni : nat) (sthm : Digest128)
                     (wf : Z) (wu : list Digest128) (wcl : HTm) (wpkg : ClaimPkg) (wc : list Z)
                     (raw : list Z)
| KA_AdmitChk        (ch : Digest128) (fuel : Z) (used : list Digest128)
                     (claim : HTm) (pkg : ClaimPkg) (cert : list Z) (raw : list Z)
| KA_Replay          (rec : LedgerRecord) (payload : BlobPayload).

Definition run_action (HO : HashOracle) (VO : VmOracle)
    (st : KernelState) (act : KernelAction) : KernelState :=
  match act with
  | KA_New => core_c_new
  | KA_AdmitHolb ops raw =>
      snd (fst (fst (core_c_admit HO VO st 1 (PayloadHolb ops raw))))
  | KA_RegisterChecker code ni sthm wf wu wcl wpkg wc raw =>
      snd (fst (fst (core_c_register_checker HO VO st (PayloadReg code ni sthm wf wu wcl wpkg wc raw))))
  | KA_AdmitChk ch fuel used claim pkg cert raw =>
      snd (fst (fst (core_c_admit HO VO st 3 (PayloadChk ch fuel used claim pkg cert raw))))
  | KA_Replay rec payload =>
      snd (core_c_replay HO VO st rec payload)
  end.

Fixpoint run_trace_from (HO : HashOracle) (VO : VmOracle)
    (st : KernelState) (acts : list KernelAction) : KernelState :=
  match acts with
  | nil => st
  | a :: rest => run_trace_from HO VO (run_action HO VO st a) rest
  end.

Definition run_trace (HO : HashOracle) (VO : VmOracle) (acts : list KernelAction) : KernelState :=
  run_trace_from HO VO core_c_new acts.

(* Well-formedness of reflective ClaimPkg encoding along a trace (guaranteed by encode_pkg_mem) *)
Fixpoint trace_pkgs_ok (HO : HashOracle) (VO : VmOracle)
    (st : KernelState) (acts : list KernelAction) : Prop :=
  match acts with
  | nil => True
  | a :: rest =>
      (match a with
       | KA_AdmitChk ch fuel used claim pkg cert raw =>
           payload_pkg_ok st (PayloadChk ch fuel used claim pkg cert raw)
       | KA_Replay _ payload =>
           payload_pkg_ok st payload
       | _ => True
       end) /\
      trace_pkgs_ok HO VO (run_action HO VO st a) rest
  end.

Lemma run_action_preserves_invariant :
  forall HO VO st M act,
    PinnedReflectSpec HO VO ->
    KernelInvariant HO VO st M ->
    (match act with
     | KA_AdmitChk ch fuel used claim pkg cert raw =>
         payload_pkg_ok st (PayloadChk ch fuel used claim pkg cert raw)
     | KA_Replay _ payload => payload_pkg_ok st payload
     | _ => True
     end) ->
    exists (M' : HolModel (ks_sig (run_action HO VO st act))),
      KernelInvariant HO VO (run_action HO VO st act) M'.
Proof.
  intros HO VO st M act Hpin Hinv Hpkg.
  destruct act; simpl.
  - exists M_new. apply core_c_new_invariant.
  - destruct (core_c_admit HO VO st 1 (PayloadHolb ops raw)) as [[[rc st'] d] ro] eqn:E.
    simpl. destruct (core_c_admit_preserves_invariant HO VO st M 1 (PayloadHolb ops raw)
                       rc st' d ro Hpin Hinv I E) as [M' [_ Hinv']].
    exists M'; exact Hinv'.
  - destruct (core_c_register_checker HO VO st (PayloadReg code ni sthm wf wu wcl wpkg wc raw))
      as [[[rc st'] d] ro] eqn:E.
    simpl. destruct (core_c_register_checker_preserves_invariant HO VO st M
                       (PayloadReg code ni sthm wf wu wcl wpkg wc raw)
                       rc st' d ro Hpin Hinv I E) as [M' [_ Hinv']].
    exists M'; exact Hinv'.
  - destruct (core_c_admit HO VO st 3 (PayloadChk ch fuel used claim pkg cert raw))
      as [[[rc st'] d] ro] eqn:E.
    simpl. destruct (core_c_admit_preserves_invariant HO VO st M 3
                       (PayloadChk ch fuel used claim pkg cert raw)
                       rc st' d ro Hpin Hinv Hpkg E) as [M' [_ Hinv']].
    exists M'; exact Hinv'.
  - destruct (core_c_replay HO VO st rec payload) as [rc st'] eqn:E.
    simpl. destruct (core_c_replay_preserves_invariant HO VO st M rec payload
                       rc st' Hpin Hinv Hpkg E) as [M' [_ Hinv']].
    exists M'; exact Hinv'.
Qed.

Lemma run_trace_from_invariant :
  forall HO VO acts st M,
    PinnedReflectSpec HO VO ->
    KernelInvariant HO VO st M ->
    trace_pkgs_ok HO VO st acts ->
    exists (M' : HolModel (ks_sig (run_trace_from HO VO st acts))),
      KernelInvariant HO VO (run_trace_from HO VO st acts) M'.
Proof.
  intros HO VO acts. induction acts as [| a rest IH]; intros st M Hpin Hinv Hpkgs; simpl in *.
  - exists M; exact Hinv.
  - destruct Hpkgs as [Ha Hrest].
    destruct (run_action_preserves_invariant HO VO st M a Hpin Hinv Ha) as [M1 Hinv1].
    exact (IH (run_action HO VO st a) M1 Hpin Hinv1 Hrest).
Qed.

(* OBLIGATION (d) MAIN THEOREM 1: KernelInvariant holds after ANY finite trace! *)
Theorem kernel_trace_invariant :
  forall HO VO acts,
    PinnedReflectSpec HO VO ->
    trace_pkgs_ok HO VO core_c_new acts ->
    exists (M : HolModel (ks_sig (run_trace HO VO acts))),
      KernelInvariant HO VO (run_trace HO VO acts) M.
Proof.
  intros HO VO acts Hpin Hpkgs.
  exact (run_trace_from_invariant HO VO acts core_c_new M_new Hpin (core_c_new_invariant HO VO) Hpkgs).
Qed.

(* OBLIGATION (d) MAIN THEOREM 2: Every admitted theorem in thms[] holds semantically in M! *)
Theorem kernel_trace_sound :
  forall HO VO acts,
    PinnedReflectSpec HO VO ->
    trace_pkgs_ok HO VO core_c_new acts ->
    exists (M : HolModel (ks_sig (run_trace HO VO acts))),
      forall e, In e (ks_thms (run_trace HO VO acts)) -> holds_in M (te_concl e).
Proof.
  intros HO VO acts Hpin Hpkgs.
  destruct (kernel_trace_invariant HO VO acts Hpin Hpkgs) as [M Hinv].
  exists M. intros e Hin. exact (KernelInvariant_all_thms_hold HO VO _ M e Hinv Hin).
Qed.

(* OBLIGATION (d) MAIN THEOREM 3: NO semantically false theorem (in particular tm_false)
   is EVER inserted into thms[] along ANY finite trace of core_c_new, admits, registrations, replays! *)
Theorem kernel_never_admits_false :
  forall HO VO acts,
    PinnedReflectSpec HO VO ->
    trace_pkgs_ok HO VO core_c_new acts ->
    ~ In tm_false (map te_concl (ks_thms (run_trace HO VO acts))).
Proof.
  intros HO VO acts Hpin Hpkgs.
  destruct (kernel_trace_invariant HO VO acts Hpin Hpkgs) as [M Hinv].
  exact (KernelInvariant_no_false HO VO _ M Hinv).
Qed.

(* UNCONDITIONAL PURE-.holb TRACE SOUNDNESS (zero assumptions on HashOracle or VmOracle!) *)
Definition is_pure_holb_action (a : KernelAction) : Prop :=
  match a with
  | KA_New => True
  | KA_AdmitHolb _ _ => True
  | KA_Replay rec (PayloadHolb _ _) => lr_kind rec = 1
  | _ => False
  end.

Lemma run_pure_holb_action_unconditional :
  forall HO VO st M act,
    KernelInvariant HO VO st M ->
    is_pure_holb_action act ->
    exists (M' : HolModel (ks_sig (run_action HO VO st act))),
      KernelInvariant HO VO (run_action HO VO st act) M'.
Proof.
  intros HO VO st M act Hinv Hpure.
  destruct act; simpl in *; try contradiction.
  - exists M_new; apply core_c_new_invariant.
  - unfold core_c_admit, commit_tx. simpl.
    destruct (apply_kind HO VO st 1 (PayloadHolb ops raw)) as [[rc1 st1] res] eqn:Happ.
    pose proof (apply_kind_holb_unconditional HO VO st M ops raw rc1 st1 res Hinv Happ)
      as [M1 [_ [Hinv1 Hpref1]]].
    destruct (negb (Z.eqb rc1 OK)); simpl.
    + destruct (hol_rollback_preserves_invariant HO VO st st1 M Hinv Hpref1) as [Erb Hinv_rb].
      exists (eq_rect_r HolModel M Erb); exact Hinv_rb.
    + exists M1; apply advance_tip_preserves_invariant; exact Hinv1.
  - destruct payload; try contradiction.
    unfold core_c_replay. rewrite Hpure. cbn [payload_bytes].
    destruct (negb (Zlist_eqb (lr_magic rec) MAGIC_LDG2) ||
              negb (Zlist_eqb (lr_reserved rec) [0; 0; 0]) ||
              Z.ltb 1 1 || Z.ltb 3 1 ||
              negb (Nat.eqb (lr_seq rec) (ks_n_entries st)));
      [simpl; exists M; exact Hinv |].
    destruct (Z.ltb MAX_HOLB_BYTES (Z.of_nat (length raw_bytes)));
      [simpl; exists M; exact Hinv |].
    destruct (negb (Zlist_eqb (ho_blob HO 1 raw_bytes) (lr_blob_hash rec)));
      [simpl; exists M; exact Hinv |].
    destruct (apply_kind HO VO st 1 (PayloadHolb ops raw_bytes)) as [[rc1 st1] res] eqn:Happ.
    pose proof (apply_kind_holb_unconditional HO VO st M ops raw_bytes rc1 st1 res Hinv Happ)
      as [M1 [_ [Hinv1 Hpref1]]].
    destruct (negb (Z.eqb rc1 OK)); simpl.
    + destruct (hol_rollback_preserves_invariant HO VO st st1 M Hinv Hpref1) as [Erb Hinv_rb].
      exists (eq_rect_r HolModel M Erb); exact Hinv_rb.
    + destruct (negb (Zlist_eqb res (lr_res_hash rec))); simpl.
      * destruct (hol_rollback_preserves_invariant HO VO st st1 M Hinv Hpref1) as [Erb Hinv_rb].
        exists (eq_rect_r HolModel M Erb); exact Hinv_rb.
      * exists M1; apply advance_tip_preserves_invariant; exact Hinv1.
Qed.

Theorem kernel_holb_trace_sound_unconditional :
  forall HO VO acts,
    Forall is_pure_holb_action acts ->
    exists (M : HolModel (ks_sig (run_trace HO VO acts))),
      KernelInvariant HO VO (run_trace HO VO acts) M /\
      ~ In tm_false (map te_concl (ks_thms (run_trace HO VO acts))).
Proof.
  intros HO VO acts Hall.
  assert (Hgen : forall st M, KernelInvariant HO VO st M ->
    exists (M' : HolModel (ks_sig (run_trace_from HO VO st acts))),
      KernelInvariant HO VO (run_trace_from HO VO st acts) M').
  { induction acts as [| a rest IH]; intros st M Hinv; simpl.
    - exists M; exact Hinv.
    - inversion Hall; subst.
      destruct (run_pure_holb_action_unconditional HO VO st M a Hinv H1) as [M1 Hinv1].
      exact (IH H2 (run_action HO VO st a) M1 Hinv1). }
  destruct (Hgen core_c_new M_new (core_c_new_invariant HO VO)) as [M Hinv].
  exists M; split; [exact Hinv | exact (KernelInvariant_no_false HO VO _ M Hinv)].
Qed.
