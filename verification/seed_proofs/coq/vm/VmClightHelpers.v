(* ========================================================================== *)
(* Wrela Stage 4 PR-51 Shard 3: CompCert Clight Refinement of Helper Functions*)
(*                                                                            *)
(* Proves exact Clight.step2 refinement for all 7 helper functions in         *)
(* core/seed/vm.c against vm_clight.v:                                        *)
(*   - f_le_rd16, f_le_rd32, f_le_rd64                                        *)
(*   - f_le_wr16, f_le_wr32, f_le_wr64                                        *)
(*   - f_vm_ret                                                               *)
(* ========================================================================== *)

From Coq Require Import Bool List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory
                             Globalenvs Events Smallstep Ctypes Cop Clight Clightdefs.
Require Import VmSpec vm_clight VmClightMem.

Open Scope Z_scope.

(* -------------------------------------------------------------------------- *)
(* 1. Local evaluation & entry helpers                                        *)
(* -------------------------------------------------------------------------- *)

Lemma empty_env_free_list : forall m,
  Mem.free_list m (blocks_of_env ge empty_env) = Some m.
Proof. intros m. reflexivity. Qed.

Lemma call_cont_id : forall k, is_call_cont k -> call_cont k = k.
Proof. intros [] H; simpl in *; try contradiction; reflexivity. Qed.

Lemma le_byte_of_Z_0 : forall v, le_byte_of_Z v 0 = Byte.repr v.
Proof. intros v. unfold le_byte_of_Z. change (2 ^ (8 * 0)) with 1. rewrite Z.div_1_r. reflexivity. Qed.

Lemma eval_ptr_add_u8_sint : forall e le m id b o d,
  le!id = Some (Vptr b (Ptrofs.repr o)) ->
  0 <= o -> 0 <= d <= Int.max_signed -> o + d <= Ptrofs.max_unsigned ->
  eval_expr ge e le m
    (Ebinop Oadd (Etempvar id (tptr tuchar)) (Econst_int (Int.repr d) tint) (tptr tuchar))
    (Vptr b (Ptrofs.repr (o + d))).
Proof.
  intros e le m id b o d Hle Ho Hd Hmax.
  eapply eval_Ebinop; [apply eval_Etempvar; exact Hle | apply eval_Econst_int |].
  simpl. unfold Cop.sem_add, Cop.sem_add_ptr_int. simpl.
  rewrite ptrofs_of_ints_repr by exact Hd.
  rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  rewrite ptrofs_add_repr by lia. reflexivity.
Qed.

Lemma eval_ptr_add_u8_uint : forall e le m id b o d,
  le!id = Some (Vptr b (Ptrofs.repr o)) ->
  0 <= o -> 0 <= d <= Int.max_unsigned -> o + d <= Ptrofs.max_unsigned ->
  eval_expr ge e le m
    (Ebinop Oadd (Etempvar id (tptr tuchar)) (Econst_int (Int.repr d) tuint) (tptr tuchar))
    (Vptr b (Ptrofs.repr (o + d))).
Proof.
  intros e le m id b o d Hle Ho Hd Hmax.
  eapply eval_Ebinop; [apply eval_Etempvar; exact Hle | apply eval_Econst_int |].
  simpl. unfold Cop.sem_add, Cop.sem_add_ptr_int. simpl.
  rewrite ptrofs_of_intu_repr by exact Hd.
  rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  rewrite ptrofs_add_repr by lia. reflexivity.
Qed.

Lemma eval_load_u8_at : forall e le m id b o d bval,
  le!id = Some (Vptr b (Ptrofs.repr o)) ->
  0 <= o -> 0 <= d <= Int.max_signed -> o + d <= Ptrofs.max_unsigned ->
  Mem.load Mint8unsigned m b (o + d) = Some (Vint (Int.repr (Byte.unsigned bval))) ->
  eval_expr ge e le m
    (Ederef
      (Ebinop Oadd (Etempvar id (tptr tuchar)) (Econst_int (Int.repr d) tint) (tptr tuchar))
      tuchar)
    (Vint (Int.repr (Byte.unsigned bval))).
Proof.
  intros e le m id b o d bval Hle Ho Hd Hmax Hld.
  eapply eval_Elvalue.
  - apply eval_Ederef. eapply eval_ptr_add_u8_sint; eauto.
  - eapply deref_loc_value; [reflexivity |].
    simpl. rewrite Ptrofs.unsigned_repr by lia. exact Hld.
Qed.

Lemma eval_global_fun : forall le m id ty b,
  Genv.find_symbol ge id = Some b ->
  access_mode ty = By_reference ->
  eval_expr ge empty_env le m (Evar id ty) (Vptr b Ptrofs.zero).
Proof.
  intros le m id ty b Hsym Hacc.
  eapply eval_Elvalue.
  - eapply eval_Evar_global; [apply PTree.gempty | exact Hsym].
  - apply deref_loc_reference. exact Hacc.
Qed.

Lemma step_call_internal_novars : forall f vargs m le k vres m',
  list_norepet (var_names f.(fn_params)) ->
  list_disjoint (var_names f.(fn_params)) (var_names f.(fn_temps)) ->
  f.(fn_vars) = nil ->
  bind_parameter_temps f.(fn_params) vargs (create_undef_temps f.(fn_temps)) = Some le ->
  is_call_cont k ->
  star step2 ge (State f f.(fn_body) k empty_env le m) E0 (Returnstate vres k m') ->
  star step2 ge (Callstate (Internal f) vargs k m) E0 (Returnstate vres k m').
Proof.
  intros f vargs m le k vres m' Hnp Hdisj Hvars Hbind Hcc Hbody.
  eapply star_left.
  - apply step_internal_function.
    econstructor; eauto.
    + rewrite Hvars. constructor.
    + rewrite Hvars. constructor.
  - exact Hbody.
  - reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)
(* 2. f_le_rd16 refinement                                                    *)
(* -------------------------------------------------------------------------- *)

Lemma f_le_rd16_correct : forall m bp op b0 b1,
  0 <= op -> op + 2 <= Ptrofs.max_unsigned ->
  Mem.load Mint8unsigned m bp (op + 0) = Some (Vint (Int.repr (Byte.unsigned b0))) ->
  Mem.load Mint8unsigned m bp (op + 1) = Some (Vint (Int.repr (Byte.unsigned b1))) ->
  exec_call ge (Internal f_le_rd16)
    (Vptr bp (Ptrofs.repr op) :: nil) m
    (Vint (Int.repr (le16_dec b0 b1))) m.
Proof.
  intros m bp op b0 b1 Hop Hmax H0 H1 k Hcc.
  eapply step_call_internal_novars with
    (le := PTree.set _p (Vptr bp (Ptrofs.repr op))
             (create_undef_temps f_le_rd16.(fn_temps)));
    try exact Hcc; try reflexivity.
  - repeat constructor; intro H; simpl in H; intuition discriminate.
  - intros x y Hx Hy. simpl in Hx, Hy.
    destruct Hx as [<- | []]; destruct Hy as [<- | [<- | []]]; discriminate.
  - set (le0 := PTree.set _p (Vptr bp (Ptrofs.repr op))
                  (create_undef_temps (fn_temps f_le_rd16))).
    assert (Hstmt : exec_stmt_ret ge f_le_rd16 empty_env f_le_rd16.(fn_body) le0 m
                      (Vint (Int.repr (le16_dec b0 b1))) m).
    { unfold f_le_rd16; simpl fn_body.
      eapply exec_seq_ret2.
      - apply exec_set.
        eapply eval_load_u8_at;
          [subst le0; rewrite PTree.gss; reflexivity
          | lia | change Int.max_signed with 2147483647; lia | lia | exact H0].
      - eapply exec_seq_ret2.
        + apply exec_set.
          eapply eval_load_u8_at;
            [rewrite PTree.gso by discriminate; subst le0; rewrite PTree.gss; reflexivity
            | lia | change Int.max_signed with 2147483647; lia | lia | exact H1].
        + eapply exec_return_some; [| | apply empty_env_free_list].
          * eapply eval_Ecast.
            -- eapply eval_Ebinop.
               ++ eapply eval_Ecast.
                  ** apply eval_Etempvar.
                     rewrite PTree.gso by discriminate. rewrite PTree.gss. reflexivity.
                  ** c_eval. rewrite zero_ext_16_small by
                       (pose proof (Byte.unsigned_range b0); change Byte.modulus with 256 in *; lia).
                     reflexivity.
               ++ eapply eval_Ebinop.
                  ** eapply eval_Ecast.
                     --- apply eval_Etempvar. rewrite PTree.gss. reflexivity.
                     --- c_eval. rewrite zero_ext_16_small by
                           (pose proof (Byte.unsigned_range b1); change Byte.modulus with 256 in *; lia).
                         reflexivity.
                  ** apply eval_Econst_int.
                  ** c_eval. reflexivity.
               ++ c_eval. reflexivity.
            -- c_eval. rewrite le16_or_shl_eq.
               rewrite zero_ext_16_small by apply le16_dec_range.
               reflexivity.
          * c_eval.
            rewrite zero_ext_16_small by apply le16_dec_range.
            reflexivity. }
    pose proof (Hstmt k) as Hs.
    rewrite call_cont_id in Hs by exact Hcc. exact Hs.
Qed.

(* -------------------------------------------------------------------------- *)
(* 3. f_le_rd32 refinement                                                    *)
(* -------------------------------------------------------------------------- *)

Lemma f_le_rd32_correct : forall m bp op b0 b1 b2 b3,
  0 <= op -> op + 4 <= Ptrofs.max_unsigned ->
  Mem.load Mint8unsigned m bp (op + 0) = Some (Vint (Int.repr (Byte.unsigned b0))) ->
  Mem.load Mint8unsigned m bp (op + 1) = Some (Vint (Int.repr (Byte.unsigned b1))) ->
  Mem.load Mint8unsigned m bp (op + 2) = Some (Vint (Int.repr (Byte.unsigned b2))) ->
  Mem.load Mint8unsigned m bp (op + 3) = Some (Vint (Int.repr (Byte.unsigned b3))) ->
  exec_call ge (Internal f_le_rd32)
    (Vptr bp (Ptrofs.repr op) :: nil) m
    (Vint (Int.repr (le32_dec b0 b1 b2 b3))) m.
Proof.
  intros m bp op b0 b1 b2 b3 Hop Hmax H0 H1 H2 H3 k Hcc.
  eapply step_call_internal_novars with
    (le := PTree.set _p (Vptr bp (Ptrofs.repr op))
             (create_undef_temps f_le_rd32.(fn_temps)));
    try exact Hcc; try reflexivity.
  - repeat constructor; intro H; simpl in H; intuition discriminate.
  - intros x y Hx Hy. simpl in Hx, Hy.
    destruct Hx as [<- | []];
    destruct Hy as [<- | [<- | [<- | [<- | []]]]]; discriminate.
  - set (le0 := PTree.set _p (Vptr bp (Ptrofs.repr op))
                  (create_undef_temps (fn_temps f_le_rd32))).
    assert (Hstmt : exec_stmt_ret ge f_le_rd32 empty_env f_le_rd32.(fn_body) le0 m
                      (Vint (Int.repr (le32_dec b0 b1 b2 b3))) m).
    { unfold f_le_rd32; simpl fn_body.
      eapply exec_seq_ret2.
      - apply exec_set.
        eapply eval_load_u8_at;
          [subst le0; rewrite PTree.gss; reflexivity
          | lia | change Int.max_signed with 2147483647; lia | lia | exact H0].
      - eapply exec_seq_ret2.
        + apply exec_set.
          eapply eval_load_u8_at;
            [rewrite PTree.gso by discriminate; subst le0; rewrite PTree.gss; reflexivity
            | lia | change Int.max_signed with 2147483647; lia | lia | exact H1].
        + eapply exec_seq_ret2.
          * apply exec_set.
            eapply eval_load_u8_at;
              [rewrite !PTree.gso by discriminate; subst le0; rewrite PTree.gss; reflexivity
              | lia | change Int.max_signed with 2147483647; lia | lia | exact H2].
          * eapply exec_seq_ret2.
            -- apply exec_set.
               eapply eval_load_u8_at;
                 [rewrite !PTree.gso by discriminate; subst le0; rewrite PTree.gss; reflexivity
                 | lia | change Int.max_signed with 2147483647; lia | lia | exact H3].
            -- eapply exec_return_some with (v := Vint (Int.repr (le32_dec b0 b1 b2 b3))); [| reflexivity | apply empty_env_free_list].
               eapply eval_Ebinop.
               ++ eapply eval_Ebinop.
                  ** eapply eval_Ebinop.
                     --- eapply eval_Ecast; [apply eval_Etempvar; rewrite !PTree.gso by discriminate; rewrite PTree.gss; reflexivity | c_eval; reflexivity].
                     --- eapply eval_Ebinop.
                         +++ eapply eval_Ecast; [apply eval_Etempvar; rewrite !PTree.gso by discriminate; rewrite PTree.gss; reflexivity | c_eval; reflexivity].
                         +++ apply eval_Econst_int.
                         +++ c_eval. reflexivity.
                     --- c_eval. reflexivity.
                  ** eapply eval_Ebinop.
                     --- eapply eval_Ecast; [apply eval_Etempvar; rewrite !PTree.gso by discriminate; rewrite PTree.gss; reflexivity | c_eval; reflexivity].
                     --- apply eval_Econst_int.
                     --- c_eval. reflexivity.
                  ** c_eval. reflexivity.
               ++ eapply eval_Ebinop.
                  ** eapply eval_Ecast; [apply eval_Etempvar; rewrite PTree.gss; reflexivity | c_eval; reflexivity].
                  ** apply eval_Econst_int.
                  ** c_eval. reflexivity.
               ++ c_eval. rewrite le32_or_shl_eq. reflexivity. }
    pose proof (Hstmt k) as Hs.
    rewrite call_cont_id in Hs by exact Hcc. exact Hs.
Qed.

(* -------------------------------------------------------------------------- *)
(* 4. f_le_rd64 refinement                                                    *)
(* -------------------------------------------------------------------------- *)

Lemma f_le_rd64_correct : forall m bp op b0 b1 b2 b3 b4 b5 b6 b7,
  0 <= op -> op + 8 <= Ptrofs.max_unsigned ->
  Mem.load Mint8unsigned m bp (op + 0) = Some (Vint (Int.repr (Byte.unsigned b0))) ->
  Mem.load Mint8unsigned m bp (op + 1) = Some (Vint (Int.repr (Byte.unsigned b1))) ->
  Mem.load Mint8unsigned m bp (op + 2) = Some (Vint (Int.repr (Byte.unsigned b2))) ->
  Mem.load Mint8unsigned m bp (op + 3) = Some (Vint (Int.repr (Byte.unsigned b3))) ->
  Mem.load Mint8unsigned m bp (op + 4) = Some (Vint (Int.repr (Byte.unsigned b4))) ->
  Mem.load Mint8unsigned m bp (op + 5) = Some (Vint (Int.repr (Byte.unsigned b5))) ->
  Mem.load Mint8unsigned m bp (op + 6) = Some (Vint (Int.repr (Byte.unsigned b6))) ->
  Mem.load Mint8unsigned m bp (op + 7) = Some (Vint (Int.repr (Byte.unsigned b7))) ->
  exec_call ge (Internal f_le_rd64)
    (Vptr bp (Ptrofs.repr op) :: nil) m
    (Vlong (Int64.repr (le64_dec b0 b1 b2 b3 b4 b5 b6 b7))) m.
Proof.
  intros m bp op b0 b1 b2 b3 b4 b5 b6 b7 Hop Hmax H0 H1 H2 H3 H4 H5 H6 H7 k Hcc.
  destruct find_funct_le_rd32 as [b_rd32 [Hsym_rd32 Hfun_rd32]].
  eapply step_call_internal_novars with
    (le := PTree.set _p (Vptr bp (Ptrofs.repr op))
             (create_undef_temps f_le_rd64.(fn_temps)));
    try exact Hcc; try reflexivity.
  - repeat constructor; intro H; simpl in H; intuition discriminate.
  - intros x y Hx Hy. simpl in Hx, Hy.
    destruct Hx as [<- | []]; destruct Hy as [<- | [<- | []]]; discriminate.
  - set (le0 := PTree.set _p (Vptr bp (Ptrofs.repr op))
                  (create_undef_temps (fn_temps f_le_rd64))).
    assert (Hstmt : exec_stmt_ret ge f_le_rd64 empty_env f_le_rd64.(fn_body) le0 m
                      (Vlong (Int64.repr (le64_dec b0 b1 b2 b3 b4 b5 b6 b7))) m).
    { unfold f_le_rd64; simpl fn_body.
      eapply exec_seq_ret2.
      - eapply exec_seq.
        + eapply exec_call_stmt with (fd := Internal f_le_rd32);
            [reflexivity | apply eval_global_fun; [exact Hsym_rd32 | reflexivity] | | exact Hfun_rd32 | reflexivity |].
          * econstructor; [apply eval_Etempvar; subst le0; rewrite PTree.gss; reflexivity | reflexivity | constructor].
          * eapply f_le_rd32_correct; try lia; eauto.
        + eapply exec_call_stmt with (fd := Internal f_le_rd32);
            [reflexivity | apply eval_global_fun; [exact Hsym_rd32 | reflexivity] | | exact Hfun_rd32 | reflexivity |].
          * econstructor.
            -- eapply eval_ptr_add_u8_uint;
                 [simpl; rewrite PTree.gso by discriminate; subst le0; rewrite PTree.gss; reflexivity
                 | lia | change Int.max_unsigned with 4294967295; lia | lia].
            -- reflexivity.
            -- constructor.
          * eapply f_le_rd32_correct; try lia;
            rewrite <- Z.add_assoc; simpl (4 + 0); simpl (4 + 1); simpl (4 + 2); simpl (4 + 3); eauto.
      - eapply exec_return_some with (v := Vlong (Int64.repr (le64_dec b0 b1 b2 b3 b4 b5 b6 b7))); [| reflexivity | apply empty_env_free_list].
        pose proof (le32_dec_range b0 b1 b2 b3) as Hr1.
        pose proof (le32_dec_range b4 b5 b6 b7) as Hr2.
        eapply eval_Ebinop.
        + eapply eval_Ecast.
          * apply eval_Etempvar. simpl. rewrite PTree.gso by discriminate. rewrite PTree.gss. reflexivity.
          * c_eval. rewrite Int.unsigned_repr by
              (change Int.modulus with 4294967296 in Hr1; change Int.max_unsigned with 4294967295; lia).
            reflexivity.
        + eapply eval_Ebinop.
          * eapply eval_Ecast.
            -- apply eval_Etempvar. simpl. rewrite PTree.gss. reflexivity.
            -- c_eval. rewrite Int.unsigned_repr by
                 (change Int.modulus with 4294967296 in Hr2; change Int.max_unsigned with 4294967295; lia).
               reflexivity.
          * apply eval_Econst_int.
          * c_eval. reflexivity.
        + c_eval. unfold le64_dec.
          change (Int64.repr (Int.unsigned (Int.repr 32))) with (Int64.repr 32).
          rewrite le64_or_shl_eq by assumption. reflexivity. }
    pose proof (Hstmt k) as Hs.
    rewrite call_cont_id in Hs by exact Hcc. exact Hs.
Qed.

(* -------------------------------------------------------------------------- *)
(* 5. f_le_wr16 refinement                                                    *)
(* -------------------------------------------------------------------------- *)

Lemma f_le_wr16_correct : forall m bp o_base len f ea (v : int),
  byte_array_rw m bp o_base len f ->
  0 <= ea -> ea + 2 <= len ->
  0 <= Int.unsigned v < 65536 ->
  exists m',
    exec_call ge (Internal f_le_wr16)
      (Vptr bp (Ptrofs.repr (o_base + ea)) :: Vint v :: nil) m
      Vundef m' /\
    byte_array_rw m' bp o_base len (mem_upd2 f ea (Int.unsigned v)) /\
    Mem.unchanged_on (not_in_range bp (o_base + ea) (o_base + ea + 2)) m m'.
Proof.
  intros m bp o_base len f ea v Hmem Hea Hlen Hv.
  destruct Hmem as (Ho & Hmax & Hvb & Hperm & Hld).
  assert (Hmem0 : byte_array_rw m bp o_base len f) by (repeat split; assumption).
  destruct (byte_array_rw_store1 m bp o_base len f ea (le_byte_of_Z (Int.unsigned v) 0) Hmem0 ltac:(lia))
    as [m1 [Hst1 [Hmem1 Hunc1]]].
  destruct (byte_array_rw_store1 m1 bp o_base len _ (ea + 1) (le_byte_of_Z (Int.unsigned v) 1) Hmem1 ltac:(lia))
    as [m2 [Hst2 [Hmem2 Hunc2]]].
  exists m2.
  assert (Hunc : Mem.unchanged_on (not_in_range bp (o_base + ea) (o_base + ea + 2)) m m2).
  { eapply Mem.unchanged_on_trans.
    - eapply Mem.unchanged_on_implies; [exact Hunc1 |].
      intros b p [Hne | [Hlt | Hge]] _; unfold not_in_range; [left; exact Hne | right; left; lia | right; right; lia].
    - eapply Mem.unchanged_on_implies; [exact Hunc2 |].
      intros b p [Hne | [Hlt | Hge]] _; unfold not_in_range; [left; exact Hne | right; left; lia | right; right; lia]. }
  assert (Hmem2' : byte_array_rw m2 bp o_base len (mem_upd2 f ea (Int.unsigned v))).
  { destruct Hmem2 as (Ho2 & Hmax2 & Hvb2 & Hperm2 & Hld2).
    refine (conj Ho2 (conj Hmax2 (conj Hvb2 (conj Hperm2 _)))).
    intros i Hi. rewrite Hld2 by exact Hi.
    f_equal. f_equal. f_equal. f_equal.
    unfold mem_upd1, mem_upd2.
    destruct (Z.eqb_spec i (ea + 1)); destruct (Z.eqb_spec i ea); try lia; reflexivity. }
  refine (conj _ (conj Hmem2' Hunc)).
  intros k Hcc.
  set (le0 := PTree.set _v (Vint v) (PTree.set _p (Vptr bp (Ptrofs.repr (o_base + ea)))
                (create_undef_temps (fn_temps f_le_wr16)))).
  eapply step_call_internal_novars with (le := le0); try exact Hcc; try reflexivity.
  - repeat constructor; intro H; simpl in H; intuition discriminate.
  - intros x y Hx Hy. simpl in Hy. contradiction.
  - assert (Hstmt : exec_stmt ge f_le_wr16 empty_env f_le_wr16.(fn_body) le0 m le0 m2).
    { unfold f_le_wr16; simpl fn_body.
      eapply exec_seq.
      - eapply exec_assign.
        + apply eval_Ederef.
          eapply eval_ptr_add_u8_sint;
            [subst le0; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
            | lia | change Int.max_signed with 2147483647; lia | lia].
        + eapply eval_Ecast.
          * eapply eval_Ebinop;
              [apply eval_Etempvar; subst le0; rewrite PTree.gss; reflexivity
              | apply eval_Econst_int | c_eval; reflexivity].
          * c_eval.
            rewrite int_and_255_zero_ext_8, zero_ext_8_and255, <- le_byte_of_Z_0. reflexivity.
        + c_eval. rewrite zero_ext_8_byte. reflexivity.
        + eapply assign_loc_value; [reflexivity |].
          simpl. rewrite Ptrofs.unsigned_repr by lia. rewrite Z.add_0_r. exact Hst1.
      - eapply exec_assign.
        + apply eval_Ederef.
          eapply eval_ptr_add_u8_sint;
            [subst le0; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
            | lia | change Int.max_signed with 2147483647; lia | lia].
        + eapply eval_Ecast.
          * eapply eval_Ebinop;
              [apply eval_Etempvar; subst le0; rewrite PTree.gss; reflexivity
              | apply eval_Econst_int | c_eval; reflexivity].
          * c_eval. rewrite int_shr_u16_8 by exact Hv. reflexivity.
        + c_eval. rewrite zero_ext_8_byte. reflexivity.
        + eapply assign_loc_value; [reflexivity |].
          simpl. rewrite Ptrofs.unsigned_repr by lia. rewrite <- Z.add_assoc. exact Hst2. }
    eapply star_trans; [apply Hstmt | | reflexivity].
    apply star_one. apply step_skip_call; [exact Hcc | apply empty_env_free_list].
Qed.

(* -------------------------------------------------------------------------- *)
(* 6. f_le_wr32 refinement                                                    *)
(* -------------------------------------------------------------------------- *)

Lemma f_le_wr32_correct : forall m bp o_base len f ea (v : int),
  byte_array_rw m bp o_base len f ->
  0 <= ea -> ea + 4 <= len ->
  exists m',
    exec_call ge (Internal f_le_wr32)
      (Vptr bp (Ptrofs.repr (o_base + ea)) :: Vint v :: nil) m
      Vundef m' /\
    byte_array_rw m' bp o_base len (mem_upd4 f ea (Int.unsigned v)) /\
    Mem.unchanged_on (not_in_range bp (o_base + ea) (o_base + ea + 4)) m m'.
Proof.
  intros m bp o_base len f ea v Hmem Hea Hlen.
  destruct Hmem as (Ho & Hmax & Hvb & Hperm & Hld).
  assert (Hmem0 : byte_array_rw m bp o_base len f) by (repeat split; assumption).
  destruct (byte_array_rw_store1 m bp o_base len f ea (le_byte_of_Z (Int.unsigned v) 0) Hmem0 ltac:(lia))
    as [m1 [Hst1 [Hmem1 Hunc1]]].
  destruct (byte_array_rw_store1 m1 bp o_base len _ (ea + 1) (le_byte_of_Z (Int.unsigned v) 1) Hmem1 ltac:(lia))
    as [m2 [Hst2 [Hmem2 Hunc2]]].
  destruct (byte_array_rw_store1 m2 bp o_base len _ (ea + 2) (le_byte_of_Z (Int.unsigned v) 2) Hmem2 ltac:(lia))
    as [m3 [Hst3 [Hmem3 Hunc3]]].
  destruct (byte_array_rw_store1 m3 bp o_base len _ (ea + 3) (le_byte_of_Z (Int.unsigned v) 3) Hmem3 ltac:(lia))
    as [m4 [Hst4 [Hmem4 Hunc4]]].
  exists m4.
  assert (Hunc : Mem.unchanged_on (not_in_range bp (o_base + ea) (o_base + ea + 4)) m m4).
  { eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hunc1 | intros b p [Hne|[Hlt|Hge]] _; unfold not_in_range; lia || auto] |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hunc2 | intros b p [Hne|[Hlt|Hge]] _; unfold not_in_range; lia || auto] |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.unchanged_on_implies; [exact Hunc3 | intros b p [Hne|[Hlt|Hge]] _; unfold not_in_range; lia || auto] |].
    eapply Mem.unchanged_on_implies; [exact Hunc4 | intros b p [Hne|[Hlt|Hge]] _; unfold not_in_range; lia || auto]. }
  assert (Hmem4' : byte_array_rw m4 bp o_base len (mem_upd4 f ea (Int.unsigned v))).
  { destruct Hmem4 as (Ho4 & Hmax4 & Hvb4 & Hperm4 & Hld4).
    refine (conj Ho4 (conj Hmax4 (conj Hvb4 (conj Hperm4 _)))).
    intros i Hi. rewrite Hld4 by exact Hi.
    f_equal. f_equal. f_equal. f_equal.
    unfold mem_upd1, mem_upd4.
    destruct (Z.eqb_spec i (ea + 3)); destruct (Z.eqb_spec i (ea + 2));
    destruct (Z.eqb_spec i (ea + 1)); destruct (Z.eqb_spec i ea); try lia; reflexivity. }
  refine (conj _ (conj Hmem4' Hunc)).
  intros k Hcc.
  set (le0 := PTree.set _v (Vint v) (PTree.set _p (Vptr bp (Ptrofs.repr (o_base + ea)))
                (create_undef_temps (fn_temps f_le_wr32)))).
  eapply step_call_internal_novars with (le := le0); try exact Hcc; try reflexivity.
  - repeat constructor; intro H; simpl in H; intuition discriminate.
  - intros x y Hx Hy. simpl in Hy. contradiction.
  - assert (Hstmt : exec_stmt ge f_le_wr32 empty_env f_le_wr32.(fn_body) le0 m le0 m4).
    { unfold f_le_wr32; simpl fn_body.
      eapply exec_seq.
      - eapply exec_assign.
        + apply eval_Ederef.
          eapply eval_ptr_add_u8_sint;
            [subst le0; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
            | lia | change Int.max_signed with 2147483647; lia | lia].
        + eapply eval_Ecast.
          * eapply eval_Ebinop; [apply eval_Etempvar; subst le0; rewrite PTree.gss; reflexivity | apply eval_Econst_int | c_eval; reflexivity].
          * c_eval.
            rewrite int_and_255_zero_ext_8, zero_ext_8_and255, <- le_byte_of_Z_0. reflexivity.
        + c_eval. rewrite zero_ext_8_byte. reflexivity.
        + eapply assign_loc_value; [reflexivity |].
          simpl. rewrite Ptrofs.unsigned_repr by lia. rewrite Z.add_0_r. exact Hst1.
      - eapply exec_seq.
        + eapply exec_assign.
          * apply eval_Ederef.
            eapply eval_ptr_add_u8_sint;
              [subst le0; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
              | lia | change Int.max_signed with 2147483647; lia | lia].
          * eapply eval_Ecast.
            -- eapply eval_Ebinop.
               ++ eapply eval_Ebinop; [apply eval_Etempvar; subst le0; rewrite PTree.gss; reflexivity | apply eval_Econst_int | c_eval; reflexivity].
               ++ apply eval_Econst_int.
               ++ c_eval. reflexivity.
            -- c_eval.
               rewrite int_and_255_zero_ext_8.
               change (Int.repr 8) with (Int.repr (8 * 1)).
               rewrite (int_shru_byte_eq v 1 ltac:(lia)). reflexivity.
          * c_eval. rewrite zero_ext_8_byte. reflexivity.
          * eapply assign_loc_value; [reflexivity |].
            simpl. rewrite Ptrofs.unsigned_repr by lia. rewrite <- Z.add_assoc. exact Hst2.
        + eapply exec_seq.
          * eapply exec_assign.
            -- apply eval_Ederef.
               eapply eval_ptr_add_u8_sint;
                 [subst le0; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
                 | lia | change Int.max_signed with 2147483647; lia | lia].
            -- eapply eval_Ecast.
               ++ eapply eval_Ebinop.
                  ** eapply eval_Ebinop; [apply eval_Etempvar; subst le0; rewrite PTree.gss; reflexivity | apply eval_Econst_int | c_eval; reflexivity].
                  ** apply eval_Econst_int.
                  ** c_eval. reflexivity.
               ++ c_eval.
                  rewrite int_and_255_zero_ext_8.
                  change (Int.repr 16) with (Int.repr (8 * 2)).
                  rewrite (int_shru_byte_eq v 2 ltac:(lia)). reflexivity.
            -- c_eval. rewrite zero_ext_8_byte. reflexivity.
            -- eapply assign_loc_value; [reflexivity |].
               simpl. rewrite Ptrofs.unsigned_repr by lia. rewrite <- Z.add_assoc. exact Hst3.
          * eapply exec_assign.
            -- apply eval_Ederef.
               eapply eval_ptr_add_u8_sint;
                 [subst le0; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
                 | lia | change Int.max_signed with 2147483647; lia | lia].
            -- eapply eval_Ecast.
               ++ eapply eval_Ebinop; [apply eval_Etempvar; subst le0; rewrite PTree.gss; reflexivity | apply eval_Econst_int | c_eval; reflexivity].
               ++ c_eval.
                  change (Int.repr 24) with (Int.repr (8 * 3)).
                  rewrite (int_shru_byte_eq v 3 ltac:(lia)). reflexivity.
            -- c_eval. rewrite zero_ext_8_byte. reflexivity.
            -- eapply assign_loc_value; [reflexivity |].
               simpl. rewrite Ptrofs.unsigned_repr by lia. rewrite <- Z.add_assoc. exact Hst4. }
    eapply star_trans; [apply Hstmt | | reflexivity].
    apply star_one. apply step_skip_call; [exact Hcc | apply empty_env_free_list].
Qed.

(* -------------------------------------------------------------------------- *)
(* 7. f_le_wr64 refinement                                                    *)
(* -------------------------------------------------------------------------- *)

Lemma f_le_wr64_correct : forall m bp o_base len f ea (v : int64),
  byte_array_rw m bp o_base len f ->
  0 <= ea -> ea + 8 <= len ->
  exists m',
    exec_call ge (Internal f_le_wr64)
      (Vptr bp (Ptrofs.repr (o_base + ea)) :: Vlong v :: nil) m
      Vundef m' /\
    byte_array_rw m' bp o_base len (mem_upd8 f ea (Int64.unsigned v)) /\
    Mem.unchanged_on (not_in_range bp (o_base + ea) (o_base + ea + 8)) m m'.
Proof.
  intros m bp o_base len f ea v Hmem Hea Hlen.
  destruct find_funct_le_wr32 as [b_wr32 [Hsym_wr32 Hfun_wr32]].
  destruct Hmem as (Ho & Hmax & Hvb & Hperm & Hld).
  assert (Hmem0 : byte_array_rw m bp o_base len f) by (repeat split; assumption).
  set (lo32 := Int.repr (Int64.unsigned v)).
  set (hi32 := Int.repr (Int64.unsigned (Int64.shru v (Int64.repr 32)))).
  destruct (f_le_wr32_correct m bp o_base len f ea lo32 Hmem0 ltac:(lia) ltac:(lia))
    as [m1 [Hcall1 [Hmem1 Hunc1]]].
  destruct (f_le_wr32_correct m1 bp o_base len _ (ea + 4) hi32 Hmem1 ltac:(lia) ltac:(lia))
    as [m2 [Hcall2 [Hmem2 Hunc2]]].
  exists m2.
  assert (Hunc : Mem.unchanged_on (not_in_range bp (o_base + ea) (o_base + ea + 8)) m m2).
  { eapply Mem.unchanged_on_trans.
    - eapply Mem.unchanged_on_implies; [exact Hunc1 |].
      intros b p [Hne | [Hlt | Hge]] _; unfold not_in_range; [left; exact Hne | right; left; lia | right; right; lia].
    - eapply Mem.unchanged_on_implies; [exact Hunc2 |].
      intros b p [Hne | [Hlt | Hge]] _; unfold not_in_range; [left; exact Hne | right; left; lia | right; right; lia]. }
  assert (Hmem2' : byte_array_rw m2 bp o_base len (mem_upd8 f ea (Int64.unsigned v))).
  { destruct Hmem2 as (Ho2 & Hmax2 & Hvb2 & Hperm2 & Hld2).
    refine (conj Ho2 (conj Hmax2 (conj Hvb2 (conj Hperm2 _)))).
    intros i Hi. rewrite Hld2 by exact Hi.
    f_equal. f_equal. f_equal. f_equal.
    unfold mem_upd4, mem_upd8, lo32, hi32.
    repeat match goal with |- context [Z.eqb i ?x] => destruct (Z.eqb_spec i x) end;
    try lia; try reflexivity.
    - change 4 with (4 + 0). apply (int64_shru_32_byte v 0 ltac:(lia)).
    - change 5 with (4 + 1). apply (int64_shru_32_byte v 1 ltac:(lia)).
    - change 6 with (4 + 2). apply (int64_shru_32_byte v 2 ltac:(lia)).
    - change 7 with (4 + 3). apply (int64_shru_32_byte v 3 ltac:(lia)).
    - apply le_byte_of_Z_low32. lia.
    - apply le_byte_of_Z_low32. lia.
    - apply le_byte_of_Z_low32. lia.
    - apply le_byte_of_Z_low32. lia. }
  refine (conj _ (conj Hmem2' Hunc)).
  intros k Hcc.
  set (le0 := PTree.set _v (Vlong v) (PTree.set _p (Vptr bp (Ptrofs.repr (o_base + ea)))
                (create_undef_temps (fn_temps f_le_wr64)))).
  eapply step_call_internal_novars with (le := le0); try exact Hcc; try reflexivity.
  - repeat constructor; intro H; simpl in H; intuition discriminate.
  - intros x y Hx Hy. simpl in Hy. contradiction.
  - assert (Hstmt : exec_stmt ge f_le_wr64 empty_env f_le_wr64.(fn_body) le0 m le0 m2).
    { unfold f_le_wr64; simpl fn_body.
      eapply exec_seq.
      - eapply exec_call_stmt with (fd := Internal f_le_wr32);
          [reflexivity | apply eval_global_fun; [exact Hsym_wr32 | reflexivity] | | exact Hfun_wr32 | reflexivity | exact Hcall1].
        econstructor.
        + apply eval_Etempvar. subst le0. rewrite PTree.gso by discriminate. rewrite PTree.gss. reflexivity.
        + reflexivity.
        + econstructor.
          * eapply eval_Ecast.
            -- eapply eval_Ebinop;
                 [apply eval_Etempvar; subst le0; rewrite PTree.gss; reflexivity
                 | apply eval_Econst_int | c_eval; reflexivity].
            -- c_eval. unfold lo32. rewrite int64_and_mask32_low. reflexivity.
          * reflexivity.
          * constructor.
      - simpl set_opttemp.
        change le0 with (set_opttemp None Vundef le0) at 2.
        eapply exec_call_stmt with (fd := Internal f_le_wr32);
          [reflexivity | apply eval_global_fun; [exact Hsym_wr32 | reflexivity] | | exact Hfun_wr32 | reflexivity |].
        + econstructor.
          * eapply eval_ptr_add_u8_uint;
              [subst le0; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity
              | lia | change Int.max_unsigned with 4294967295; lia | lia].
          * reflexivity.
          * econstructor.
            -- eapply eval_Ecast.
               ++ eapply eval_Ebinop;
                    [apply eval_Etempvar; subst le0; rewrite PTree.gss; reflexivity
                    | apply eval_Econst_int | c_eval; reflexivity].
               ++ c_eval. reflexivity.
            -- reflexivity.
            -- constructor.
        + rewrite <- Z.add_assoc. exact Hcall2. }
    eapply star_trans; [apply Hstmt | | reflexivity].
    apply star_one. apply step_skip_call; [exact Hcc | apply empty_env_free_list].
Qed.

(* -------------------------------------------------------------------------- *)
(* 8. f_vm_ret refinement                                                     *)
(* -------------------------------------------------------------------------- *)

Lemma f_vm_ret_correct : forall m b_out o_out st trap pc used,
  vm_out_writable m b_out o_out ->
  0 <= st <= Int.max_unsigned ->
  0 <= trap <= Int.max_unsigned ->
  0 <= pc <= Int.max_unsigned ->
  0 <= used <= Int64.max_unsigned ->
  exists m',
    exec_call ge (Internal f_vm_ret)
      (Vptr b_out (Ptrofs.repr o_out) ::
       Vint (Int.repr st) :: Vint (Int.repr trap) ::
       Vint (Int.repr pc) :: Vlong (Int64.repr used) :: nil) m
      (Vint (Int.repr st)) m' /\
    vm_out_at m' b_out o_out st trap pc used /\
    Mem.unchanged_on (not_in_range b_out o_out (o_out + 24)) m m'.
Proof.
  intros m b_out o_out st trap pc used (Hal & Ho & Hmax & Hvb & Hperm) Hst Htr Hpc Hused.
  destruct cenv_VmOut_fields as [co [Hco [Hf0 [Hf4 [Hf8 [Hf12 Hf16]]]]]].
  assert (Hva0 : Mem.valid_access m Mint32 b_out o_out Writable).
  { split; [intros p Hp; apply Hperm; change (size_chunk Mint32) with 4 in Hp; lia
           | change (align_chunk Mint32) with 4; destruct Hal as [q ->]; exists (2 * q); lia]. }
  destruct (Mem.valid_access_store m Mint32 b_out o_out (Vint (Int.repr st)) Hva0) as [m1 Hst0].
  assert (Hva4 : Mem.valid_access m1 Mint32 b_out (o_out + 4) Writable).
  { split; [intros p Hp; eapply Mem.perm_store_1; [exact Hst0 | apply Hperm; change (size_chunk Mint32) with 4 in Hp; lia]
           | change (align_chunk Mint32) with 4; destruct Hal as [q ->]; exists (2 * q + 1); lia]. }
  destruct (Mem.valid_access_store m1 Mint32 b_out (o_out + 4) (Vint (Int.repr trap)) Hva4) as [m2 Hst4].
  assert (Hva8 : Mem.valid_access m2 Mint32 b_out (o_out + 8) Writable).
  { split; [intros p Hp; eapply Mem.perm_store_1; [exact Hst4 | eapply Mem.perm_store_1; [exact Hst0 | apply Hperm; change (size_chunk Mint32) with 4 in Hp; lia]]
           | change (align_chunk Mint32) with 4; destruct Hal as [q ->]; exists (2 * q + 2); lia]. }
  destruct (Mem.valid_access_store m2 Mint32 b_out (o_out + 8) (Vint (Int.repr pc)) Hva8) as [m3 Hst8].
  assert (Hva12 : Mem.valid_access m3 Mint32 b_out (o_out + 12) Writable).
  { split; [intros p Hp; eapply Mem.perm_store_1; [exact Hst8 | eapply Mem.perm_store_1; [exact Hst4 | eapply Mem.perm_store_1; [exact Hst0 | apply Hperm; change (size_chunk Mint32) with 4 in Hp; lia]]]
           | change (align_chunk Mint32) with 4; destruct Hal as [q ->]; exists (2 * q + 3); lia]. }
  destruct (Mem.valid_access_store m3 Mint32 b_out (o_out + 12) (Vint Int.zero) Hva12) as [m4 Hst12].
  assert (Hva16 : Mem.valid_access m4 Mint64 b_out (o_out + 16) Writable).
  { split; [intros p Hp; eapply Mem.perm_store_1; [exact Hst12 | eapply Mem.perm_store_1; [exact Hst8 | eapply Mem.perm_store_1; [exact Hst4 | eapply Mem.perm_store_1; [exact Hst0 | apply Hperm; change (size_chunk Mint64) with 8 in Hp; lia]]]]
           | change (align_chunk Mint64) with 8; destruct Hal as [q ->]; exists (q + 2); lia]. }
  destruct (Mem.valid_access_store m4 Mint64 b_out (o_out + 16) (Vlong (Int64.repr used)) Hva16) as [m5 Hst16].
  exists m5.
  assert (Hunc : Mem.unchanged_on (not_in_range b_out o_out (o_out + 24)) m m5).
  { eapply Mem.unchanged_on_trans;
      [eapply Mem.store_unchanged_on; [exact Hst0 | intros p Hp [Hne|[Hlt|Hge]]; change (size_chunk Mint32) with 4 in Hp; lia || contradiction] |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.store_unchanged_on; [exact Hst4 | intros p Hp [Hne|[Hlt|Hge]]; change (size_chunk Mint32) with 4 in Hp; lia || contradiction] |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.store_unchanged_on; [exact Hst8 | intros p Hp [Hne|[Hlt|Hge]]; change (size_chunk Mint32) with 4 in Hp; lia || contradiction] |].
    eapply Mem.unchanged_on_trans;
      [eapply Mem.store_unchanged_on; [exact Hst12 | intros p Hp [Hne|[Hlt|Hge]]; change (size_chunk Mint32) with 4 in Hp; lia || contradiction] |].
    eapply Mem.store_unchanged_on; [exact Hst16 | intros p Hp [Hne|[Hlt|Hge]]; change (size_chunk Mint64) with 8 in Hp; lia || contradiction]. }
  assert (Hout : vm_out_at m5 b_out o_out st trap pc used).
  { unfold vm_out_at, vm_out_writable.
    repeat split; try assumption.
    - eapply Mem.store_valid_block_1; [exact Hst16 | eapply Mem.store_valid_block_1; [exact Hst12 | eapply Mem.store_valid_block_1; [exact Hst8 | eapply Mem.store_valid_block_1; [exact Hst4 | eapply Mem.store_valid_block_1; [exact Hst0 | exact Hvb]]]]].
    - intros p Hp.
      eapply Mem.perm_store_1; [exact Hst16 | eapply Mem.perm_store_1; [exact Hst12 | eapply Mem.perm_store_1; [exact Hst8 | eapply Mem.perm_store_1; [exact Hst4 | eapply Mem.perm_store_1; [exact Hst0 | apply Hperm; exact Hp]]]]].
    - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst16) by (right; change (size_chunk Mint32) with 4; change (size_chunk Mint64) with 8; lia).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst12) by (right; change (size_chunk Mint32) with 4; lia).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst8)  by (right; change (size_chunk Mint32) with 4; lia).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst4)  by (right; change (size_chunk Mint32) with 4; lia).
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst0). reflexivity.
    - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst16) by (right; change (size_chunk Mint32) with 4; change (size_chunk Mint64) with 8; lia).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst12) by (right; change (size_chunk Mint32) with 4; lia).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst8)  by (right; change (size_chunk Mint32) with 4; lia).
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst4). reflexivity.
    - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst16) by (right; change (size_chunk Mint32) with 4; change (size_chunk Mint64) with 8; lia).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst12) by (right; change (size_chunk Mint32) with 4; lia).
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst8). reflexivity.
    - rewrite (Mem.load_store_other _ _ _ _ _ _ Hst16) by (right; change (size_chunk Mint32) with 4; change (size_chunk Mint64) with 8; lia).
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst12). reflexivity.
    - rewrite (Mem.load_store_same _ _ _ _ _ _ Hst16). reflexivity. }
  refine (conj _ (conj Hout Hunc)).
  intros k Hcc.
  set (le0 := PTree.set _used (Vlong (Int64.repr used))
             (PTree.set _pc (Vint (Int.repr pc))
             (PTree.set _trap (Vint (Int.repr trap))
             (PTree.set _st (Vint (Int.repr st))
             (PTree.set _out (Vptr b_out (Ptrofs.repr o_out))
               (create_undef_temps (fn_temps f_vm_ret))))))).
  eapply step_call_internal_novars with (le := le0); try exact Hcc; try reflexivity.
  - repeat constructor; intro H; simpl in H; intuition discriminate.
  - intros x y Hx Hy. simpl in Hy. contradiction.
  - assert (Hstmt : exec_stmt_ret ge f_vm_ret empty_env f_vm_ret.(fn_body) le0 m
                      (Vint (Int.repr st)) m5).
    { unfold f_vm_ret; simpl fn_body.
      eapply exec_seq_ret2.
      - eapply exec_assign.
        + eapply eval_Efield_struct; [eapply eval_Elvalue; [apply eval_Ederef; apply eval_Etempvar; subst le0; rewrite !PTree.gso by discriminate; rewrite PTree.gss; reflexivity | apply deref_loc_copy; reflexivity] | reflexivity | exact Hco | exact Hf0].
        + apply eval_Etempvar. subst le0. rewrite !PTree.gso by discriminate. rewrite PTree.gss. reflexivity.
        + reflexivity.
        + eapply assign_loc_value; [reflexivity |].
          simpl. rewrite ptrofs_add_repr by lia. rewrite Ptrofs.unsigned_repr by lia. rewrite Z.add_0_r. exact Hst0.
      - eapply exec_seq_ret2.
        + eapply exec_assign.
          * eapply eval_Efield_struct; [eapply eval_Elvalue; [apply eval_Ederef; apply eval_Etempvar; subst le0; rewrite !PTree.gso by discriminate; rewrite PTree.gss; reflexivity | apply deref_loc_copy; reflexivity] | reflexivity | exact Hco | exact Hf4].
          * apply eval_Etempvar. subst le0. rewrite !PTree.gso by discriminate. rewrite PTree.gss. reflexivity.
          * reflexivity.
          * eapply assign_loc_value; [reflexivity |].
            simpl. rewrite ptrofs_add_repr by lia. rewrite Ptrofs.unsigned_repr by lia. exact Hst4.
        + eapply exec_seq_ret2.
          * eapply exec_assign.
            -- eapply eval_Efield_struct; [eapply eval_Elvalue; [apply eval_Ederef; apply eval_Etempvar; subst le0; rewrite !PTree.gso by discriminate; rewrite PTree.gss; reflexivity | apply deref_loc_copy; reflexivity] | reflexivity | exact Hco | exact Hf8].
            -- apply eval_Etempvar. subst le0. rewrite !PTree.gso by discriminate. rewrite PTree.gss. reflexivity.
            -- reflexivity.
            -- eapply assign_loc_value; [reflexivity |].
               simpl. rewrite ptrofs_add_repr by lia. rewrite Ptrofs.unsigned_repr by lia. exact Hst8.
          * eapply exec_seq_ret2.
            -- eapply exec_assign.
               ++ eapply eval_Efield_struct; [eapply eval_Elvalue; [apply eval_Ederef; apply eval_Etempvar; subst le0; rewrite !PTree.gso by discriminate; rewrite PTree.gss; reflexivity | apply deref_loc_copy; reflexivity] | reflexivity | exact Hco | exact Hf12].
               ++ apply eval_Econst_int.
               ++ reflexivity.
               ++ eapply assign_loc_value; [reflexivity |].
                  simpl. rewrite ptrofs_add_repr by lia. rewrite Ptrofs.unsigned_repr by lia. exact Hst12.
            -- eapply exec_seq_ret2.
               ++ eapply exec_assign.
                  ** eapply eval_Efield_struct; [eapply eval_Elvalue; [apply eval_Ederef; apply eval_Etempvar; subst le0; rewrite !PTree.gso by discriminate; rewrite PTree.gss; reflexivity | apply deref_loc_copy; reflexivity] | reflexivity | exact Hco | exact Hf16].
                  ** apply eval_Etempvar. subst le0. rewrite PTree.gss. reflexivity.
                  ** reflexivity.
                  ** eapply assign_loc_value; [reflexivity |].
                     simpl. rewrite ptrofs_add_repr by lia. rewrite Ptrofs.unsigned_repr by lia. exact Hst16.
               ++ eapply exec_return_some with (v := Vint (Int.repr st)); [| reflexivity | apply empty_env_free_list].
                  apply eval_Etempvar. subst le0. rewrite !PTree.gso by discriminate. rewrite PTree.gss. reflexivity. }
    pose proof (Hstmt k) as Hs.
    rewrite call_cont_id in Hs by exact Hcc. exact Hs.
Qed.
