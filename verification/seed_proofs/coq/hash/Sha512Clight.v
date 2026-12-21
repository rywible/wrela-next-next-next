(* Sha512Clight.v: CompCert Clight.step2 refinement proofs for
   rd_be64, wr_be64, sha512_compress, sha512_init, sha512_update, and sha512_final
   in core/seed/hash.c (hash_clight.v) against FIPS 180-4 Sha512Spec.v. *)

From Coq Require Import List ZArith Bool Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory
                             Globalenvs Events Smallstep Ctypes Cop Clight Clightdefs.
Require Import ByteOps Sha512Spec Sha3Spec HashV2Spec hash_clight ClightMem ClightUtil.
Import ListNotations.

Open Scope Z_scope.

(* ---- 1. f_rd_be64 refinement ---- *)

Lemma rd_be64_correct : forall m bp op bs,
  0 <= op ->
  op + 8 <= Ptrofs.max_unsigned ->
  length bs = 8%nat ->
  bytes_at m bp op bs ->
  exec_call_cc ge (Internal f_rd_be64) [Vptr bp (Ptrofs.repr op)] m
    (Vlong (be64_of_bytes bs)) m.
Proof.
  intros m bp op bs Hop1 Hop2 Hlen Hbytes.
  set (le0 := PTree.set _p (Vptr bp (Ptrofs.repr op)) (create_undef_temps (fn_temps f_rd_be64))).
  assert (Hld : forall k, (k < 8)%nat ->
    Mem.load Mint8unsigned m bp (op + Z.of_nat k) =
    Some (Vint (Int.repr (Byte.unsigned (nth_byte bs k))))).
  { intros k Hk. apply bytes_at_load_u8; [lia | exact Hbytes]. }
  assert (Hstep_k : forall le id k,
    le ! _p = Some (Vptr bp (Ptrofs.repr op)) ->
    (k < 8)%nat ->
    exec_stmt ge f_rd_be64 empty_env
      (Sset id (Ederef (Ebinop Oadd (Etempvar _p (tptr tuchar))
                               (Econst_int (Int.repr (Z.of_nat k)) tint) (tptr tuchar)) tuchar))
      le m (PTree.set id (Vint (Int.repr (Byte.unsigned (nth_byte bs k)))) le) m).
  { intros le id k Hp Hk.
    apply exec_set.
    eapply eval_deref_load_u8 with (b := bp) (ofs := op + Z.of_nat k);
      [| lia | apply Hld; exact Hk].
    eapply eval_ptr_add_u8_u32;
      [left; reflexivity | right; reflexivity | change Int.max_signed with 2147483647; lia |
       apply eval_Etempvar; exact Hp | reflexivity | apply eval_Econst_int | reflexivity]. }
  eapply exec_fn_return_8sets with (le0 := le0) (v := Vlong (be64_of_bytes bs)).
  - reflexivity.
  - reflexivity.
  - apply list_norepet_ident_b_sound; vm_compute; reflexivity.
  - apply list_disjoint_ident_b_sound; vm_compute; reflexivity.
  - reflexivity.
  - apply (Hstep_k le0 _t'1 0%nat); [reflexivity | lia].
  - apply (Hstep_k _ _t'2 1%nat); [reflexivity | lia].
  - apply (Hstep_k _ _t'3 2%nat); [reflexivity | lia].
  - apply (Hstep_k _ _t'4 3%nat); [reflexivity | lia].
  - apply (Hstep_k _ _t'5 4%nat); [reflexivity | lia].
  - apply (Hstep_k _ _t'6 5%nat); [reflexivity | lia].
  - apply (Hstep_k _ _t'7 6%nat); [reflexivity | lia].
  - apply (Hstep_k _ _t'8 7%nat); [reflexivity | lia].
  - unfold be64_of_bytes, be64_of_8.
    repeat (apply (eval_u64_binop empty_env _ m Oor); [| reflexivity | | reflexivity]);
      try (eapply eval_u64_shl; [right; reflexivity | lia | | reflexivity | apply eval_Econst_int | reflexivity]);
      (eapply eval_cast_u8_to_u64; [apply eval_Etempvar; reflexivity | reflexivity]).
  - reflexivity.
Qed.

(* ---- 2. f_wr_be64 refinement ---- *)

Lemma wr_be64_loop_correct : forall bp op v rem i le m,
  0 <= op ->
  op + 8 <= Ptrofs.max_unsigned ->
  (i + rem = 8)%nat ->
  writable_region m bp op 8 ->
  bytes_at m bp op (firstn i (be64_to_bytes v)) ->
  le ! _p = Some (Vptr bp (Ptrofs.repr op)) ->
  le ! _v = Some (Vlong v) ->
  le ! _i = Some (Vint (Int.repr (Z.of_nat i))) ->
  exists le' m',
    exec_stmt ge f_wr_be64 empty_env
      (Sloop
        (Ssequence
          (Sifthenelse (Ebinop Olt (Etempvar _i tuint) (Econst_int (Int.repr 8) tuint) tint)
            Sskip Sbreak)
          (Sassign
            (Ederef (Ebinop Oadd (Etempvar _p (tptr tuchar)) (Etempvar _i tuint) (tptr tuchar)) tuchar)
            (Ecast
              (Ebinop Oshr (Etempvar _v tulong)
                (Ebinop Osub (Econst_int (Int.repr 56) tuint)
                  (Ebinop Omul (Econst_int (Int.repr 8) tuint) (Etempvar _i tuint) tuint) tuint)
                tulong) tuchar)))
        (Sset _i (Ebinop Oadd (Etempvar _i tuint) (Econst_int (Int.repr 1) tint) tuint)))
      le m le' m' /\
    bytes_at m' bp op (be64_to_bytes v) /\
    mem_frame (outside_range bp op 8) m m'.
Proof.
  intros bp op v rem.
  induction rem as [|rem IH]; intros i le m Hop1 Hop2 Hsum Hwr Hbytes Hp Hv Hi.
  - assert (Hi8 : i = 8%nat) by lia. subst i.
    exists le, m. splits.
    + eapply exec_for_done.
      * eapply (eval_u32_cmp empty_env le m Olt) with (x := 8) (y := 8);
          [change Int.max_unsigned with 4294967295; lia |
           change Int.max_unsigned with 4294967295; lia |
           apply eval_Etempvar; exact Hi | reflexivity |
           apply eval_Econst_int | reflexivity | left; reflexivity].
      * apply bool_val_of_bool.
    + rewrite firstn_all2 in Hbytes by (rewrite be64_to_bytes_length; lia). exact Hbytes.
    + apply mem_frame_refl.
  - assert (Hilt : (i < 8)%nat) by lia.
    set (sh := 56 - 8 * Z.of_nat i).
    set (bval := Int.zero_ext 8 (Int.repr (Int64.unsigned (Int64.shru v (Int64.repr sh))))).
    destruct (writable_store_exists Mint8unsigned m bp (op + Z.of_nat i) (Vint bval))
      as [m1 Hst1].
    { simpl. apply Z.divide_1_l. }
    { eapply writable_subrange; [exact Hwr | lia | change (size_chunk Mint8unsigned) with 1; lia]. }
    assert (Hf1 : mem_frame (outside_range bp op 8) m m1).
    { eapply mem_frame_outside_sub;
        [| | apply (mem_frame_store _ _ _ _ _ _ Hst1)];
        change (size_chunk Mint8unsigned) with 1; lia. }
    assert (Hwr1 : writable_region m1 bp op 8).
    { eapply mem_frame_writable_region; [exact Hf1 | eapply valid_block_of_writable; [exact Hwr | lia] | exact Hwr]. }
    assert (Hbytes1 : bytes_at m1 bp op (firstn (S i) (be64_to_bytes v))).
    { rewrite (firstn_S_nth byte (be64_to_bytes v) i Byte.zero) by (rewrite be64_to_bytes_length; lia).
      replace (nth i (be64_to_bytes v) Byte.zero) with (Byte.repr (Int.unsigned bval)).
      - apply bytes_at_store_u8_extend with (m := m); [exact Hbytes |].
        rewrite length_firstn, be64_to_bytes_length.
        replace (Nat.min i 8) with i by lia. exact Hst1.
      - unfold bval. rewrite int_zero_ext_8_byte.
        symmetry. apply nth_be64_to_bytes; exact Hilt. }
    set (le1 := PTree.set _i (Vint (Int.repr (Z.of_nat (S i)))) le).
    destruct (IH (S i) le1 m1 Hop1 Hop2 ltac:(lia) Hwr1 Hbytes1
                ltac:(unfold le1; rewrite PTree.gso by neq_ident; exact Hp)
                ltac:(unfold le1; rewrite PTree.gso by neq_ident; exact Hv)
                ltac:(unfold le1; rewrite PTree.gss; reflexivity))
      as [le' [m' [Hloop [Hb' Hf2]]]].
    exists le', m'. splits; [| exact Hb' | eapply mem_frame_trans; eauto].
    eapply exec_for_iter with (le1 := le) (m1 := m1) (le2 := le1) (m2 := m1).
    + eapply (eval_u32_cmp empty_env le m Olt) with (x := Z.of_nat i) (y := 8);
        [change Int.max_unsigned with 4294967295; lia |
         change Int.max_unsigned with 4294967295; lia |
         apply eval_Etempvar; exact Hi | reflexivity |
         apply eval_Econst_int | reflexivity | left; reflexivity].
    + cbv beta iota. rewrite (proj2 (Z.ltb_lt (Z.of_nat i) 8) ltac:(lia)). apply bool_val_of_bool.
    + eapply exec_assign_deref_u8 with (b := bp) (ofs := op + Z.of_nat i) (v := bval) (ty2 := tuchar).
      * eapply eval_ptr_add_u8_uint;
          [left; reflexivity | change Int.max_unsigned with 4294967295; lia |
           apply eval_Etempvar; exact Hp | reflexivity | apply eval_Etempvar; exact Hi | reflexivity].
      * lia.
      * unfold bval. eapply eval_cast_u64_to_u8; [| reflexivity].
        eapply eval_u64_shr;
          [left; reflexivity | unfold sh; lia |
           apply eval_Etempvar; exact Hv | reflexivity | | reflexivity].
        unfold sh. eapply eval_u32_sub;
          [lia | change Int.max_unsigned with 4294967295; lia |
           apply eval_Econst_int | reflexivity | | reflexivity].
        eapply eval_u32_mul;
          [change Int.max_unsigned with 4294967295; lia |
           change Int.max_unsigned with 4294967295; lia |
           apply eval_Econst_int | reflexivity | apply eval_Etempvar; exact Hi | reflexivity].
      * left; reflexivity.
      * reflexivity.
      * unfold bval. rewrite int_zero_ext_8_idem. exact Hst1.
    + unfold le1. replace (Z.of_nat (S i)) with (Z.of_nat i + 1) by lia.
      apply exec_set.
      eapply eval_u32_add;
        [right; reflexivity | change Int.max_unsigned with 4294967295; lia |
         change Int.max_signed with 2147483647; lia |
         apply eval_Etempvar; exact Hi | reflexivity | apply eval_Econst_int | reflexivity].
    + exact Hloop.
Qed.

Lemma wr_be64_correct : forall m bp op v,
  0 <= op ->
  op + 8 <= Ptrofs.max_unsigned ->
  writable_region m bp op 8 ->
  exists m',
    exec_call_cc ge (Internal f_wr_be64) [Vptr bp (Ptrofs.repr op); Vlong v] m Vundef m' /\
    bytes_at m' bp op (be64_to_bytes v) /\
    mem_frame (outside_range bp op 8) m m'.
Proof.
  intros m bp op v Hop1 Hop2 Hwr.
  set (le0 := PTree.set _v (Vlong v) (PTree.set _p (Vptr bp (Ptrofs.repr op))
                (create_undef_temps (fn_temps f_wr_be64)))).
  set (le1 := PTree.set _i (Vint (Int.repr 0)) le0).
  destruct (wr_be64_loop_correct bp op v 8%nat 0%nat le1 m Hop1 Hop2 eq_refl Hwr
              (bytes_at_nil m bp op)
              ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity))
    as [le' [m' [Hloop [Hb' Hf]]]].
  exists m'. splits; [| exact Hb' | exact Hf].
  eapply exec_fn_void_novars with (le0 := le0) (le1 := le').
  - reflexivity.
  - apply list_norepet_ident_b_sound; vm_compute; reflexivity.
  - apply list_disjoint_ident_b_sound; vm_compute; reflexivity.
  - reflexivity.
  - eapply exec_seq; [| exact Hloop].
    apply exec_set. apply eval_Econst_int.
Qed.

(* ---- 3. f_sha512_compress refinement ---- *)

Lemma sha512_compress_loop1 : forall bw bblk oblk blk rem i le m,
  0 <= oblk ->
  oblk + 128 <= Ptrofs.max_unsigned ->
  length blk = 128%nat ->
  bw <> bblk ->
  (i + rem = 16)%nat ->
  writable_region m bw 0 640 ->
  bytes_at m bblk oblk blk ->
  words64_at m bw 0 (firstn i (sha512_schedule blk)) ->
  le ! _blk = Some (Vptr bblk (Ptrofs.repr oblk)) ->
  le ! _i = Some (Vint (Int.repr (Z.of_nat i))) ->
  exists le' m',
    exec_stmt ge f_sha512_compress (PTree.set _w (bw, tarray tulong 80) empty_env)
      (Sloop
        (Ssequence
          (Sifthenelse (Ebinop Olt (Etempvar _i tuint) (Econst_int (Int.repr 16) tuint) tint)
            Sskip Sbreak)
          (Ssequence
            (Scall (Some _t'1)
              (Evar _rd_be64 (Tfunction ((tptr tuchar) :: nil) tulong cc_default))
              ((Ebinop Oadd (Etempvar _blk (tptr tuchar))
                 (Ebinop Omul (Econst_int (Int.repr 8) tuint) (Etempvar _i tuint) tuint)
                 (tptr tuchar)) :: nil))
            (Sassign
              (Ederef (Ebinop Oadd (Evar _w (tarray tulong 80)) (Etempvar _i tuint) (tptr tulong)) tulong)
              (Etempvar _t'1 tulong))))
        (Sset _i (Ebinop Oadd (Etempvar _i tuint) (Econst_int (Int.repr 1) tint) tuint)))
      le m le' m' /\
    (forall id, id <> _i -> id <> _t'1 -> le' ! id = le ! id) /\
    words64_at m' bw 0 (firstn 16 (sha512_schedule blk)) /\
    mem_frame (outside_range bw 0 640) m m'.
Proof.
  intros bw bblk oblk blk rem.
  set (e := PTree.set _w (bw, tarray tulong 80) empty_env).
  induction rem as [|rem IH]; intros i le m Ho1 Ho2 Hblk Hne Hsum Hwr Hbytes Hw Hle_blk Hle_i.
  - assert (Hi16 : i = 16%nat) by lia. subst i.
    exists le, m. splits; [| auto | exact Hw | apply mem_frame_refl].
    eapply exec_for_done.
    + eapply (eval_u32_cmp e le m Olt) with (x := 16) (y := 16);
        [change Int.max_unsigned with 4294967295; lia |
         change Int.max_unsigned with 4294967295; lia |
         apply eval_Etempvar; exact Hle_i | reflexivity |
         apply eval_Econst_int | reflexivity | left; reflexivity].
    + apply bool_val_of_bool.
  - assert (Hilt : (i < 16)%nat) by lia.
    set (sl := slice blk (8 * i)%nat 8%nat).
    assert (Hsl_len : length sl = 8%nat) by (apply slice_length; lia).
    assert (Hsl_bytes : bytes_at m bblk (oblk + 8 * Z.of_nat i) sl).
    { replace (8 * Z.of_nat i) with (Z.of_nat (8 * i)) by lia.
      apply bytes_at_slice; [lia | exact Hbytes]. }
    set (wi := be64_of_bytes sl).
    destruct find_funct_rd_be64 as [brd [Hsym_rd Hfun_rd]].
    set (le1 := PTree.set _t'1 (Vlong wi) le).
    destruct (writable_store_exists Mint64 m bw (8 * Z.of_nat i) (Vlong wi)) as [m1 Hst1].
    { change (align_chunk Mint64) with 8. exists (Z.of_nat i); lia. }
    { eapply writable_subrange; [exact Hwr | lia | change (size_chunk Mint64) with 8; lia]. }
    assert (Hf1 : mem_frame (outside_range bw 0 640) m m1).
    { eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst1)];
        change (size_chunk Mint64) with 8; lia. }
    assert (Hwr1 : writable_region m1 bw 0 640).
    { eapply mem_frame_writable_region; [exact Hf1 | eapply valid_block_of_writable; [exact Hwr | lia] | exact Hwr]. }
    assert (Hbytes1 : bytes_at m1 bblk oblk blk).
    { eapply mem_frame_bytes_at; [exact Hf1 | intros p _; left; auto | exact Hbytes]. }
    assert (Hw1 : words64_at m1 bw 0 (firstn (S i) (sha512_schedule blk))).
    { rewrite (firstn_S_nth_i64 (sha512_schedule blk) i)
        by (rewrite sha512_schedule_length; lia).
      rewrite sha512_schedule_lt16 by exact Hilt.
      change (be64_of_bytes (slice blk (8 * i)%nat 8%nat)) with wi.
      eapply words64_at_store_extend; [exact Hw |].
      rewrite length_firstn, sha512_schedule_length.
      replace (Nat.min i 80) with i by lia.
      rewrite Z.add_0_l. exact Hst1. }
    set (le2 := PTree.set _i (Vint (Int.repr (Z.of_nat (S i)))) le1).
    destruct (IH (S i) le2 m1 Ho1 Ho2 Hblk Hne ltac:(lia) Hwr1 Hbytes1 Hw1
                ltac:(unfold le2, le1; rewrite !PTree.gso by neq_ident; exact Hle_blk)
                ltac:(unfold le2; rewrite PTree.gss; reflexivity))
      as [le' [m' [Hloop [Hpres [Hw' Hf2]]]]].
    exists le', m'. splits; [| | exact Hw' | eapply mem_frame_trans; eauto].
    + eapply exec_for_iter with (le1 := le1) (m1 := m1) (le2 := le2) (m2 := m1).
      * eapply (eval_u32_cmp e le m Olt) with (x := Z.of_nat i) (y := 16);
          [change Int.max_unsigned with 4294967295; lia |
           change Int.max_unsigned with 4294967295; lia |
           apply eval_Etempvar; exact Hle_i | reflexivity |
           apply eval_Econst_int | reflexivity | left; reflexivity].
      * cbv beta iota. rewrite (proj2 (Z.ltb_lt (Z.of_nat i) 16) ltac:(lia)). apply bool_val_of_bool.
      * eapply exec_seq.
        -- eapply exec_call_stmt_cc with
             (vf := Vptr brd Ptrofs.zero)
             (vargs := [Vptr bblk (Ptrofs.repr (oblk + 8 * Z.of_nat i))])
             (vres := Vlong wi).
           ++ reflexivity.
           ++ eapply eval_var_global_fun; [unfold e; rewrite PTree.gso by neq_ident; apply PTree.gempty | exact Hsym_rd].
           ++ eapply eval_Econs with (v1 := Vptr bblk (Ptrofs.repr (oblk + 8 * Z.of_nat i))); [| reflexivity | constructor].
              eapply eval_ptr_add_u8_uint;
                [left; reflexivity | change Int.max_unsigned with 4294967295; lia |
                 apply eval_Etempvar; exact Hle_blk | reflexivity | | reflexivity].
              eapply eval_u32_mul;
                [change Int.max_unsigned with 4294967295; lia |
                 change Int.max_unsigned with 4294967295; lia |
                 apply eval_Econst_int | reflexivity | apply eval_Etempvar; exact Hle_i | reflexivity].
           ++ exact Hfun_rd.
           ++ reflexivity.
           ++ apply rd_be64_correct; [lia | lia | exact Hsl_len | exact Hsl_bytes].
        -- eapply exec_assign_deref_u64 with (b := bw) (ofs := 0 + 8 * Z.of_nat i) (v := wi).
           ++ eapply eval_ptr_add_u64_u32;
                [right; exists 80; reflexivity | left; reflexivity |
                 change Int.max_signed with 2147483647; lia |
                 apply eval_var_local_array; unfold e; rewrite PTree.gss; reflexivity |
                 reflexivity | apply eval_Etempvar; unfold le1; rewrite PTree.gso by neq_ident; exact Hle_i | reflexivity].
           ++ change Ptrofs.max_unsigned with 18446744073709551615. lia.
           ++ apply eval_Etempvar. unfold le1; rewrite PTree.gss; reflexivity.
           ++ reflexivity.
           ++ rewrite Z.add_0_l. exact Hst1.
      * unfold le2. replace (Z.of_nat (S i)) with (Z.of_nat i + 1) by lia.
        apply exec_set.
        eapply eval_u32_add;
          [right; reflexivity | change Int.max_unsigned with 4294967295; lia |
           change Int.max_signed with 2147483647; lia |
           apply eval_Etempvar; unfold le1; rewrite PTree.gso by neq_ident; exact Hle_i |
           reflexivity | apply eval_Econst_int | reflexivity].
      * exact Hloop.
    + intros id Hid1 Hid2. rewrite Hpres by assumption.
      unfold le2, le1. rewrite !PTree.gso by assumption. reflexivity.
Qed.

Lemma sha512_compress_loop2 : forall bw blk rem i le m,
  (16 <= i)%nat ->
  (i + rem = 80)%nat ->
  writable_region m bw 0 640 ->
  words64_at m bw 0 (firstn i (sha512_schedule blk)) ->
  le ! _i = Some (Vint (Int.repr (Z.of_nat i))) ->
  exists le' m',
    exec_stmt ge f_sha512_compress (PTree.set _w (bw, tarray tulong 80) empty_env)
      (Sloop
        (Ssequence
          (Sifthenelse (Ebinop Olt (Etempvar _i tuint) (Econst_int (Int.repr 80) tuint) tint)
            Sskip Sbreak)
          (Ssequence
            (Ssequence
              (Sset _t'19 (Ederef (Ebinop Oadd (Evar _w (tarray tulong 80)) (Ebinop Osub (Etempvar _i tuint) (Econst_int (Int.repr 15) tuint) tuint) (tptr tulong)) tulong))
              (Ssequence
                (Sset _t'20 (Ederef (Ebinop Oadd (Evar _w (tarray tulong 80)) (Ebinop Osub (Etempvar _i tuint) (Econst_int (Int.repr 15) tuint) tuint) (tptr tulong)) tulong))
                (Ssequence
                  (Sset _t'21 (Ederef (Ebinop Oadd (Evar _w (tarray tulong 80)) (Ebinop Osub (Etempvar _i tuint) (Econst_int (Int.repr 15) tuint) tuint) (tptr tulong)) tulong))
                  (Ssequence
                    (Sset _t'22 (Ederef (Ebinop Oadd (Evar _w (tarray tulong 80)) (Ebinop Osub (Etempvar _i tuint) (Econst_int (Int.repr 15) tuint) tuint) (tptr tulong)) tulong))
                    (Ssequence
                      (Sset _t'23 (Ederef (Ebinop Oadd (Evar _w (tarray tulong 80)) (Ebinop Osub (Etempvar _i tuint) (Econst_int (Int.repr 15) tuint) tuint) (tptr tulong)) tulong))
                      (Sset _s0
                        (Ebinop Oxor
                          (Ebinop Oxor
                            (Ebinop Oor (Ebinop Oshr (Etempvar _t'19 tulong) (Econst_int (Int.repr 1) tuint) tulong)
                                        (Ebinop Oshl (Etempvar _t'20 tulong) (Ebinop Osub (Econst_int (Int.repr 64) tuint) (Econst_int (Int.repr 1) tuint) tuint) tulong) tulong)
                            (Ebinop Oor (Ebinop Oshr (Etempvar _t'21 tulong) (Econst_int (Int.repr 8) tuint) tulong)
                                        (Ebinop Oshl (Etempvar _t'22 tulong) (Ebinop Osub (Econst_int (Int.repr 64) tuint) (Econst_int (Int.repr 8) tuint) tuint) tulong) tulong) tulong)
                          (Ebinop Oshr (Etempvar _t'23 tulong) (Econst_int (Int.repr 7) tuint) tulong) tulong)))))))
            (Ssequence
              (Ssequence
                (Sset _t'14 (Ederef (Ebinop Oadd (Evar _w (tarray tulong 80)) (Ebinop Osub (Etempvar _i tuint) (Econst_int (Int.repr 2) tuint) tuint) (tptr tulong)) tulong))
                (Ssequence
                  (Sset _t'15 (Ederef (Ebinop Oadd (Evar _w (tarray tulong 80)) (Ebinop Osub (Etempvar _i tuint) (Econst_int (Int.repr 2) tuint) tuint) (tptr tulong)) tulong))
                  (Ssequence
                    (Sset _t'16 (Ederef (Ebinop Oadd (Evar _w (tarray tulong 80)) (Ebinop Osub (Etempvar _i tuint) (Econst_int (Int.repr 2) tuint) tuint) (tptr tulong)) tulong))
                    (Ssequence
                      (Sset _t'17 (Ederef (Ebinop Oadd (Evar _w (tarray tulong 80)) (Ebinop Osub (Etempvar _i tuint) (Econst_int (Int.repr 2) tuint) tuint) (tptr tulong)) tulong))
                      (Ssequence
                        (Sset _t'18 (Ederef (Ebinop Oadd (Evar _w (tarray tulong 80)) (Ebinop Osub (Etempvar _i tuint) (Econst_int (Int.repr 2) tuint) tuint) (tptr tulong)) tulong))
                        (Sset _s1
                          (Ebinop Oxor
                            (Ebinop Oxor
                              (Ebinop Oor (Ebinop Oshr (Etempvar _t'14 tulong) (Econst_int (Int.repr 19) tuint) tulong)
                                          (Ebinop Oshl (Etempvar _t'15 tulong) (Ebinop Osub (Econst_int (Int.repr 64) tuint) (Econst_int (Int.repr 19) tuint) tuint) tulong) tulong)
                              (Ebinop Oor (Ebinop Oshr (Etempvar _t'16 tulong) (Econst_int (Int.repr 61) tuint) tulong)
                                          (Ebinop Oshl (Etempvar _t'17 tulong) (Ebinop Osub (Econst_int (Int.repr 64) tuint) (Econst_int (Int.repr 61) tuint) tuint) tulong) tulong) tulong)
                            (Ebinop Oshr (Etempvar _t'18 tulong) (Econst_int (Int.repr 6) tuint) tulong) tulong)))))))
              (Ssequence
                (Sset _t'12 (Ederef (Ebinop Oadd (Evar _w (tarray tulong 80)) (Ebinop Osub (Etempvar _i tuint) (Econst_int (Int.repr 16) tuint) tuint) (tptr tulong)) tulong))
                (Ssequence
                  (Sset _t'13 (Ederef (Ebinop Oadd (Evar _w (tarray tulong 80)) (Ebinop Osub (Etempvar _i tuint) (Econst_int (Int.repr 7) tuint) tuint) (tptr tulong)) tulong))
                  (Sassign
                    (Ederef (Ebinop Oadd (Evar _w (tarray tulong 80)) (Etempvar _i tuint) (tptr tulong)) tulong)
                    (Ebinop Oadd (Ebinop Oadd (Ebinop Oadd (Etempvar _t'12 tulong) (Etempvar _s0 tulong) tulong)
                                              (Etempvar _t'13 tulong) tulong)
                                 (Etempvar _s1 tulong) tulong)))))))
        (Sset _i (Ebinop Oadd (Etempvar _i tuint) (Econst_int (Int.repr 1) tint) tuint)))
      le m le' m' /\
    (forall id, id = _h -> le' ! id = le ! id) /\
    words64_at m' bw 0 (sha512_schedule blk) /\
    mem_frame (outside_range bw 0 640) m m'.
Proof.
  intros bw blk rem.
  set (e := PTree.set _w (bw, tarray tulong 80) empty_env).
  induction rem as [|rem IH]; intros i le m Hge Hsum Hwr Hw Hle_i.
  - assert (Hi80 : i = 80%nat) by lia. subst i.
    exists le, m. splits; [| auto | | apply mem_frame_refl].
    + eapply exec_for_done.
      * eapply (eval_u32_cmp e le m Olt) with (x := 80) (y := 80);
          [change Int.max_unsigned with 4294967295; lia |
           change Int.max_unsigned with 4294967295; lia |
           apply eval_Etempvar; exact Hle_i | reflexivity |
           apply eval_Econst_int | reflexivity | left; reflexivity].
      * apply bool_val_of_bool.
    + rewrite firstn_all2 in Hw by (rewrite sha512_schedule_length; lia). exact Hw.
  - assert (Hilt : (i < 80)%nat) by lia.
    set (W := sha512_schedule blk).
    assert (HWlen : length W = 80%nat) by (apply sha512_schedule_length).
    assert (Hld_w : forall le_cur d,
      le_cur ! _i = Some (Vint (Int.repr (Z.of_nat i))) ->
      (0 < d <= i)%nat ->
      eval_expr ge e le_cur m
        (Ederef (Ebinop Oadd (Evar _w (tarray tulong 80))
                   (Ebinop Osub (Etempvar _i tuint) (Econst_int (Int.repr (Z.of_nat d)) tuint) tuint)
                   (tptr tulong)) tulong)
        (Vlong (nth_i64 W (i - d)%nat))).
    { intros le_cur d Hli Hd.
      eapply eval_deref_load_u64 with (b := bw) (ofs := 0 + 8 * (Z.of_nat i - Z.of_nat d)).
      - eapply eval_ptr_add_u64_u32;
          [right; exists 80; reflexivity | left; reflexivity |
           change Int.max_signed with 2147483647; lia |
           apply eval_var_local_array; unfold e; rewrite PTree.gss; reflexivity |
           reflexivity | | reflexivity].
        eapply eval_u32_sub;
          [lia | change Int.max_unsigned with 4294967295; lia |
           apply eval_Etempvar; exact Hli | reflexivity | apply eval_Econst_int | reflexivity].
      - change Ptrofs.max_unsigned with 18446744073709551615. lia.
      - replace (0 + 8 * (Z.of_nat i - Z.of_nat d)) with (0 + 8 * Z.of_nat (i - d)%nat) by lia.
        pose proof (words64_at_load m bw 0 (firstn i W) (i - d)%nat
                      ltac:(rewrite length_firstn; lia) Hw) as Hld.
        unfold nth_i64 in *. rewrite nth_firstn_lt in Hld by lia. exact Hld. }
    set (w15 := nth_i64 W (i - 15)%nat).
    set (w2  := nth_i64 W (i - 2)%nat).
    set (w16 := nth_i64 W (i - 16)%nat).
    set (w7  := nth_i64 W (i - 7)%nat).
    set (s0v := sha512_sigma0 w15).
    set (s1v := sha512_sigma1 w2).
    set (wi  := Int64.add (Int64.add (Int64.add w16 s0v) w7) s1v).
    set (le1 := PTree.set _s0 (Vlong s0v)
                  (PTree.set _t'23 (Vlong w15)
                    (PTree.set _t'22 (Vlong w15)
                      (PTree.set _t'21 (Vlong w15)
                        (PTree.set _t'20 (Vlong w15)
                          (PTree.set _t'19 (Vlong w15) le)))))).
    set (le2 := PTree.set _s1 (Vlong s1v)
                  (PTree.set _t'18 (Vlong w2)
                    (PTree.set _t'17 (Vlong w2)
                      (PTree.set _t'16 (Vlong w2)
                        (PTree.set _t'15 (Vlong w2)
                          (PTree.set _t'14 (Vlong w2) le1)))))).
    set (le3 := PTree.set _t'13 (Vlong w7) (PTree.set _t'12 (Vlong w16) le2)).
    set (le4 := PTree.set _i (Vint (Int.repr (Z.of_nat (S i)))) le3).
    destruct (writable_store_exists Mint64 m bw (8 * Z.of_nat i) (Vlong wi)) as [m1 Hst1].
    { change (align_chunk Mint64) with 8. exists (Z.of_nat i); lia. }
    { eapply writable_subrange; [exact Hwr | lia | change (size_chunk Mint64) with 8; lia]. }
    assert (Hf1 : mem_frame (outside_range bw 0 640) m m1).
    { eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst1)];
        change (size_chunk Mint64) with 8; lia. }
    assert (Hwr1 : writable_region m1 bw 0 640).
    { eapply mem_frame_writable_region; [exact Hf1 | eapply valid_block_of_writable; [exact Hwr | lia] | exact Hwr]. }
    assert (Hw1 : words64_at m1 bw 0 (firstn (S i) W)).
    { rewrite (firstn_S_nth_i64 W i) by lia.
      replace (nth_i64 W i) with wi.
      - eapply words64_at_store_extend; [exact Hw |].
        rewrite length_firstn, HWlen.
        replace (Nat.min i 80) with i by lia.
        rewrite Z.add_0_l. exact Hst1.
      - unfold wi, s0v, s1v, w16, w15, w7, w2, W.
        symmetry. apply sha512_schedule_ge16. lia. }
    destruct (IH (S i) le4 m1 ltac:(lia) ltac:(lia) Hwr1 Hw1
                ltac:(unfold le4; rewrite PTree.gss; reflexivity))
      as [le' [m' [Hloop [Hpres [Hw' Hf2]]]]].
    exists le', m'. splits; [| | exact Hw' | eapply mem_frame_trans; eauto].
    + eapply exec_for_iter with (le1 := le3) (m1 := m1) (le2 := le4) (m2 := m1).
      * eapply (eval_u32_cmp e le m Olt) with (x := Z.of_nat i) (y := 80);
          [change Int.max_unsigned with 4294967295; lia |
           change Int.max_unsigned with 4294967295; lia |
           apply eval_Etempvar; exact Hle_i | reflexivity |
           apply eval_Econst_int | reflexivity | left; reflexivity].
      * cbv beta iota. rewrite (proj2 (Z.ltb_lt (Z.of_nat i) 80) ltac:(lia)). apply bool_val_of_bool.
      * eapply exec_seq with (le1 := le1) (m1 := m).
        -- unfold le1.
           eapply exec_seq; [apply exec_set; apply (Hld_w _ 15%nat); [exact Hle_i | lia] |].
           eapply exec_seq; [apply exec_set; apply (Hld_w _ 15%nat); [rewrite PTree.gso by neq_ident; exact Hle_i | lia] |].
           eapply exec_seq; [apply exec_set; apply (Hld_w _ 15%nat); [rewrite !PTree.gso by neq_ident; exact Hle_i | lia] |].
           eapply exec_seq; [apply exec_set; apply (Hld_w _ 15%nat); [rewrite !PTree.gso by neq_ident; exact Hle_i | lia] |].
           eapply exec_seq; [apply exec_set; apply (Hld_w _ 15%nat); [rewrite !PTree.gso by neq_ident; exact Hle_i | lia] |].
           apply exec_set. unfold s0v, sha512_sigma0.
           apply (eval_u64_binop e _ m Oxor); [| reflexivity | | reflexivity].
           ++ apply (eval_u64_binop e _ m Oxor); [| reflexivity | | reflexivity].
              ** apply eval_ror64_expr; [lia | apply eval_Etempvar; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity |
                                         apply eval_Etempvar; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity |
                                         apply eval_Econst_int | reflexivity].
              ** apply eval_ror64_expr; [lia | apply eval_Etempvar; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity |
                                         apply eval_Etempvar; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity |
                                         apply eval_Econst_int | reflexivity].
           ++ eapply eval_u64_shr; [left; reflexivity | lia | apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity |
                                    apply eval_Econst_int | reflexivity].
        -- eapply exec_seq with (le1 := le2) (m1 := m).
           ++ unfold le2.
              assert (Hle1_i : le1 ! _i = Some (Vint (Int.repr (Z.of_nat i))))
                by (unfold le1; rewrite !PTree.gso by neq_ident; exact Hle_i).
              eapply exec_seq; [apply exec_set; apply (Hld_w _ 2%nat); [exact Hle1_i | lia] |].
              eapply exec_seq; [apply exec_set; apply (Hld_w _ 2%nat); [rewrite PTree.gso by neq_ident; exact Hle1_i | lia] |].
              eapply exec_seq; [apply exec_set; apply (Hld_w _ 2%nat); [rewrite !PTree.gso by neq_ident; exact Hle1_i | lia] |].
              eapply exec_seq; [apply exec_set; apply (Hld_w _ 2%nat); [rewrite !PTree.gso by neq_ident; exact Hle1_i | lia] |].
              eapply exec_seq; [apply exec_set; apply (Hld_w _ 2%nat); [rewrite !PTree.gso by neq_ident; exact Hle1_i | lia] |].
              apply exec_set. unfold s1v, sha512_sigma1.
              apply (eval_u64_binop e _ m Oxor); [| reflexivity | | reflexivity].
              ** apply (eval_u64_binop e _ m Oxor); [| reflexivity | | reflexivity].
                 --- apply eval_ror64_expr; [lia | apply eval_Etempvar; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity |
                                             apply eval_Etempvar; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity |
                                             apply eval_Econst_int | reflexivity].
                 --- apply eval_ror64_expr; [lia | apply eval_Etempvar; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity |
                                             apply eval_Etempvar; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity |
                                             apply eval_Econst_int | reflexivity].
              ** eapply eval_u64_shr; [left; reflexivity | lia | apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity |
                                       apply eval_Econst_int | reflexivity].
           ++ assert (Hle2_i : le2 ! _i = Some (Vint (Int.repr (Z.of_nat i))))
                by (unfold le2, le1; rewrite !PTree.gso by neq_ident; exact Hle_i).
              unfold le3.
              eapply exec_seq; [apply exec_set; apply (Hld_w _ 16%nat); [exact Hle2_i | lia] |].
              eapply exec_seq; [apply exec_set; apply (Hld_w _ 7%nat); [rewrite PTree.gso by neq_ident; exact Hle2_i | lia] |].
              eapply exec_assign_deref_u64 with (b := bw) (ofs := 0 + 8 * Z.of_nat i) (v := wi).
              ** eapply eval_ptr_add_u64_u32;
                   [right; exists 80; reflexivity | left; reflexivity |
                    change Int.max_signed with 2147483647; lia |
                    apply eval_var_local_array; unfold e; rewrite PTree.gss; reflexivity |
                    reflexivity | apply eval_Etempvar; rewrite !PTree.gso by neq_ident; exact Hle2_i | reflexivity].
              ** change Ptrofs.max_unsigned with 18446744073709551615. lia.
              ** unfold wi.
                 apply (eval_u64_binop e _ m Oadd); [| reflexivity | | reflexivity].
                 --- apply (eval_u64_binop e _ m Oadd); [| reflexivity | | reflexivity].
                     +++ apply (eval_u64_binop e _ m Oadd); [| reflexivity | | reflexivity].
                         *** apply eval_Etempvar. rewrite PTree.gso, PTree.gss by neq_ident. reflexivity.
                         *** apply eval_Etempvar. unfold le2, le1. rewrite !PTree.gso, PTree.gss by neq_ident. reflexivity.
                     +++ apply eval_Etempvar. rewrite PTree.gss. reflexivity.
                 --- apply eval_Etempvar. unfold le2. rewrite !PTree.gso, PTree.gss by neq_ident. reflexivity.
              ** reflexivity.
              ** rewrite Z.add_0_l. exact Hst1.
      * unfold le4. replace (Z.of_nat (S i)) with (Z.of_nat i + 1) by lia.
        apply exec_set.
        eapply eval_u32_add;
          [right; reflexivity | change Int.max_unsigned with 4294967295; lia |
           change Int.max_signed with 2147483647; lia |
           apply eval_Etempvar; unfold le3, le2, le1; rewrite !PTree.gso by neq_ident; exact Hle_i |
           reflexivity | apply eval_Econst_int | reflexivity].
      * exact Hloop.
    + intros id Hid. subst id. rewrite Hpres by reflexivity.
      unfold le4, le3, le2, le1. rewrite !PTree.gso by neq_ident. reflexivity.
Qed.

Lemma sha512_compress_loop3 : forall bw bK W rem i v le m,
  length W = 80%nat ->
  (i + rem = 80)%nat ->
  Genv.find_symbol ge _SHA512_K = Some bK ->
  words64_at m bK 0 SHA512_K_spec ->
  words64_at m bw 0 W ->
  le ! _i = Some (Vint (Int.repr (Z.of_nat i))) ->
  le ! _a = Some (Vlong (sv_a v)) ->
  le ! _b = Some (Vlong (sv_b v)) ->
  le ! _c = Some (Vlong (sv_c v)) ->
  le ! _d = Some (Vlong (sv_d v)) ->
  le ! _e = Some (Vlong (sv_e v)) ->
  le ! _f = Some (Vlong (sv_f v)) ->
  le ! _g = Some (Vlong (sv_g v)) ->
  le ! _hh = Some (Vlong (sv_h v)) ->
  exists le',
    exec_stmt ge f_sha512_compress (PTree.set _w (bw, tarray tulong 80) empty_env)
      (Sloop
        (Ssequence
          (Sifthenelse (Ebinop Olt (Etempvar _i tuint) (Econst_int (Int.repr 80) tuint) tint)
            Sskip Sbreak)
          (Ssequence
            (Sset _S1
              (Ebinop Oxor
                (Ebinop Oxor
                  (Ebinop Oor (Ebinop Oshr (Etempvar _e tulong) (Econst_int (Int.repr 14) tuint) tulong)
                              (Ebinop Oshl (Etempvar _e tulong) (Ebinop Osub (Econst_int (Int.repr 64) tuint) (Econst_int (Int.repr 14) tuint) tuint) tulong) tulong)
                  (Ebinop Oor (Ebinop Oshr (Etempvar _e tulong) (Econst_int (Int.repr 18) tuint) tulong)
                              (Ebinop Oshl (Etempvar _e tulong) (Ebinop Osub (Econst_int (Int.repr 64) tuint) (Econst_int (Int.repr 18) tuint) tuint) tulong) tulong) tulong)
                (Ebinop Oor (Ebinop Oshr (Etempvar _e tulong) (Econst_int (Int.repr 41) tuint) tulong)
                            (Ebinop Oshl (Etempvar _e tulong) (Ebinop Osub (Econst_int (Int.repr 64) tuint) (Econst_int (Int.repr 41) tuint) tuint) tulong) tulong) tulong))
            (Ssequence
              (Sset _ch
                (Ebinop Oxor (Ebinop Oand (Etempvar _e tulong) (Etempvar _f tulong) tulong)
                             (Ebinop Oand (Eunop Onotint (Etempvar _e tulong) tulong) (Etempvar _g tulong) tulong) tulong))
              (Ssequence
                (Ssequence
                  (Sset _t'10 (Ederef (Ebinop Oadd (Evar _SHA512_K (tarray tulong 80)) (Etempvar _i tuint) (tptr tulong)) tulong))
                  (Ssequence
                    (Sset _t'11 (Ederef (Ebinop Oadd (Evar _w (tarray tulong 80)) (Etempvar _i tuint) (tptr tulong)) tulong))
                    (Sset _t1
                      (Ebinop Oadd (Ebinop Oadd (Ebinop Oadd (Ebinop Oadd (Etempvar _hh tulong) (Etempvar _S1 tulong) tulong)
                                                            (Etempvar _ch tulong) tulong)
                                                (Etempvar _t'10 tulong) tulong)
                                   (Etempvar _t'11 tulong) tulong))))
                (Ssequence
                  (Sset _S0
                    (Ebinop Oxor
                      (Ebinop Oxor
                        (Ebinop Oor (Ebinop Oshr (Etempvar _a tulong) (Econst_int (Int.repr 28) tuint) tulong)
                                    (Ebinop Oshl (Etempvar _a tulong) (Ebinop Osub (Econst_int (Int.repr 64) tuint) (Econst_int (Int.repr 28) tuint) tuint) tulong) tulong)
                        (Ebinop Oor (Ebinop Oshr (Etempvar _a tulong) (Econst_int (Int.repr 34) tuint) tulong)
                                    (Ebinop Oshl (Etempvar _a tulong) (Ebinop Osub (Econst_int (Int.repr 64) tuint) (Econst_int (Int.repr 34) tuint) tuint) tulong) tulong) tulong)
                      (Ebinop Oor (Ebinop Oshr (Etempvar _a tulong) (Econst_int (Int.repr 39) tuint) tulong)
                                  (Ebinop Oshl (Etempvar _a tulong) (Ebinop Osub (Econst_int (Int.repr 64) tuint) (Econst_int (Int.repr 39) tuint) tuint) tulong) tulong) tulong))
                  (Ssequence
                    (Sset _maj
                      (Ebinop Oxor (Ebinop Oxor (Ebinop Oand (Etempvar _a tulong) (Etempvar _b tulong) tulong)
                                                (Ebinop Oand (Etempvar _a tulong) (Etempvar _c tulong) tulong) tulong)
                                   (Ebinop Oand (Etempvar _b tulong) (Etempvar _c tulong) tulong) tulong))
                    (Ssequence
                      (Sset _t2 (Ebinop Oadd (Etempvar _S0 tulong) (Etempvar _maj tulong) tulong))
                      (Ssequence
                        (Sset _hh (Etempvar _g tulong))
                        (Ssequence
                          (Sset _g (Etempvar _f tulong))
                          (Ssequence
                            (Sset _f (Etempvar _e tulong))
                            (Ssequence
                              (Sset _e (Ebinop Oadd (Etempvar _d tulong) (Etempvar _t1 tulong) tulong))
                              (Ssequence
                                (Sset _d (Etempvar _c tulong))
                                (Ssequence
                                  (Sset _c (Etempvar _b tulong))
                                  (Ssequence
                                    (Sset _b (Etempvar _a tulong))
                                    (Sset _a (Ebinop Oadd (Etempvar _t1 tulong) (Etempvar _t2 tulong) tulong))))))))))))))))
        (Sset _i (Ebinop Oadd (Etempvar _i tuint) (Econst_int (Int.repr 1) tint) tuint)))
      le m le' m /\
    let vf := sha512_rounds W i rem v in
    le' ! _h = le ! _h /\
    le' ! _a = Some (Vlong (sv_a vf)) /\
    le' ! _b = Some (Vlong (sv_b vf)) /\
    le' ! _c = Some (Vlong (sv_c vf)) /\
    le' ! _d = Some (Vlong (sv_d vf)) /\
    le' ! _e = Some (Vlong (sv_e vf)) /\
    le' ! _f = Some (Vlong (sv_f vf)) /\
    le' ! _g = Some (Vlong (sv_g vf)) /\
    le' ! _hh = Some (Vlong (sv_h vf)).
Proof.
  intros bw bK W rem.
  set (e := PTree.set _w (bw, tarray tulong 80) empty_env).
  induction rem as [|rem IH]; intros i v le m HWlen Hsum HsymK HwK Hww Hi Ha Hb Hc Hd He Hf Hg Hhh.
  - assert (Hi80 : i = 80%nat) by lia. subst i.
    exists le. cbn [sha512_rounds]. splits; try assumption; [| reflexivity].
    eapply exec_for_done.
    + eapply (eval_u32_cmp e le m Olt) with (x := 80) (y := 80);
        [change Int.max_unsigned with 4294967295; lia |
         change Int.max_unsigned with 4294967295; lia |
         apply eval_Etempvar; exact Hi | reflexivity |
         apply eval_Econst_int | reflexivity | left; reflexivity].
    + apply bool_val_of_bool.
  - assert (Hilt : (i < 80)%nat) by lia.
    set (S1v  := sha512_Sigma1 (sv_e v)).
    set (chv  := sha512_Ch (sv_e v) (sv_f v) (sv_g v)).
    set (ki   := nth_i64 SHA512_K_spec i).
    set (wi   := nth_i64 W i).
    set (t1v  := Int64.add (Int64.add (Int64.add (Int64.add (sv_h v) S1v) chv) ki) wi).
    set (S0v  := sha512_Sigma0 (sv_a v)).
    set (majv := sha512_Maj (sv_a v) (sv_b v) (sv_c v)).
    set (t2v  := Int64.add S0v majv).
    set (v'   := sha512_round v ki wi).
    set (le1  := PTree.set _S1 (Vlong S1v) le).
    set (le2  := PTree.set _ch (Vlong chv) le1).
    set (le3  := PTree.set _t'10 (Vlong ki) le2).
    set (le4  := PTree.set _t'11 (Vlong wi) le3).
    set (le5  := PTree.set _t1 (Vlong t1v) le4).
    set (le6  := PTree.set _S0 (Vlong S0v) le5).
    set (le7  := PTree.set _maj (Vlong majv) le6).
    set (le8  := PTree.set _t2 (Vlong t2v) le7).
    set (le9  := PTree.set _a (Vlong (sv_a v'))
                   (PTree.set _b (Vlong (sv_b v'))
                     (PTree.set _c (Vlong (sv_c v'))
                       (PTree.set _d (Vlong (sv_d v'))
                         (PTree.set _e (Vlong (sv_e v'))
                           (PTree.set _f (Vlong (sv_f v'))
                             (PTree.set _g (Vlong (sv_g v'))
                               (PTree.set _hh (Vlong (sv_h v')) le8)))))))).
    set (le10 := PTree.set _i (Vint (Int.repr (Z.of_nat (S i)))) le9).
    destruct (IH (S i) v' le10 m HWlen ltac:(lia) HsymK HwK Hww
                ltac:(unfold le10; rewrite PTree.gss; reflexivity)
                ltac:(unfold le10, le9; rewrite PTree.gso, PTree.gss by neq_ident; reflexivity)
                ltac:(unfold le10, le9; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity)
                ltac:(unfold le10, le9; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity)
                ltac:(unfold le10, le9; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity)
                ltac:(unfold le10, le9; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity)
                ltac:(unfold le10, le9; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity)
                ltac:(unfold le10, le9; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity)
                ltac:(unfold le10, le9; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity))
      as [le' [Hloop (Hh' & Ha' & Hb' & Hc' & Hd' & He' & Hf' & Hg' & Hhh')]].
    exists le'. cbn [sha512_rounds]. fold ki wi v'.
    splits; try assumption.
    + eapply exec_for_iter with (le1 := le9) (m1 := m) (le2 := le10) (m2 := m).
      * eapply (eval_u32_cmp e le m Olt) with (x := Z.of_nat i) (y := 80);
          [change Int.max_unsigned with 4294967295; lia |
           change Int.max_unsigned with 4294967295; lia |
           apply eval_Etempvar; exact Hi | reflexivity |
           apply eval_Econst_int | reflexivity | left; reflexivity].
      * cbv beta iota. rewrite (proj2 (Z.ltb_lt (Z.of_nat i) 80) ltac:(lia)). apply bool_val_of_bool.
      * eapply exec_seq with (le1 := le1) (m1 := m).
        -- unfold le1. apply exec_set. unfold S1v, sha512_Sigma1.
           apply (eval_u64_binop e le m Oxor); [| reflexivity | | reflexivity].
           ++ apply (eval_u64_binop e le m Oxor); [| reflexivity | | reflexivity].
              ** apply eval_ror64_expr; [lia | apply eval_Etempvar; exact He | reflexivity |
                                         apply eval_Etempvar; exact He | reflexivity | apply eval_Econst_int | reflexivity].
              ** apply eval_ror64_expr; [lia | apply eval_Etempvar; exact He | reflexivity |
                                         apply eval_Etempvar; exact He | reflexivity | apply eval_Econst_int | reflexivity].
           ++ apply eval_ror64_expr; [lia | apply eval_Etempvar; exact He | reflexivity |
                                      apply eval_Etempvar; exact He | reflexivity | apply eval_Econst_int | reflexivity].
        -- eapply exec_seq with (le1 := le2) (m1 := m).
           ++ unfold le2. apply exec_set. unfold chv, sha512_Ch.
              apply (eval_u64_binop e le1 m Oxor); [| reflexivity | | reflexivity].
              ** apply (eval_u64_binop e le1 m Oand);
                   [apply eval_Etempvar; unfold le1; rewrite PTree.gso by neq_ident; exact He | reflexivity |
                    apply eval_Etempvar; unfold le1; rewrite PTree.gso by neq_ident; exact Hf | reflexivity].
              ** apply (eval_u64_binop e le1 m Oand);
                   [apply eval_u64_not; [apply eval_Etempvar; unfold le1; rewrite PTree.gso by neq_ident; exact He | reflexivity] | reflexivity |
                    apply eval_Etempvar; unfold le1; rewrite PTree.gso by neq_ident; exact Hg | reflexivity].
           ++ eapply exec_seq with (le1 := le5) (m1 := m).
              ** eapply exec_seq with (le1 := le3) (m1 := m).
                 --- unfold le3. apply exec_set.
                     eapply eval_deref_load_u64 with (b := bK) (ofs := 0 + 8 * Z.of_nat i).
                     +++ eapply eval_ptr_add_u64_u32;
                           [right; exists 80; reflexivity | left; reflexivity |
                            change Int.max_signed with 2147483647; lia |
                            eapply eval_var_global_array; [unfold e; rewrite PTree.gso by neq_ident; apply PTree.gempty | exact HsymK] |
                            reflexivity | apply eval_Etempvar; unfold le2, le1; rewrite !PTree.gso by neq_ident; exact Hi | reflexivity].
                     +++ change Ptrofs.max_unsigned with 18446744073709551615. lia.
                     +++ apply words64_at_load; [change (length SHA512_K_spec) with 80%nat; exact Hilt | exact HwK].
                 --- eapply exec_seq with (le1 := le4) (m1 := m).
                     +++ unfold le4. apply exec_set.
                         eapply eval_deref_load_u64 with (b := bw) (ofs := 0 + 8 * Z.of_nat i).
                         *** eapply eval_ptr_add_u64_u32;
                               [right; exists 80; reflexivity | left; reflexivity |
                                change Int.max_signed with 2147483647; lia |
                                apply eval_var_local_array; unfold e; rewrite PTree.gss; reflexivity |
                                reflexivity | apply eval_Etempvar; unfold le3, le2, le1; rewrite !PTree.gso by neq_ident; exact Hi | reflexivity].
                         *** change Ptrofs.max_unsigned with 18446744073709551615. lia.
                         *** apply words64_at_load; [lia | exact Hww].
                     +++ unfold le5. apply exec_set. unfold t1v.
                         apply (eval_u64_binop e le4 m Oadd); [| reflexivity | apply eval_Etempvar; unfold le4; rewrite PTree.gss; reflexivity | reflexivity].
                         apply (eval_u64_binop e le4 m Oadd); [| reflexivity | apply eval_Etempvar; unfold le4, le3; rewrite PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity].
                         apply (eval_u64_binop e le4 m Oadd); [| reflexivity | apply eval_Etempvar; unfold le4, le3, le2; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity].
                         apply (eval_u64_binop e le4 m Oadd);
                           [apply eval_Etempvar; unfold le4, le3, le2, le1; rewrite !PTree.gso by neq_ident; exact Hhh | reflexivity |
                            apply eval_Etempvar; unfold le4, le3, le2, le1; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity].
              ** eapply exec_seq with (le1 := le6) (m1 := m).
                 --- unfold le6. apply exec_set. unfold S0v, sha512_Sigma0.
                     assert (Ha5 : le5 ! _a = Some (Vlong (sv_a v)))
                       by (unfold le5, le4, le3, le2, le1; rewrite !PTree.gso by neq_ident; exact Ha).
                     apply (eval_u64_binop e le5 m Oxor); [| reflexivity | | reflexivity].
                     +++ apply (eval_u64_binop e le5 m Oxor); [| reflexivity | | reflexivity].
                         *** apply eval_ror64_expr; [lia | apply eval_Etempvar; exact Ha5 | reflexivity |
                                                     apply eval_Etempvar; exact Ha5 | reflexivity | apply eval_Econst_int | reflexivity].
                         *** apply eval_ror64_expr; [lia | apply eval_Etempvar; exact Ha5 | reflexivity |
                                                     apply eval_Etempvar; exact Ha5 | reflexivity | apply eval_Econst_int | reflexivity].
                     +++ apply eval_ror64_expr; [lia | apply eval_Etempvar; exact Ha5 | reflexivity |
                                                 apply eval_Etempvar; exact Ha5 | reflexivity | apply eval_Econst_int | reflexivity].
                 --- eapply exec_seq with (le1 := le7) (m1 := m).
                     +++ unfold le7. apply exec_set. unfold majv, sha512_Maj.
                         assert (Ha6 : le6 ! _a = Some (Vlong (sv_a v)))
                           by (unfold le6, le5, le4, le3, le2, le1; rewrite !PTree.gso by neq_ident; exact Ha).
                         assert (Hb6 : le6 ! _b = Some (Vlong (sv_b v)))
                           by (unfold le6, le5, le4, le3, le2, le1; rewrite !PTree.gso by neq_ident; exact Hb).
                         assert (Hc6 : le6 ! _c = Some (Vlong (sv_c v)))
                           by (unfold le6, le5, le4, le3, le2, le1; rewrite !PTree.gso by neq_ident; exact Hc).
                         apply (eval_u64_binop e le6 m Oxor); [| reflexivity | | reflexivity].
                         *** apply (eval_u64_binop e le6 m Oxor); [| reflexivity | | reflexivity].
                             ---- apply (eval_u64_binop e le6 m Oand); [apply eval_Etempvar; exact Ha6 | reflexivity | apply eval_Etempvar; exact Hb6 | reflexivity].
                             ---- apply (eval_u64_binop e le6 m Oand); [apply eval_Etempvar; exact Ha6 | reflexivity | apply eval_Etempvar; exact Hc6 | reflexivity].
                         *** apply (eval_u64_binop e le6 m Oand); [apply eval_Etempvar; exact Hb6 | reflexivity | apply eval_Etempvar; exact Hc6 | reflexivity].
                     +++ eapply exec_seq with (le1 := le8) (m1 := m).
                         *** unfold le8. apply exec_set. unfold t2v.
                             apply (eval_u64_binop e le7 m Oadd);
                               [apply eval_Etempvar; unfold le7, le6; rewrite PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity |
                                apply eval_Etempvar; unfold le7; rewrite PTree.gss; reflexivity | reflexivity].
                         *** unfold le9.
                             eapply exec_seq; [apply exec_set; apply eval_Etempvar; unfold le8, le7, le6, le5, le4, le3, le2, le1; rewrite !PTree.gso by neq_ident; exact Hg |].
                             eapply exec_seq; [apply exec_set; apply eval_Etempvar; unfold le8, le7, le6, le5, le4, le3, le2, le1; rewrite !PTree.gso by neq_ident; exact Hf |].
                             eapply exec_seq; [apply exec_set; apply eval_Etempvar; unfold le8, le7, le6, le5, le4, le3, le2, le1; rewrite !PTree.gso by neq_ident; exact He |].
                             eapply exec_seq; [apply exec_set; apply (eval_u64_binop e _ m Oadd);
                                               [apply eval_Etempvar; unfold le8, le7, le6, le5, le4, le3, le2, le1; rewrite !PTree.gso by neq_ident; exact Hd | reflexivity |
                                                apply eval_Etempvar; unfold le8, le7, le6, le5; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity] |].
                             eapply exec_seq; [apply exec_set; apply eval_Etempvar; unfold le8, le7, le6, le5, le4, le3, le2, le1; rewrite !PTree.gso by neq_ident; exact Hc |].
                             eapply exec_seq; [apply exec_set; apply eval_Etempvar; unfold le8, le7, le6, le5, le4, le3, le2, le1; rewrite !PTree.gso by neq_ident; exact Hb |].
                             eapply exec_seq; [apply exec_set; apply eval_Etempvar; unfold le8, le7, le6, le5, le4, le3, le2, le1; rewrite !PTree.gso by neq_ident; exact Ha |].
                             apply exec_set.
                             apply (eval_u64_binop e _ m Oadd);
                               [apply eval_Etempvar; unfold le8, le7, le6, le5; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity |
                                apply eval_Etempvar; unfold le8; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity].
      * unfold le10. replace (Z.of_nat (S i)) with (Z.of_nat i + 1) by lia.
        apply exec_set.
        eapply eval_u32_add;
          [right; reflexivity | change Int.max_unsigned with 4294967295; lia |
           change Int.max_signed with 2147483647; lia |
           apply eval_Etempvar; unfold le9, le8, le7, le6, le5, le4, le3, le2, le1; rewrite !PTree.gso by neq_ident; exact Hi |
           reflexivity | apply eval_Econst_int | reflexivity].
      * exact Hloop.
    + rewrite Hh'. unfold le10, le9, le8, le7, le6, le5, le4, le3, le2, le1.
      rewrite !PTree.gso by neq_ident. reflexivity.
Qed.

Lemma sha512_add_h_slot : forall e bh oh k tid rid hs rv le m,
  (8 | oh) ->
  0 <= oh ->
  oh + 64 <= Ptrofs.max_unsigned ->
  (k < 8)%nat ->
  tid <> _h -> tid <> rid ->
  writable_region m bh oh 64 ->
  words64_at m bh oh hs ->
  length hs = 8%nat ->
  le ! _h = Some (Vptr bh (Ptrofs.repr oh)) ->
  le ! rid = Some (Vlong rv) ->
  exists m',
    exec_stmt ge f_sha512_compress e
      (Ssequence
        (Sset tid (Ederef (Ebinop Oadd (Etempvar _h (tptr tulong)) (Econst_int (Int.repr (Z.of_nat k)) tint) (tptr tulong)) tulong))
        (Sassign (Ederef (Ebinop Oadd (Etempvar _h (tptr tulong)) (Econst_int (Int.repr (Z.of_nat k)) tint) (tptr tulong)) tulong)
          (Ebinop Oadd (Etempvar tid tulong) (Etempvar rid tulong) tulong)))
      le m (PTree.set tid (Vlong (nth_i64 hs k)) le) m' /\
    words64_at m' bh oh (upd_nth hs k (Int64.add (nth_i64 hs k) rv)) /\
    writable_region m' bh oh 64 /\
    mem_frame (outside_range bh oh 64) m m'.
Proof.
  intros e bh oh k tid rid hs rv le m Hal Ho1 Ho2 Hk Hnt1 Hnt2 Hwr Hw Hlen Hlh Hlr.
  destruct (writable_store_exists Mint64 m bh (oh + 8 * Z.of_nat k)
              (Vlong (Int64.add (nth_i64 hs k) rv))) as [m' Hst].
  { change (align_chunk Mint64) with 8. apply Z.divide_add_r; [exact Hal | exists (Z.of_nat k); lia]. }
  { eapply writable_subrange; [exact Hwr | lia | change (size_chunk Mint64) with 8; lia]. }
  assert (Hf : mem_frame (outside_range bh oh 64) m m').
  { eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst)];
      change (size_chunk Mint64) with 8; lia. }
  exists m'. splits.
  - eapply exec_seq.
    + apply exec_set.
      eapply eval_deref_load_u64 with (b := bh) (ofs := oh + 8 * Z.of_nat k).
      * eapply eval_ptr_add_u64_u32;
          [left; reflexivity | right; reflexivity | change Int.max_signed with 2147483647; lia |
           apply eval_Etempvar; exact Hlh | reflexivity | apply eval_Econst_int | reflexivity].
      * lia.
      * eapply words64_at_load'; [exact Hw | lia].
    + eapply exec_assign_deref_u64 with (b := bh) (ofs := oh + 8 * Z.of_nat k).
      * eapply eval_ptr_add_u64_u32;
          [left; reflexivity | right; reflexivity | change Int.max_signed with 2147483647; lia |
           apply eval_Etempvar; rewrite PTree.gso by auto; exact Hlh | reflexivity | apply eval_Econst_int | reflexivity].
      * lia.
      * apply (eval_u64_binop e _ m Oadd);
          [apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity |
           apply eval_Etempvar; rewrite PTree.gso by auto; exact Hlr | reflexivity].
      * reflexivity.
      * exact Hst.
  - eapply words64_at_store; [lia | exact Hw | exact Hst].
  - eapply mem_frame_writable_region; [exact Hf | eapply valid_block_of_writable; [exact Hwr | lia] | exact Hwr].
  - exact Hf.
Qed.

Lemma sha512_compress_correct : forall m bh oh bblk oblk h blk,
  hash_globals_valid m ->
  (8 | oh) ->
  0 <= oh -> oh + 64 <= Ptrofs.max_unsigned ->
  0 <= oblk -> oblk + 128 <= Ptrofs.max_unsigned ->
  length h = 8%nat ->
  length blk = 128%nat ->
  writable_region m bh oh 64 ->
  words64_at m bh oh h ->
  bytes_at m bblk oblk blk ->
  exists m',
    exec_call_cc ge (Internal f_sha512_compress)
      [Vptr bh (Ptrofs.repr oh); Vptr bblk (Ptrofs.repr oblk)] m Vundef m' /\
    words64_at m' bh oh (sha512_compress_spec h blk) /\
    mem_frame (outside_range bh oh 64) m m'.
Proof.
  intros m bh oh bblk oblk h blk Hg Hal Hoh1 Hoh2 Hoblk1 Hoblk2 Hhlen Hblklen Hwr Hwh Hbytes.
  destruct Hg as [_ [bK [HsymK HwK]]].
  assert (Hvb_h : Mem.valid_block m bh) by (eapply valid_block_of_writable; [exact Hwr | lia]).
  assert (Hvb_blk : Mem.valid_block m bblk) by (eapply valid_block_of_bytes_at; [exact Hbytes | lia]).
  assert (Hvb_K : Mem.valid_block m bK) by (eapply valid_block_of_words64_at; [exact HwK | change (length SHA512_K_spec) with 80%nat; lia]).
  destruct (Mem.alloc m 0 (sizeof ge (tarray tulong 80))) as [m0 bw] eqn:Hall.
  assert (Hsz_w : sizeof ge (tarray tulong 80) = 640) by reflexivity.
  rewrite Hsz_w in Hall.
  assert (Hbw_fresh : ~ Mem.valid_block m bw) by (eapply Mem.fresh_block_alloc; eauto).
  assert (Hbw_ne_h : bw <> bh) by (intro Heq; subst; contradiction).
  assert (Hbw_ne_blk : bw <> bblk) by (intro Heq; subst; contradiction).
  assert (Hbw_ne_K : bw <> bK) by (intro Heq; subst; contradiction).
  assert (Hwr_w0 : writable_region m0 bw 0 640) by (eapply alloc_writable; eauto).
  assert (Hfr_w0 : Mem.range_perm m0 bw 0 640 Cur Freeable) by (eapply alloc_freeable; eauto).
  assert (Hvb_w0 : Mem.valid_block m0 bw) by (eapply Mem.valid_new_block; eauto).
  assert (Hall_frame : mem_frame (fun b _ => b <> bw) m m0)
    by (eapply mem_frame_alloc; exact Hall).
  assert (Hwh0 : words64_at m0 bh oh h)
    by (eapply mem_frame_words64_at; [exact Hall_frame | intros p _; congruence | exact Hwh]).
  assert (Hwrh0 : writable_region m0 bh oh 64)
    by (eapply mem_frame_writable_region; [exact Hall_frame | exact Hvb_h | exact Hwr]).
  assert (Hbytes0 : bytes_at m0 bblk oblk blk)
    by (eapply mem_frame_bytes_at; [exact Hall_frame | intros p _; congruence | exact Hbytes]).
  assert (HwK0 : words64_at m0 bK 0 SHA512_K_spec)
    by (eapply mem_frame_words64_at; [exact Hall_frame | intros p _; congruence | exact HwK]).
  set (e := PTree.set _w (bw, tarray tulong 80) empty_env).
  set (le0 := PTree.set _blk (Vptr bblk (Ptrofs.repr oblk))
                (PTree.set _h (Vptr bh (Ptrofs.repr oh))
                  (create_undef_temps (fn_temps f_sha512_compress)))).
  (* Loop 1 *)
  destruct (sha512_compress_loop1 bw bblk oblk blk 16%nat 0%nat
              (PTree.set _i (Vint (Int.repr 0)) le0) m0
              Hoblk1 Hoblk2 Hblklen Hbw_ne_blk eq_refl Hwr_w0 Hbytes0
              (words64_at_nil m0 bw 0 ltac:(exists 0; lia))
              ltac:(reflexivity) ltac:(reflexivity))
    as [le1 [m1 [Hloop1 [Hpres1 [Hw1 Hf1]]]]].
  assert (Hwr_w1 : writable_region m1 bw 0 640)
    by (eapply mem_frame_writable_region; [exact Hf1 | exact Hvb_w0 | exact Hwr_w0]).
  (* Loop 2 *)
  destruct (sha512_compress_loop2 bw blk 64%nat 16%nat
              (PTree.set _i (Vint (Int.repr 16)) le1) m1
              ltac:(lia) eq_refl Hwr_w1 Hw1 ltac:(rewrite PTree.gss; reflexivity))
    as [le2 [m2 [Hloop2 [Hpres2 [Hw2 Hf2]]]]].
  assert (Hf02 : mem_frame (outside_range bw 0 640) m0 m2) by (eapply mem_frame_trans; eauto).
  assert (Hwh2 : words64_at m2 bh oh h)
    by (eapply mem_frame_words64_at; [exact Hf02 | intros p _; left; congruence | exact Hwh0]).
  assert (Hwrh2 : writable_region m2 bh oh 64)
    by (eapply mem_frame_writable_region; [exact Hf02 | eapply Mem.valid_block_alloc; eauto | exact Hwrh0]).
  assert (HwK2 : words64_at m2 bK 0 SHA512_K_spec)
    by (eapply mem_frame_words64_at; [exact Hf02 | intros p _; left; congruence | exact HwK0]).
  assert (Hle2_h : le2 ! _h = Some (Vptr bh (Ptrofs.repr oh))).
  { rewrite Hpres2 by reflexivity. rewrite PTree.gso by neq_ident.
    rewrite Hpres1 by neq_ident. reflexivity. }
  (* Load a..hh *)
  set (v0 := {| sv_a := nth_i64 h 0; sv_b := nth_i64 h 1; sv_c := nth_i64 h 2; sv_d := nth_i64 h 3;
                sv_e := nth_i64 h 4; sv_f := nth_i64 h 5; sv_g := nth_i64 h 6; sv_h := nth_i64 h 7 |}).
  set (le3 := PTree.set _hh (Vlong (sv_h v0))
                (PTree.set _g (Vlong (sv_g v0))
                  (PTree.set _f (Vlong (sv_f v0))
                    (PTree.set _e (Vlong (sv_e v0))
                      (PTree.set _d (Vlong (sv_d v0))
                        (PTree.set _c (Vlong (sv_c v0))
                          (PTree.set _b (Vlong (sv_b v0))
                            (PTree.set _a (Vlong (sv_a v0)) le2)))))))).
  assert (Hld_h : forall le_cur k,
    le_cur ! _h = Some (Vptr bh (Ptrofs.repr oh)) ->
    (k < 8)%nat ->
    eval_expr ge e le_cur m2
      (Ederef (Ebinop Oadd (Etempvar _h (tptr tulong)) (Econst_int (Int.repr (Z.of_nat k)) tint) (tptr tulong)) tulong)
      (Vlong (nth_i64 h k))).
  { intros le_cur k Hlh Hk.
    eapply eval_deref_load_u64 with (b := bh) (ofs := oh + 8 * Z.of_nat k); [| lia | apply words64_at_load; [lia | exact Hwh2]].
    eapply eval_ptr_add_u64_u32;
      [left; reflexivity | right; reflexivity | change Int.max_signed with 2147483647; lia |
       apply eval_Etempvar; exact Hlh | reflexivity | apply eval_Econst_int | reflexivity]. }
  (* Loop 3 *)
  destruct (sha512_compress_loop3 bw bK (sha512_schedule blk) 80%nat 0%nat v0
              (PTree.set _i (Vint (Int.repr 0)) le3) m2
              (sha512_schedule_length blk) eq_refl HsymK HwK2 Hw2
              ltac:(rewrite PTree.gss; reflexivity)
              ltac:(unfold le3; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity)
              ltac:(unfold le3; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity)
              ltac:(unfold le3; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity)
              ltac:(unfold le3; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity)
              ltac:(unfold le3; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity)
              ltac:(unfold le3; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity)
              ltac:(unfold le3; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity)
              ltac:(unfold le3; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity))
    as [le4 [Hloop3 (Hle4_h & Hle4_a & Hle4_b & Hle4_c & Hle4_d & Hle4_e & Hle4_f & Hle4_g & Hle4_hh)]].
  assert (Hle4_h' : le4 ! _h = Some (Vptr bh (Ptrofs.repr oh))).
  { rewrite Hle4_h. unfold le3. rewrite !PTree.gso by neq_ident. exact Hle2_h. }
  remember (sha512_rounds (sha512_schedule blk) 0 80 v0) as vf eqn:Hvf in *.
  (* Update h[0..7] *)
  set (h0_0 := upd_nth h 0 (Int64.add (nth_i64 h 0) (sv_a vf))).
  set (h0_1 := upd_nth h0_0 1 (Int64.add (nth_i64 h0_0 1) (sv_b vf))).
  set (h0_2 := upd_nth h0_1 2 (Int64.add (nth_i64 h0_1 2) (sv_c vf))).
  set (h0_3 := upd_nth h0_2 3 (Int64.add (nth_i64 h0_2 3) (sv_d vf))).
  set (h0_4 := upd_nth h0_3 4 (Int64.add (nth_i64 h0_3 4) (sv_e vf))).
  set (h0_5 := upd_nth h0_4 5 (Int64.add (nth_i64 h0_4 5) (sv_f vf))).
  set (h0_6 := upd_nth h0_5 6 (Int64.add (nth_i64 h0_5 6) (sv_g vf))).
  set (h0_7 := upd_nth h0_6 7 (Int64.add (nth_i64 h0_6 7) (sv_h vf))).
  destruct (sha512_add_h_slot e bh oh 0%nat _t'9 _a h (sv_a vf) le4 m2
              Hal Hoh1 Hoh2 ltac:(lia) ltac:(neq_ident) ltac:(neq_ident) Hwrh2 Hwh2 Hhlen Hle4_h' Hle4_a)
    as [m3_0 [Hst_0 [Hw3_0 [Hwr3_0 Hf3_0]]]].
  change (words64_at m3_0 bh oh h0_0) in Hw3_0.
  set (le5_0 := PTree.set _t'9 (Vlong (nth_i64 h 0)) le4).
  destruct (sha512_add_h_slot e bh oh 1%nat _t'8 _b h0_0 (sv_b vf) le5_0 m3_0
              Hal Hoh1 Hoh2 ltac:(lia) ltac:(neq_ident) ltac:(neq_ident) Hwr3_0 Hw3_0
              ltac:(unfold h0_0; rewrite upd_nth_length; lia)
              ltac:(unfold le5_0; rewrite !PTree.gso by neq_ident; exact Hle4_h')
              ltac:(unfold le5_0; rewrite !PTree.gso by neq_ident; exact Hle4_b))
    as [m3_1 [Hst_1 [Hw3_1 [Hwr3_1 Hf3_1]]]].
  change (words64_at m3_1 bh oh h0_1) in Hw3_1.
  set (le5_1 := PTree.set _t'8 (Vlong (nth_i64 h0_0 1)) le5_0).
  destruct (sha512_add_h_slot e bh oh 2%nat _t'7 _c h0_1 (sv_c vf) le5_1 m3_1
              Hal Hoh1 Hoh2 ltac:(lia) ltac:(neq_ident) ltac:(neq_ident) Hwr3_1 Hw3_1
              ltac:(unfold h0_1, h0_0; rewrite !upd_nth_length; lia)
              ltac:(unfold le5_1, le5_0; rewrite !PTree.gso by neq_ident; exact Hle4_h')
              ltac:(unfold le5_1, le5_0; rewrite !PTree.gso by neq_ident; exact Hle4_c))
    as [m3_2 [Hst_2 [Hw3_2 [Hwr3_2 Hf3_2]]]].
  change (words64_at m3_2 bh oh h0_2) in Hw3_2.
  set (le5_2 := PTree.set _t'7 (Vlong (nth_i64 h0_1 2)) le5_1).
  destruct (sha512_add_h_slot e bh oh 3%nat _t'6 _d h0_2 (sv_d vf) le5_2 m3_2
              Hal Hoh1 Hoh2 ltac:(lia) ltac:(neq_ident) ltac:(neq_ident) Hwr3_2 Hw3_2
              ltac:(unfold h0_2, h0_1, h0_0; rewrite !upd_nth_length; lia)
              ltac:(unfold le5_2, le5_1, le5_0; rewrite !PTree.gso by neq_ident; exact Hle4_h')
              ltac:(unfold le5_2, le5_1, le5_0; rewrite !PTree.gso by neq_ident; exact Hle4_d))
    as [m3_3 [Hst_3 [Hw3_3 [Hwr3_3 Hf3_3]]]].
  change (words64_at m3_3 bh oh h0_3) in Hw3_3.
  set (le5_3 := PTree.set _t'6 (Vlong (nth_i64 h0_2 3)) le5_2).
  destruct (sha512_add_h_slot e bh oh 4%nat _t'5 _e h0_3 (sv_e vf) le5_3 m3_3
              Hal Hoh1 Hoh2 ltac:(lia) ltac:(neq_ident) ltac:(neq_ident) Hwr3_3 Hw3_3
              ltac:(unfold h0_3, h0_2, h0_1, h0_0; rewrite !upd_nth_length; lia)
              ltac:(unfold le5_3, le5_2, le5_1, le5_0; rewrite !PTree.gso by neq_ident; exact Hle4_h')
              ltac:(unfold le5_3, le5_2, le5_1, le5_0; rewrite !PTree.gso by neq_ident; exact Hle4_e))
    as [m3_4 [Hst_4 [Hw3_4 [Hwr3_4 Hf3_4]]]].
  change (words64_at m3_4 bh oh h0_4) in Hw3_4.
  set (le5_4 := PTree.set _t'5 (Vlong (nth_i64 h0_3 4)) le5_3).
  destruct (sha512_add_h_slot e bh oh 5%nat _t'4 _f h0_4 (sv_f vf) le5_4 m3_4
              Hal Hoh1 Hoh2 ltac:(lia) ltac:(neq_ident) ltac:(neq_ident) Hwr3_4 Hw3_4
              ltac:(unfold h0_4, h0_3, h0_2, h0_1, h0_0; rewrite !upd_nth_length; lia)
              ltac:(unfold le5_4, le5_3, le5_2, le5_1, le5_0; rewrite !PTree.gso by neq_ident; exact Hle4_h')
              ltac:(unfold le5_4, le5_3, le5_2, le5_1, le5_0; rewrite !PTree.gso by neq_ident; exact Hle4_f))
    as [m3_5 [Hst_5 [Hw3_5 [Hwr3_5 Hf3_5]]]].
  change (words64_at m3_5 bh oh h0_5) in Hw3_5.
  set (le5_5 := PTree.set _t'4 (Vlong (nth_i64 h0_4 5)) le5_4).
  destruct (sha512_add_h_slot e bh oh 6%nat _t'3 _g h0_5 (sv_g vf) le5_5 m3_5
              Hal Hoh1 Hoh2 ltac:(lia) ltac:(neq_ident) ltac:(neq_ident) Hwr3_5 Hw3_5
              ltac:(unfold h0_5, h0_4, h0_3, h0_2, h0_1, h0_0; rewrite !upd_nth_length; lia)
              ltac:(unfold le5_5, le5_4, le5_3, le5_2, le5_1, le5_0; rewrite !PTree.gso by neq_ident; exact Hle4_h')
              ltac:(unfold le5_5, le5_4, le5_3, le5_2, le5_1, le5_0; rewrite !PTree.gso by neq_ident; exact Hle4_g))
    as [m3_6 [Hst_6 [Hw3_6 [Hwr3_6 Hf3_6]]]].
  change (words64_at m3_6 bh oh h0_6) in Hw3_6.
  set (le5_6 := PTree.set _t'3 (Vlong (nth_i64 h0_5 6)) le5_5).
  destruct (sha512_add_h_slot e bh oh 7%nat _t'2 _hh h0_6 (sv_h vf) le5_6 m3_6
              Hal Hoh1 Hoh2 ltac:(lia) ltac:(neq_ident) ltac:(neq_ident) Hwr3_6 Hw3_6
              ltac:(unfold h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0; rewrite !upd_nth_length; lia)
              ltac:(unfold le5_6, le5_5, le5_4, le5_3, le5_2, le5_1, le5_0; rewrite !PTree.gso by neq_ident; exact Hle4_h')
              ltac:(unfold le5_6, le5_5, le5_4, le5_3, le5_2, le5_1, le5_0; rewrite !PTree.gso by neq_ident; exact Hle4_hh))
    as [m3_7 [Hst_7 [Hw3_7 [_ Hf3_7]]]].
  change (words64_at m3_7 bh oh h0_7) in Hw3_7.
  assert (Hf23 : mem_frame (outside_range bh oh 64) m2 m3_7).
  { repeat (eapply mem_frame_trans; [eassumption |]); apply mem_frame_refl. }
  assert (Hf03 : mem_frame (fun b ofs => b <> bw /\ outside_range bh oh 64 b ofs) m0 m3_7).
  { eapply mem_frame_trans.
    - eapply mem_frame_weaken; [| exact Hf02]. intros b p [Hne _]. left; exact Hne.
    - eapply mem_frame_weaken; [| exact Hf23]. intros b p [_ Ho]. exact Ho. }
  (* Free bw *)
  destruct (mem_frame_free_exists _ m0 m3_7 bw 640 Hf03 Hvb_w0 Hfr_w0) as [m_end Hfree].
  assert (Hf_end : mem_frame (outside_range bh oh 64) m m_end)
    by (eapply mem_frame_alloc_free; [exact Hall | exact Hf03 | exact Hfree]).
  assert (Hres_eq : h0_7 = sha512_compress_spec h blk).
  { unfold h0_7, h0_6, h0_5, h0_4, h0_3, h0_2, h0_1, h0_0, sha512_compress_spec.
    change (sha512_rounds (sha512_schedule blk) 0 80
              {| sv_a := nth_i64 h 0; sv_b := nth_i64 h 1; sv_c := nth_i64 h 2; sv_d := nth_i64 h 3;
                 sv_e := nth_i64 h 4; sv_f := nth_i64 h 5; sv_g := nth_i64 h 6; sv_h := nth_i64 h 7 |})
      with (sha512_rounds (sha512_schedule blk) 0 80 v0).
    rewrite <- Hvf.
    destruct h as [|h0 [|h1 [|h2 [|h3 [|h4 [|h5 [|h6 [|h7 [|]]]]]]]]];
      simpl in Hhlen; try lia.
    reflexivity. }
  rewrite Hres_eq in Hw3_7.
  assert (Hwh_end : words64_at m_end bh oh (sha512_compress_spec h blk)).
  { split; [exact Hal |].
    eapply Mem.loadbytes_unchanged_on;
      [eapply Mem.free_unchanged_on with (P := fun b _ => b <> bw); [exact Hfree | intros i _ Hne; exact (Hne eq_refl)]
      | intros p _; congruence | destruct Hw3_7; exact H0]. }
  exists m_end. splits; [| exact Hwh_end | exact Hf_end].
  eapply exec_fn_void with (e := e) (m_entry := m0) (le0 := le0) (m1 := m3_7).
  - apply list_norepet_ident_b_sound; vm_compute; reflexivity.
  - apply list_norepet_ident_b_sound; vm_compute; reflexivity.
  - apply list_disjoint_ident_b_sound; vm_compute; reflexivity.
  - apply alloc_1var. rewrite Hsz_w. exact Hall.
  - reflexivity.
  - unfold f_sha512_compress; cbn [fn_body].
    eapply exec_seq; [eapply exec_seq; [apply exec_set; apply eval_Econst_int | exact Hloop1] |].
    eapply exec_seq; [eapply exec_seq; [apply exec_set; apply eval_Econst_int | exact Hloop2] |].
    eapply exec_seq; [apply exec_set; apply (Hld_h _ 0%nat); [exact Hle2_h | lia] |].
    eapply exec_seq; [apply exec_set; apply (Hld_h _ 1%nat); [rewrite PTree.gso by neq_ident; exact Hle2_h | lia] |].
    eapply exec_seq; [apply exec_set; apply (Hld_h _ 2%nat); [rewrite !PTree.gso by neq_ident; exact Hle2_h | lia] |].
    eapply exec_seq; [apply exec_set; apply (Hld_h _ 3%nat); [rewrite !PTree.gso by neq_ident; exact Hle2_h | lia] |].
    eapply exec_seq; [apply exec_set; apply (Hld_h _ 4%nat); [rewrite !PTree.gso by neq_ident; exact Hle2_h | lia] |].
    eapply exec_seq; [apply exec_set; apply (Hld_h _ 5%nat); [rewrite !PTree.gso by neq_ident; exact Hle2_h | lia] |].
    eapply exec_seq; [apply exec_set; apply (Hld_h _ 6%nat); [rewrite !PTree.gso by neq_ident; exact Hle2_h | lia] |].
    eapply exec_seq; [apply exec_set; apply (Hld_h _ 7%nat); [rewrite !PTree.gso by neq_ident; exact Hle2_h | lia] |].
    eapply exec_seq; [eapply exec_seq; [apply exec_set; apply eval_Econst_int | exact Hloop3] |].
    eapply exec_seq; [exact Hst_0 |].
    eapply exec_seq; [exact Hst_1 |].
    eapply exec_seq; [exact Hst_2 |].
    eapply exec_seq; [exact Hst_3 |].
    eapply exec_seq; [exact Hst_4 |].
    eapply exec_seq; [exact Hst_5 |].
    eapply exec_seq; [exact Hst_6 |].
    exact Hst_7.
  - apply free_1var. rewrite Hsz_w. exact Hfree.
Qed.

(* ---- 4. f_sha512_init refinement ---- *)

Lemma sha512_init_correct : forall m bc oc,
  memcpy_spec ge ->
  hash_globals_valid m ->
  disjoint_from_globals bc ->
  (8 | oc) ->
  0 <= oc -> oc + 208 <= Ptrofs.max_unsigned ->
  writable_region m bc oc 208 ->
  exists m',
    exec_call_cc ge (Internal f_sha512_init) [Vptr bc (Ptrofs.repr oc)] m Vundef m' /\
    sha512_ctx_at m' bc oc sha512_st_init /\
    mem_frame (outside_range bc oc 208) m m'.
Proof.
  intros m bc oc Hmc Hg Hdisj Hal Ho1 Ho2 Hwr.
  destruct Hg as [[bH0 [HsymH0 [_ HlbH0]]] _].
  destruct ge_field_191 as [co [Hco (Hfh & Hfbuf & Hfpos & Hfnb)]].
  assert (Hvb_c : Mem.valid_block m bc) by (eapply valid_block_of_writable; [exact Hwr | lia]).
  destruct (writable_storebytes_exists m bc oc (encode_i64_list SHA512_H0_spec)) as [m1 Hsb1].
  { rewrite encode_i64_list_length. change (length SHA512_H0_spec) with 8%nat.
    eapply writable_subrange; [exact Hwr | lia | lia]. }
  assert (Hf1 : mem_frame (outside_range bc oc 208) m m1).
  { eapply mem_frame_outside_sub;
      [| | apply (mem_frame_storebytes _ _ _ _ _ Hsb1)];
      [lia | rewrite encode_i64_list_length; change (length SHA512_H0_spec) with 8%nat; lia]. }
  assert (Hwr1 : writable_region m1 bc oc 208)
    by (eapply mem_frame_writable_region; [exact Hf1 | exact Hvb_c | exact Hwr]).
  assert (Hvb_c1 : Mem.valid_block m1 bc) by (eapply mem_frame_valid_block; [exact Hf1 | exact Hvb_c]).
  destruct (writable_store_exists Mint32 m1 bc (oc + 192) (Vint (Int.repr 0))) as [m2 Hst2].
  { change (align_chunk Mint32) with 4. apply Z.divide_add_r; [eapply Z.divide_trans; [exists 2; reflexivity | exact Hal] | exists 48; lia]. }
  { eapply writable_subrange; [exact Hwr1 | lia | change (size_chunk Mint32) with 4; lia]. }
  assert (Hf2 : mem_frame (outside_range bc oc 208) m1 m2).
  { eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst2)];
      change (size_chunk Mint32) with 4; lia. }
  assert (Hwr2 : writable_region m2 bc oc 208)
    by (eapply mem_frame_writable_region; [exact Hf2 | exact Hvb_c1 | exact Hwr1]).
  destruct (writable_store_exists Mint64 m2 bc (oc + 200) (Vlong Int64.zero)) as [m3 Hst3].
  { change (align_chunk Mint64) with 8. apply Z.divide_add_r; [exact Hal | exists 25; lia]. }
  { eapply writable_subrange; [exact Hwr2 | lia | change (size_chunk Mint64) with 8; lia]. }
  assert (Hf3 : mem_frame (outside_range bc oc 208) m2 m3).
  { eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst3)];
      change (size_chunk Mint64) with 8; lia. }
  assert (Hf13 : mem_frame (outside_range bc oc 208) m m3)
    by (eapply mem_frame_trans; [exact Hf1 | eapply mem_frame_trans; [exact Hf2 | exact Hf3]]).
  set (le0 := PTree.set _c (Vptr bc (Ptrofs.repr oc)) (create_undef_temps (fn_temps f_sha512_init))).
  exists m3. splits.
  - eapply exec_fn_void_novars with (le0 := le0) (le1 := le0).
    + reflexivity.
    + apply list_norepet_ident_b_sound; vm_compute; reflexivity.
    + apply list_disjoint_ident_b_sound; vm_compute; reflexivity.
    + reflexivity.
    + unfold f_sha512_init; cbn [fn_body].
      eapply exec_seq with (le1 := le0) (m1 := m1).
      * eapply exec_call_memcpy with
          (bdst := bc) (odst := oc + 0) (bsrc := bH0) (osrc := 0) (sz := 64)
          (bytes := encode_i64_list SHA512_H0_spec);
          [exact Hmc | apply PTree.gempty |
           eapply eval_field_array; [reflexivity | exact Hco | exact Hfh] |
           right; right; exists tulong, 8; reflexivity |
           eapply eval_var_global_array; [apply PTree.gempty | exact HsymH0] |
           right; right; exists tulong, 8; reflexivity |
           left; split; [change 64 with (8 * 8); apply eval_sizeof_array_u64; lia | reflexivity] |
           lia | change Ptrofs.max_unsigned with 18446744073709551615; lia |
           change Int64.max_unsigned with 18446744073709551615; lia |
           left; destruct Hdisj as [HH0 _]; symmetry; exact (HH0 bH0 HsymH0) |
           exact HlbH0 | rewrite Z.add_0_r; exact Hsb1].
      * eapply exec_seq with (le1 := le0) (m1 := m2).
        -- eapply exec_assign_field_u32;
             [reflexivity | exact Hco | exact Hfpos | lia | apply eval_Econst_int | reflexivity | exact Hst2].
        -- eapply exec_assign_field_u64_from_u32;
             [reflexivity | exact Hco | exact Hfnb | lia | apply eval_Econst_int | reflexivity | exact Hst3].
  - unfold sha512_ctx_at, sha512_st_init. cbn [s512_h s512_buf s512_nb length].
    splits; try assumption; try reflexivity; try lia.
    + eapply mem_frame_valid_block; [exact Hf13 | exact Hvb_c].
    + eapply mem_frame_writable_region; [exact Hf13 | exact Hvb_c | exact Hwr].
    + eapply mem_frame_words64_at.
      * eapply mem_frame_trans.
        -- eapply mem_frame_outside_sub with (o1 := oc + 192) (n1 := 16);
             [| | apply (mem_frame_store _ _ _ _ _ _ Hst2)]; change (size_chunk Mint32) with 4; lia.
        -- eapply mem_frame_outside_sub with (o1 := oc + 192) (n1 := 16);
             [| | apply (mem_frame_store _ _ _ _ _ _ Hst3)]; change (size_chunk Mint64) with 8; lia.
      * intros p Hp. change (length SHA512_H0_spec) with 8%nat in Hp. right; left; lia.
      * eapply words64_at_storebytes; [exact Hal | exact Hsb1].
    + apply bytes_at_nil.
    + eapply mem_frame_u32_at; [apply (mem_frame_store _ _ _ _ _ _ Hst3) | intros p Hp; right; left; change (size_chunk Mint64) with 8; lia |].
      unfold u32_at. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst2). reflexivity.
    + unfold u64_at. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst3). reflexivity.
  - exact Hf13.
Qed.

(* ---- 5. f_sha512_update refinement ---- *)

Lemma sha512_update_while_loop : forall bc oc bp op chunk h0 off0 nb0 le m,
  hash_globals_valid m ->
  disjoint_from_globals bc ->
  (8 | oc) -> 0 <= oc -> oc + 208 <= Ptrofs.max_unsigned ->
  0 <= op -> op + Z.of_nat (length chunk) <= Ptrofs.max_unsigned ->
  Z.of_nat (length chunk) <= Int.max_unsigned ->
  range_disjoint bc oc 208 bp op (Z.of_nat (length chunk)) ->
  (off0 <= length chunk)%nat ->
  length h0 = 8%nat ->
  writable_region m bc oc 208 ->
  words64_at m bc oc h0 ->
  u32_at m bc (oc + 192) (Int.repr 0) ->
  u64_at m bc (oc + 200) nb0 ->
  bytes_at m bp op chunk ->
  le ! _c = Some (Vptr bc (Ptrofs.repr oc)) ->
  le ! _p = Some (Vptr bp (Ptrofs.repr op)) ->
  le ! _n = Some (Vint (Int.repr (Z.of_nat (length chunk)))) ->
  le ! _off = Some (Vint (Int.repr (Z.of_nat off0))) ->
  let blks := split_blocks 128%nat (skipn off0 chunk) in
  let off_end := (off0 + 128 * length blks)%nat in
  exists le' m',
    exec_stmt ge f_sha512_update empty_env
      (Swhile
        (Ebinop Oge (Ebinop Osub (Etempvar _n tuint) (Etempvar _off tuint) tuint)
                    (Econst_int (Int.repr 128) tuint) tint)
        (Ssequence
          (Scall None
            (Evar _sha512_compress (Tfunction ((tptr tulong) :: (tptr tuchar) :: nil) tvoid cc_default))
            ((Efield (Ederef (Etempvar _c (tptr (Tstruct __191 noattr))) (Tstruct __191 noattr)) _h (tarray tulong 8)) ::
             (Ebinop Oadd (Etempvar _p (tptr tuchar)) (Etempvar _off tuint) (tptr tuchar)) :: nil))
          (Sset _off (Ebinop Oadd (Etempvar _off tuint) (Econst_int (Int.repr 128) tuint) tuint))))
      le m le' m' /\
    (off_end <= length chunk)%nat /\
    (length chunk - off_end < 128)%nat /\
    le' ! _c = Some (Vptr bc (Ptrofs.repr oc)) /\
    le' ! _p = Some (Vptr bp (Ptrofs.repr op)) /\
    le' ! _n = Some (Vint (Int.repr (Z.of_nat (length chunk)))) /\
    le' ! _off = Some (Vint (Int.repr (Z.of_nat off_end))) /\
    words64_at m' bc oc (sha512_compress_blocks h0 blks) /\
    u32_at m' bc (oc + 192) (Int.repr 0) /\
    u64_at m' bc (oc + 200) nb0 /\
    writable_region m' bc oc 208 /\
    bytes_at m' bp op chunk /\
    hash_globals_valid m' /\
    mem_frame (outside_range bc oc 64) m m'.
Proof.
  intros bc oc bp op chunk.
  set (n := length chunk).
  intros h0 off0 nb0 le m.
  remember (length (split_blocks 128%nat (skipn off0 chunk))) as k eqn:Hk.
  revert h0 off0 le m Hk.
  induction k as [|k IH]; intros h0 off0 le m Hk Hg Hdisj Hal Hoc1 Hoc2 Hop1 Hop2 Hnmax Hrd Hoff Hhlen Hwr Hwh Hpos Hnb Hbytes Hlc Hlp Hln Hloff;
    fold n in Hnmax, Hoff, Hop2.
  - destruct (split_blocks 128%nat (skipn off0 chunk)) as [|b bs] eqn:Esp; [| simpl in Hk; lia].
    assert (Hlt : (n - off0 < 128)%nat).
    { destruct (Nat.lt_ge_cases (n - off0) 128) as [Hlt | Hge]; [exact Hlt |].
      exfalso.
      pose proof (split_blocks_cons_skipn byte 128%nat chunk off0 ltac:(lia) ltac:(unfold n in *; lia)) as Hc.
      rewrite Esp in Hc. discriminate. }
    simpl length. rewrite Nat.mul_0_r, Nat.add_0_r. cbn [sha512_compress_blocks fold_left].
    exists le, m. splits; try assumption; try lia; [| apply mem_frame_refl].
    eapply exec_while_done.
    + eapply (eval_u32_cmp empty_env le m Oge) with (x := Z.of_nat n - Z.of_nat off0) (y := 128);
        [lia |
         change Int.max_unsigned with 4294967295; lia |
         eapply eval_u32_sub with (x := Z.of_nat n) (y := Z.of_nat off0); [lia | lia | apply eval_Etempvar; exact Hln | reflexivity | apply eval_Etempvar; exact Hloff | reflexivity] |
         reflexivity | apply eval_Econst_int | reflexivity | right; right; right; left; reflexivity].
    + cbv beta iota. rewrite (proj2 (Z.leb_gt 128 (Z.of_nat n - Z.of_nat off0)) ltac:(lia)).
      apply bool_val_of_bool.
  - assert (Hge : (off0 + 128 <= n)%nat).
    { destruct (Nat.le_gt_cases (off0 + 128) n) as [Hle | Hgt]; [exact Hle |].
      exfalso.
      rewrite split_blocks_short in Hk by (rewrite ?length_skipn; unfold n in *; lia).
      simpl in Hk; lia. }
    pose proof (split_blocks_cons_skipn byte 128%nat chunk off0 ltac:(lia) ltac:(unfold n in *; lia)) as Hcons.
    rewrite Hcons.
    assert (Hk' : k = length (split_blocks 128%nat (skipn (off0 + 128) chunk)))
      by (rewrite Hcons in Hk; simpl in Hk; lia).
    destruct ge_field_191 as [co [Hco (Hfh & _ & _ & _)]].
    destruct find_funct_sha512_compress as [bcmp [Hsym_cmp Hfun_cmp]].
    set (blk := slice chunk off0 128%nat).
    assert (Hblk_len : length blk = 128%nat) by (apply slice_length; unfold n in *; lia).
    assert (Hblk_bytes : bytes_at m bp (op + Z.of_nat off0) blk)
      by (apply bytes_at_slice; [unfold n in *; lia | exact Hbytes]).
    destruct (sha512_compress_correct m bc oc bp (op + Z.of_nat off0) h0 blk
                Hg Hal Hoc1 ltac:(lia) ltac:(lia) ltac:(lia) Hhlen Hblk_len
                ltac:(eapply writable_subrange; [exact Hwr | lia | lia]) Hwh Hblk_bytes)
      as [m1 [Hcall1 [Hwh1 Hf1]]].
    assert (Hvb_c : Mem.valid_block m bc) by (eapply valid_block_of_writable; [exact Hwr | lia]).
    assert (Hwr1 : writable_region m1 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf1 | exact Hvb_c | exact Hwr]).
    assert (Hpos1 : u32_at m1 bc (oc + 192) (Int.repr 0))
      by (eapply mem_frame_u32_at; [exact Hf1 | intros p Hp; right; right; lia | exact Hpos]).
    assert (Hnb1 : u64_at m1 bc (oc + 200) nb0)
      by (eapply mem_frame_u64_at; [exact Hf1 | intros p Hp; right; right; lia | exact Hnb]).
    assert (Hbytes1 : bytes_at m1 bp op chunk).
    { eapply mem_frame_bytes_at; [exact Hf1 | | exact Hbytes].
      intros p Hp. eapply range_disjoint_outside; [| exact Hp]; eapply range_disjoint_sub; [exact Hrd | lia | lia | lia | lia]. }
    assert (Hg1 : hash_globals_valid m1)
      by (eapply mem_frame_preserves_globals_outside; [exact Hf1 | exact Hdisj | exact Hg]).
    set (le1 := PTree.set _off (Vint (Int.repr (Z.of_nat (off0 + 128)))) le).
    destruct (IH (sha512_compress_spec h0 blk) (off0 + 128)%nat le1 m1 Hk'
                Hg1 Hdisj Hal Hoc1 Hoc2 Hop1 Hop2 Hnmax Hrd ltac:(unfold n in *; lia)
                (sha512_compress_spec_length h0 blk) Hwr1 Hwh1 Hpos1 Hnb1 Hbytes1
                ltac:(unfold le1; rewrite PTree.gso by neq_ident; exact Hlc)
                ltac:(unfold le1; rewrite PTree.gso by neq_ident; exact Hlp)
                ltac:(unfold le1; rewrite PTree.gso by neq_ident; exact Hln)
                ltac:(unfold le1; rewrite PTree.gss; reflexivity))
      as [le' [m' (Hloop & Hoff' & Hlt' & Hlc' & Hlp' & Hln' & Hloff' & Hwh' & Hpos' & Hnb' & Hwr' & Hbytes' & Hg' & Hf2)]].
    simpl length.
    replace (off0 + 128 * S (length (split_blocks 128 (skipn (off0 + 128) chunk))))%nat
      with (off0 + 128 + 128 * length (split_blocks 128 (skipn (off0 + 128) chunk)))%nat by lia.
    cbn [sha512_compress_blocks fold_left].
    exists le', m'. splits; try assumption; [| eapply mem_frame_trans; eauto].
    eapply exec_while_iter with (le1 := le1) (m1 := m1).
    + eapply (eval_u32_cmp empty_env le m Oge) with (x := Z.of_nat n - Z.of_nat off0) (y := 128);
        [lia |
         change Int.max_unsigned with 4294967295; lia |
         eapply eval_u32_sub with (x := Z.of_nat n) (y := Z.of_nat off0); [lia | lia | apply eval_Etempvar; exact Hln | reflexivity | apply eval_Etempvar; exact Hloff | reflexivity] |
         reflexivity | apply eval_Econst_int | reflexivity | right; right; right; left; reflexivity].
    + cbv beta iota. rewrite (proj2 (Z.leb_le 128 (Z.of_nat n - Z.of_nat off0)) ltac:(lia)).
      apply bool_val_of_bool.
    + eapply exec_seq with (le1 := le) (m1 := m1).
      * eapply exec_call_stmt_cc with
          (vf := Vptr bcmp Ptrofs.zero)
          (vargs := [Vptr bc (Ptrofs.repr (oc + 0)); Vptr bp (Ptrofs.repr (op + Z.of_nat off0))])
          (vres := Vundef).
        -- reflexivity.
        -- eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym_cmp].
        -- econstructor; [eapply eval_field_array; [exact Hlc | exact Hco | exact Hfh] | reflexivity |].
           eapply eval_Econs with (v1 := Vptr bp (Ptrofs.repr (op + Z.of_nat off0)));
             [eapply eval_ptr_add_u8_uint;
                [left; reflexivity | lia | apply eval_Etempvar; exact Hlp | reflexivity |
                 apply eval_Etempvar; exact Hloff | reflexivity] | reflexivity | constructor].
        -- exact Hfun_cmp.
        -- reflexivity.
        -- rewrite Z.add_0_r. exact Hcall1.
      * unfold le1. replace (Z.of_nat (off0 + 128)) with (Z.of_nat off0 + 128) by lia.
        apply exec_set.
        eapply eval_u32_add;
          [left; reflexivity | lia | change Int.max_signed with 2147483647; lia |
           apply eval_Etempvar; exact Hloff | reflexivity | apply eval_Econst_int | reflexivity].
    + exact Hloop.
Qed.

Lemma sha512_update_phase23 : forall bc oc bp op chunk h0 off0 nb0 le m,
  memcpy_spec ge ->
  hash_globals_valid m ->
  disjoint_from_globals bc ->
  (8 | oc) -> 0 <= oc -> oc + 208 <= Ptrofs.max_unsigned ->
  0 <= op -> op + Z.of_nat (length chunk) <= Ptrofs.max_unsigned ->
  Z.of_nat (length chunk) <= Int.max_unsigned ->
  range_disjoint bc oc 208 bp op (Z.of_nat (length chunk)) ->
  (off0 <= length chunk)%nat ->
  length h0 = 8%nat ->
  writable_region m bc oc 208 ->
  words64_at m bc oc h0 ->
  u32_at m bc (oc + 192) (Int.repr 0) ->
  u64_at m bc (oc + 200) nb0 ->
  bytes_at m bp op chunk ->
  le ! _c = Some (Vptr bc (Ptrofs.repr oc)) ->
  le ! _p = Some (Vptr bp (Ptrofs.repr op)) ->
  le ! _n = Some (Vint (Int.repr (Z.of_nat (length chunk)))) ->
  le ! _off = Some (Vint (Int.repr (Z.of_nat off0))) ->
  let rest := skipn off0 chunk in
  let blks := split_blocks 128%nat rest in
  let rem  := skipn (128 * length blks)%nat rest in
  exists le' m',
    exec_stmt ge f_sha512_update empty_env
      (Ssequence
        (Swhile
          (Ebinop Oge (Ebinop Osub (Etempvar _n tuint) (Etempvar _off tuint) tuint)
                      (Econst_int (Int.repr 128) tuint) tint)
          (Ssequence
            (Scall None
              (Evar _sha512_compress (Tfunction ((tptr tulong) :: (tptr tuchar) :: nil) tvoid cc_default))
              ((Efield (Ederef (Etempvar _c (tptr (Tstruct __191 noattr))) (Tstruct __191 noattr)) _h (tarray tulong 8)) ::
               (Ebinop Oadd (Etempvar _p (tptr tuchar)) (Etempvar _off tuint) (tptr tuchar)) :: nil))
            (Sset _off (Ebinop Oadd (Etempvar _off tuint) (Econst_int (Int.repr 128) tuint) tuint))))
        (Sifthenelse (Ebinop Olt (Etempvar _off tuint) (Etempvar _n tuint) tint)
          (Ssequence
            (Sassign (Efield (Ederef (Etempvar _c (tptr (Tstruct __191 noattr))) (Tstruct __191 noattr)) _pos tuint)
                     (Ebinop Osub (Etempvar _n tuint) (Etempvar _off tuint) tuint))
            (Ssequence
              (Sset _t'1 (Efield (Ederef (Etempvar _c (tptr (Tstruct __191 noattr))) (Tstruct __191 noattr)) _pos tuint))
              (Scall None
                (Evar _memcpy (Tfunction ((tptr tvoid) :: (tptr tvoid) :: tulong :: nil) (tptr tvoid) cc_default))
                ((Efield (Ederef (Etempvar _c (tptr (Tstruct __191 noattr))) (Tstruct __191 noattr)) _buf (tarray tuchar 128)) ::
                 (Ebinop Oadd (Etempvar _p (tptr tuchar)) (Etempvar _off tuint) (tptr tuchar)) ::
                 (Etempvar _t'1 tuint) :: nil))))
          Sskip))
      le m le' m' /\
    sha512_ctx_at m' bc oc
      {| s512_h := sha512_compress_blocks h0 blks;
         s512_buf := rem;
         s512_nb := nb0 |} /\
    mem_frame (outside_range bc oc 208) m m'.
Proof.
  intros bc oc bp op chunk h0 off0 nb0 le m
         Hmc Hg Hdisj Hal Hoc1 Hoc2 Hop1 Hop2 Hnmax Hrd Hoff Hhlen Hwr Hwh Hpos Hnb Hbytes Hlc Hlp Hln Hloff.
  destruct (sha512_update_while_loop bc oc bp op chunk h0 off0 nb0 le m
              Hg Hdisj Hal Hoc1 Hoc2 Hop1 Hop2 Hnmax Hrd Hoff Hhlen Hwr Hwh Hpos Hnb Hbytes Hlc Hlp Hln Hloff)
    as [le1 [m1 (Hwhile & Hoff1 & Hlt1 & Hlc1 & Hlp1 & Hln1 & Hloff1 & Hwh1 & Hpos1 & Hnb1 & Hwr1 & Hbytes1 & Hg1 & Hf1)]].
  set (rest := skipn off0 chunk) in *.
  set (blks := split_blocks 128%nat rest) in *.
  set (off1 := (off0 + 128 * length blks)%nat) in *.
  set (rem := skipn (128 * length blks)%nat rest) in *.
  assert (Hrem_eq : rem = skipn off1 chunk).
  { unfold rem, rest, off1. rewrite skipn_skipn, Nat.add_comm. reflexivity. }
  assert (Hrem_len : length rem = (length chunk - off1)%nat)
    by (rewrite Hrem_eq, length_skipn; reflexivity).
  assert (Hvb_c1 : Mem.valid_block m1 bc) by (eapply valid_block_of_writable; [exact Hwr1 | lia]).
  assert (Hh1_len : length (sha512_compress_blocks h0 blks) = 8%nat).
  { clear - Hhlen. generalize dependent h0. induction blks as [|b bs IH]; intros h Hh; simpl; [exact Hh |].
    apply IH, sha512_compress_spec_length. }
  destruct (Nat.lt_ge_cases off1 (length chunk)) as [Hlt_off | Hge_off].
  - (* off1 < n: copy remaining bytes to c->buf *)
    destruct ge_field_191 as [co [Hco (Hfh & Hfbuf & Hfpos & Hfnb)]].
    destruct (writable_store_exists Mint32 m1 bc (oc + 192) (Vint (Int.repr (Z.of_nat (length chunk) - Z.of_nat off1))))
      as [m2 Hst2].
    { change (align_chunk Mint32) with 4.
      apply Z.divide_add_r; [eapply Z.divide_trans; [exists 2; reflexivity | exact Hal] | exists 48; lia]. }
    { eapply writable_subrange; [exact Hwr1 | lia | change (size_chunk Mint32) with 4; lia]. }
    assert (Hf2 : mem_frame (outside_range bc (oc + 192) 4) m1 m2)
      by (apply (mem_frame_store _ _ _ _ _ _ Hst2)).
    assert (Hwr2 : writable_region m2 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf2 | exact Hvb_c1 | exact Hwr1]).
    assert (Hbytes2 : bytes_at m2 bp op chunk).
    { eapply mem_frame_bytes_at; [exact Hf2 | | exact Hbytes1].
      intros p Hp. eapply range_disjoint_outside; [| exact Hp]; eapply range_disjoint_sub; [exact Hrd | lia | lia | lia | lia]. }
    assert (Hsl_rem : bytes_at m2 bp (op + Z.of_nat off1) rem).
    { replace rem with (slice chunk off1 (length chunk - off1)%nat).
      - apply bytes_at_slice; [lia | exact Hbytes2].
      - unfold slice. rewrite Hrem_eq, firstn_all2 by (rewrite length_skipn; lia). reflexivity. }
    destruct (writable_storebytes_exists m2 bc (oc + 64) (inj_bytes rem)) as [m3 Hsb3].
    { rewrite inj_bytes_length, Hrem_len. eapply writable_subrange; [exact Hwr2 | lia | lia]. }
    assert (Hf3 : mem_frame (outside_range bc (oc + 64) (Z.of_nat (length rem))) m2 m3).
    { pose proof (mem_frame_storebytes _ _ _ _ _ Hsb3) as H. rewrite inj_bytes_length in H. exact H. }
    assert (Hf_all : mem_frame (outside_range bc oc 208) m m3).
    { eapply mem_frame_trans; [eapply mem_frame_outside_sub; [| | exact Hf1]; lia |].
      eapply mem_frame_trans; [eapply mem_frame_outside_sub; [| | exact Hf2]; lia |].
      eapply mem_frame_outside_sub; [| | exact Hf3]; lia. }
    set (le2 := PTree.set _t'1 (Vint (Int.repr (Z.of_nat (length chunk) - Z.of_nat off1))) le1).
    exists le2, m3. splits.
    + eapply exec_seq; [exact Hwhile |].
      eapply exec_ifthenelse_true.
      * eapply (eval_u32_cmp empty_env le1 m1 Olt) with (x := Z.of_nat off1) (y := Z.of_nat (length chunk));
          [lia | lia | apply eval_Etempvar; exact Hloff1 | reflexivity | apply eval_Etempvar; exact Hln1 | reflexivity | left; reflexivity].
      * cbv beta iota. rewrite (proj2 (Z.ltb_lt (Z.of_nat off1) (Z.of_nat (length chunk))) ltac:(lia)). apply bool_val_of_bool.
      * eapply exec_seq with (le1 := le1) (m1 := m2).
        -- eapply exec_assign_field_u32; [exact Hlc1 | exact Hco | exact Hfpos | lia | | reflexivity | exact Hst2].
           eapply eval_u32_sub; [lia | lia | apply eval_Etempvar; exact Hln1 | reflexivity | apply eval_Etempvar; exact Hloff1 | reflexivity].
        -- eapply exec_seq with (le1 := le2) (m1 := m2).
           ++ unfold le2. apply exec_set.
              eapply eval_field_load_u32; [exact Hlc1 | exact Hco | exact Hfpos | lia |].
              unfold u32_at. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst2). reflexivity.
           ++ eapply exec_call_memcpy with
                (bdst := bc) (odst := oc + 64) (bsrc := bp) (osrc := op + Z.of_nat off1)
                (sz := Z.of_nat (length rem)) (bytes := inj_bytes rem);
                [exact Hmc | apply PTree.gempty |
                 eapply eval_field_array; [unfold le2; rewrite PTree.gso by neq_ident; exact Hlc1 | exact Hco | exact Hfbuf] |
                 right; right; exists tuchar, 128; reflexivity |
                 eapply eval_ptr_add_u8_uint;
                   [left; reflexivity | lia |
                    apply eval_Etempvar; unfold le2; rewrite PTree.gso by neq_ident; exact Hlp1 | reflexivity |
                    apply eval_Etempvar; unfold le2; rewrite PTree.gso by neq_ident; exact Hloff1 | reflexivity] |
                 left; reflexivity |
                 right; split; [apply eval_Etempvar; unfold le2; rewrite PTree.gss; f_equal; f_equal; f_equal; lia | split; [reflexivity | lia]] |
                 lia | lia | change Int64.max_unsigned with 18446744073709551615; lia |
                 eapply range_disjoint_sym, range_disjoint_sub; [exact Hrd | lia | lia | lia | lia] |
                 exact Hsl_rem | exact Hsb3].
    + unfold sha512_ctx_at. cbn [s512_h s512_buf s512_nb].
      change (split_blocks 128 rest) with blks.
      change (skipn (128 * length blks) rest) with rem.
      splits; try assumption; try lia.
      * eapply mem_frame_valid_block; [exact Hf_all | eapply valid_block_of_writable; [exact Hwr | lia]].
      * eapply mem_frame_writable_region; [exact Hf_all | eapply valid_block_of_writable; [exact Hwr | lia] | exact Hwr].
      * eapply mem_frame_words64_at; [exact Hf3 | intros p Hp; right; left; lia |].
        eapply mem_frame_words64_at; [exact Hf2 | intros p Hp; right; left; lia | exact Hwh1].
      * eapply bytes_at_storebytes; exact Hsb3.
      * eapply mem_frame_u32_at; [exact Hf3 | intros p Hp; right; right; lia |].
        unfold u32_at. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst2). cbn [Val.load_result]. f_equal; f_equal; f_equal; lia.
      * eapply mem_frame_u64_at; [exact Hf3 | intros p Hp; right; right; lia |].
        eapply mem_frame_u64_at; [exact Hf2 | intros p Hp; right; right; lia | exact Hnb1].
    + exact Hf_all.
  - (* off1 = n: rem = nil, pos already 0 *)
    assert (Hoff_eq : off1 = length chunk) by lia.
    assert (Hrem_nil : rem = nil).
    { destruct rem; [reflexivity | simpl in Hrem_len; lia]. }
    exists le1, m1. splits.
    + eapply exec_seq; [exact Hwhile |].
      eapply exec_ifthenelse_false; [| | apply exec_skip].
      * eapply (eval_u32_cmp empty_env le1 m1 Olt) with (x := Z.of_nat off1) (y := Z.of_nat (length chunk));
          [lia | lia | apply eval_Etempvar; exact Hloff1 | reflexivity | apply eval_Etempvar; exact Hln1 | reflexivity | left; reflexivity].
      * cbv beta iota. rewrite (proj2 (Z.ltb_ge (Z.of_nat off1) (Z.of_nat (length chunk))) ltac:(lia)). apply bool_val_of_bool.
    + unfold sha512_ctx_at. cbn [s512_h s512_buf s512_nb].
      change (split_blocks 128 rest) with blks.
      change (skipn (128 * length blks) rest) with rem.
      rewrite Hrem_nil. cbn [length Z.of_nat].
      splits; try assumption; try lia. apply bytes_at_nil.
    + eapply mem_frame_outside_sub; [| | exact Hf1]; lia.
Qed.

Lemma sha512_update_correct : forall m bc oc bp op st chunk,
  memcpy_spec ge ->
  hash_globals_valid m ->
  disjoint_from_globals bc ->
  sha512_ctx_at m bc oc st ->
  0 <= op -> op + Z.of_nat (length chunk) <= Ptrofs.max_unsigned ->
  Z.of_nat (length chunk) <= Int.max_unsigned ->
  bytes_at m bp op chunk ->
  range_disjoint bc oc 208 bp op (Z.of_nat (length chunk)) ->
  exists m',
    exec_call_cc ge (Internal f_sha512_update)
      [Vptr bc (Ptrofs.repr oc); Vptr bp (Ptrofs.repr op); Vint (Int.repr (Z.of_nat (length chunk)))]
      m Vundef m' /\
    sha512_ctx_at m' bc oc (sha512_st_update st chunk) /\
    mem_frame (outside_range bc oc 208) m m'.
Proof.
  intros m bc oc bp op st chunk Hmc Hg Hdisj Hctx Hop1 Hop2 Hnmax Hbytes Hrd.
  destruct Hctx as (Hal & Hoc1 & Hoc2 & Hvb_c & Hwr & Hhlen & Hbuflen & Hwh & Hbuf & Hpos & Hnb).
  destruct ge_field_191 as [co [Hco (Hfh & Hfbuf & Hfpos & Hfnb)]].
  set (n := length chunk).
  set (pos0 := length (s512_buf st)).
  set (nb1 := Int64.add (s512_nb st) (Int64.repr (Z.of_nat n))).
  (* Step 1: c->nb += (uint64_t)n *)
  destruct (writable_store_exists Mint64 m bc (oc + 200) (Vlong nb1)) as [m1 Hst_nb].
  { change (align_chunk Mint64) with 8. apply Z.divide_add_r; [exact Hal | exists 25; lia]. }
  { eapply writable_subrange; [exact Hwr | lia | change (size_chunk Mint64) with 8; lia]. }
  assert (Hf_nb : mem_frame (outside_range bc (oc + 200) 8) m m1) by (apply (mem_frame_store _ _ _ _ _ _ Hst_nb)).
  assert (Hf_nb208 : mem_frame (outside_range bc oc 208) m m1) by (eapply mem_frame_outside_sub; [| | exact Hf_nb]; lia).
  assert (Hwr1 : writable_region m1 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf_nb208 | exact Hvb_c | exact Hwr]).
  assert (Hvb_c1 : Mem.valid_block m1 bc) by (eapply mem_frame_valid_block; [exact Hf_nb208 | exact Hvb_c]).
  assert (Hwh1 : words64_at m1 bc oc (s512_h st)) by (eapply mem_frame_words64_at; [exact Hf_nb | intros p Hp; right; left; lia | exact Hwh]).
  assert (Hbuf1 : bytes_at m1 bc (oc + 64) (s512_buf st)) by (eapply mem_frame_bytes_at; [exact Hf_nb | intros p Hp; right; left; lia | exact Hbuf]).
  assert (Hpos1 : u32_at m1 bc (oc + 192) (Int.repr (Z.of_nat pos0)))
    by (eapply mem_frame_u32_at; [exact Hf_nb | intros p Hp; right; left; lia | exact Hpos]).
  assert (Hnb1 : u64_at m1 bc (oc + 200) nb1) by (unfold u64_at; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_nb); reflexivity).
  assert (Hbytes1 : bytes_at m1 bp op chunk).
  { eapply mem_frame_bytes_at; [exact Hf_nb208 | | exact Hbytes].
    intros p Hp. eapply range_disjoint_outside; [exact Hrd | exact Hp]. }
  assert (Hg1 : hash_globals_valid m1) by (eapply mem_frame_preserves_globals_outside; [exact Hf_nb208 | exact Hdisj | exact Hg]).
  set (le0 := PTree.set _n (Vint (Int.repr (Z.of_nat n)))
                (PTree.set _p (Vptr bp (Ptrofs.repr op))
                  (PTree.set _c (Vptr bc (Ptrofs.repr oc))
                    (create_undef_temps (fn_temps f_sha512_update))))).
  set (le1 := PTree.set _t'7 (Vlong (s512_nb st)) (PTree.set _off (Vint (Int.repr 0)) le0)).
  (* Split on pos0 = 0 vs pos0 > 0 *)
  destruct (Nat.eq_dec pos0 0) as [Hpos0 | Hpos_gt].
  - (* Case 1: pos0 = 0 -> s512_buf st = nil *)
    assert (Hbuf_nil : s512_buf st = nil) by (unfold pos0 in Hpos0; destruct (s512_buf st); [reflexivity | simpl in Hpos0; lia]).
    set (le2 := PTree.set _t'2 (Vint (Int.repr 0)) le1).
    destruct (sha512_update_phase23 bc oc bp op chunk (s512_h st) 0%nat nb1 le2 m1
                Hmc Hg1 Hdisj Hal Hoc1 Hoc2 Hop1 Hop2 Hnmax Hrd ltac:(lia) Hhlen Hwr1 Hwh1
                ltac:(rewrite Hpos0 in Hpos1; exact Hpos1) Hnb1 Hbytes1
                ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity))
      as [le_end [m_end [Hp23 [Hctx_end Hf23]]]].
    assert (Hst_eq : sha512_st_update st chunk =
      {| s512_h := sha512_compress_blocks (s512_h st) (split_blocks 128 (skipn 0 chunk));
         s512_buf := skipn (128 * length (split_blocks 128 (skipn 0 chunk))) (skipn 0 chunk);
         s512_nb := nb1 |}).
    { unfold sha512_st_update. rewrite Hbuf_nil, app_nil_l, skipn_O. reflexivity. }
    exists m_end. splits; [| rewrite Hst_eq; exact Hctx_end | eapply mem_frame_trans; eauto].
    eapply exec_fn_void_novars with (le0 := le0) (le1 := le_end);
      [reflexivity | apply list_norepet_ident_b_sound; vm_compute; reflexivity
      | apply list_disjoint_ident_b_sound; vm_compute; reflexivity | reflexivity |].
    unfold f_sha512_update; cbn [fn_body].
    eapply exec_seq with (le1 := PTree.set _off (Vint (Int.repr 0)) le0) (m1 := m);
      [apply exec_set; apply eval_Econst_int |].
    eapply exec_seq with (le1 := le1) (m1 := m1).
    { eapply exec_seq; [apply exec_set; eapply eval_field_load_u64; [reflexivity | exact Hco | exact Hfnb | lia | exact Hnb] |].
      eapply exec_assign_field_u64; [reflexivity | exact Hco | exact Hfnb | lia | | reflexivity | exact Hst_nb].
      unfold nb1. replace (Int64.repr (Z.of_nat n)) with (Int64.repr (Int.unsigned (Int.repr (Z.of_nat n))))
        by (rewrite Int.unsigned_repr by lia; reflexivity).
      apply (eval_u64_binop empty_env le1 m Oadd);
        [apply eval_Etempvar; reflexivity | reflexivity |
         eapply eval_cast_u32_to_u64; [apply eval_Etempvar; reflexivity | reflexivity] | reflexivity]. }
    eapply exec_seq with (le1 := le2) (m1 := m1); [| exact Hp23].
    eapply exec_seq; [unfold le2; apply exec_set; eapply eval_field_load_u32;
                        [reflexivity | exact Hco | exact Hfpos | lia | rewrite Hpos0 in Hpos1; exact Hpos1] |].
    eapply exec_ifthenelse_false; [| | apply exec_skip].
    + eapply (eval_u32_cmp empty_env le2 m1 Ogt) with (x := 0) (y := 0);
        [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
         apply eval_Etempvar; reflexivity | reflexivity | apply eval_Econst_int | reflexivity | right; right; left; reflexivity].
    + apply bool_val_of_bool.
  - (* Case 2: pos0 > 0 *)
    set (take := Nat.min (128 - pos0) n).
    assert (Htake_le_n : (take <= n)%nat) by (unfold take; lia).
    assert (Htake_le_rem : (pos0 + take <= 128)%nat) by (unfold take; lia).
    set (sl_take := firstn take chunk).
    assert (Hsl_take_len : length sl_take = take) by (unfold sl_take; rewrite length_firstn; lia).
    assert (Hsl_take_bytes : bytes_at m1 bp op sl_take).
    { replace sl_take with (slice chunk 0%nat take) by (unfold slice, sl_take; rewrite skipn_O; reflexivity).
      replace op with (op + Z.of_nat 0) by lia.
      apply bytes_at_slice; [lia | exact Hbytes1]. }
    destruct (writable_storebytes_exists m1 bc (oc + 64 + Z.of_nat pos0) (inj_bytes sl_take)) as [m2 Hsb2].
    { rewrite inj_bytes_length, Hsl_take_len. eapply writable_subrange; [exact Hwr1 | lia | lia]. }
    assert (Hf2 : mem_frame (outside_range bc (oc + 64 + Z.of_nat pos0) (Z.of_nat take)) m1 m2).
    { pose proof (mem_frame_storebytes _ _ _ _ _ Hsb2) as H. rewrite inj_bytes_length, Hsl_take_len in H. exact H. }
    assert (Hf2_208 : mem_frame (outside_range bc oc 208) m1 m2) by (eapply mem_frame_outside_sub; [| | exact Hf2]; lia).
    assert (Hwr2 : writable_region m2 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf2_208 | exact Hvb_c1 | exact Hwr1]).
    assert (Hvb_c2 : Mem.valid_block m2 bc) by (eapply mem_frame_valid_block; [exact Hf2_208 | exact Hvb_c1]).
    assert (Hwh2 : words64_at m2 bc oc (s512_h st)) by (eapply mem_frame_words64_at; [exact Hf2 | intros p Hp; right; left; lia | exact Hwh1]).
    assert (Hbuf2 : bytes_at m2 bc (oc + 64) (s512_buf st ++ sl_take)).
    { apply bytes_at_app. split.
      - eapply mem_frame_bytes_at; [exact Hf2 | intros p Hp; right; left; fold pos0 in Hp; lia | exact Hbuf1].
      - fold pos0. eapply bytes_at_storebytes; exact Hsb2. }
    assert (Hpos2_pre : u32_at m2 bc (oc + 192) (Int.repr (Z.of_nat pos0)))
      by (eapply mem_frame_u32_at; [exact Hf2 | intros p Hp; right; right; lia | exact Hpos1]).
    assert (Hnb2 : u64_at m2 bc (oc + 200) nb1)
      by (eapply mem_frame_u64_at; [exact Hf2 | intros p Hp; right; right; lia | exact Hnb1]).
    destruct (writable_store_exists Mint32 m2 bc (oc + 192) (Vint (Int.repr (Z.of_nat (pos0 + take)))))
      as [m3 Hst3].
    { change (align_chunk Mint32) with 4.
      apply Z.divide_add_r; [eapply Z.divide_trans; [exists 2; reflexivity | exact Hal] | exists 48; lia]. }
    { eapply writable_subrange; [exact Hwr2 | lia | change (size_chunk Mint32) with 4; lia]. }
    assert (Hf3 : mem_frame (outside_range bc (oc + 192) 4) m2 m3) by (apply (mem_frame_store _ _ _ _ _ _ Hst3)).
    assert (Hf3_208 : mem_frame (outside_range bc oc 208) m2 m3) by (eapply mem_frame_outside_sub; [| | exact Hf3]; lia).
    assert (Hf13 : mem_frame (outside_range bc oc 208) m1 m3) by (eapply mem_frame_trans; eauto).
    assert (Hwr3 : writable_region m3 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf3_208 | exact Hvb_c2 | exact Hwr2]).
    assert (Hvb_c3 : Mem.valid_block m3 bc) by (eapply mem_frame_valid_block; [exact Hf3_208 | exact Hvb_c2]).
    assert (Hwh3 : words64_at m3 bc oc (s512_h st)) by (eapply mem_frame_words64_at; [exact Hf3 | intros p Hp; right; left; lia | exact Hwh2]).
    assert (Hbuf3 : bytes_at m3 bc (oc + 64) (s512_buf st ++ sl_take))
      by (eapply mem_frame_bytes_at; [exact Hf3 | intros p Hp; right; left; rewrite length_app, Hsl_take_len in Hp; fold pos0 in Hp; lia | exact Hbuf2]).
    assert (Hpos3 : u32_at m3 bc (oc + 192) (Int.repr (Z.of_nat (pos0 + take))))
      by (unfold u32_at; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst3); reflexivity).
    assert (Hnb3 : u64_at m3 bc (oc + 200) nb1)
      by (eapply mem_frame_u64_at; [exact Hf3 | intros p Hp; right; right; lia | exact Hnb2]).
    assert (Hbytes3 : bytes_at m3 bp op chunk).
    { eapply mem_frame_bytes_at; [exact Hf13 | intros p Hp; eapply range_disjoint_outside; [exact Hrd | exact Hp] | exact Hbytes1]. }
    assert (Hg3 : hash_globals_valid m3) by (eapply mem_frame_preserves_globals_outside; [exact Hf13 | exact Hdisj | exact Hg1]).
    set (le2 := PTree.set _t'2 (Vint (Int.repr (Z.of_nat pos0))) le1).
    set (le_tk0 := PTree.set _take (Vint (Int.repr (128 - Z.of_nat pos0)))
                     (PTree.set _t'6 (Vint (Int.repr (Z.of_nat pos0))) le2)).
    set (le_tk := if Nat.ltb n (128 - pos0)
                  then PTree.set _take (Vint (Int.repr (Z.of_nat n))) le_tk0
                  else le_tk0).
    assert (Hle_tk_take : le_tk ! _take = Some (Vint (Int.repr (Z.of_nat take)))).
    { unfold le_tk, le_tk0, take. destruct (Nat.ltb n (128 - pos0)) eqn:E.
      - apply Nat.ltb_lt in E. rewrite PTree.gss. f_equal; f_equal; f_equal; lia.
      - apply Nat.ltb_ge in E. rewrite PTree.gss. f_equal; f_equal; f_equal; lia. }
    assert (Hle_tk_c : le_tk ! _c = Some (Vptr bc (Ptrofs.repr oc)))
      by (unfold le_tk, le_tk0, le2, le1, le0; destruct (Nat.ltb n (128 - pos0)); reflexivity).
    assert (Hle_tk_p : le_tk ! _p = Some (Vptr bp (Ptrofs.repr op)))
      by (unfold le_tk, le_tk0, le2, le1, le0; destruct (Nat.ltb n (128 - pos0)); reflexivity).
    assert (Hle_tk_n : le_tk ! _n = Some (Vint (Int.repr (Z.of_nat n))))
      by (unfold le_tk, le_tk0, le2, le1, le0; destruct (Nat.ltb n (128 - pos0)); reflexivity).
    assert (Hle_tk_off : le_tk ! _off = Some (Vint (Int.repr 0)))
      by (unfold le_tk, le_tk0, le2, le1, le0; destruct (Nat.ltb n (128 - pos0)); reflexivity).
    set (le3 := PTree.set _t'3 (Vint (Int.repr (Z.of_nat (pos0 + take))))
                  (PTree.set _off (Vint (Int.repr (Z.of_nat take)))
                    (PTree.set _t'4 (Vint (Int.repr (Z.of_nat pos0)))
                      (PTree.set _t'5 (Vint (Int.repr (Z.of_nat pos0))) le_tk)))).
    (* Now split on pos0 + take = 128 vs pos0 + take < 128 *)
    destruct (Nat.eq_dec (pos0 + take) 128) as [Hfull | Hpartial].
    + (* Subcase 2a: filled 128-byte buffer -> compress, reset pos = 0, then Phase 2+3 *)
      assert (Htake_eq : take = (128 - pos0)%nat) by lia.
      assert (Hn_ge : (pos0 + n >= 128)%nat) by (unfold take in *; lia).
      set (blk0 := s512_buf st ++ sl_take).
      assert (Hblk0_len : length blk0 = 128%nat) by (unfold blk0; rewrite length_app, Hsl_take_len; fold pos0; lia).
      destruct find_funct_sha512_compress as [bcmp [Hsym_cmp Hfun_cmp]].
      destruct (sha512_compress_correct m3 bc oc bc (oc + 64) (s512_h st) blk0
                  Hg3 Hal Hoc1 ltac:(lia) ltac:(lia) ltac:(lia) Hhlen Hblk0_len
                  ltac:(eapply writable_subrange; [exact Hwr3 | lia | lia]) Hwh3 Hbuf3)
        as [m4 [Hcmp4 [Hwh4 Hf4]]].
      assert (Hf4_208 : mem_frame (outside_range bc oc 208) m3 m4) by (eapply mem_frame_outside_sub; [| | exact Hf4]; lia).
      assert (Hwr4 : writable_region m4 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf4_208 | exact Hvb_c3 | exact Hwr3]).
      assert (Hvb_c4 : Mem.valid_block m4 bc) by (eapply mem_frame_valid_block; [exact Hf4_208 | exact Hvb_c3]).
      assert (Hnb4 : u64_at m4 bc (oc + 200) nb1) by (eapply mem_frame_u64_at; [exact Hf4 | intros p Hp; right; right; lia | exact Hnb3]).
      destruct (writable_store_exists Mint32 m4 bc (oc + 192) (Vint (Int.repr 0))) as [m5 Hst5].
      { change (align_chunk Mint32) with 4.
        apply Z.divide_add_r; [eapply Z.divide_trans; [exists 2; reflexivity | exact Hal] | exists 48; lia]. }
      { eapply writable_subrange; [exact Hwr4 | lia | change (size_chunk Mint32) with 4; lia]. }
      assert (Hf5 : mem_frame (outside_range bc (oc + 192) 4) m4 m5) by (apply (mem_frame_store _ _ _ _ _ _ Hst5)).
      assert (Hf5_208 : mem_frame (outside_range bc oc 208) m4 m5) by (eapply mem_frame_outside_sub; [| | exact Hf5]; lia).
      assert (Hf35 : mem_frame (outside_range bc oc 208) m3 m5) by (eapply mem_frame_trans; eauto).
      assert (Hwr5 : writable_region m5 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf5_208 | exact Hvb_c4 | exact Hwr4]).
      assert (Hwh5 : words64_at m5 bc oc (sha512_compress_spec (s512_h st) blk0))
        by (eapply mem_frame_words64_at; [exact Hf5 | intros p Hp; right; left; rewrite sha512_compress_spec_length in Hp; lia | exact Hwh4]).
      assert (Hpos5 : u32_at m5 bc (oc + 192) (Int.repr 0))
        by (unfold u32_at; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst5); reflexivity).
      assert (Hnb5 : u64_at m5 bc (oc + 200) nb1) by (eapply mem_frame_u64_at; [exact Hf5 | intros p Hp; right; right; lia | exact Hnb4]).
      assert (Hbytes5 : bytes_at m5 bp op chunk)
        by (eapply mem_frame_bytes_at; [exact Hf35 | intros p Hp; eapply range_disjoint_outside; [exact Hrd | exact Hp] | exact Hbytes3]).
      assert (Hg5 : hash_globals_valid m5) by (eapply mem_frame_preserves_globals_outside; [exact Hf35 | exact Hdisj | exact Hg3]).
      assert (Hle3_c : le3 ! _c = Some (Vptr bc (Ptrofs.repr oc))) by (unfold le3; rewrite !PTree.gso by neq_ident; exact Hle_tk_c).
      assert (Hle3_p : le3 ! _p = Some (Vptr bp (Ptrofs.repr op))) by (unfold le3; rewrite !PTree.gso by neq_ident; exact Hle_tk_p).
      assert (Hle3_n : le3 ! _n = Some (Vint (Int.repr (Z.of_nat n)))) by (unfold le3; rewrite !PTree.gso by neq_ident; exact Hle_tk_n).
      assert (Hle3_off : le3 ! _off = Some (Vint (Int.repr (Z.of_nat take)))) by (unfold le3; rewrite PTree.gso, PTree.gss by neq_ident; reflexivity).
      destruct (sha512_update_phase23 bc oc bp op chunk (sha512_compress_spec (s512_h st) blk0) take nb1 le3 m5
                  Hmc Hg5 Hdisj Hal Hoc1 Hoc2 Hop1 Hop2 Hnmax Hrd Htake_le_n
                  (sha512_compress_spec_length _ _) Hwr5 Hwh5 Hpos5 Hnb5 Hbytes5
                  Hle3_c Hle3_p Hle3_n Hle3_off)
        as [le_end [m_end [Hp23 [Hctx_end Hf23]]]].
      assert (Hst_eq : sha512_st_update st chunk =
        {| s512_h := sha512_compress_blocks (sha512_compress_spec (s512_h st) blk0) (split_blocks 128 (skipn take chunk));
           s512_buf := skipn (128 * length (split_blocks 128 (skipn take chunk))) (skipn take chunk);
           s512_nb := nb1 |}).
      { unfold sha512_st_update.
        assert (Hcomb : s512_buf st ++ chunk = blk0 ++ skipn take chunk).
        { unfold blk0, sl_take. rewrite <- app_assoc, firstn_skipn. reflexivity. }
        rewrite Hcomb, (split_blocks_cons byte 128%nat blk0 (skipn take chunk) ltac:(lia) Hblk0_len).
        cbn [sha512_compress_blocks fold_left length].
        f_equal.
        replace (128 * S (length (split_blocks 128 (skipn take chunk))))%nat
          with (length blk0 + 128 * length (split_blocks 128 (skipn take chunk)))%nat by lia.
        rewrite skipn_app_ge by lia. f_equal. lia. }
      exists m_end. splits; [| rewrite Hst_eq; exact Hctx_end |].
      * eapply exec_fn_void_novars with (le0 := le0) (le1 := le_end);
          [reflexivity | apply list_norepet_ident_b_sound; vm_compute; reflexivity
          | apply list_disjoint_ident_b_sound; vm_compute; reflexivity | reflexivity |].
        unfold f_sha512_update; cbn [fn_body].
        eapply exec_seq with (le1 := PTree.set _off (Vint (Int.repr 0)) le0) (m1 := m);
          [apply exec_set; apply eval_Econst_int |].
        eapply exec_seq with (le1 := le1) (m1 := m1).
        { eapply exec_seq; [apply exec_set; eapply eval_field_load_u64; [reflexivity | exact Hco | exact Hfnb | lia | exact Hnb] |].
          eapply exec_assign_field_u64; [reflexivity | exact Hco | exact Hfnb | lia | | reflexivity | exact Hst_nb].
          unfold nb1. replace (Int64.repr (Z.of_nat n)) with (Int64.repr (Int.unsigned (Int.repr (Z.of_nat n))))
            by (rewrite Int.unsigned_repr by lia; reflexivity).
          apply (eval_u64_binop empty_env le1 m Oadd);
            [apply eval_Etempvar; reflexivity | reflexivity |
             eapply eval_cast_u32_to_u64; [apply eval_Etempvar; reflexivity | reflexivity] | reflexivity]. }
        eapply exec_seq with (le1 := le3) (m1 := m5); [| exact Hp23].
        eapply exec_seq; [unfold le2; apply exec_set; eapply eval_field_load_u32; [reflexivity | exact Hco | exact Hfpos | lia | exact Hpos1] |].
        eapply exec_ifthenelse_true.
        -- eapply (eval_u32_cmp empty_env le2 m1 Ogt) with (x := Z.of_nat pos0) (y := 0);
             [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
              apply eval_Etempvar; reflexivity | reflexivity | apply eval_Econst_int | reflexivity | right; right; left; reflexivity].
        -- cbv beta iota. rewrite (proj2 (Z.ltb_lt 0 (Z.of_nat pos0)) ltac:(lia)). apply bool_val_of_bool.
        -- eapply exec_seq with (le1 := le_tk0) (m1 := m1);
             [eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [reflexivity | exact Hco | exact Hfpos | lia | exact Hpos1] |
                                unfold le_tk0; apply exec_set; eapply eval_u32_sub;
                                  [lia | change Int.max_unsigned with 4294967295; lia | apply eval_Econst_int | reflexivity | apply eval_Etempvar; reflexivity | reflexivity]] |].
           eapply exec_seq with (le1 := le_tk) (m1 := m1).
           { unfold le_tk. destruct (Nat.ltb n (128 - pos0)) eqn:E; [apply Nat.ltb_lt in E; lia | apply Nat.ltb_ge in E].
             eapply exec_ifthenelse_false; [| | apply exec_skip].
             - eapply (eval_u32_cmp empty_env le_tk0 m1 Ogt) with (x := 128 - Z.of_nat pos0) (y := Z.of_nat n);
                 [change Int.max_unsigned with 4294967295; lia | lia | apply eval_Etempvar; reflexivity | reflexivity | apply eval_Etempvar; reflexivity | reflexivity | right; right; left; reflexivity].
             - cbv beta iota. rewrite (proj2 (Z.ltb_ge (Z.of_nat n) (128 - Z.of_nat pos0)) ltac:(lia)). apply bool_val_of_bool. }
           eapply exec_seq with (le1 := PTree.set _t'5 (Vint (Int.repr (Z.of_nat pos0))) le_tk) (m1 := m2).
           { eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [exact Hle_tk_c | exact Hco | exact Hfpos | lia | exact Hpos1] |].
             eapply exec_call_memcpy with
               (bdst := bc) (odst := oc + 64 + Z.of_nat pos0) (bsrc := bp) (osrc := op)
               (sz := Z.of_nat take) (bytes := inj_bytes sl_take);
               [exact Hmc | apply PTree.gempty |
                eapply eval_ptr_add_u8_uint;
                  [right; exists 128; reflexivity | change Int.max_unsigned with 4294967295; lia |
                   eapply eval_field_array; [rewrite PTree.gso by neq_ident; exact Hle_tk_c | exact Hco | exact Hfbuf] |
                   reflexivity | apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity] |
                left; reflexivity |
                apply eval_Etempvar; rewrite PTree.gso by neq_ident; exact Hle_tk_p | left; reflexivity |
                right; split; [apply eval_Etempvar; rewrite PTree.gso by neq_ident; exact Hle_tk_take | split; [reflexivity | change Int.max_unsigned with 4294967295; lia]] |
                lia | lia | change Int64.max_unsigned with 18446744073709551615; lia |
                eapply range_disjoint_sym, range_disjoint_sub; [exact Hrd | lia | lia | lia | lia] |
                unfold bytes_at in Hsl_take_bytes; rewrite Hsl_take_len in Hsl_take_bytes; exact Hsl_take_bytes |
                exact Hsb2]. }
           eapply exec_seq with (le1 := PTree.set _t'4 (Vint (Int.repr (Z.of_nat pos0))) (PTree.set _t'5 (Vint (Int.repr (Z.of_nat pos0))) le_tk)) (m1 := m3).
           { eapply exec_seq; [apply exec_set; eapply eval_field_load_u32;
                                [rewrite PTree.gso by neq_ident; exact Hle_tk_c | exact Hco | exact Hfpos | lia | exact Hpos2_pre] |].
             eapply exec_assign_field_u32;
               [rewrite !PTree.gso by neq_ident; exact Hle_tk_c | exact Hco | exact Hfpos | lia | | reflexivity | exact Hst3].
             replace (Z.of_nat (pos0 + take)) with (Z.of_nat pos0 + Z.of_nat take) by lia.
             eapply eval_u32_add;
               [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
                apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity |
                apply eval_Etempvar; rewrite !PTree.gso by neq_ident; exact Hle_tk_take | reflexivity]. }
           eapply exec_seq with (le1 := PTree.set _off (Vint (Int.repr (Z.of_nat take)))
                                          (PTree.set _t'4 (Vint (Int.repr (Z.of_nat pos0)))
                                            (PTree.set _t'5 (Vint (Int.repr (Z.of_nat pos0))) le_tk))) (m1 := m3).
           { apply exec_set. replace (Z.of_nat take) with (0 + Z.of_nat take) by lia.
             eapply eval_u32_add;
               [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
                apply eval_Etempvar; rewrite !PTree.gso by neq_ident; exact Hle_tk_off | reflexivity |
                apply eval_Etempvar; rewrite !PTree.gso by neq_ident; exact Hle_tk_take | reflexivity]. }
           eapply exec_seq with (le1 := le3) (m1 := m3);
             [unfold le3; apply exec_set; eapply eval_field_load_u32;
                [rewrite !PTree.gso by neq_ident; exact Hle_tk_c | exact Hco | exact Hfpos | lia | exact Hpos3] |].
           eapply exec_ifthenelse_true.
           { eapply (eval_u32_cmp empty_env le3 m3 Oeq) with (x := Z.of_nat (pos0 + take)) (y := 128);
               [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
                apply eval_Etempvar; unfold le3; rewrite PTree.gss; reflexivity | reflexivity |
                apply eval_Econst_int | reflexivity | right; right; right; right; reflexivity]. }
           { cbv beta iota. rewrite (proj2 (Z.eqb_eq (Z.of_nat (pos0 + take)) 128) ltac:(lia)). apply bool_val_of_bool. }
           eapply exec_seq with (le1 := le3) (m1 := m4).
           { eapply exec_call_stmt_cc with
               (vf := Vptr bcmp Ptrofs.zero)
               (vargs := [Vptr bc (Ptrofs.repr (oc + 0)); Vptr bc (Ptrofs.repr (oc + 64))])
               (vres := Vundef);
               [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym_cmp] |
                econstructor; [eapply eval_field_array; [exact Hle3_c | exact Hco | exact Hfh] | reflexivity |
                econstructor; [eapply eval_field_array; [exact Hle3_c | exact Hco | exact Hfbuf] | reflexivity | constructor]] |
                exact Hfun_cmp | reflexivity | rewrite Z.add_0_r; exact Hcmp4]. }
           eapply exec_assign_field_u32;
             [exact Hle3_c | exact Hco | exact Hfpos | lia | apply eval_Econst_int | reflexivity | exact Hst5].
      * eapply mem_frame_trans; [exact Hf_nb208 | eapply mem_frame_trans; [exact Hf13 | eapply mem_frame_trans; [exact Hf35 | exact Hf23]]].
    + (* Subcase 2b: pos0 + take < 128 -> take = n, chunk completely buffered, Phase 2 & 3 skipped *)
      assert (Htake_eq : take = n) by (unfold take in *; lia).
      assert (Hsl_all : sl_take = chunk) by (unfold sl_take; rewrite Htake_eq; apply firstn_all).
      rewrite Hsl_all in Hbuf3.
      assert (Hst_eq : sha512_st_update st chunk =
        {| s512_h := s512_h st;
           s512_buf := s512_buf st ++ chunk;
           s512_nb := nb1 |}).
      { unfold sha512_st_update.
        rewrite split_blocks_short by (rewrite ?length_app; fold pos0 n; lia).
        simpl. reflexivity. }
      assert (Hle3_c : le3 ! _c = Some (Vptr bc (Ptrofs.repr oc))) by (unfold le3; rewrite !PTree.gso by neq_ident; exact Hle_tk_c).
      assert (Hle3_n : le3 ! _n = Some (Vint (Int.repr (Z.of_nat n)))) by (unfold le3; rewrite !PTree.gso by neq_ident; exact Hle_tk_n).
      assert (Hle3_off : le3 ! _off = Some (Vint (Int.repr (Z.of_nat n))))
        by (unfold le3; rewrite PTree.gso, PTree.gss by neq_ident; rewrite Htake_eq; reflexivity).
      exists m3. splits; [| | eapply mem_frame_trans; [exact Hf_nb208 | exact Hf13]].
      * eapply exec_fn_void_novars with (le0 := le0) (le1 := le3);
          [reflexivity | apply list_norepet_ident_b_sound; vm_compute; reflexivity
          | apply list_disjoint_ident_b_sound; vm_compute; reflexivity | reflexivity |].
        unfold f_sha512_update; cbn [fn_body].
        eapply exec_seq with (le1 := PTree.set _off (Vint (Int.repr 0)) le0) (m1 := m);
          [apply exec_set; apply eval_Econst_int |].
        eapply exec_seq with (le1 := le1) (m1 := m1).
        { eapply exec_seq; [apply exec_set; eapply eval_field_load_u64; [reflexivity | exact Hco | exact Hfnb | lia | exact Hnb] |].
          eapply exec_assign_field_u64; [reflexivity | exact Hco | exact Hfnb | lia | | reflexivity | exact Hst_nb].
          unfold nb1. replace (Int64.repr (Z.of_nat n)) with (Int64.repr (Int.unsigned (Int.repr (Z.of_nat n))))
            by (rewrite Int.unsigned_repr by lia; reflexivity).
          apply (eval_u64_binop empty_env le1 m Oadd);
            [apply eval_Etempvar; reflexivity | reflexivity |
             eapply eval_cast_u32_to_u64; [apply eval_Etempvar; reflexivity | reflexivity] | reflexivity]. }
        eapply exec_seq with (le1 := le3) (m1 := m3).
        { eapply exec_seq; [unfold le2; apply exec_set; eapply eval_field_load_u32; [reflexivity | exact Hco | exact Hfpos | lia | exact Hpos1] |].
          eapply exec_ifthenelse_true.
          - eapply (eval_u32_cmp empty_env le2 m1 Ogt) with (x := Z.of_nat pos0) (y := 0);
              [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
               apply eval_Etempvar; reflexivity | reflexivity | apply eval_Econst_int | reflexivity | right; right; left; reflexivity].
          - cbv beta iota. rewrite (proj2 (Z.ltb_lt 0 (Z.of_nat pos0)) ltac:(lia)). apply bool_val_of_bool.
          - eapply exec_seq with (le1 := le_tk0) (m1 := m1);
              [eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [reflexivity | exact Hco | exact Hfpos | lia | exact Hpos1] |
                                 unfold le_tk0; apply exec_set; eapply eval_u32_sub;
                                   [lia | change Int.max_unsigned with 4294967295; lia | apply eval_Econst_int | reflexivity | apply eval_Etempvar; reflexivity | reflexivity]] |].
            eapply exec_seq with (le1 := le_tk) (m1 := m1).
            { unfold le_tk. destruct (Nat.ltb n (128 - pos0)) eqn:E; [apply Nat.ltb_lt in E | apply Nat.ltb_ge in E; lia].
              eapply exec_ifthenelse_true.
              - eapply (eval_u32_cmp empty_env le_tk0 m1 Ogt) with (x := 128 - Z.of_nat pos0) (y := Z.of_nat n);
                  [change Int.max_unsigned with 4294967295; lia | lia | apply eval_Etempvar; reflexivity | reflexivity | apply eval_Etempvar; reflexivity | reflexivity | right; right; left; reflexivity].
              - cbv beta iota. rewrite (proj2 (Z.ltb_lt (Z.of_nat n) (128 - Z.of_nat pos0)) ltac:(lia)). apply bool_val_of_bool.
              - apply exec_set; apply eval_Etempvar; reflexivity. }
            eapply exec_seq with (le1 := PTree.set _t'5 (Vint (Int.repr (Z.of_nat pos0))) le_tk) (m1 := m2).
            { eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [exact Hle_tk_c | exact Hco | exact Hfpos | lia | exact Hpos1] |].
              eapply exec_call_memcpy with
                (bdst := bc) (odst := oc + 64 + Z.of_nat pos0) (bsrc := bp) (osrc := op)
                (sz := Z.of_nat take) (bytes := inj_bytes sl_take);
                [exact Hmc | apply PTree.gempty |
                 eapply eval_ptr_add_u8_uint;
                   [right; exists 128; reflexivity | change Int.max_unsigned with 4294967295; lia |
                    eapply eval_field_array; [rewrite PTree.gso by neq_ident; exact Hle_tk_c | exact Hco | exact Hfbuf] |
                    reflexivity | apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity] |
                 left; reflexivity |
                 apply eval_Etempvar; rewrite PTree.gso by neq_ident; exact Hle_tk_p | left; reflexivity |
                 right; split; [apply eval_Etempvar; rewrite PTree.gso by neq_ident; exact Hle_tk_take | split; [reflexivity | change Int.max_unsigned with 4294967295; lia]] |
                 lia | lia | change Int64.max_unsigned with 18446744073709551615; lia |
                 eapply range_disjoint_sym, range_disjoint_sub; [exact Hrd | lia | lia | lia | lia] |
                 unfold bytes_at in Hsl_take_bytes; rewrite Hsl_take_len in Hsl_take_bytes; exact Hsl_take_bytes |
                 exact Hsb2]. }
            eapply exec_seq with (le1 := PTree.set _t'4 (Vint (Int.repr (Z.of_nat pos0))) (PTree.set _t'5 (Vint (Int.repr (Z.of_nat pos0))) le_tk)) (m1 := m3).
            { eapply exec_seq; [apply exec_set; eapply eval_field_load_u32;
                                 [rewrite PTree.gso by neq_ident; exact Hle_tk_c | exact Hco | exact Hfpos | lia | exact Hpos2_pre] |].
              eapply exec_assign_field_u32;
                [rewrite !PTree.gso by neq_ident; exact Hle_tk_c | exact Hco | exact Hfpos | lia | | reflexivity | exact Hst3].
              replace (Z.of_nat (pos0 + take)) with (Z.of_nat pos0 + Z.of_nat take) by lia.
              eapply eval_u32_add;
                [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
                 apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity |
                 apply eval_Etempvar; rewrite !PTree.gso by neq_ident; exact Hle_tk_take | reflexivity]. }
            eapply exec_seq with (le1 := PTree.set _off (Vint (Int.repr (Z.of_nat take)))
                                           (PTree.set _t'4 (Vint (Int.repr (Z.of_nat pos0)))
                                             (PTree.set _t'5 (Vint (Int.repr (Z.of_nat pos0))) le_tk))) (m1 := m3).
            { apply exec_set. replace (Z.of_nat take) with (0 + Z.of_nat take) by lia.
              eapply eval_u32_add;
                [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
                 apply eval_Etempvar; rewrite !PTree.gso by neq_ident; exact Hle_tk_off | reflexivity |
                 apply eval_Etempvar; rewrite !PTree.gso by neq_ident; exact Hle_tk_take | reflexivity]. }
            eapply exec_seq with (le1 := le3) (m1 := m3);
              [unfold le3; apply exec_set; eapply eval_field_load_u32;
                 [rewrite !PTree.gso by neq_ident; exact Hle_tk_c | exact Hco | exact Hfpos | lia | exact Hpos3] |].
            eapply exec_ifthenelse_false; [| | apply exec_skip].
            { eapply (eval_u32_cmp empty_env le3 m3 Oeq) with (x := Z.of_nat (pos0 + take)) (y := 128);
                [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
                 apply eval_Etempvar; unfold le3; rewrite PTree.gss; reflexivity | reflexivity |
                 apply eval_Econst_int | reflexivity | right; right; right; right; reflexivity]. }
            { cbv beta iota. rewrite (proj2 (Z.eqb_neq (Z.of_nat (pos0 + take)) 128) ltac:(lia)). apply bool_val_of_bool. } }
        eapply exec_seq.
        -- eapply exec_while_done.
           ++ eapply (eval_u32_cmp empty_env le3 m3 Oge) with (x := Z.of_nat n - Z.of_nat n) (y := 128);
                [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
                 eapply eval_u32_sub with (x := Z.of_nat n) (y := Z.of_nat n); [lia | lia | apply eval_Etempvar; exact Hle3_n | reflexivity | apply eval_Etempvar; exact Hle3_off | reflexivity] |
                 reflexivity | apply eval_Econst_int | reflexivity | right; right; right; left; reflexivity].
           ++ cbv beta iota. rewrite (proj2 (Z.leb_gt 128 (Z.of_nat n - Z.of_nat n)) ltac:(lia)). apply bool_val_of_bool.
        -- eapply exec_ifthenelse_false; [| | apply exec_skip].
           ++ eapply (eval_u32_cmp empty_env le3 m3 Olt) with (x := Z.of_nat n) (y := Z.of_nat n);
                [lia | lia | apply eval_Etempvar; exact Hle3_off | reflexivity | apply eval_Etempvar; exact Hle3_n | reflexivity | left; reflexivity].
           ++ cbv beta iota. rewrite (proj2 (Z.ltb_ge (Z.of_nat n) (Z.of_nat n)) ltac:(lia)). apply bool_val_of_bool.
      * rewrite Hst_eq. unfold sha512_ctx_at. cbn [s512_h s512_buf s512_nb].
        splits; try assumption; rewrite length_app; fold pos0 n; try lia.
        replace (pos0 + n)%nat with (pos0 + take)%nat by lia. exact Hpos3.
Qed.

(* ---- 6. f_sha512_final refinement ---- *)

Lemma sha512_final_out_loop : forall bc oc bout oout h rem i le m,
  0 <= oc -> oc + 208 <= Ptrofs.max_unsigned ->
  0 <= oout -> oout + 64 <= Ptrofs.max_unsigned ->
  (i + rem = 8)%nat ->
  length h = 8%nat ->
  range_disjoint bc oc 208 bout oout 64 ->
  writable_region m bout oout 64 ->
  words64_at m bc oc h ->
  bytes_at m bout oout (flat_map be64_to_bytes (firstn i h)) ->
  le ! _c = Some (Vptr bc (Ptrofs.repr oc)) ->
  le ! _out = Some (Vptr bout (Ptrofs.repr oout)) ->
  le ! _i = Some (Vint (Int.repr (Z.of_nat i))) ->
  exists le' m',
    exec_stmt ge f_sha512_final empty_env
      (Sloop
        (Ssequence
          (Sifthenelse (Ebinop Olt (Etempvar _i tuint) (Econst_int (Int.repr 8) tuint) tint)
            Sskip Sbreak)
          (Ssequence
            (Sset _t'2
              (Ederef
                (Ebinop Oadd
                  (Efield (Ederef (Etempvar _c (tptr (Tstruct __191 noattr))) (Tstruct __191 noattr)) _h (tarray tulong 8))
                  (Etempvar _i tuint) (tptr tulong)) tulong))
            (Scall None
              (Evar _wr_be64 (Tfunction ((tptr tuchar) :: tulong :: nil) tvoid cc_default))
              ((Ebinop Oadd (Etempvar _out (tptr tuchar))
                 (Ebinop Omul (Econst_int (Int.repr 8) tuint) (Etempvar _i tuint) tuint) (tptr tuchar)) ::
               (Etempvar _t'2 tulong) :: nil))))
        (Sset _i (Ebinop Oadd (Etempvar _i tuint) (Econst_int (Int.repr 1) tint) tuint)))
      le m le' m' /\
    bytes_at m' bout oout (sha512_words_to_bytes h) /\
    mem_frame (outside_range bout oout 64) m m'.
Proof.
  intros bc oc bout oout h rem.
  induction rem as [|rem IH]; intros i le m Hoc1 Hoc2 Hout1 Hout2 Hsum Hhlen Hrd Hwr Hwh Hbytes Hlc Hlout Hli.
  - assert (Hi8 : i = 8%nat) by lia. subst i.
    exists le, m. splits; [| exact Hbytes | apply mem_frame_refl].
    eapply exec_for_done.
    + eapply (eval_u32_cmp empty_env le m Olt) with (x := 8) (y := 8);
        [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
         apply eval_Etempvar; exact Hli | reflexivity | apply eval_Econst_int | reflexivity | left; reflexivity].
    + apply bool_val_of_bool.
  - assert (Hilt : (i < 8)%nat) by lia.
    destruct ge_field_191 as [co [Hco (Hfh & _ & _ & _)]].
    destruct find_funct_wr_be64 as [bwr [Hsym_wr Hfun_wr]].
    set (hi_val := nth_i64 h i).
    destruct (wr_be64_correct m bout (oout + 8 * Z.of_nat i) hi_val
                ltac:(lia) ltac:(lia) ltac:(eapply writable_subrange; [exact Hwr | lia | lia]))
      as [m1 [Hcall1 [Hb1 Hf1]]].
    assert (Hf1_64 : mem_frame (outside_range bout oout 64) m m1) by (eapply mem_frame_outside_sub; [| | exact Hf1]; lia).
    assert (Hwr1 : writable_region m1 bout oout 64)
      by (eapply mem_frame_writable_region; [exact Hf1_64 | eapply valid_block_of_writable; [exact Hwr | lia] | exact Hwr]).
    assert (Hwh1 : words64_at m1 bc oc h).
    { eapply mem_frame_words64_at; [exact Hf1_64 | | exact Hwh].
      intros p Hp. eapply range_disjoint_outside; [apply range_disjoint_sym; exact Hrd | lia]. }
    assert (Hfm_len : length (flat_map be64_to_bytes (firstn i h)) = (8 * i)%nat).
    { clear - Hilt Hhlen.
      assert (Hgen : forall l, length (flat_map be64_to_bytes l) = (8 * length l)%nat).
      { induction l as [|x xs IHl]; [reflexivity | cbn [flat_map length]; rewrite length_app, be64_to_bytes_length, IHl; lia]. }
      rewrite Hgen, length_firstn. lia. }
    assert (Hbytes1 : bytes_at m1 bout oout (flat_map be64_to_bytes (firstn (S i) h))).
    { rewrite (firstn_S_nth int64 h i Int64.zero) by lia.
      rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r.
      apply bytes_at_app. split.
      - eapply mem_frame_bytes_at; [exact Hf1 | intros p Hp; right; left; rewrite Hfm_len in Hp; lia | exact Hbytes].
      - rewrite Hfm_len, Nat2Z.inj_mul. exact Hb1. }
    set (le1 := PTree.set _t'2 (Vlong hi_val) le).
    set (le2 := PTree.set _i (Vint (Int.repr (Z.of_nat (S i)))) le1).
    destruct (IH (S i) le2 m1 Hoc1 Hoc2 Hout1 Hout2 ltac:(lia) Hhlen Hrd Hwr1 Hwh1 Hbytes1
                ltac:(unfold le2, le1; rewrite !PTree.gso by neq_ident; exact Hlc)
                ltac:(unfold le2, le1; rewrite !PTree.gso by neq_ident; exact Hlout)
                ltac:(unfold le2; rewrite PTree.gss; reflexivity))
      as [le' [m' [Hloop [Hb' Hf2]]]].
    exists le', m'. splits; [| exact Hb' | eapply mem_frame_trans; eauto].
    eapply exec_for_iter with (le1 := le1) (m1 := m1) (le2 := le2) (m2 := m1).
    + eapply (eval_u32_cmp empty_env le m Olt) with (x := Z.of_nat i) (y := 8);
        [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
         apply eval_Etempvar; exact Hli | reflexivity | apply eval_Econst_int | reflexivity | left; reflexivity].
    + cbv beta iota. rewrite (proj2 (Z.ltb_lt (Z.of_nat i) 8) ltac:(lia)). apply bool_val_of_bool.
    + eapply exec_seq with (le1 := le1) (m1 := m).
      * unfold le1. apply exec_set.
        eapply eval_deref_load_u64 with (b := bc) (ofs := oc + 0 + 8 * Z.of_nat i).
        -- eapply eval_ptr_add_u64_u32;
             [right; exists 8; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
              eapply eval_field_array; [exact Hlc | exact Hco | exact Hfh] | reflexivity |
              apply eval_Etempvar; exact Hli | reflexivity].
        -- lia.
        -- rewrite Z.add_0_r. eapply words64_at_load'; [exact Hwh | lia].
      * eapply exec_call_stmt_cc with
          (vf := Vptr bwr Ptrofs.zero)
          (vargs := [Vptr bout (Ptrofs.repr (oout + 8 * Z.of_nat i)); Vlong hi_val])
          (vres := Vundef).
        -- reflexivity.
        -- eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym_wr].
        -- eapply eval_Econs with (v1 := Vptr bout (Ptrofs.repr (oout + 8 * Z.of_nat i))); [| reflexivity |].
           ++ eapply eval_ptr_add_u8_uint;
                [left; reflexivity | change Int.max_unsigned with 4294967295; lia |
                 apply eval_Etempvar; unfold le1; rewrite PTree.gso by neq_ident; exact Hlout | reflexivity | | reflexivity].
              eapply eval_u32_mul;
                [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
                 apply eval_Econst_int | reflexivity | apply eval_Etempvar; unfold le1; rewrite PTree.gso by neq_ident; exact Hli | reflexivity].
           ++ econstructor; [apply eval_Etempvar; unfold le1; rewrite PTree.gss; reflexivity | reflexivity | constructor].
        -- exact Hfun_wr.
        -- reflexivity.
        -- exact Hcall1.
    + unfold le2. replace (Z.of_nat (S i)) with (Z.of_nat i + 1) by lia.
      apply exec_set.
      eapply eval_u32_add;
        [right; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
         apply eval_Etempvar; unfold le1; rewrite PTree.gso by neq_ident; exact Hli | reflexivity |
         apply eval_Econst_int | reflexivity].
    + exact Hloop.
Qed.

Lemma sha512_final_correct : forall m bc oc bout oout st,
  memset_spec ge ->
  hash_globals_valid m ->
  disjoint_from_globals bc ->
  sha512_ctx_at m bc oc st ->
  0 <= oout -> oout + 64 <= Ptrofs.max_unsigned ->
  writable_region m bout oout 64 ->
  range_disjoint bc oc 208 bout oout 64 ->
  exists m',
    exec_call_cc ge (Internal f_sha512_final)
      [Vptr bc (Ptrofs.repr oc); Vptr bout (Ptrofs.repr oout)] m Vundef m' /\
    bytes_at m' bout oout (sha512_st_final st) /\
    mem_frame (fun b p => outside_range bc oc 208 b p /\ outside_range bout oout 64 b p) m m'.
Proof.
  intros m bc oc bout oout st Hms Hg Hdisj Hctx Hout1 Hout2 Hwr_out Hrd.
  destruct Hctx as (Hal & Hoc1 & Hoc2 & Hvb_c & Hwr_c & Hhlen & Hbuflen & Hwh & Hbuf & Hpos & Hnb).
  destruct ge_field_191 as [co [Hco (Hfh & Hfbuf & Hfpos & Hfnb)]].
  destruct find_funct_sha512_compress as [bcmp [Hsym_cmp Hfun_cmp]].
  destruct find_funct_wr_be64 as [bwr [Hsym_wr Hfun_wr]].
  set (pos0 := length (s512_buf st)).
  set (hi := Int64.shru (s512_nb st) (Int64.repr 61)).
  set (lo := Int64.shl (s512_nb st) (Int64.repr 3)).
  set (le0 := PTree.set _out (Vptr bout (Ptrofs.repr oout))
                (PTree.set _c (Vptr bc (Ptrofs.repr oc))
                  (create_undef_temps (fn_temps f_sha512_final)))).
  set (le1 := PTree.set _hi (Vlong hi) (PTree.set _t'9 (Vlong (s512_nb st)) le0)).
  set (le2 := PTree.set _lo (Vlong lo) (PTree.set _t'8 (Vlong (s512_nb st)) le1)).
  set (le3 := PTree.set _t'1 (Vint (Int.repr (Z.of_nat pos0))) le2).
  (* Step 1: c->pos = pos0 + 1; c->buf[pos0] = 0x80 *)
  destruct (writable_store_exists Mint32 m bc (oc + 192) (Vint (Int.repr (Z.of_nat (S pos0))))) as [m1 Hst_pos1].
  { change (align_chunk Mint32) with 4.
    apply Z.divide_add_r; [eapply Z.divide_trans; [exists 2; reflexivity | exact Hal] | exists 48; lia]. }
  { eapply writable_subrange; [exact Hwr_c | lia | change (size_chunk Mint32) with 4; lia]. }
  assert (Hf1 : mem_frame (outside_range bc (oc + 192) 4) m m1) by (apply (mem_frame_store _ _ _ _ _ _ Hst_pos1)).
  assert (Hf1_208 : mem_frame (outside_range bc oc 208) m m1) by (eapply mem_frame_outside_sub; [| | exact Hf1]; lia).
  assert (Hwr_c1 : writable_region m1 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf1_208 | exact Hvb_c | exact Hwr_c]).
  assert (Hvb_c1 : Mem.valid_block m1 bc) by (eapply mem_frame_valid_block; [exact Hf1_208 | exact Hvb_c]).
  assert (Hbuf1_pre : bytes_at m1 bc (oc + 64) (s512_buf st))
    by (eapply mem_frame_bytes_at; [exact Hf1 | intros p Hp; right; left; fold pos0 in Hp; lia | exact Hbuf]).
  destruct (writable_store_exists Mint8unsigned m1 bc (oc + 64 + Z.of_nat pos0) (Vint (Int.zero_ext 8 (Int.repr 128)))) as [m2 Hst_80].
  { simpl; apply Z.divide_1_l. }
  { eapply writable_subrange; [exact Hwr_c1 | lia | change (size_chunk Mint8unsigned) with 1; lia]. }
  assert (Hf2 : mem_frame (outside_range bc (oc + 64 + Z.of_nat pos0) 1) m1 m2) by (apply (mem_frame_store _ _ _ _ _ _ Hst_80)).
  assert (Hf2_208 : mem_frame (outside_range bc oc 208) m1 m2) by (eapply mem_frame_outside_sub; [| | exact Hf2]; lia).
  assert (Hf02 : mem_frame (outside_range bc oc 208) m m2) by (eapply mem_frame_trans; eauto).
  assert (Hwr_c2 : writable_region m2 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf02 | exact Hvb_c | exact Hwr_c]).
  assert (Hvb_c2 : Mem.valid_block m2 bc) by (eapply mem_frame_valid_block; [exact Hf02 | exact Hvb_c]).
  assert (Hwh2 : words64_at m2 bc oc (s512_h st)).
  { eapply mem_frame_words64_at; [exact Hf2 | intros p Hp; right; left; lia |].
    eapply mem_frame_words64_at; [exact Hf1 | intros p Hp; right; left; lia | exact Hwh]. }
  set (buf1 := s512_buf st ++ [Byte.repr 0x80]).
  assert (Hbuf1_len : length buf1 = S pos0) by (unfold buf1; rewrite length_app; simpl; fold pos0; lia).
  assert (Hbuf2 : bytes_at m2 bc (oc + 64) buf1).
  { unfold buf1. replace (Byte.repr 0x80) with (Byte.repr (Int.unsigned (Int.zero_ext 8 (Int.repr 128)))) by (vm_compute; reflexivity).
    apply bytes_at_store_u8_extend with (m := m1); [exact Hbuf1_pre | exact Hst_80]. }
  assert (Hpos2 : u32_at m2 bc (oc + 192) (Int.repr (Z.of_nat (S pos0)))).
  { eapply mem_frame_u32_at; [exact Hf2 | intros p Hp; right; right; lia |].
    unfold u32_at. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_pos1). reflexivity. }
  assert (Hg2 : hash_globals_valid m2) by (eapply mem_frame_preserves_globals_outside; [exact Hf02 | exact Hdisj | exact Hg]).
  set (le4 := PTree.set _t'5 (Vint (Int.repr (Z.of_nat (S pos0)))) le3).
  (* Step 2: if (c->pos > 112u) -> produce intermediate (m_mid, h_mid, buf_mid, pos_mid) *)
  assert (Hmid : exists le_mid m_mid h_mid buf_mid,
    exec_stmt ge f_sha512_final empty_env
      (Sifthenelse (Ebinop Ogt (Etempvar _t'5 tuint) (Econst_int (Int.repr 112) tuint) tint)
        (Ssequence
          (Ssequence
            (Sset _t'6 (Efield (Ederef (Etempvar _c (tptr (Tstruct __191 noattr))) (Tstruct __191 noattr)) _pos tuint))
            (Ssequence
              (Sset _t'7 (Efield (Ederef (Etempvar _c (tptr (Tstruct __191 noattr))) (Tstruct __191 noattr)) _pos tuint))
              (Scall None
                (Evar _memset (Tfunction ((tptr tvoid) :: tint :: tulong :: nil) (tptr tvoid) cc_default))
                ((Ebinop Oadd (Efield (Ederef (Etempvar _c (tptr (Tstruct __191 noattr))) (Tstruct __191 noattr)) _buf (tarray tuchar 128))
                              (Etempvar _t'6 tuint) (tptr tuchar)) ::
                 (Econst_int (Int.repr 0) tint) ::
                 (Ebinop Osub (Econst_int (Int.repr 128) tuint) (Etempvar _t'7 tuint) tuint) :: nil))))
          (Ssequence
            (Scall None
              (Evar _sha512_compress (Tfunction ((tptr tulong) :: (tptr tuchar) :: nil) tvoid cc_default))
              ((Efield (Ederef (Etempvar _c (tptr (Tstruct __191 noattr))) (Tstruct __191 noattr)) _h (tarray tulong 8)) ::
               (Efield (Ederef (Etempvar _c (tptr (Tstruct __191 noattr))) (Tstruct __191 noattr)) _buf (tarray tuchar 128)) :: nil))
            (Sassign (Efield (Ederef (Etempvar _c (tptr (Tstruct __191 noattr))) (Tstruct __191 noattr)) _pos tuint)
                     (Econst_int (Int.repr 0) tuint))))
        Sskip)
      le4 m2 le_mid m_mid /\
    le_mid ! _c = Some (Vptr bc (Ptrofs.repr oc)) /\
    le_mid ! _out = Some (Vptr bout (Ptrofs.repr oout)) /\
    le_mid ! _hi = Some (Vlong hi) /\
    le_mid ! _lo = Some (Vlong lo) /\
    length h_mid = 8%nat /\
    (length buf_mid <= 112)%nat /\
    words64_at m_mid bc oc h_mid /\
    bytes_at m_mid bc (oc + 64) buf_mid /\
    u32_at m_mid bc (oc + 192) (Int.repr (Z.of_nat (length buf_mid))) /\
    writable_region m_mid bc oc 208 /\
    hash_globals_valid m_mid /\
    mem_frame (outside_range bc oc 208) m2 m_mid /\
    sha512_compress_spec h_mid
      (buf_mid ++ repeat Byte.zero (112 - length buf_mid)%nat ++ sha512_len_bytes (s512_nb st)) =
    sha512_compress_blocks (s512_h st)
      (if Nat.ltb 112 (length buf1) then
         [buf1 ++ repeat Byte.zero (128 - length buf1)%nat;
          repeat Byte.zero 112%nat ++ sha512_len_bytes (s512_nb st)]
       else
         [buf1 ++ repeat Byte.zero (112 - length buf1)%nat ++ sha512_len_bytes (s512_nb st)])).
  { destruct (Nat.lt_ge_cases 112 (S pos0)) as [Hgt112 | Hle112].
    - (* Two final blocks *)
      set (z1 := (128 - S pos0)%nat).
      destruct (writable_storebytes_exists m2 bc (oc + 64 + Z.of_nat (S pos0))
                  (List.repeat (Byte Byte.zero) z1)) as [m3 Hsb3].
      { rewrite repeat_length. eapply writable_subrange; [exact Hwr_c2 | lia | lia]. }
      assert (Hf3 : mem_frame (outside_range bc (oc + 64 + Z.of_nat (S pos0)) (Z.of_nat z1)) m2 m3).
      { pose proof (mem_frame_storebytes _ _ _ _ _ Hsb3) as H. rewrite repeat_length in H. exact H. }
      assert (Hf3_208 : mem_frame (outside_range bc oc 208) m2 m3) by (eapply mem_frame_outside_sub; [| | exact Hf3]; lia).
      assert (Hwr_c3 : writable_region m3 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf3_208 | exact Hvb_c2 | exact Hwr_c2]).
      assert (Hvb_c3 : Mem.valid_block m3 bc) by (eapply mem_frame_valid_block; [exact Hf3_208 | exact Hvb_c2]).
      assert (Hwh3 : words64_at m3 bc oc (s512_h st)) by (eapply mem_frame_words64_at; [exact Hf3 | intros p Hp; right; left; lia | exact Hwh2]).
      set (blk1 := buf1 ++ repeat Byte.zero z1).
      assert (Hblk1_len : length blk1 = 128%nat) by (unfold blk1, z1; rewrite length_app, repeat_length, Hbuf1_len; lia).
      assert (Hbuf3 : bytes_at m3 bc (oc + 64) blk1).
      { unfold blk1. apply bytes_at_app. split.
        - eapply mem_frame_bytes_at; [exact Hf3 | intros p Hp; right; left; rewrite Hbuf1_len in Hp; lia | exact Hbuf2].
        - rewrite Hbuf1_len. eapply bytes_at_storebytes. rewrite inj_bytes_repeat. exact Hsb3. }
      assert (Hg3 : hash_globals_valid m3) by (eapply mem_frame_preserves_globals_outside; [exact Hf3_208 | exact Hdisj | exact Hg2]).
      destruct (sha512_compress_correct m3 bc oc bc (oc + 64) (s512_h st) blk1
                  Hg3 Hal Hoc1 ltac:(lia) ltac:(lia) ltac:(lia) Hhlen Hblk1_len
                  ltac:(eapply writable_subrange; [exact Hwr_c3 | lia | lia]) Hwh3 Hbuf3)
        as [m4 [Hcmp4 [Hwh4 Hf4]]].
      assert (Hf4_208 : mem_frame (outside_range bc oc 208) m3 m4) by (eapply mem_frame_outside_sub; [| | exact Hf4]; lia).
      assert (Hwr_c4 : writable_region m4 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf4_208 | exact Hvb_c3 | exact Hwr_c3]).
      destruct (writable_store_exists Mint32 m4 bc (oc + 192) (Vint (Int.repr 0))) as [m5 Hst5].
      { change (align_chunk Mint32) with 4.
        apply Z.divide_add_r; [eapply Z.divide_trans; [exists 2; reflexivity | exact Hal] | exists 48; lia]. }
      { eapply writable_subrange; [exact Hwr_c4 | lia | change (size_chunk Mint32) with 4; lia]. }
      assert (Hf5 : mem_frame (outside_range bc (oc + 192) 4) m4 m5) by (apply (mem_frame_store _ _ _ _ _ _ Hst5)).
      assert (Hf5_208 : mem_frame (outside_range bc oc 208) m4 m5) by (eapply mem_frame_outside_sub; [| | exact Hf5]; lia).
      assert (Hf25 : mem_frame (outside_range bc oc 208) m2 m5)
        by (eapply mem_frame_trans; [exact Hf3_208 | eapply mem_frame_trans; [exact Hf4_208 | exact Hf5_208]]).
      set (le5 := PTree.set _t'7 (Vint (Int.repr (Z.of_nat (S pos0))))
                    (PTree.set _t'6 (Vint (Int.repr (Z.of_nat (S pos0)))) le4)).
      exists le5, m5, (sha512_compress_spec (s512_h st) blk1), nil.
      splits; simpl length; try reflexivity; try lia.
      * eapply exec_ifthenelse_true.
        -- eapply (eval_u32_cmp empty_env le4 m2 Ogt) with (x := Z.of_nat (S pos0)) (y := 112);
             [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
              apply eval_Etempvar; reflexivity | reflexivity | apply eval_Econst_int | reflexivity | right; right; left; reflexivity].
        -- cbv beta iota. rewrite (proj2 (Z.ltb_lt 112 (Z.of_nat (S pos0))) ltac:(lia)). apply bool_val_of_bool.
        -- eapply exec_seq with (le1 := le5) (m1 := m3).
           ++ eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [reflexivity | exact Hco | exact Hfpos | lia | exact Hpos2] |].
              eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [reflexivity | exact Hco | exact Hfpos | lia | exact Hpos2] |].
              eapply exec_call_memset with
                (bdst := bc) (odst := oc + 64 + Z.of_nat (S pos0)) (c := Int.repr 0) (sz := Z.of_nat z1);
                [exact Hms | apply PTree.gempty |
                 eapply eval_ptr_add_u8_uint;
                   [right; exists 128; reflexivity | change Int.max_unsigned with 4294967295; lia |
                    eapply eval_field_array; [reflexivity | exact Hco | exact Hfbuf] | reflexivity |
                    apply eval_Etempvar; reflexivity | reflexivity] |
                 left; reflexivity | apply eval_Econst_int | reflexivity |
                 right; split; [replace (Z.of_nat z1) with (128 - Z.of_nat (S pos0)) by (unfold z1; lia);
                                eapply eval_u32_sub; [lia | change Int.max_unsigned with 4294967295; lia |
                                                      apply eval_Econst_int | reflexivity | apply eval_Etempvar; reflexivity | reflexivity] |
                                split; [reflexivity | change Int.max_unsigned with 4294967295; lia]] |
                 lia | change Int64.max_unsigned with 18446744073709551615; lia |
                 rewrite Nat2Z.id; exact Hsb3].
           ++ eapply exec_seq with (le1 := le5) (m1 := m4).
              ** eapply exec_call_stmt_cc with
                   (vf := Vptr bcmp Ptrofs.zero)
                   (vargs := [Vptr bc (Ptrofs.repr (oc + 0)); Vptr bc (Ptrofs.repr (oc + 64))])
                   (vres := Vundef);
                   [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym_cmp] |
                    econstructor; [eapply eval_field_array; [reflexivity | exact Hco | exact Hfh] | reflexivity |
                    econstructor; [eapply eval_field_array; [reflexivity | exact Hco | exact Hfbuf] | reflexivity | constructor]] |
                    exact Hfun_cmp | reflexivity | rewrite Z.add_0_r; exact Hcmp4].
              ** eapply exec_assign_field_u32;
                   [reflexivity | exact Hco | exact Hfpos | lia | apply eval_Econst_int | reflexivity | exact Hst5].
      * eapply mem_frame_words64_at; [exact Hf5 | intros p Hp; right; left; rewrite sha512_compress_spec_length in Hp; lia | exact Hwh4].
      * apply bytes_at_nil.
      * unfold u32_at; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst5); reflexivity.
      * eapply mem_frame_writable_region; [exact Hf25 | exact Hvb_c2 | exact Hwr_c2].
      * eapply mem_frame_preserves_globals_outside; [exact Hf25 | exact Hdisj | exact Hg2].
      * exact Hf25.
      * rewrite Hbuf1_len. rewrite (proj2 (Nat.ltb_lt 112 (S pos0)) Hgt112).
        cbn [sha512_compress_blocks fold_left length Nat.sub app]. unfold blk1, z1. reflexivity.
    - (* Single final block *)
      exists le4, m2, (s512_h st), buf1.
      splits; try assumption; try reflexivity; try lia.
      * eapply exec_ifthenelse_false; [| | apply exec_skip].
        -- eapply (eval_u32_cmp empty_env le4 m2 Ogt) with (x := Z.of_nat (S pos0)) (y := 112);
             [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
              apply eval_Etempvar; reflexivity | reflexivity | apply eval_Econst_int | reflexivity | right; right; left; reflexivity].
        -- cbv beta iota. rewrite (proj2 (Z.ltb_ge 112 (Z.of_nat (S pos0))) ltac:(lia)). apply bool_val_of_bool.
      * rewrite Hbuf1_len. exact Hpos2.
      * apply mem_frame_refl.
      * rewrite Hbuf1_len. rewrite (proj2 (Nat.ltb_ge 112 (S pos0)) Hle112).
        cbn [sha512_compress_blocks fold_left]. reflexivity. }
  destruct Hmid as [le_mid [m_mid [h_mid [buf_mid
    (Hif_mid & Hlc_m & Hlout_m & Hlhi_m & Hllo_m & Hhmid_len & Hbufm_len & Hwh_m & Hbuf_m & Hpos_m & Hwr_m & Hg_m & Hf2m & Hspec_eq)]]]].
  assert (Hvb_cm : Mem.valid_block m_mid bc) by (eapply valid_block_of_writable; [exact Hwr_m | lia]).
  (* Step 3: memset(c->buf + pos, 0, 112 - pos) *)
  set (pm := length buf_mid).
  set (z2 := (112 - pm)%nat).
  destruct (writable_storebytes_exists m_mid bc (oc + 64 + Z.of_nat pm) (List.repeat (Byte Byte.zero) z2)) as [m6 Hsb6].
  { rewrite repeat_length. eapply writable_subrange; [exact Hwr_m | lia | lia]. }
  assert (Hf6 : mem_frame (outside_range bc (oc + 64 + Z.of_nat pm) (Z.of_nat z2)) m_mid m6).
  { pose proof (mem_frame_storebytes _ _ _ _ _ Hsb6) as H. rewrite repeat_length in H. exact H. }
  assert (Hf6_208 : mem_frame (outside_range bc oc 208) m_mid m6) by (eapply mem_frame_outside_sub; [| | exact Hf6]; lia).
  assert (Hwr6 : writable_region m6 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf6_208 | exact Hvb_cm | exact Hwr_m]).
  assert (Hvb_c6 : Mem.valid_block m6 bc) by (eapply mem_frame_valid_block; [exact Hf6_208 | exact Hvb_cm]).
  assert (Hwh6 : words64_at m6 bc oc h_mid) by (eapply mem_frame_words64_at; [exact Hf6 | intros p Hp; right; left; lia | exact Hwh_m]).
  assert (Hbuf6 : bytes_at m6 bc (oc + 64) (buf_mid ++ repeat Byte.zero z2)).
  { apply bytes_at_app. split.
    - eapply mem_frame_bytes_at; [exact Hf6 | intros p Hp; right; left; fold pm in Hp; lia | exact Hbuf_m].
    - fold pm. eapply bytes_at_storebytes. rewrite inj_bytes_repeat. exact Hsb6. }
  (* Step 4: wr_be64(c->buf + 112, hi); wr_be64(c->buf + 120, lo) *)
  destruct (wr_be64_correct m6 bc (oc + 64 + 112) hi ltac:(lia) ltac:(lia)
              ltac:(eapply writable_subrange; [exact Hwr6 | lia | lia]))
    as [m7 [Hwr_hi [Hb_hi Hf7]]].
  assert (Hf7_208 : mem_frame (outside_range bc oc 208) m6 m7) by (eapply mem_frame_outside_sub; [| | exact Hf7]; lia).
  assert (Hwr7 : writable_region m7 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf7_208 | exact Hvb_c6 | exact Hwr6]).
  assert (Hvb_c7 : Mem.valid_block m7 bc) by (eapply mem_frame_valid_block; [exact Hf7_208 | exact Hvb_c6]).
  destruct (wr_be64_correct m7 bc (oc + 64 + 120) lo ltac:(lia) ltac:(lia)
              ltac:(eapply writable_subrange; [exact Hwr7 | lia | lia]))
    as [m8 [Hwr_lo [Hb_lo Hf8]]].
  assert (Hf8_208 : mem_frame (outside_range bc oc 208) m7 m8) by (eapply mem_frame_outside_sub; [| | exact Hf8]; lia).
  assert (Hfm8 : mem_frame (outside_range bc oc 208) m_mid m8)
    by (eapply mem_frame_trans; [exact Hf6_208 | eapply mem_frame_trans; [exact Hf7_208 | exact Hf8_208]]).
  assert (Hwr8 : writable_region m8 bc oc 208) by (eapply mem_frame_writable_region; [exact Hfm8 | exact Hvb_cm | exact Hwr_m]).
  assert (Hvb_c8 : Mem.valid_block m8 bc) by (eapply mem_frame_valid_block; [exact Hfm8 | exact Hvb_cm]).
  assert (Hwh8 : words64_at m8 bc oc h_mid).
  { eapply mem_frame_words64_at; [exact Hf8 | intros p Hp; right; left; lia |].
    eapply mem_frame_words64_at; [exact Hf7 | intros p Hp; right; left; lia | exact Hwh6]. }
  set (blk_final := buf_mid ++ repeat Byte.zero z2 ++ sha512_len_bytes (s512_nb st)).
  assert (Hblkf_len : length blk_final = 128%nat).
  { unfold blk_final, z2, sha512_len_bytes. rewrite !length_app, repeat_length, !be64_to_bytes_length. fold pm. lia. }
  assert (Hbuf8 : bytes_at m8 bc (oc + 64) blk_final).
  { unfold blk_final, sha512_len_bytes. fold hi lo.
    rewrite app_assoc. apply bytes_at_app. split.
    - eapply mem_frame_bytes_at; [exact Hf8 | intros p Hp; right; left; rewrite length_app, repeat_length in Hp; fold pm in Hp; unfold z2 in Hp; lia |].
      eapply mem_frame_bytes_at; [exact Hf7 | intros p Hp; right; left; rewrite length_app, repeat_length in Hp; fold pm in Hp; unfold z2 in Hp; lia | exact Hbuf6].
    - rewrite length_app, repeat_length. fold pm. replace (Z.of_nat (pm + z2)) with 112 by (unfold z2; lia).
      apply bytes_at_app. split.
      + eapply mem_frame_bytes_at; [exact Hf8 | intros p Hp; right; left; rewrite be64_to_bytes_length in Hp; lia | exact Hb_hi].
      + rewrite be64_to_bytes_length. replace (oc + 64 + 112 + Z.of_nat 8) with (oc + 64 + 120) by lia. exact Hb_lo. }
  assert (Hg8 : hash_globals_valid m8) by (eapply mem_frame_preserves_globals_outside; [exact Hfm8 | exact Hdisj | exact Hg_m]).
  (* Step 5: sha512_compress(c->h, c->buf) *)
  destruct (sha512_compress_correct m8 bc oc bc (oc + 64) h_mid blk_final
              Hg8 Hal Hoc1 ltac:(lia) ltac:(lia) ltac:(lia) Hhmid_len Hblkf_len
              ltac:(eapply writable_subrange; [exact Hwr8 | lia | lia]) Hwh8 Hbuf8)
    as [m9 [Hcmp9 [Hwh9 Hf9]]].
  assert (Hf9_208 : mem_frame (outside_range bc oc 208) m8 m9) by (eapply mem_frame_outside_sub; [| | exact Hf9]; lia).
  assert (Hf09 : mem_frame (outside_range bc oc 208) m m9)
    by (eapply mem_frame_trans; [exact Hf02 | eapply mem_frame_trans; [exact Hf2m | eapply mem_frame_trans; [exact Hfm8 | exact Hf9_208]]]).
  assert (Hwr_out9 : writable_region m9 bout oout 64)
    by (eapply mem_frame_writable_region; [exact Hf09 | eapply valid_block_of_writable; [exact Hwr_out | lia] | exact Hwr_out]).
  (* Step 6: write 8 words to out *)
  set (le6 := PTree.set _t'4 (Vint (Int.repr (Z.of_nat pm)))
                (PTree.set _t'3 (Vint (Int.repr (Z.of_nat pm))) le_mid)).
  set (le7 := PTree.set _i (Vint (Int.repr 0)) le6).
  destruct (sha512_final_out_loop bc oc bout oout (sha512_compress_spec h_mid blk_final) 8%nat 0%nat le7 m9
              Hoc1 Hoc2 Hout1 Hout2 eq_refl (sha512_compress_spec_length _ _) Hrd Hwr_out9 Hwh9
              (bytes_at_nil m9 bout oout)
              ltac:(unfold le7, le6; rewrite !PTree.gso by neq_ident; exact Hlc_m)
              ltac:(unfold le7, le6; rewrite !PTree.gso by neq_ident; exact Hlout_m)
              ltac:(unfold le7; rewrite PTree.gss; reflexivity))
    as [le_end [m_end [Hout_loop [Hb_out Hf_out]]]].
  assert (Hfinal_eq : sha512_words_to_bytes (sha512_compress_spec h_mid blk_final) = sha512_st_final st).
  { unfold sha512_st_final. fold buf1. unfold blk_final, z2, pm. rewrite Hspec_eq. reflexivity. }
  rewrite Hfinal_eq in Hb_out.
  exists m_end. splits; [| exact Hb_out |].
  - eapply exec_fn_void_novars with (le0 := le0) (le1 := le_end);
      [reflexivity | apply list_norepet_ident_b_sound; vm_compute; reflexivity
      | apply list_disjoint_ident_b_sound; vm_compute; reflexivity | reflexivity |].
    unfold f_sha512_final; cbn [fn_body].
    eapply exec_seq with (le1 := le1) (m1 := m).
    { eapply exec_seq; [apply exec_set; eapply eval_field_load_u64; [reflexivity | exact Hco | exact Hfnb | lia | exact Hnb] |].
      unfold le1, hi. apply exec_set.
      eapply eval_u64_shr; [left; reflexivity | lia | apply eval_Etempvar; reflexivity | reflexivity | apply eval_Econst_int | reflexivity]. }
    eapply exec_seq with (le1 := le2) (m1 := m).
    { eapply exec_seq; [apply exec_set; eapply eval_field_load_u64; [reflexivity | exact Hco | exact Hfnb | lia | exact Hnb] |].
      unfold le2, lo. apply exec_set.
      eapply eval_u64_shl; [left; reflexivity | lia | apply eval_Etempvar; reflexivity | reflexivity | apply eval_Econst_int | reflexivity]. }
    eapply exec_seq with (le1 := le3) (m1 := m2).
    { eapply exec_seq with (le1 := le3) (m1 := m1).
      - eapply exec_seq; [unfold le3; apply exec_set; eapply eval_field_load_u32; [reflexivity | exact Hco | exact Hfpos | lia | exact Hpos] |].
        eapply exec_assign_field_u32; [reflexivity | exact Hco | exact Hfpos | lia | | reflexivity | exact Hst_pos1].
        replace (Z.of_nat (S pos0)) with (Z.of_nat pos0 + 1) by lia.
        eapply eval_u32_add; [right; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
                              apply eval_Etempvar; reflexivity | reflexivity | apply eval_Econst_int | reflexivity].
      - eapply exec_assign_deref_u8 with (b := bc) (ofs := oc + 64 + Z.of_nat pos0) (v := Int.repr 128) (ty2 := tuint);
          [eapply eval_ptr_add_u8_uint;
             [right; exists 128; reflexivity | change Int.max_unsigned with 4294967295; lia |
              eapply eval_field_array; [reflexivity | exact Hco | exact Hfbuf] | reflexivity | apply eval_Etempvar; reflexivity | reflexivity] |
           lia | apply eval_Econst_int | right; reflexivity | reflexivity | exact Hst_80]. }
    eapply exec_seq with (le1 := le_mid) (m1 := m_mid).
    { eapply exec_seq; [unfold le4; apply exec_set; eapply eval_field_load_u32; [reflexivity | exact Hco | exact Hfpos | lia | exact Hpos2] | exact Hif_mid]. }
    eapply exec_seq with (le1 := le6) (m1 := m6).
    { eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [exact Hlc_m | exact Hco | exact Hfpos | lia | exact Hpos_m] |].
      eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [rewrite PTree.gso by neq_ident; exact Hlc_m | exact Hco | exact Hfpos | lia | exact Hpos_m] |].
      eapply exec_call_memset with
        (bdst := bc) (odst := oc + 64 + Z.of_nat pm) (c := Int.repr 0) (sz := Z.of_nat z2);
        [exact Hms | apply PTree.gempty |
         eapply eval_ptr_add_u8_uint;
           [right; exists 128; reflexivity | change Int.max_unsigned with 4294967295; lia |
            eapply eval_field_array; [unfold le6; rewrite !PTree.gso by neq_ident; exact Hlc_m | exact Hco | exact Hfbuf] | reflexivity |
            apply eval_Etempvar; unfold le6; rewrite PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity] |
         left; reflexivity | apply eval_Econst_int | reflexivity |
         right; split; [replace (Z.of_nat z2) with (112 - Z.of_nat pm) by (unfold z2; lia);
                        eapply eval_u32_sub; [lia | change Int.max_unsigned with 4294967295; lia |
                                              apply eval_Econst_int | reflexivity | apply eval_Etempvar; unfold le6; rewrite PTree.gss; reflexivity | reflexivity] |
                        split; [reflexivity | change Int.max_unsigned with 4294967295; lia]] |
         lia | change Int64.max_unsigned with 18446744073709551615; lia |
         rewrite Nat2Z.id; exact Hsb6]. }
    eapply exec_seq with (le1 := le6) (m1 := m7).
    { eapply exec_call_stmt_cc with
        (vf := Vptr bwr Ptrofs.zero)
        (vargs := [Vptr bc (Ptrofs.repr (oc + 64 + 112)); Vlong hi])
        (vres := Vundef);
        [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym_wr] |
         eapply eval_Econs with (v1 := Vptr bc (Ptrofs.repr (oc + 64 + 112)));
           [eapply eval_ptr_add_u8_uint;
              [right; exists 128; reflexivity | change Int.max_unsigned with 4294967295; lia |
               eapply eval_field_array; [unfold le6; rewrite !PTree.gso by neq_ident; exact Hlc_m | exact Hco | exact Hfbuf] |
               reflexivity | apply eval_Econst_int | reflexivity] | reflexivity |
         econstructor; [apply eval_Etempvar; unfold le6; rewrite !PTree.gso by neq_ident; exact Hlhi_m | reflexivity | constructor]] |
         exact Hfun_wr | reflexivity | exact Hwr_hi]. }
    eapply exec_seq with (le1 := le6) (m1 := m8).
    { eapply exec_call_stmt_cc with
        (vf := Vptr bwr Ptrofs.zero)
        (vargs := [Vptr bc (Ptrofs.repr (oc + 64 + 120)); Vlong lo])
        (vres := Vundef);
        [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym_wr] |
         eapply eval_Econs with (v1 := Vptr bc (Ptrofs.repr (oc + 64 + 120)));
           [eapply eval_ptr_add_u8_uint;
              [right; exists 128; reflexivity | change Int.max_unsigned with 4294967295; lia |
               eapply eval_field_array; [unfold le6; rewrite !PTree.gso by neq_ident; exact Hlc_m | exact Hco | exact Hfbuf] |
               reflexivity | apply eval_Econst_int | reflexivity] | reflexivity |
         econstructor; [apply eval_Etempvar; unfold le6; rewrite !PTree.gso by neq_ident; exact Hllo_m | reflexivity | constructor]] |
         exact Hfun_wr | reflexivity | exact Hwr_lo]. }
    eapply exec_seq with (le1 := le6) (m1 := m9).
    { eapply exec_call_stmt_cc with
        (vf := Vptr bcmp Ptrofs.zero)
        (vargs := [Vptr bc (Ptrofs.repr (oc + 0)); Vptr bc (Ptrofs.repr (oc + 64))])
        (vres := Vundef);
        [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym_cmp] |
         econstructor; [eapply eval_field_array; [unfold le6; rewrite !PTree.gso by neq_ident; exact Hlc_m | exact Hco | exact Hfh] | reflexivity |
         econstructor; [eapply eval_field_array; [unfold le6; rewrite !PTree.gso by neq_ident; exact Hlc_m | exact Hco | exact Hfbuf] | reflexivity | constructor]] |
         exact Hfun_cmp | reflexivity | rewrite Z.add_0_r; exact Hcmp9]. }
    eapply exec_seq with (le1 := le7) (m1 := m9);
      [unfold le7; apply exec_set; apply eval_Econst_int | exact Hout_loop].
  - eapply mem_frame_trans.
    + eapply mem_frame_weaken; [| exact Hf09]. intros b p [H1 _]. exact H1.
    + eapply mem_frame_weaken; [| exact Hf_out]. intros b p [_ H2]. exact H2.
Qed.

