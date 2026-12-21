(* Sha3Clight.v: CompCert Clight.step2 refinement proofs for
   rd_le64_h, keccak_f1600, sha3_512_init, sha3_512_update, and sha3_512_final
   in core/seed/hash.c (hash_clight.v) against FIPS 202 Sha3Spec.v. *)

From Coq Require Import List ZArith Bool Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory
                             Globalenvs Events Smallstep Ctypes Cop Clight Clightdefs.
Require Import ByteOps Sha512Spec Sha3Spec HashV2Spec hash_clight ClightMem ClightUtil.
Import ListNotations.

Open Scope Z_scope.

(* ---- Arithmetic & list helpers for SHA3 / Keccak ---- *)

Lemma z_shiftr_3_div8 : forall n : nat,
  Z.shiftr (Z.of_nat n) 3 = Z.of_nat (n / 8)%nat.
Proof.
  intros n. rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 3) with 8. rewrite Nat2Z.inj_div. reflexivity.
Qed.

Lemma z_land_7_mod8 : forall n : nat,
  Z.land (Z.of_nat n) 7 = Z.of_nat (n mod 8)%nat.
Proof.
  intros n. change 7 with (Z.ones 3).
  rewrite Z.land_ones by lia.
  change (2 ^ 3) with 8. rewrite Nat2Z.inj_mod. reflexivity.
Qed.

Lemma sha3_squeeze_64_length : forall s,
  length s = 25%nat ->
  length (sha3_squeeze_64 s) = 64%nat.
Proof.
  intros s Hs. unfold sha3_squeeze_64.
  destruct s as [|s0 [|s1 [|s2 [|s3 [|s4 [|s5 [|s6 [|s7 r]]]]]]]];
    simpl in Hs; try lia; reflexivity.
Qed.

Lemma nth_sha3_squeeze_64 : forall s i,
  length s = 25%nat ->
  (i < 64)%nat ->
  nth_byte (sha3_squeeze_64 s) i =
  i64_to_byte (Int64.shru (nth_i64 s (i / 8)%nat) (Int64.repr (Z.of_nat ((i mod 8) * 8)))).
Proof.
  intros s i Hs Hi.
  destruct s as [|s0 [|s1 [|s2 [|s3 [|s4 [|s5 [|s6 [|s7 r]]]]]]]];
    simpl in Hs; try lia.
  unfold sha3_squeeze_64, firstn, flat_map, le64_to_bytes, nth_byte, nth_i64.
  do 64 (destruct i as [|i]; [reflexivity |]).
  lia.
Qed.

Lemma sha3_st_update_app : forall st bs1 bs2,
  sha3_st_update st (bs1 ++ bs2) = sha3_st_update (sha3_st_update st bs1) bs2.
Proof.
  intros st bs1 bs2. unfold sha3_st_update. apply fold_left_app.
Qed.

Lemma sha3_st_update_short_from_0 : forall bs s pos,
  (pos + length bs < 72)%nat ->
  sha3_st_update {| s3_s := s; s3_pos := pos |} bs =
  {| s3_s := sha3_xor_bytes_from s pos bs; s3_pos := (pos + length bs)%nat |}.
Proof.
  induction bs as [|b rest IH]; intros s pos Hlt; simpl in *.
  - rewrite Nat.add_0_r. reflexivity.
  - unfold sha3_st_update. cbn [fold_left].
    replace (sha3_st_step_byte {| s3_s := s; s3_pos := pos |} b)
      with {| s3_s := sha3_xor_byte s pos b; s3_pos := S pos |}
      by (unfold sha3_st_step_byte; cbn [s3_s s3_pos]; rewrite (proj2 (Nat.eqb_neq (S pos) 72) ltac:(lia)); reflexivity).
    change (fold_left sha3_st_step_byte rest {| s3_s := sha3_xor_byte s pos b; s3_pos := S pos |})
      with (sha3_st_update {| s3_s := sha3_xor_byte s pos b; s3_pos := S pos |} rest).
    rewrite IH by lia. f_equal. lia.
Qed.

Lemma sha3_st_update_block72_any : forall s blk,
  length s = 25%nat ->
  length blk = 72%nat ->
  sha3_st_update {| s3_s := s; s3_pos := 0%nat |} blk =
  {| s3_s := keccak_f1600_spec (sha3_xor_block72 s blk); s3_pos := 0%nat |}.
Proof.
  intros s blk Hs Hblk.
  assert (Hdec : blk = firstn 71 blk ++ [nth_byte blk 71]).
  { rewrite <- (firstn_all blk) at 1. rewrite Hblk.
    change 72%nat with (S 71)%nat. apply firstn_S_nth. lia. }
  rewrite Hdec at 1.
  rewrite sha3_st_update_app.
  rewrite sha3_st_update_short_from_0 by (rewrite length_firstn; lia).
  unfold sha3_st_update, sha3_st_step_byte. cbn [fold_left s3_s s3_pos].
  rewrite length_firstn. replace (Nat.min 71 (length blk)) with 71%nat by lia.
  cbn [Nat.add Nat.eqb].
  f_equal. f_equal.
  rewrite <- sha3_xor_bytes_72_eq_block72 by assumption.
  rewrite Hdec at 3. rewrite sha3_xor_bytes_from_app.
  rewrite length_firstn. replace (Nat.min 71 (length blk)) with 71%nat by lia.
  reflexivity.
Qed.

(* ---- 1. f_rd_le64_h refinement ---- *)

Lemma rd_le64_h_correct : forall m bp op bs,
  0 <= op ->
  op + 8 <= Ptrofs.max_unsigned ->
  length bs = 8%nat ->
  bytes_at m bp op bs ->
  exec_call_cc ge (Internal f_rd_le64_h) [Vptr bp (Ptrofs.repr op)] m
    (Vlong (le64_of_bytes bs)) m.
Proof.
  intros m bp op bs Hop1 Hop2 Hlen Hbytes.
  set (le0 := PTree.set _p (Vptr bp (Ptrofs.repr op)) (create_undef_temps (fn_temps f_rd_le64_h))).
  assert (Hld : forall k, (k < 8)%nat ->
    Mem.load Mint8unsigned m bp (op + Z.of_nat k) =
    Some (Vint (Int.repr (Byte.unsigned (nth_byte bs k))))).
  { intros k Hk. apply bytes_at_load_u8; [lia | exact Hbytes]. }
  assert (Hstep_k : forall le id k,
    le ! _p = Some (Vptr bp (Ptrofs.repr op)) ->
    (k < 8)%nat ->
    exec_stmt ge f_rd_le64_h empty_env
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
  eapply exec_fn_return_8sets with (le0 := le0) (v := Vlong (le64_of_bytes bs)).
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
  - unfold le64_of_bytes, le64_of_8.
    repeat (apply (eval_u64_binop empty_env _ m Oor); [| reflexivity | | reflexivity]);
      try (eapply eval_u64_shl; [right; reflexivity | lia | | reflexivity | apply eval_Econst_int | reflexivity]);
      (eapply eval_cast_u8_to_u64; [apply eval_Etempvar; reflexivity | reflexivity]).
  - reflexivity.
Qed.

(* ---- 2. f_keccak_f1600 refinement ---- *)

Definition e_keccak (ba bc bd : block) : env :=
  PTree.set _d (bd, tarray tulong 5)
    (PTree.set _c (bc, tarray tulong 5)
      (PTree.set _a (ba, tarray tulong 25) empty_env)).

Lemma e_keccak_a : forall ba bc bd, (e_keccak ba bc bd) ! _a = Some (ba, tarray tulong 25).
Proof. intros. unfold e_keccak. rewrite !PTree.gso, PTree.gss by neq_ident. reflexivity. Qed.

Lemma e_keccak_c : forall ba bc bd, (e_keccak ba bc bd) ! _c = Some (bc, tarray tulong 5).
Proof. intros. unfold e_keccak. rewrite PTree.gso, PTree.gss by neq_ident. reflexivity. Qed.

Lemma e_keccak_d : forall ba bc bd, (e_keccak ba bc bd) ! _d = Some (bd, tarray tulong 5).
Proof. intros. unfold e_keccak. rewrite PTree.gss. reflexivity. Qed.

Lemma e_keccak_memcpy : forall ba bc bd, (e_keccak ba bc bd) ! _memcpy = None.
Proof. intros. unfold e_keccak. rewrite !PTree.gso by neq_ident. apply PTree.gempty. Qed.

(* Step 2a: theta C loop (x = 0..4) *)
Lemma keccak_theta_C_loop : forall ba bc bd a rem x le m,
  ba <> bc ->
  length a = 25%nat ->
  (x + rem = 5)%nat ->
  writable_region m bc 0 40 ->
  words64_at m ba 0 a ->
  words64_at m bc 0 (map (keccak_theta_C a) (seq 0 x)) ->
  le ! _x = Some (Vint (Int.repr (Z.of_nat x))) ->
  exists le' m',
    exec_stmt ge f_keccak_f1600 (e_keccak ba bc bd)
      (Sloop
        (Ssequence
          (Sifthenelse (Ebinop Olt (Etempvar _x tuint) (Econst_int (Int.repr 5) tuint) tint)
            Sskip Sbreak)
          (Ssequence
            (Sset _t'28 (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Etempvar _x tuint) (tptr tulong)) tulong))
            (Ssequence
              (Sset _t'29 (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _x tuint) (Econst_int (Int.repr 5) tuint) tuint) (tptr tulong)) tulong))
              (Ssequence
                (Sset _t'30 (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _x tuint) (Econst_int (Int.repr 10) tuint) tuint) (tptr tulong)) tulong))
                (Ssequence
                  (Sset _t'31 (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _x tuint) (Econst_int (Int.repr 15) tuint) tuint) (tptr tulong)) tulong))
                  (Ssequence
                    (Sset _t'32 (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _x tuint) (Econst_int (Int.repr 20) tuint) tuint) (tptr tulong)) tulong))
                    (Sassign
                      (Ederef (Ebinop Oadd (Evar _c (tarray tulong 5)) (Etempvar _x tuint) (tptr tulong)) tulong)
                      (Ebinop Oxor (Ebinop Oxor (Ebinop Oxor (Ebinop Oxor (Etempvar _t'28 tulong) (Etempvar _t'29 tulong) tulong)
                                                             (Etempvar _t'30 tulong) tulong)
                                                (Etempvar _t'31 tulong) tulong)
                                   (Etempvar _t'32 tulong) tulong))))))))
        (Sset _x (Ebinop Oadd (Etempvar _x tuint) (Econst_int (Int.repr 1) tint) tuint)))
      le m le' m' /\
    (forall id, id = _s \/ id = _lfsr \/ id = _rnd \/ id = _rc \/ id = _r -> le' ! id = le ! id) /\
    words64_at m' bc 0 (map (keccak_theta_C a) (seq 0 5)) /\
    mem_frame (outside_range bc 0 40) m m'.
Proof.
  intros ba bc bd a rem.
  set (e := e_keccak ba bc bd).
  induction rem as [|rem IH]; intros x le m Hne Halen Hsum Hwr Hwa Hwc Hlx.
  - assert (Hx5 : x = 5%nat) by lia. subst x.
    exists le, m. splits; [| auto | exact Hwc | apply mem_frame_refl].
    eapply exec_for_done.
    + eapply (eval_u32_cmp e le m Olt) with (x := 5) (y := 5);
        [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
         apply eval_Etempvar; exact Hlx | reflexivity | apply eval_Econst_int | reflexivity | left; reflexivity].
    + apply bool_val_of_bool.
  - assert (Hxlt : (x < 5)%nat) by lia.
    set (v0 := nth_i64 a x).
    set (v1 := nth_i64 a (x + 5)%nat).
    set (v2 := nth_i64 a (x + 10)%nat).
    set (v3 := nth_i64 a (x + 15)%nat).
    set (v4 := nth_i64 a (x + 20)%nat).
    set (cx := keccak_theta_C a x).
    assert (Hld_a : forall le_cur off,
      le_cur ! _x = Some (Vint (Int.repr (Z.of_nat x))) ->
      (off = 5 \/ off = 10 \/ off = 15 \/ off = 20)%nat ->
      eval_expr ge e le_cur m
        (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25))
                   (Ebinop Oadd (Etempvar _x tuint) (Econst_int (Int.repr (Z.of_nat off)) tuint) tuint)
                   (tptr tulong)) tulong)
        (Vlong (nth_i64 a (x + off)%nat))).
    { intros le_cur off Hxcur Hoff.
      eapply eval_deref_load_u64 with (b := ba) (ofs := 0 + 8 * (Z.of_nat x + Z.of_nat off)).
      - eapply eval_ptr_add_u64_u32;
          [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
           apply eval_var_local_array; apply e_keccak_a | reflexivity | | reflexivity].
        eapply eval_u32_add;
          [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
           apply eval_Etempvar; exact Hxcur | reflexivity | apply eval_Econst_int | reflexivity].
      - change Ptrofs.max_unsigned with 18446744073709551615. lia.
      - replace (0 + 8 * (Z.of_nat x + Z.of_nat off)) with (0 + 8 * Z.of_nat (x + off)%nat) by lia.
        eapply words64_at_load'; [exact Hwa | lia]. }
    destruct (writable_store_exists Mint64 m bc (8 * Z.of_nat x) (Vlong cx)) as [m1 Hst1].
    { change (align_chunk Mint64) with 8. exists (Z.of_nat x); lia. }
    { eapply writable_subrange; [exact Hwr | lia | change (size_chunk Mint64) with 8; lia]. }
    assert (Hf1 : mem_frame (outside_range bc 0 40) m m1).
    { eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst1)];
        change (size_chunk Mint64) with 8; lia. }
    assert (Hwr1 : writable_region m1 bc 0 40)
      by (eapply mem_frame_writable_region; [exact Hf1 | eapply valid_block_of_writable; [exact Hwr | lia] | exact Hwr]).
    assert (Hwa1 : words64_at m1 ba 0 a)
      by (eapply mem_frame_words64_at; [exact Hf1 | intros p _; left; exact Hne | exact Hwa]).
    assert (Hwc1 : words64_at m1 bc 0 (map (keccak_theta_C a) (seq 0 (S x)))).
    { replace (S x) with (x + 1)%nat by lia.
      rewrite seq_app, map_app. cbn [seq map].
      rewrite Nat.add_0_l.
      eapply words64_at_store_extend; [exact Hwc |].
      rewrite length_map, length_seq, Z.add_0_l. exact Hst1. }
    set (le1 := PTree.set _t'32 (Vlong v4)
                  (PTree.set _t'31 (Vlong v3)
                    (PTree.set _t'30 (Vlong v2)
                      (PTree.set _t'29 (Vlong v1)
                        (PTree.set _t'28 (Vlong v0) le))))).
    set (le2 := PTree.set _x (Vint (Int.repr (Z.of_nat (S x)))) le1).
    destruct (IH (S x) le2 m1 Hne Halen ltac:(lia) Hwr1 Hwa1 Hwc1
                ltac:(unfold le2; rewrite PTree.gss; reflexivity))
      as [le' [m' [Hloop [Hpres [Hwc' Hf2]]]]].
    exists le', m'. splits; [| | exact Hwc' | eapply mem_frame_trans; eauto].
    + eapply exec_for_iter with (le1 := le1) (m1 := m1) (le2 := le2) (m2 := m1).
      * eapply (eval_u32_cmp e le m Olt) with (x := Z.of_nat x) (y := 5);
          [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
           apply eval_Etempvar; exact Hlx | reflexivity | apply eval_Econst_int | reflexivity | left; reflexivity].
      * cbv beta iota. rewrite (proj2 (Z.ltb_lt (Z.of_nat x) 5) ltac:(lia)). apply bool_val_of_bool.
      * unfold le1.
        eapply exec_seq.
        { apply exec_set. eapply eval_deref_load_u64 with (b := ba) (ofs := 0 + 8 * Z.of_nat x);
            [eapply eval_ptr_add_u64_u32;
               [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
                apply eval_var_local_array; apply e_keccak_a | reflexivity | apply eval_Etempvar; exact Hlx | reflexivity]
            | change Ptrofs.max_unsigned with 18446744073709551615; lia
            | eapply words64_at_load'; [exact Hwa | lia]]. }
        eapply exec_seq; [apply exec_set; apply (Hld_a _ 5%nat); [rewrite PTree.gso by neq_ident; exact Hlx | lia] |].
        eapply exec_seq; [apply exec_set; apply (Hld_a _ 10%nat); [rewrite !PTree.gso by neq_ident; exact Hlx | lia] |].
        eapply exec_seq; [apply exec_set; apply (Hld_a _ 15%nat); [rewrite !PTree.gso by neq_ident; exact Hlx | lia] |].
        eapply exec_seq; [apply exec_set; apply (Hld_a _ 20%nat); [rewrite !PTree.gso by neq_ident; exact Hlx | lia] |].
        eapply exec_assign_deref_u64 with (b := bc) (ofs := 0 + 8 * Z.of_nat x) (v := cx).
        -- eapply eval_ptr_add_u64_u32;
             [right; exists 5; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
              apply eval_var_local_array; apply e_keccak_c | reflexivity |
              apply eval_Etempvar; rewrite !PTree.gso by neq_ident; exact Hlx | reflexivity].
        -- change Ptrofs.max_unsigned with 18446744073709551615. lia.
        -- unfold cx, keccak_theta_C.
           apply (eval_u64_binop e _ m Oxor); [| reflexivity | apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity].
           apply (eval_u64_binop e _ m Oxor); [| reflexivity | apply eval_Etempvar; rewrite PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity].
           apply (eval_u64_binop e _ m Oxor); [| reflexivity | apply eval_Etempvar; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity].
           apply (eval_u64_binop e _ m Oxor);
             [apply eval_Etempvar; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity |
              apply eval_Etempvar; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity].
        -- reflexivity.
        -- rewrite Z.add_0_l. exact Hst1.
      * unfold le2. replace (Z.of_nat (S x)) with (Z.of_nat x + 1) by lia.
        apply exec_set.
        eapply eval_u32_add;
          [right; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
           apply eval_Etempvar; unfold le1; rewrite !PTree.gso by neq_ident; exact Hlx | reflexivity |
           apply eval_Econst_int | reflexivity].
      * exact Hloop.
    + intros id Hid. rewrite Hpres by exact Hid.
      unfold le2, le1. destruct Hid as [->|[->|[->|[->| ->]]]]; rewrite !PTree.gso by neq_ident; reflexivity.
Qed.

(* Step 2b: theta D slot helper (d[k] = c[iprev] ^ ROL64(c[inext], 1)) *)
Lemma keccak_theta_D_slot : forall ba bc bd a k iprev inext t1 t2 t3 ds le m,
  bc <> bd ->
  (k < 5)%nat -> (iprev < 5)%nat -> (inext < 5)%nat ->
  iprev = ((k + 4) mod 5)%nat -> inext = ((k + 1) mod 5)%nat ->
  t1 <> t2 -> t1 <> t3 -> t2 <> t3 ->
  writable_region m bd 0 40 ->
  words64_at m bc 0 (map (keccak_theta_C a) (seq 0 5)) ->
  words64_at m bd 0 ds ->
  length ds = k ->
  exists le' m',
    exec_stmt ge f_keccak_f1600 (e_keccak ba bc bd)
      (Ssequence
        (Sset t1 (Ederef (Ebinop Oadd (Evar _c (tarray tulong 5)) (Econst_int (Int.repr (Z.of_nat iprev)) tint) (tptr tulong)) tulong))
        (Ssequence
          (Sset t2 (Ederef (Ebinop Oadd (Evar _c (tarray tulong 5)) (Econst_int (Int.repr (Z.of_nat inext)) tint) (tptr tulong)) tulong))
          (Ssequence
            (Sset t3 (Ederef (Ebinop Oadd (Evar _c (tarray tulong 5)) (Econst_int (Int.repr (Z.of_nat inext)) tint) (tptr tulong)) tulong))
            (Sassign
              (Ederef (Ebinop Oadd (Evar _d (tarray tulong 5)) (Econst_int (Int.repr (Z.of_nat k)) tint) (tptr tulong)) tulong)
              (Ebinop Oxor (Etempvar t1 tulong)
                (Ebinop Oor
                  (Ebinop Oshl (Etempvar t2 tulong) (Econst_int (Int.repr 1) tuint) tulong)
                  (Ebinop Oshr (Etempvar t3 tulong) (Ebinop Osub (Econst_int (Int.repr 64) tuint) (Econst_int (Int.repr 1) tuint) tuint) tulong)
                  tulong) tulong)))))
      le m le' m' /\
    (forall id, id <> t1 -> id <> t2 -> id <> t3 -> le' ! id = le ! id) /\
    words64_at m' bc 0 (map (keccak_theta_C a) (seq 0 5)) /\
    words64_at m' bd 0 (ds ++ [keccak_theta_D a k]) /\
    writable_region m' bd 0 40 /\
    mem_frame (outside_range bd 0 40) m m'.
Proof.
  intros ba bc bd a k iprev inext t1 t2 t3 ds le m Hne Hk Hip Hin Hep Hen Ht12 Ht13 Ht23 Hwr Hwc Hwd Hdslen.
  set (e := e_keccak ba bc bd).
  set (cprev := keccak_theta_C a iprev).
  set (cnext := keccak_theta_C a inext).
  set (dk := keccak_theta_D a k).
  assert (Hld_c : forall le_cur idx,
    (idx < 5)%nat ->
    eval_expr ge e le_cur m
      (Ederef (Ebinop Oadd (Evar _c (tarray tulong 5)) (Econst_int (Int.repr (Z.of_nat idx)) tint) (tptr tulong)) tulong)
      (Vlong (keccak_theta_C a idx))).
  { intros le_cur idx Hidx.
    eapply eval_deref_load_u64 with (b := bc) (ofs := 0 + 8 * Z.of_nat idx).
    - eapply eval_ptr_add_u64_u32;
        [right; exists 5; reflexivity | right; reflexivity | change Int.max_signed with 2147483647; lia |
         apply eval_var_local_array; apply e_keccak_c | reflexivity | apply eval_Econst_int | reflexivity].
    - change Ptrofs.max_unsigned with 18446744073709551615. lia.
    - pose proof (words64_at_load m bc 0 (map (keccak_theta_C a) (seq 0 5)) idx
                    ltac:(rewrite length_map, length_seq; exact Hidx) Hwc) as Hld.
      unfold nth_i64 in Hld. rewrite nth_map_seq in Hld by exact Hidx. exact Hld. }
  destruct (writable_store_exists Mint64 m bd (8 * Z.of_nat k) (Vlong dk)) as [m' Hst].
  { change (align_chunk Mint64) with 8. exists (Z.of_nat k); lia. }
  { eapply writable_subrange; [exact Hwr | lia | change (size_chunk Mint64) with 8; lia]. }
  assert (Hf : mem_frame (outside_range bd 0 40) m m').
  { eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst)];
      change (size_chunk Mint64) with 8; lia. }
  set (le' := PTree.set t3 (Vlong cnext) (PTree.set t2 (Vlong cnext) (PTree.set t1 (Vlong cprev) le))).
  exists le', m'. splits.
  - unfold le'.
    eapply exec_seq; [apply exec_set; apply Hld_c; exact Hip |].
    eapply exec_seq; [apply exec_set; apply Hld_c; exact Hin |].
    eapply exec_seq; [apply exec_set; apply Hld_c; exact Hin |].
    eapply exec_assign_deref_u64 with (b := bd) (ofs := 0 + 8 * Z.of_nat k) (v := dk).
    + eapply eval_ptr_add_u64_u32;
        [right; exists 5; reflexivity | right; reflexivity | change Int.max_signed with 2147483647; lia |
         apply eval_var_local_array; apply e_keccak_d | reflexivity | apply eval_Econst_int | reflexivity].
    + change Ptrofs.max_unsigned with 18446744073709551615. lia.
    + unfold dk, keccak_theta_D. rewrite <- Hep, <- Hen. fold cprev cnext.
      apply (eval_u64_binop e _ m Oxor); [apply eval_Etempvar; rewrite !PTree.gso, PTree.gss by auto; reflexivity | reflexivity | | reflexivity].
      apply eval_rol64_expr; [lia | apply eval_Etempvar; rewrite PTree.gso, PTree.gss by auto; reflexivity | reflexivity |
                              apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity | apply eval_Econst_int | reflexivity].
    + reflexivity.
    + rewrite Z.add_0_l. exact Hst.
  - intros id H1 H2 H3. unfold le'. rewrite !PTree.gso by auto. reflexivity.
  - eapply mem_frame_words64_at; [exact Hf | intros p _; left; exact Hne | exact Hwc].
  - eapply words64_at_store_extend; [exact Hwd | rewrite Hdslen, Z.add_0_l; exact Hst].
  - eapply mem_frame_writable_region; [exact Hf | eapply valid_block_of_writable; [exact Hwr | lia] | exact Hwr].
  - exact Hf.
Qed.

(* Helper: updating 5 consecutive slots of a 25-word list advances firstn (5*row) f ++ skipn (5*row) a *)
Lemma upd5_row_advance : forall (f a : list int64) (row : nat),
  length a = 25%nat ->
  length f = 25%nat ->
  (row < 5)%nat ->
  let cur := firstn (5 * row) f ++ skipn (5 * row) a in
  upd_nth
    (upd_nth
      (upd_nth
        (upd_nth
          (upd_nth cur (5 * row) (nth_i64 f (5 * row)))
          (5 * row + 1) (nth_i64 f (5 * row + 1)))
        (5 * row + 2) (nth_i64 f (5 * row + 2)))
      (5 * row + 3) (nth_i64 f (5 * row + 3)))
    (5 * row + 4) (nth_i64 f (5 * row + 4)) =
  firstn (5 * S row) f ++ skipn (5 * S row) a.
Proof.
  intros f a row Ha Hf Hrow cur.
  assert (Hcur_len : length cur = 25%nat)
    by (unfold cur; rewrite length_app, length_firstn, length_skipn; lia).
  apply nth_ext with (d := Int64.zero) (d' := Int64.zero).
  - rewrite !upd_nth_length, length_app, length_firstn, length_skipn. lia.
  - intros i Hi. rewrite !upd_nth_length in Hi.
    assert (Hcases : i = (5 * row)%nat \/ i = (5 * row + 1)%nat \/ i = (5 * row + 2)%nat \/
                     i = (5 * row + 3)%nat \/ i = (5 * row + 4)%nat \/
                     (i < 5 * row)%nat \/ (5 * S row <= i)%nat) by lia.
    destruct Hcases as [-> | [-> | [-> | [-> | [-> | [Hlt | Hge]]]]]].
    + rewrite !nth_upd_nth_other by lia. rewrite nth_upd_nth_same by (rewrite ?upd_nth_length; lia).
      rewrite app_nth1 by (rewrite length_firstn; lia). rewrite nth_firstn_lt by lia. reflexivity.
    + rewrite !nth_upd_nth_other by lia. rewrite nth_upd_nth_same by (rewrite ?upd_nth_length; lia).
      rewrite app_nth1 by (rewrite length_firstn; lia). rewrite nth_firstn_lt by lia. reflexivity.
    + rewrite !nth_upd_nth_other by lia. rewrite nth_upd_nth_same by (rewrite ?upd_nth_length; lia).
      rewrite app_nth1 by (rewrite length_firstn; lia). rewrite nth_firstn_lt by lia. reflexivity.
    + rewrite !nth_upd_nth_other by lia. rewrite nth_upd_nth_same by (rewrite ?upd_nth_length; lia).
      rewrite app_nth1 by (rewrite length_firstn; lia). rewrite nth_firstn_lt by lia. reflexivity.
    + rewrite nth_upd_nth_same by (rewrite ?upd_nth_length; lia).
      rewrite app_nth1 by (rewrite length_firstn; lia). rewrite nth_firstn_lt by lia. reflexivity.
    + rewrite !nth_upd_nth_other by lia. unfold cur.
      rewrite !app_nth1 by (rewrite length_firstn; lia). rewrite !nth_firstn_lt by lia. reflexivity.
    + rewrite !nth_upd_nth_other by lia. unfold cur.
      rewrite !app_nth2 by (rewrite length_firstn; lia).
      rewrite !length_firstn.
      replace (Nat.min (5 * row) (length f)) with (5 * row)%nat by lia.
      replace (Nat.min (5 * S row) (length f)) with (5 * S row)%nat by lia.
      rewrite !nth_skipn. f_equal. lia.
Qed.

Lemma nth_row_cur : forall (f a : list int64) (row k : nat),
  length a = 25%nat ->
  length f = 25%nat ->
  (row < 5)%nat -> (k < 5)%nat ->
  nth_i64 (firstn (5 * row) f ++ skipn (5 * row) a) (5 * row + k)%nat =
  nth_i64 a (5 * row + k)%nat.
Proof.
  intros f a row k Ha Hf Hrow Hk. unfold nth_i64.
  rewrite app_nth2 by (rewrite length_firstn; lia).
  rewrite length_firstn. replace (Nat.min (5 * row) (length f)) with (5 * row)%nat by lia.
  rewrite nth_skipn. f_equal. lia.
Qed.

(* Step 2c: theta apply loop (y = 0, 5, 10, 15, 20) *)
Lemma keccak_theta_apply_loop : forall ba bc bd a rem row le m,
  ba <> bd ->
  length a = 25%nat ->
  (row + rem = 5)%nat ->
  writable_region m ba 0 200 ->
  words64_at m ba 0 (firstn (5 * row) (keccak_theta a) ++ skipn (5 * row) a) ->
  words64_at m bd 0 (map (keccak_theta_D a) (seq 0 5)) ->
  le ! _y = Some (Vint (Int.repr (Z.of_nat (5 * row)))) ->
  exists le' m',
    exec_stmt ge f_keccak_f1600 (e_keccak ba bc bd)
      (Sloop
        (Ssequence
          (Sifthenelse (Ebinop Olt (Etempvar _y tuint) (Econst_int (Int.repr 25) tuint) tint)
            Sskip Sbreak)
          (Ssequence
            (Ssequence
              (Sset _t'11 (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Etempvar _y tuint) (tptr tulong)) tulong))
              (Ssequence
                (Sset _t'12 (Ederef (Ebinop Oadd (Evar _d (tarray tulong 5)) (Econst_int (Int.repr 0) tint) (tptr tulong)) tulong))
                (Sassign (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Etempvar _y tuint) (tptr tulong)) tulong)
                         (Ebinop Oxor (Etempvar _t'11 tulong) (Etempvar _t'12 tulong) tulong))))
            (Ssequence
              (Ssequence
                (Sset _t'9 (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 1) tuint) tuint) (tptr tulong)) tulong))
                (Ssequence
                  (Sset _t'10 (Ederef (Ebinop Oadd (Evar _d (tarray tulong 5)) (Econst_int (Int.repr 1) tint) (tptr tulong)) tulong))
                  (Sassign (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 1) tuint) tuint) (tptr tulong)) tulong)
                           (Ebinop Oxor (Etempvar _t'9 tulong) (Etempvar _t'10 tulong) tulong))))
              (Ssequence
                (Ssequence
                  (Sset _t'7 (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 2) tuint) tuint) (tptr tulong)) tulong))
                  (Ssequence
                    (Sset _t'8 (Ederef (Ebinop Oadd (Evar _d (tarray tulong 5)) (Econst_int (Int.repr 2) tint) (tptr tulong)) tulong))
                    (Sassign (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 2) tuint) tuint) (tptr tulong)) tulong)
                             (Ebinop Oxor (Etempvar _t'7 tulong) (Etempvar _t'8 tulong) tulong))))
                (Ssequence
                  (Ssequence
                    (Sset _t'5 (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 3) tuint) tuint) (tptr tulong)) tulong))
                    (Ssequence
                      (Sset _t'6 (Ederef (Ebinop Oadd (Evar _d (tarray tulong 5)) (Econst_int (Int.repr 3) tint) (tptr tulong)) tulong))
                      (Sassign (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 3) tuint) tuint) (tptr tulong)) tulong)
                               (Ebinop Oxor (Etempvar _t'5 tulong) (Etempvar _t'6 tulong) tulong))))
                  (Ssequence
                    (Sset _t'3 (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 4) tuint) tuint) (tptr tulong)) tulong))
                    (Ssequence
                      (Sset _t'4 (Ederef (Ebinop Oadd (Evar _d (tarray tulong 5)) (Econst_int (Int.repr 4) tint) (tptr tulong)) tulong))
                      (Sassign (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 4) tuint) tuint) (tptr tulong)) tulong)
                               (Ebinop Oxor (Etempvar _t'3 tulong) (Etempvar _t'4 tulong) tulong)))))))))
        (Sset _y (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 5) tuint) tuint)))
      le m le' m' /\
    (forall id, id = _s \/ id = _lfsr \/ id = _rnd \/ id = _rc \/ id = _r -> le' ! id = le ! id) /\
    words64_at m' ba 0 (keccak_theta a) /\
    mem_frame (outside_range ba 0 200) m m'.
Proof.
  intros ba bc bd a rem.
  set (e := e_keccak ba bc bd).
  induction rem as [|rem IH]; intros row le m Hne Halen Hsum Hwr Hwa Hwd Hly.
  - assert (Hr5 : row = 5%nat) by lia. subst row.
    rewrite firstn_all2, skipn_all2, app_nil_r in Hwa by (rewrite ?keccak_theta_length; lia).
    exists le, m. splits; [| auto | exact Hwa | apply mem_frame_refl].
    eapply exec_for_done.
    + eapply (eval_u32_cmp e le m Olt) with (x := 25) (y := 25);
        [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
         apply eval_Etempvar; exact Hly | reflexivity | apply eval_Econst_int | reflexivity | left; reflexivity].
    + apply bool_val_of_bool.
  - assert (Hrlt : (row < 5)%nat) by lia.
    set (cur := firstn (5 * row) (keccak_theta a) ++ skipn (5 * row) a).
    assert (Hcur_len : length cur = 25%nat)
      by (unfold cur; rewrite length_app, length_firstn, length_skipn, keccak_theta_length; lia).
    assert (Hth_nth : forall k, (k < 5)%nat ->
      nth_i64 (keccak_theta a) (5 * row + k)%nat =
      Int64.xor (nth_i64 a (5 * row + k)%nat) (keccak_theta_D a k)).
    { intros k Hk. unfold keccak_theta, nth_i64.
      rewrite nth_map_seq by lia.
      replace ((5 * row + k) mod 5)%nat with k.
      - reflexivity.
      - rewrite Nat.add_comm, Nat.mul_comm, Nat.Div0.mod_add, Nat.mod_small by lia. reflexivity. }
    (* Helper for updating lane y + k with d[k] for k in {1,2,3,4} *)
    assert (Hslot_k : forall k t1 t2 cur_k le_k m_k,
      (1 <= k < 5)%nat ->
      t1 <> t2 -> t1 <> _y -> t2 <> _y ->
      writable_region m_k ba 0 200 ->
      words64_at m_k ba 0 cur_k ->
      length cur_k = 25%nat ->
      words64_at m_k bd 0 (map (keccak_theta_D a) (seq 0 5)) ->
      le_k ! _y = Some (Vint (Int.repr (Z.of_nat (5 * row)))) ->
      exists le_next m_next,
        exec_stmt ge f_keccak_f1600 e
          (Ssequence
            (Sset t1 (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr (Z.of_nat k)) tuint) tuint) (tptr tulong)) tulong))
            (Ssequence
              (Sset t2 (Ederef (Ebinop Oadd (Evar _d (tarray tulong 5)) (Econst_int (Int.repr (Z.of_nat k)) tint) (tptr tulong)) tulong))
              (Sassign (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr (Z.of_nat k)) tuint) tuint) (tptr tulong)) tulong)
                       (Ebinop Oxor (Etempvar t1 tulong) (Etempvar t2 tulong) tulong))))
          le_k m_k le_next m_next /\
        (forall id, id <> t1 -> id <> t2 -> le_next ! id = le_k ! id) /\
        words64_at m_next ba 0 (upd_nth cur_k (5 * row + k)%nat (Int64.xor (nth_i64 cur_k (5 * row + k)%nat) (keccak_theta_D a k))) /\
        words64_at m_next bd 0 (map (keccak_theta_D a) (seq 0 5)) /\
        writable_region m_next ba 0 200 /\
        mem_frame (outside_range ba 0 200) m_k m_next).
    { intros k t1 t2 cur_k le_k m_k Hk Hnt12 Hnt1y Hnt2y Hwrk Hwak Hcl Hwdk Hlyk.
      set (idx := (5 * row + k)%nat).
      set (newv := Int64.xor (nth_i64 cur_k idx) (keccak_theta_D a k)).
      destruct (writable_store_exists Mint64 m_k ba (8 * Z.of_nat idx) (Vlong newv)) as [m_n Hst].
      { change (align_chunk Mint64) with 8. exists (Z.of_nat idx); lia. }
      { eapply writable_subrange; [exact Hwrk | lia | change (size_chunk Mint64) with 8; lia]. }
      assert (Hf : mem_frame (outside_range ba 0 200) m_k m_n)
        by (eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst)]; change (size_chunk Mint64) with 8; lia).
      set (le_n := PTree.set t2 (Vlong (keccak_theta_D a k)) (PTree.set t1 (Vlong (nth_i64 cur_k idx)) le_k)).
      exists le_n, m_n. splits.
      - unfold le_n.
        eapply exec_seq.
        { apply exec_set. eapply eval_deref_load_u64 with (b := ba) (ofs := 0 + 8 * (Z.of_nat (5 * row) + Z.of_nat k)).
          - eapply eval_ptr_add_u64_u32;
              [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
               apply eval_var_local_array; apply e_keccak_a | reflexivity |
               eapply eval_u32_add; [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
                                     apply eval_Etempvar; exact Hlyk | reflexivity | apply eval_Econst_int | reflexivity] | reflexivity].
          - change Ptrofs.max_unsigned with 18446744073709551615. lia.
          - replace (0 + 8 * (Z.of_nat (5 * row) + Z.of_nat k)) with (0 + 8 * Z.of_nat idx) by (unfold idx; lia).
            eapply words64_at_load'; [exact Hwak | unfold idx; lia]. }
        eapply exec_seq.
        { apply exec_set. eapply eval_deref_load_u64 with (b := bd) (ofs := 0 + 8 * Z.of_nat k).
          - eapply eval_ptr_add_u64_u32;
              [right; exists 5; reflexivity | right; reflexivity | change Int.max_signed with 2147483647; lia |
               apply eval_var_local_array; apply e_keccak_d | reflexivity | apply eval_Econst_int | reflexivity].
          - change Ptrofs.max_unsigned with 18446744073709551615. lia.
          - pose proof (words64_at_load m_k bd 0 (map (keccak_theta_D a) (seq 0 5)) k ltac:(rewrite length_map, length_seq; lia) Hwdk) as Hld.
            unfold nth_i64 in Hld. rewrite nth_map_seq in Hld by lia. exact Hld. }
        eapply exec_assign_deref_u64 with (b := ba) (ofs := 0 + 8 * (Z.of_nat (5 * row) + Z.of_nat k)) (v := newv).
        + eapply eval_ptr_add_u64_u32;
            [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
             apply eval_var_local_array; apply e_keccak_a | reflexivity |
             eapply eval_u32_add; [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
                                   apply eval_Etempvar; rewrite !PTree.gso by auto; exact Hlyk | reflexivity | apply eval_Econst_int | reflexivity] | reflexivity].
        + change Ptrofs.max_unsigned with 18446744073709551615. lia.
        + unfold newv. apply (eval_u64_binop e _ m_k Oxor);
            [apply eval_Etempvar; rewrite PTree.gso, PTree.gss by auto; reflexivity | reflexivity |
             apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity].
        + reflexivity.
        + replace (0 + 8 * (Z.of_nat (5 * row) + Z.of_nat k)) with (8 * Z.of_nat idx) by (unfold idx; lia). exact Hst.
      - intros id H1 H2. unfold le_n. rewrite !PTree.gso by auto. reflexivity.
      - eapply words64_at_store; [unfold idx; lia | exact Hwak | rewrite Z.add_0_l; exact Hst].
      - eapply mem_frame_words64_at; [exact Hf | intros p _; left; auto | exact Hwdk].
      - eapply mem_frame_writable_region; [exact Hf | eapply valid_block_of_writable; [exact Hwrk | lia] | exact Hwrk].
      - exact Hf. }
    (* Slot 0 (uses _y directly) *)
    set (v0 := Int64.xor (nth_i64 cur (5 * row)%nat) (keccak_theta_D a 0)).
    destruct (writable_store_exists Mint64 m ba (8 * Z.of_nat (5 * row)) (Vlong v0)) as [m0 Hst0].
    { change (align_chunk Mint64) with 8. exists (Z.of_nat (5 * row)); lia. }
    { eapply writable_subrange; [exact Hwr | lia | change (size_chunk Mint64) with 8; lia]. }
    assert (Hf0 : mem_frame (outside_range ba 0 200) m m0)
      by (eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst0)]; change (size_chunk Mint64) with 8; lia).
    assert (Hwr0 : writable_region m0 ba 0 200) by (eapply mem_frame_writable_region; [exact Hf0 | eapply valid_block_of_writable; [exact Hwr | lia] | exact Hwr]).
    assert (Hwa0 : words64_at m0 ba 0 (upd_nth cur (5 * row)%nat v0)) by (eapply words64_at_store; [lia | exact Hwa | rewrite Z.add_0_l; exact Hst0]).
    assert (Hwd0 : words64_at m0 bd 0 (map (keccak_theta_D a) (seq 0 5))) by (eapply mem_frame_words64_at; [exact Hf0 | intros p _; left; auto | exact Hwd]).
    set (le0 := PTree.set _t'12 (Vlong (keccak_theta_D a 0)) (PTree.set _t'11 (Vlong (nth_i64 cur (5 * row)%nat)) le)).
    assert (Hs0 : exec_stmt ge f_keccak_f1600 e
      (Ssequence
        (Sset _t'11 (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Etempvar _y tuint) (tptr tulong)) tulong))
        (Ssequence
          (Sset _t'12 (Ederef (Ebinop Oadd (Evar _d (tarray tulong 5)) (Econst_int (Int.repr 0) tint) (tptr tulong)) tulong))
          (Sassign (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Etempvar _y tuint) (tptr tulong)) tulong)
                   (Ebinop Oxor (Etempvar _t'11 tulong) (Etempvar _t'12 tulong) tulong))))
      le m le0 m0).
    { unfold le0.
      eapply exec_seq.
      { apply exec_set. eapply eval_deref_load_u64 with (b := ba) (ofs := 0 + 8 * Z.of_nat (5 * row));
          [eapply eval_ptr_add_u64_u32; [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
                                         apply eval_var_local_array; apply e_keccak_a | reflexivity | apply eval_Etempvar; exact Hly | reflexivity]
          | change Ptrofs.max_unsigned with 18446744073709551615; lia | eapply words64_at_load'; [exact Hwa | rewrite length_app, length_firstn, length_skipn, keccak_theta_length; lia]]. }
      eapply exec_seq.
      { apply exec_set. eapply eval_deref_load_u64 with (b := bd) (ofs := 0 + 8 * 0);
          [eapply eval_ptr_add_u64_u32; [right; exists 5; reflexivity | right; reflexivity | change Int.max_signed with 2147483647; lia |
                                         apply eval_var_local_array; apply e_keccak_d | reflexivity | apply eval_Econst_int | reflexivity]
          | change Ptrofs.max_unsigned with 18446744073709551615; lia
          | pose proof (words64_at_load m bd 0 (map (keccak_theta_D a) (seq 0 5)) 0%nat ltac:(simpl; lia) Hwd) as Hld; exact Hld]. }
      eapply exec_assign_deref_u64 with (b := ba) (ofs := 0 + 8 * Z.of_nat (5 * row)) (v := v0);
        [eapply eval_ptr_add_u64_u32; [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
                                       apply eval_var_local_array; apply e_keccak_a | reflexivity | apply eval_Etempvar; rewrite !PTree.gso by neq_ident; exact Hly | reflexivity]
        | change Ptrofs.max_unsigned with 18446744073709551615; lia
        | unfold v0; apply (eval_u64_binop e _ m Oxor); [apply eval_Etempvar; rewrite PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity | apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity]
        | reflexivity | rewrite Z.add_0_l; exact Hst0]. }
    (* Slots 1, 2, 3, 4 *)
    set (cur0 := upd_nth cur (5 * row)%nat v0).
    change (words64_at m0 ba 0 cur0) in Hwa0.
    set (cur1 := upd_nth cur0 (5 * row + 1)%nat (Int64.xor (nth_i64 cur0 (5 * row + 1)%nat) (keccak_theta_D a 1))).
    set (cur2 := upd_nth cur1 (5 * row + 2)%nat (Int64.xor (nth_i64 cur1 (5 * row + 2)%nat) (keccak_theta_D a 2))).
    set (cur3 := upd_nth cur2 (5 * row + 3)%nat (Int64.xor (nth_i64 cur2 (5 * row + 3)%nat) (keccak_theta_D a 3))).
    set (cur4 := upd_nth cur3 (5 * row + 4)%nat (Int64.xor (nth_i64 cur3 (5 * row + 4)%nat) (keccak_theta_D a 4))).
    destruct (Hslot_k 1%nat _t'9 _t'10 cur0 le0 m0 ltac:(lia) ltac:(neq_ident) ltac:(neq_ident) ltac:(neq_ident)
                Hwr0 Hwa0 ltac:(unfold cur0; rewrite upd_nth_length; lia) Hwd0
                ltac:(unfold le0; rewrite !PTree.gso by neq_ident; exact Hly))
      as [le1 [m1 [Hs1 [Hp1 [Hwa1 [Hwd1 [Hwr1 Hf1]]]]]]].
    change (words64_at m1 ba 0 cur1) in Hwa1.
    destruct (Hslot_k 2%nat _t'7 _t'8 cur1 le1 m1 ltac:(lia) ltac:(neq_ident) ltac:(neq_ident) ltac:(neq_ident)
                Hwr1 Hwa1 ltac:(unfold cur1, cur0; rewrite !upd_nth_length; lia) Hwd1
                ltac:(rewrite Hp1 by neq_ident; unfold le0; rewrite !PTree.gso by neq_ident; exact Hly))
      as [le2 [m2 [Hs2 [Hp2 [Hwa2 [Hwd2 [Hwr2 Hf2]]]]]]].
    change (words64_at m2 ba 0 cur2) in Hwa2.
    destruct (Hslot_k 3%nat _t'5 _t'6 cur2 le2 m2 ltac:(lia) ltac:(neq_ident) ltac:(neq_ident) ltac:(neq_ident)
                Hwr2 Hwa2 ltac:(unfold cur2, cur1, cur0; rewrite !upd_nth_length; lia) Hwd2
                ltac:(rewrite Hp2, Hp1 by neq_ident; unfold le0; rewrite !PTree.gso by neq_ident; exact Hly))
      as [le3 [m3 [Hs3 [Hp3 [Hwa3 [Hwd3 [Hwr3 Hf3]]]]]]].
    change (words64_at m3 ba 0 cur3) in Hwa3.
    destruct (Hslot_k 4%nat _t'3 _t'4 cur3 le3 m3 ltac:(lia) ltac:(neq_ident) ltac:(neq_ident) ltac:(neq_ident)
                Hwr3 Hwa3 ltac:(unfold cur3, cur2, cur1, cur0; rewrite !upd_nth_length; lia) Hwd3
                ltac:(rewrite Hp3, Hp2, Hp1 by neq_ident; unfold le0; rewrite !PTree.gso by neq_ident; exact Hly))
      as [le4 [m4 [Hs4 [Hp4 [Hwa4 [Hwd4 [Hwr4 Hf4]]]]]]].
    change (words64_at m4 ba 0 cur4) in Hwa4.
    assert (Hf_row : mem_frame (outside_range ba 0 200) m m4)
      by (eapply mem_frame_trans; [exact Hf0 | eapply mem_frame_trans; [exact Hf1 | eapply mem_frame_trans; [exact Hf2 | eapply mem_frame_trans; [exact Hf3 | exact Hf4]]]]).
    assert (Hadv : cur4 = firstn (5 * S row) (keccak_theta a) ++ skipn (5 * S row) a).
    { unfold cur4, cur3, cur2, cur1, cur0, v0.
      unfold nth_i64.
      rewrite !nth_upd_nth_other by lia.
      change (nth (5 * row)%nat cur Int64.zero) with (nth_i64 cur (5 * row)%nat).
      change (nth (5 * row + 1)%nat cur Int64.zero) with (nth_i64 cur (5 * row + 1)%nat).
      change (nth (5 * row + 2)%nat cur Int64.zero) with (nth_i64 cur (5 * row + 2)%nat).
      change (nth (5 * row + 3)%nat cur Int64.zero) with (nth_i64 cur (5 * row + 3)%nat).
      change (nth (5 * row + 4)%nat cur Int64.zero) with (nth_i64 cur (5 * row + 4)%nat).
      replace (nth_i64 cur (5 * row)%nat) with (nth_i64 cur (5 * row + 0)%nat) by (f_equal; lia).
      unfold cur.
      repeat (rewrite nth_row_cur by (rewrite ?keccak_theta_length; lia)).
      replace (Int64.xor (nth_i64 a (5 * row + 0)%nat) (keccak_theta_D a 0))
        with (nth_i64 (keccak_theta a) (5 * row)%nat)
        by (replace (5 * row)%nat with (5 * row + 0)%nat at 1 by lia; rewrite Hth_nth by lia; reflexivity).
      rewrite <- (Hth_nth 1%nat ltac:(lia)), <- (Hth_nth 2%nat ltac:(lia)),
              <- (Hth_nth 3%nat ltac:(lia)), <- (Hth_nth 4%nat ltac:(lia)).
      apply upd5_row_advance; [exact Halen | apply keccak_theta_length | exact Hrlt]. }
    rewrite Hadv in Hwa4.
    set (le5 := PTree.set _y (Vint (Int.repr (Z.of_nat (5 * S row)))) le4).
    destruct (IH (S row) le5 m4 Hne Halen ltac:(lia) Hwr4 Hwa4 Hwd4
                ltac:(unfold le5; rewrite PTree.gss; reflexivity))
      as [le' [m' [Hloop [Hpres [Hwa' Hf_rest]]]]].
    exists le', m'. splits; [| | exact Hwa' | eapply mem_frame_trans; eauto].
    + eapply exec_for_iter with (le1 := le4) (m1 := m4) (le2 := le5) (m2 := m4).
      * eapply (eval_u32_cmp e le m Olt) with (x := Z.of_nat (5 * row)) (y := 25);
          [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
           apply eval_Etempvar; exact Hly | reflexivity | apply eval_Econst_int | reflexivity | left; reflexivity].
      * cbv beta iota. rewrite (proj2 (Z.ltb_lt (Z.of_nat (5 * row)) 25) ltac:(lia)). apply bool_val_of_bool.
      * eapply exec_seq; [exact Hs0 | eapply exec_seq; [exact Hs1 | eapply exec_seq; [exact Hs2 | eapply exec_seq; [exact Hs3 | exact Hs4]]]].
      * unfold le5. replace (Z.of_nat (5 * S row)) with (Z.of_nat (5 * row) + 5) by lia.
        apply exec_set.
        eapply eval_u32_add;
          [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
           apply eval_Etempvar; rewrite Hp4, Hp3, Hp2, Hp1 by neq_ident; unfold le0; rewrite !PTree.gso by neq_ident; exact Hly |
           reflexivity | apply eval_Econst_int | reflexivity].
      * exact Hloop.
    + intros id Hid. rewrite Hpres by exact Hid.
      unfold le5. destruct Hid as [->|[->|[->|[->| ->]]]];
        rewrite PTree.gso by neq_ident; rewrite Hp4, Hp3, Hp2, Hp1 by neq_ident;
        unfold le0; rewrite !PTree.gso by neq_ident; reflexivity.
Qed.

(* Step 2d: rho + pi loop (t = 1..24) *)
Lemma keccak_rhopi_clight_loop : forall ba bc bd steps t x y cur a le m,
  (1 <= t)%nat -> (t + steps = 25)%nat ->
  (x < 5)%nat -> (y < 5)%nat ->
  length a = 25%nat ->
  writable_region m ba 0 200 ->
  words64_at m ba 0 a ->
  le ! _t = Some (Vint (Int.repr (Z.of_nat t))) ->
  le ! _x = Some (Vint (Int.repr (Z.of_nat x))) ->
  le ! _y = Some (Vint (Int.repr (Z.of_nat y))) ->
  le ! _r = Some (Vint (Int.repr (keccak_rhopi_r_at (t - 1)%nat))) ->
  le ! _cur = Some (Vlong cur) ->
  exists le' m',
    exec_stmt ge f_keccak_f1600 (e_keccak ba bc bd)
      (Sloop
        (Ssequence
          (Sifthenelse (Ebinop Ole (Etempvar _t tuint) (Econst_int (Int.repr 24) tuint) tint)
            Sskip Sbreak)
          (Ssequence
            (Sset _nx (Etempvar _y tuint))
            (Ssequence
              (Sset _ny
                (Ebinop Omod
                  (Ebinop Oadd (Ebinop Omul (Econst_int (Int.repr 2) tuint) (Etempvar _x tuint) tuint)
                               (Ebinop Omul (Econst_int (Int.repr 3) tuint) (Etempvar _y tuint) tuint) tuint)
                  (Econst_int (Int.repr 5) tuint) tuint))
              (Ssequence
                (Sset _r (Ebinop Oand (Ebinop Oadd (Etempvar _r tuint) (Etempvar _t tuint) tuint) (Econst_int (Int.repr 63) tuint) tuint))
                (Ssequence
                  (Sset _tmp
                    (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25))
                               (Ebinop Oadd (Etempvar _nx tuint) (Ebinop Omul (Econst_int (Int.repr 5) tuint) (Etempvar _ny tuint) tuint) tuint)
                               (tptr tulong)) tulong))
                  (Ssequence
                    (Sassign
                      (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25))
                                 (Ebinop Oadd (Etempvar _nx tuint) (Ebinop Omul (Econst_int (Int.repr 5) tuint) (Etempvar _ny tuint) tuint) tuint)
                                 (tptr tulong)) tulong)
                      (Ebinop Oor (Ebinop Oshl (Etempvar _cur tulong) (Etempvar _r tuint) tulong)
                                  (Ebinop Oshr (Etempvar _cur tulong) (Ebinop Osub (Econst_int (Int.repr 64) tuint) (Etempvar _r tuint) tuint) tulong)
                                  tulong))
                    (Ssequence
                      (Sset _cur (Etempvar _tmp tulong))
                      (Ssequence
                        (Sset _x (Etempvar _nx tuint))
                        (Sset _y (Etempvar _ny tuint))))))))))
        (Sset _t (Ebinop Oadd (Etempvar _t tuint) (Econst_int (Int.repr 1) tint) tuint)))
      le m le' m' /\
    (forall id, id = _s \/ id = _lfsr \/ id = _rnd \/ id = _rc -> le' ! id = le ! id) /\
    words64_at m' ba 0 (keccak_rhopi_loop t steps x y (keccak_rhopi_r_at (t - 1)%nat) cur a) /\
    mem_frame (outside_range ba 0 200) m m'.
Proof.
  intros ba bc bd steps.
  set (e := e_keccak ba bc bd).
  induction steps as [|steps IH]; intros t x y cur a le m Ht1 Hsum Hx Hy Halen Hwr Hwa Hlt Hlx Hly Hlr Hlcur.
  - assert (Ht25 : t = 25%nat) by lia. subst t.
    cbn [keccak_rhopi_loop].
    exists le, m. splits; [| auto | exact Hwa | apply mem_frame_refl].
    eapply exec_for_done.
    + eapply (eval_u32_cmp e le m Ole) with (x := 25) (y := 24);
        [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
         apply eval_Etempvar; exact Hlt | reflexivity | apply eval_Econst_int | reflexivity | right; left; reflexivity].
    + apply bool_val_of_bool.
  - assert (Htle : (1 <= t <= 24)%nat) by lia.
    set (r_prev := keccak_rhopi_r_at (t - 1)%nat).
    assert (Hr_prev_b : 0 <= r_prev <= 63).
    { unfold r_prev. destruct (Nat.eq_dec t 1) as [-> | Hne]; [simpl; lia |].
      pose proof (keccak_rhopi_r_bounds (t - 1)%nat ltac:(lia)). lia. }
    set (r_next := keccak_rhopi_r_at t).
    assert (Hr_next_eq : Z.land (r_prev + Z.of_nat t) 63 = r_next).
    { unfold r_next, r_prev. destruct t as [|t']; [lia |].
      cbn [keccak_rhopi_r_at]. replace (S t' - 1)%nat with t' by lia. reflexivity. }
    pose proof (keccak_rhopi_r_bounds t Htle) as Hr_next_b.
    set (nx := y).
    set (ny := ((2 * x + 3 * y) mod 5)%nat).
    assert (Hny_lt : (ny < 5)%nat) by (unfold ny; apply Nat.mod_upper_bound; lia).
    set (idx := (nx + 5 * ny)%nat).
    assert (Hidx_lt : (idx < 25)%nat) by (unfold idx, nx; lia).
    set (tmpv := nth_i64 a idx).
    set (rotv := rol64 cur r_next).
    set (a' := upd_nth a idx rotv).
    destruct (writable_store_exists Mint64 m ba (8 * Z.of_nat idx) (Vlong rotv)) as [m1 Hst1].
    { change (align_chunk Mint64) with 8. exists (Z.of_nat idx); lia. }
    { eapply writable_subrange; [exact Hwr | lia | change (size_chunk Mint64) with 8; lia]. }
    assert (Hf1 : mem_frame (outside_range ba 0 200) m m1)
      by (eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst1)]; change (size_chunk Mint64) with 8; lia).
    assert (Hwr1 : writable_region m1 ba 0 200)
      by (eapply mem_frame_writable_region; [exact Hf1 | eapply valid_block_of_writable; [exact Hwr | lia] | exact Hwr]).
    assert (Hwa1 : words64_at m1 ba 0 a')
      by (eapply words64_at_store; [lia | exact Hwa | rewrite Z.add_0_l; exact Hst1]).
    set (le1 := PTree.set _nx (Vint (Int.repr (Z.of_nat nx))) le).
    set (le2 := PTree.set _ny (Vint (Int.repr (Z.of_nat ny))) le1).
    set (le3 := PTree.set _r (Vint (Int.repr r_next)) le2).
    set (le4 := PTree.set _tmp (Vlong tmpv) le3).
    set (le5 := PTree.set _y (Vint (Int.repr (Z.of_nat ny)))
                  (PTree.set _x (Vint (Int.repr (Z.of_nat nx)))
                    (PTree.set _cur (Vlong tmpv) le4))).
    set (le6 := PTree.set _t (Vint (Int.repr (Z.of_nat (S t)))) le5).
    destruct (IH (S t) nx ny tmpv a' le6 m1 ltac:(lia) ltac:(lia) ltac:(unfold nx; lia) Hny_lt
                ltac:(unfold a'; rewrite upd_nth_length; exact Halen) Hwr1 Hwa1
                ltac:(unfold le6; rewrite PTree.gss; reflexivity)
                ltac:(unfold le6, le5; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity)
                ltac:(unfold le6, le5; rewrite PTree.gso, PTree.gss by neq_ident; reflexivity)
                ltac:(unfold le6, le5, le4, le3; rewrite !PTree.gso, PTree.gss by neq_ident; replace (S t - 1)%nat with t by lia; reflexivity)
                ltac:(unfold le6, le5; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity))
      as [le' [m' [Hloop [Hpres [Hwa' Hf2]]]]].
    cbn [keccak_rhopi_loop]. fold r_prev. rewrite Hr_next_eq.
    fold nx ny idx tmpv rotv a'.
    replace (S t - 1)%nat with t in Hwa' by lia.
    exists le', m'. splits; [| | exact Hwa' | eapply mem_frame_trans; eauto].
    + eapply exec_for_iter with (le1 := le5) (m1 := m1) (le2 := le6) (m2 := m1).
      * eapply (eval_u32_cmp e le m Ole) with (x := Z.of_nat t) (y := 24);
          [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
           apply eval_Etempvar; exact Hlt | reflexivity | apply eval_Econst_int | reflexivity | right; left; reflexivity].
      * cbv beta iota. rewrite (proj2 (Z.leb_le (Z.of_nat t) 24) ltac:(lia)). apply bool_val_of_bool.
      * eapply exec_seq with (le1 := le1) (m1 := m); [unfold le1; apply exec_set; apply eval_Etempvar; exact Hly |].
        eapply exec_seq with (le1 := le2) (m1 := m).
        { unfold le2. apply exec_set.
          replace (Z.of_nat ny) with ((2 * Z.of_nat x + 3 * Z.of_nat y) mod 5)
            by (unfold ny; rewrite Nat2Z.inj_mod, Nat2Z.inj_add, !Nat2Z.inj_mul; reflexivity).
          eapply eval_u32_mod_z;
            [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia | | reflexivity | apply eval_Econst_int | reflexivity].
          eapply eval_u32_add;
            [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
             eapply eval_u32_mul; [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
                                   apply eval_Econst_int | reflexivity | apply eval_Etempvar; unfold le1; rewrite PTree.gso by neq_ident; exact Hlx | reflexivity] |
             reflexivity |
             eapply eval_u32_mul; [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
                                   apply eval_Econst_int | reflexivity | apply eval_Etempvar; unfold le1; rewrite PTree.gso by neq_ident; exact Hly | reflexivity] |
             reflexivity]. }
        eapply exec_seq with (le1 := le3) (m1 := m).
        { unfold le3. apply exec_set. rewrite <- Hr_next_eq.
          eapply eval_u32_and_z;
            [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia | | reflexivity | apply eval_Econst_int | reflexivity].
          eapply eval_u32_add;
            [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
             apply eval_Etempvar; unfold le2, le1; rewrite !PTree.gso by neq_ident; exact Hlr | reflexivity |
             apply eval_Etempvar; unfold le2, le1; rewrite !PTree.gso by neq_ident; exact Hlt | reflexivity]. }
        eapply exec_seq with (le1 := le4) (m1 := m).
        { unfold le4. apply exec_set.
          eapply eval_deref_load_u64 with (b := ba) (ofs := 0 + 8 * (Z.of_nat nx + 5 * Z.of_nat ny)).
          - eapply eval_ptr_add_u64_u32;
              [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
               apply eval_var_local_array; apply e_keccak_a | reflexivity | | reflexivity].
            eapply eval_u32_add;
              [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
               apply eval_Etempvar; unfold le3, le2, le1; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity |
               eapply eval_u32_mul; [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
                                     apply eval_Econst_int | reflexivity | apply eval_Etempvar; unfold le3, le2; rewrite PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity] |
               reflexivity].
          - change Ptrofs.max_unsigned with 18446744073709551615. lia.
          - replace (0 + 8 * (Z.of_nat nx + 5 * Z.of_nat ny)) with (0 + 8 * Z.of_nat idx) by (unfold idx; lia).
            eapply words64_at_load'; [exact Hwa | lia]. }
        eapply exec_seq with (le1 := le4) (m1 := m1).
        { eapply exec_assign_deref_u64 with (b := ba) (ofs := 0 + 8 * (Z.of_nat nx + 5 * Z.of_nat ny)) (v := rotv).
          - eapply eval_ptr_add_u64_u32;
              [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
               apply eval_var_local_array; apply e_keccak_a | reflexivity | | reflexivity].
            eapply eval_u32_add;
              [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
               apply eval_Etempvar; unfold le4, le3, le2, le1; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity |
               eapply eval_u32_mul; [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
                                     apply eval_Econst_int | reflexivity | apply eval_Etempvar; unfold le4, le3, le2; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity] |
               reflexivity].
          - change Ptrofs.max_unsigned with 18446744073709551615. lia.
          - unfold rotv. apply eval_rol64_expr;
              [exact Hr_next_b
              | apply eval_Etempvar; unfold le4, le3, le2, le1; rewrite !PTree.gso by neq_ident; exact Hlcur | reflexivity
              | apply eval_Etempvar; unfold le4, le3, le2, le1; rewrite !PTree.gso by neq_ident; exact Hlcur | reflexivity
              | apply eval_Etempvar; unfold le4, le3; rewrite PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity].
          - reflexivity.
          - replace (0 + 8 * (Z.of_nat nx + 5 * Z.of_nat ny)) with (8 * Z.of_nat idx) by (unfold idx; lia). exact Hst1. }
        unfold le5.
        eapply exec_seq; [apply exec_set; apply eval_Etempvar; unfold le4; rewrite PTree.gss; reflexivity |].
        eapply exec_seq; [apply exec_set; apply eval_Etempvar; unfold le4, le3, le2, le1; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity |].
        apply exec_set; apply eval_Etempvar; unfold le4, le3, le2; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity.
      * unfold le6. replace (Z.of_nat (S t)) with (Z.of_nat t + 1) by lia.
        apply exec_set.
        eapply eval_u32_add;
          [right; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
           apply eval_Etempvar; unfold le5, le4, le3, le2, le1; rewrite !PTree.gso by neq_ident; exact Hlt | reflexivity |
           apply eval_Econst_int | reflexivity].
      * exact Hloop.
    + intros id Hid. rewrite Hpres by exact Hid.
      unfold le6, le5, le4, le3, le2, le1.
      destruct Hid as [->|[->|[->| ->]]]; rewrite !PTree.gso by neq_ident; reflexivity.
Qed.

(* Step 2e: chi loop (y = 0, 5, 10, 15, 20) *)
Lemma keccak_chi_loop : forall ba bc bd a rem row le m,
  length a = 25%nat ->
  (row + rem = 5)%nat ->
  writable_region m ba 0 200 ->
  words64_at m ba 0 (firstn (5 * row) (keccak_chi a) ++ skipn (5 * row) a) ->
  le ! _y = Some (Vint (Int.repr (Z.of_nat (5 * row)))) ->
  exists le' m',
    exec_stmt ge f_keccak_f1600 (e_keccak ba bc bd)
      (Sloop
        (Ssequence
          (Sifthenelse (Ebinop Olt (Etempvar _y tuint) (Econst_int (Int.repr 25) tuint) tint)
            Sskip Sbreak)
          (Ssequence
            (Sset _b0 (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Etempvar _y tuint) (tptr tulong)) tulong))
            (Ssequence
              (Sset _b1 (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 1) tuint) tuint) (tptr tulong)) tulong))
              (Ssequence
                (Sset _b2 (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 2) tuint) tuint) (tptr tulong)) tulong))
                (Ssequence
                  (Sset _b3 (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 3) tuint) tuint) (tptr tulong)) tulong))
                  (Ssequence
                    (Sset _b4 (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 4) tuint) tuint) (tptr tulong)) tulong))
                    (Ssequence
                      (Sassign (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Etempvar _y tuint) (tptr tulong)) tulong)
                               (Ebinop Oxor (Etempvar _b0 tulong) (Ebinop Oand (Eunop Onotint (Etempvar _b1 tulong) tulong) (Etempvar _b2 tulong) tulong) tulong))
                      (Ssequence
                        (Sassign (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 1) tuint) tuint) (tptr tulong)) tulong)
                                 (Ebinop Oxor (Etempvar _b1 tulong) (Ebinop Oand (Eunop Onotint (Etempvar _b2 tulong) tulong) (Etempvar _b3 tulong) tulong) tulong))
                        (Ssequence
                          (Sassign (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 2) tuint) tuint) (tptr tulong)) tulong)
                                   (Ebinop Oxor (Etempvar _b2 tulong) (Ebinop Oand (Eunop Onotint (Etempvar _b3 tulong) tulong) (Etempvar _b4 tulong) tulong) tulong))
                          (Ssequence
                            (Sassign (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 3) tuint) tuint) (tptr tulong)) tulong)
                                     (Ebinop Oxor (Etempvar _b3 tulong) (Ebinop Oand (Eunop Onotint (Etempvar _b4 tulong) tulong) (Etempvar _b0 tulong) tulong) tulong))
                            (Sassign (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25)) (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 4) tuint) tuint) (tptr tulong)) tulong)
                                     (Ebinop Oxor (Etempvar _b4 tulong) (Ebinop Oand (Eunop Onotint (Etempvar _b0 tulong) tulong) (Etempvar _b1 tulong) tulong) tulong))))))))))))
        (Sset _y (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr 5) tuint) tuint)))
      le m le' m' /\
    (forall id, id = _s \/ id = _lfsr \/ id = _rnd \/ id = _rc -> le' ! id = le ! id) /\
    words64_at m' ba 0 (keccak_chi a) /\
    mem_frame (outside_range ba 0 200) m m'.
Proof.
  intros ba bc bd a rem.
  set (e := e_keccak ba bc bd).
  induction rem as [|rem IH]; intros row le m Halen Hsum Hwr Hwa Hly.
  - assert (Hr5 : row = 5%nat) by lia. subst row.
    rewrite firstn_all2, skipn_all2, app_nil_r in Hwa by (rewrite ?keccak_chi_length; lia).
    exists le, m. splits; [| auto | exact Hwa | apply mem_frame_refl].
    eapply exec_for_done.
    + eapply (eval_u32_cmp e le m Olt) with (x := 25) (y := 25);
        [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
         apply eval_Etempvar; exact Hly | reflexivity | apply eval_Econst_int | reflexivity | left; reflexivity].
    + apply bool_val_of_bool.
  - assert (Hrlt : (row < 5)%nat) by lia.
    set (cur := firstn (5 * row) (keccak_chi a) ++ skipn (5 * row) a).
    assert (Hcur_len : length cur = 25%nat)
      by (unfold cur; rewrite length_app, length_firstn, length_skipn, keccak_chi_length; lia).
    set (b0v := nth_i64 a (5 * row + 0)%nat).
    set (b1v := nth_i64 a (5 * row + 1)%nat).
    set (b2v := nth_i64 a (5 * row + 2)%nat).
    set (b3v := nth_i64 a (5 * row + 3)%nat).
    set (b4v := nth_i64 a (5 * row + 4)%nat).
    assert (Hchi_nth : forall k, (k < 5)%nat ->
      nth_i64 (keccak_chi a) (5 * row + k)%nat =
      Int64.xor (nth_i64 a (5 * row + k)%nat)
        (Int64.and (Int64.not (nth_i64 a (5 * row + ((k + 1) mod 5))%nat))
                   (nth_i64 a (5 * row + ((k + 2) mod 5))%nat))).
    { intros k Hk. unfold keccak_chi, nth_i64.
      rewrite nth_map_seq by lia.
      replace ((5 * row + k) mod 5)%nat with k
        by (rewrite Nat.add_comm, Nat.mul_comm, Nat.Div0.mod_add, Nat.mod_small by lia; reflexivity).
      replace ((5 * row + k) / 5)%nat with row
        by (rewrite Nat.add_comm, Nat.mul_comm, Nat.div_add, Nat.div_small by lia; lia).
      f_equal; [f_equal; lia | f_equal; [f_equal; f_equal; lia | f_equal; lia]]. }
    set (c0 := Int64.xor b0v (Int64.and (Int64.not b1v) b2v)).
    set (c1 := Int64.xor b1v (Int64.and (Int64.not b2v) b3v)).
    set (c2 := Int64.xor b2v (Int64.and (Int64.not b3v) b4v)).
    set (c3 := Int64.xor b3v (Int64.and (Int64.not b4v) b0v)).
    set (c4 := Int64.xor b4v (Int64.and (Int64.not b0v) b1v)).
    assert (Hld_b : forall le_cur k,
      (1 <= k < 5)%nat ->
      le_cur ! _y = Some (Vint (Int.repr (Z.of_nat (5 * row)))) ->
      eval_expr ge e le_cur m
        (Ederef (Ebinop Oadd (Evar _a (tarray tulong 25))
                   (Ebinop Oadd (Etempvar _y tuint) (Econst_int (Int.repr (Z.of_nat k)) tuint) tuint)
                   (tptr tulong)) tulong)
        (Vlong (nth_i64 a (5 * row + k)%nat))).
    { intros le_cur k Hk Hyc.
      eapply eval_deref_load_u64 with (b := ba) (ofs := 0 + 8 * (Z.of_nat (5 * row) + Z.of_nat k)).
      - eapply eval_ptr_add_u64_u32;
          [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
           apply eval_var_local_array; apply e_keccak_a | reflexivity |
           eapply eval_u32_add; [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
                                 apply eval_Etempvar; exact Hyc | reflexivity | apply eval_Econst_int | reflexivity] | reflexivity].
      - change Ptrofs.max_unsigned with 18446744073709551615. lia.
      - replace (0 + 8 * (Z.of_nat (5 * row) + Z.of_nat k)) with (0 + 8 * Z.of_nat (5 * row + k)%nat) by lia.
        rewrite <- (nth_row_cur (keccak_chi a) a row k Halen (keccak_chi_length a) Hrlt ltac:(lia)).
        eapply words64_at_load'; [exact Hwa | rewrite length_app, length_firstn, length_skipn, keccak_chi_length; lia]. }
    set (le1 := PTree.set _b4 (Vlong b4v)
                  (PTree.set _b3 (Vlong b3v)
                    (PTree.set _b2 (Vlong b2v)
                      (PTree.set _b1 (Vlong b1v)
                        (PTree.set _b0 (Vlong b0v) le))))).
    destruct (writable_store_exists Mint64 m ba (8 * Z.of_nat (5 * row)) (Vlong c0)) as [m0 Hst0];
      [change (align_chunk Mint64) with 8; exists (Z.of_nat (5 * row)); lia
      | eapply writable_subrange; [exact Hwr | lia | change (size_chunk Mint64) with 8; lia] |].
    assert (Hf0 : mem_frame (outside_range ba 0 200) m m0)
      by (eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst0)]; change (size_chunk Mint64) with 8; lia).
    assert (Hwr0 : writable_region m0 ba 0 200) by (eapply mem_frame_writable_region; [exact Hf0 | eapply valid_block_of_writable; [exact Hwr | lia] | exact Hwr]).
    destruct (writable_store_exists Mint64 m0 ba (8 * Z.of_nat (5 * row + 1)) (Vlong c1)) as [m1 Hst1];
      [change (align_chunk Mint64) with 8; exists (Z.of_nat (5 * row + 1)); lia
      | eapply writable_subrange; [exact Hwr0 | lia | change (size_chunk Mint64) with 8; lia] |].
    assert (Hf1 : mem_frame (outside_range ba 0 200) m0 m1)
      by (eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst1)]; change (size_chunk Mint64) with 8; lia).
    assert (Hwr1 : writable_region m1 ba 0 200) by (eapply mem_frame_writable_region; [exact Hf1 | eapply valid_block_of_writable; [exact Hwr0 | lia] | exact Hwr0]).
    destruct (writable_store_exists Mint64 m1 ba (8 * Z.of_nat (5 * row + 2)) (Vlong c2)) as [m2 Hst2];
      [change (align_chunk Mint64) with 8; exists (Z.of_nat (5 * row + 2)); lia
      | eapply writable_subrange; [exact Hwr1 | lia | change (size_chunk Mint64) with 8; lia] |].
    assert (Hf2 : mem_frame (outside_range ba 0 200) m1 m2)
      by (eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst2)]; change (size_chunk Mint64) with 8; lia).
    assert (Hwr2 : writable_region m2 ba 0 200) by (eapply mem_frame_writable_region; [exact Hf2 | eapply valid_block_of_writable; [exact Hwr1 | lia] | exact Hwr1]).
    destruct (writable_store_exists Mint64 m2 ba (8 * Z.of_nat (5 * row + 3)) (Vlong c3)) as [m3 Hst3];
      [change (align_chunk Mint64) with 8; exists (Z.of_nat (5 * row + 3)); lia
      | eapply writable_subrange; [exact Hwr2 | lia | change (size_chunk Mint64) with 8; lia] |].
    assert (Hf3 : mem_frame (outside_range ba 0 200) m2 m3)
      by (eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst3)]; change (size_chunk Mint64) with 8; lia).
    assert (Hwr3 : writable_region m3 ba 0 200) by (eapply mem_frame_writable_region; [exact Hf3 | eapply valid_block_of_writable; [exact Hwr2 | lia] | exact Hwr2]).
    destruct (writable_store_exists Mint64 m3 ba (8 * Z.of_nat (5 * row + 4)) (Vlong c4)) as [m4 Hst4];
      [change (align_chunk Mint64) with 8; exists (Z.of_nat (5 * row + 4)); lia
      | eapply writable_subrange; [exact Hwr3 | lia | change (size_chunk Mint64) with 8; lia] |].
    assert (Hf4 : mem_frame (outside_range ba 0 200) m3 m4)
      by (eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst4)]; change (size_chunk Mint64) with 8; lia).
    assert (Hwr4 : writable_region m4 ba 0 200) by (eapply mem_frame_writable_region; [exact Hf4 | eapply valid_block_of_writable; [exact Hwr3 | lia] | exact Hwr3]).
    assert (Hf_row : mem_frame (outside_range ba 0 200) m m4)
      by (eapply mem_frame_trans; [exact Hf0 | eapply mem_frame_trans; [exact Hf1 | eapply mem_frame_trans; [exact Hf2 | eapply mem_frame_trans; [exact Hf3 | exact Hf4]]]]).
    assert (Hwa4 : words64_at m4 ba 0 (firstn (5 * S row) (keccak_chi a) ++ skipn (5 * S row) a)).
    { assert (Hw0 : words64_at m0 ba 0 (upd_nth cur (5 * row)%nat c0)) by (eapply words64_at_store; [lia | exact Hwa | rewrite Z.add_0_l; exact Hst0]).
      assert (Hw1 : words64_at m1 ba 0 (upd_nth (upd_nth cur (5 * row)%nat c0) (5 * row + 1)%nat c1)) by (eapply words64_at_store; [rewrite upd_nth_length; lia | exact Hw0 | rewrite Z.add_0_l; exact Hst1]).
      assert (Hw2 : words64_at m2 ba 0 (upd_nth (upd_nth (upd_nth cur (5 * row)%nat c0) (5 * row + 1)%nat c1) (5 * row + 2)%nat c2)) by (eapply words64_at_store; [rewrite !upd_nth_length; lia | exact Hw1 | rewrite Z.add_0_l; exact Hst2]).
      assert (Hw3 : words64_at m3 ba 0 (upd_nth (upd_nth (upd_nth (upd_nth cur (5 * row)%nat c0) (5 * row + 1)%nat c1) (5 * row + 2)%nat c2) (5 * row + 3)%nat c3)) by (eapply words64_at_store; [rewrite !upd_nth_length; lia | exact Hw2 | rewrite Z.add_0_l; exact Hst3]).
      assert (Hw4 : words64_at m4 ba 0 (upd_nth (upd_nth (upd_nth (upd_nth (upd_nth cur (5 * row)%nat c0) (5 * row + 1)%nat c1) (5 * row + 2)%nat c2) (5 * row + 3)%nat c3) (5 * row + 4)%nat c4)) by (eapply words64_at_store; [rewrite !upd_nth_length; lia | exact Hw3 | rewrite Z.add_0_l; exact Hst4]).
      replace c0 with (nth_i64 (keccak_chi a) (5 * row)%nat) in Hw4 by (replace (5 * row)%nat with (5 * row + 0)%nat by lia; rewrite Hchi_nth by lia; reflexivity).
      replace c1 with (nth_i64 (keccak_chi a) (5 * row + 1)%nat) in Hw4 by (rewrite Hchi_nth by lia; reflexivity).
      replace c2 with (nth_i64 (keccak_chi a) (5 * row + 2)%nat) in Hw4 by (rewrite Hchi_nth by lia; reflexivity).
      replace c3 with (nth_i64 (keccak_chi a) (5 * row + 3)%nat) in Hw4 by (rewrite Hchi_nth by lia; reflexivity).
      replace c4 with (nth_i64 (keccak_chi a) (5 * row + 4)%nat) in Hw4 by (rewrite Hchi_nth by lia; reflexivity).
      unfold cur in Hw4.
      rewrite upd5_row_advance in Hw4 by (first [exact Halen | apply keccak_chi_length | exact Hrlt]).
      exact Hw4. }
    set (le2 := PTree.set _y (Vint (Int.repr (Z.of_nat (5 * S row)))) le1).
    destruct (IH (S row) le2 m4 Halen ltac:(lia) Hwr4 Hwa4 ltac:(unfold le2; rewrite PTree.gss; reflexivity))
      as [le' [m' [Hloop [Hpres [Hwa' Hf_rest]]]]].
    assert (Hle1_y : le1 ! _y = Some (Vint (Int.repr (Z.of_nat (5 * row)))))
      by (unfold le1; rewrite !PTree.gso by neq_ident; exact Hly).
    exists le', m'. splits; [| | exact Hwa' | eapply mem_frame_trans; eauto].
    + eapply exec_for_iter with (le1 := le1) (m1 := m4) (le2 := le2) (m2 := m4).
      * eapply (eval_u32_cmp e le m Olt) with (x := Z.of_nat (5 * row)) (y := 25);
          [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
           apply eval_Etempvar; exact Hly | reflexivity | apply eval_Econst_int | reflexivity | left; reflexivity].
      * cbv beta iota. rewrite (proj2 (Z.ltb_lt (Z.of_nat (5 * row)) 25) ltac:(lia)). apply bool_val_of_bool.
      * eapply exec_seq with (le1 := PTree.set _b0 (Vlong b0v) le) (m1 := m);
          [apply exec_set; eapply eval_deref_load_u64 with (b := ba) (ofs := 0 + 8 * Z.of_nat (5 * row));
             [eapply eval_ptr_add_u64_u32; [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
                                            apply eval_var_local_array; apply e_keccak_a | reflexivity | apply eval_Etempvar; exact Hly | reflexivity]
             | change Ptrofs.max_unsigned with 18446744073709551615; lia
             | unfold b0v; rewrite <- (nth_row_cur (keccak_chi a) a row 0%nat Halen (keccak_chi_length a) Hrlt ltac:(lia));
               replace (5 * row + 0)%nat with (5 * row)%nat by lia; eapply words64_at_load'; [exact Hwa | rewrite length_app, length_firstn, length_skipn, keccak_chi_length; lia]] |].
        eapply exec_seq; [apply exec_set; apply (Hld_b _ 1%nat ltac:(lia)); rewrite PTree.gso by neq_ident; exact Hly |].
        eapply exec_seq; [apply exec_set; apply (Hld_b _ 2%nat ltac:(lia)); rewrite !PTree.gso by neq_ident; exact Hly |].
        eapply exec_seq; [apply exec_set; apply (Hld_b _ 3%nat ltac:(lia)); rewrite !PTree.gso by neq_ident; exact Hly |].
        eapply exec_seq; [apply exec_set; apply (Hld_b _ 4%nat ltac:(lia)); rewrite !PTree.gso by neq_ident; exact Hly |].
        fold le1.
        eapply exec_seq with (le1 := le1) (m1 := m0).
        { eapply exec_assign_deref_u64 with (b := ba) (ofs := 0 + 8 * Z.of_nat (5 * row)) (v := c0);
            [eapply eval_ptr_add_u64_u32; [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
                                           apply eval_var_local_array; apply e_keccak_a | reflexivity | apply eval_Etempvar; exact Hle1_y | reflexivity]
            | change Ptrofs.max_unsigned with 18446744073709551615; lia
            | unfold c0; apply (eval_u64_binop e le1 m Oxor);
                [apply eval_Etempvar; unfold le1; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity |
                 apply (eval_u64_binop e le1 m Oand);
                   [apply eval_u64_not; [apply eval_Etempvar; unfold le1; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity] | reflexivity |
                    apply eval_Etempvar; unfold le1; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity] | reflexivity]
            | reflexivity | rewrite Z.add_0_l; exact Hst0]. }
        eapply exec_seq with (le1 := le1) (m1 := m1).
        { eapply exec_assign_deref_u64 with (b := ba) (ofs := 0 + 8 * (Z.of_nat (5 * row) + 1)) (v := c1);
            [eapply eval_ptr_add_u64_u32; [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
                                           apply eval_var_local_array; apply e_keccak_a | reflexivity |
                                           eapply eval_u32_add; [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
                                                                 apply eval_Etempvar; exact Hle1_y | reflexivity | apply eval_Econst_int | reflexivity] | reflexivity]
            | change Ptrofs.max_unsigned with 18446744073709551615; lia
            | unfold c1; apply (eval_u64_binop e le1 m0 Oxor);
                [apply eval_Etempvar; unfold le1; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity |
                 apply (eval_u64_binop e le1 m0 Oand);
                   [apply eval_u64_not; [apply eval_Etempvar; unfold le1; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity] | reflexivity |
                    apply eval_Etempvar; unfold le1; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity] | reflexivity]
            | reflexivity | replace (0 + 8 * (Z.of_nat (5 * row) + 1)) with (8 * Z.of_nat (5 * row + 1)) by lia; exact Hst1]. }
        eapply exec_seq with (le1 := le1) (m1 := m2).
        { eapply exec_assign_deref_u64 with (b := ba) (ofs := 0 + 8 * (Z.of_nat (5 * row) + 2)) (v := c2);
            [eapply eval_ptr_add_u64_u32; [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
                                           apply eval_var_local_array; apply e_keccak_a | reflexivity |
                                           eapply eval_u32_add; [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
                                                                 apply eval_Etempvar; exact Hle1_y | reflexivity | apply eval_Econst_int | reflexivity] | reflexivity]
            | change Ptrofs.max_unsigned with 18446744073709551615; lia
            | unfold c2; apply (eval_u64_binop e le1 m1 Oxor);
                [apply eval_Etempvar; unfold le1; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity |
                 apply (eval_u64_binop e le1 m1 Oand);
                   [apply eval_u64_not; [apply eval_Etempvar; unfold le1; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity] | reflexivity |
                    apply eval_Etempvar; unfold le1; rewrite PTree.gss; reflexivity | reflexivity] | reflexivity]
            | reflexivity | replace (0 + 8 * (Z.of_nat (5 * row) + 2)) with (8 * Z.of_nat (5 * row + 2)) by lia; exact Hst2]. }
        eapply exec_seq with (le1 := le1) (m1 := m3).
        { eapply exec_assign_deref_u64 with (b := ba) (ofs := 0 + 8 * (Z.of_nat (5 * row) + 3)) (v := c3);
            [eapply eval_ptr_add_u64_u32; [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
                                           apply eval_var_local_array; apply e_keccak_a | reflexivity |
                                           eapply eval_u32_add; [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
                                                                 apply eval_Etempvar; exact Hle1_y | reflexivity | apply eval_Econst_int | reflexivity] | reflexivity]
            | change Ptrofs.max_unsigned with 18446744073709551615; lia
            | unfold c3; apply (eval_u64_binop e le1 m2 Oxor);
                [apply eval_Etempvar; unfold le1; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity |
                 apply (eval_u64_binop e le1 m2 Oand);
                   [apply eval_u64_not; [apply eval_Etempvar; unfold le1; rewrite PTree.gss; reflexivity | reflexivity] | reflexivity |
                    apply eval_Etempvar; unfold le1; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity] | reflexivity]
            | reflexivity | replace (0 + 8 * (Z.of_nat (5 * row) + 3)) with (8 * Z.of_nat (5 * row + 3)) by lia; exact Hst3]. }
        eapply exec_assign_deref_u64 with (b := ba) (ofs := 0 + 8 * (Z.of_nat (5 * row) + 4)) (v := c4);
          [eapply eval_ptr_add_u64_u32; [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
                                         apply eval_var_local_array; apply e_keccak_a | reflexivity |
                                         eapply eval_u32_add; [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
                                                               apply eval_Etempvar; exact Hle1_y | reflexivity | apply eval_Econst_int | reflexivity] | reflexivity]
          | change Ptrofs.max_unsigned with 18446744073709551615; lia
          | unfold c4; apply (eval_u64_binop e le1 m3 Oxor);
              [apply eval_Etempvar; unfold le1; rewrite PTree.gss; reflexivity | reflexivity |
               apply (eval_u64_binop e le1 m3 Oand);
                 [apply eval_u64_not; [apply eval_Etempvar; unfold le1; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity] | reflexivity |
                  apply eval_Etempvar; unfold le1; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity] | reflexivity]
          | reflexivity | replace (0 + 8 * (Z.of_nat (5 * row) + 4)) with (8 * Z.of_nat (5 * row + 4)) by lia; exact Hst4].
      * unfold le2. replace (Z.of_nat (5 * S row)) with (Z.of_nat (5 * row) + 5) by lia.
        apply exec_set.
        eapply eval_u32_add;
          [left; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
           apply eval_Etempvar; exact Hle1_y | reflexivity | apply eval_Econst_int | reflexivity].
      * exact Hloop.
    + intros id Hid. rewrite Hpres by exact Hid.
      unfold le2, le1. destruct Hid as [->|[->|[->| ->]]]; rewrite !PTree.gso by neq_ident; reflexivity.
Qed.

(* Step 2f: iota LFSR loop (j = 0..6) *)
Lemma keccak_iota_lfsr_loop : forall ba bc bd steps j rc lfsr le m,
  (j + steps = 7)%nat ->
  le ! _j = Some (Vint (Int.repr (Z.of_nat j))) ->
  le ! _rc = Some (Vlong rc) ->
  le ! _lfsr = Some (Vint (Int.repr (Byte.unsigned lfsr))) ->
  exists le',
    exec_stmt ge f_keccak_f1600 (e_keccak ba bc bd)
      (Sloop
        (Ssequence
          (Sifthenelse (Ebinop Olt (Etempvar _j tuint) (Econst_int (Int.repr 7) tuint) tint)
            Sskip Sbreak)
          (Ssequence
            (Sifthenelse (Ebinop Oand (Etempvar _lfsr tuchar) (Econst_int (Int.repr 1) tuint) tuint)
              (Sset _rc
                (Ebinop Oxor (Etempvar _rc tulong)
                  (Ebinop Oshl (Ecast (Econst_int (Int.repr 1) tuint) tulong)
                    (Ebinop Osub (Ebinop Oshl (Econst_int (Int.repr 1) tuint) (Etempvar _j tuint) tuint)
                                 (Econst_int (Int.repr 1) tuint) tuint) tulong) tulong))
              Sskip)
            (Ssequence
              (Sifthenelse (Ebinop Oand (Etempvar _lfsr tuchar) (Econst_int (Int.repr 128) tuint) tuint)
                (Sset _t'1 (Ecast (Econst_int (Int.repr 113) tuint) tuint))
                (Sset _t'1 (Ecast (Econst_int (Int.repr 0) tuint) tuint)))
              (Sset _lfsr
                (Ecast (Ecast (Ebinop Oxor (Ebinop Oshl (Etempvar _lfsr tuchar) (Econst_int (Int.repr 1) tuint) tint)
                                           (Etempvar _t'1 tuint) tuint) tuchar) tuchar)))))
        (Sset _j (Ebinop Oadd (Etempvar _j tuint) (Econst_int (Int.repr 1) tint) tuint)))
      le m le' m /\
    (forall id, id = _s \/ id = _rnd -> le' ! id = le ! id) /\
    le' ! _rc = Some (Vlong (fst (keccak_rc_loop j steps rc lfsr))) /\
    le' ! _lfsr = Some (Vint (Int.repr (Byte.unsigned (snd (keccak_rc_loop j steps rc lfsr))))).
Proof.
  intros ba bc bd steps.
  set (e := e_keccak ba bc bd).
  induction steps as [|steps IH]; intros j rc lfsr le m Hsum Hlj Hlrc Hllfsr.
  - assert (Hj7 : j = 7%nat) by lia. subst j.
    cbn [keccak_rc_loop fst snd].
    exists le. splits; [| auto | exact Hlrc | exact Hllfsr].
    eapply exec_for_done.
    + eapply (eval_u32_cmp e le m Olt) with (x := 7) (y := 7);
        [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
         apply eval_Etempvar; exact Hlj | reflexivity | apply eval_Econst_int | reflexivity | left; reflexivity].
    + apply bool_val_of_bool.
  - assert (Hjlt : (j < 7)%nat) by lia.
    pose proof (Byte.unsigned_range lfsr) as Hlb. change Byte.modulus with 256 in Hlb.
    assert (Hpow_b : 1 <= Z.shiftl 1 (Z.of_nat j) <= 64).
    { clear - Hjlt. do 7 (destruct j as [|j]; [simpl; lia |]). lia. }
    assert (Hland1_b : 0 <= Z.land (Byte.unsigned lfsr) 1 <= 1).
    { change (Z.land (Byte.unsigned lfsr) 1) with (Z.land (Byte.unsigned lfsr) (Z.ones 1)).
      rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound (Byte.unsigned lfsr) (2 ^ 1) ltac:(lia)) as Hm.
      change (2 ^ 1) with 2 in *. lia. }
    assert (Hland128_b : 0 <= Z.land (Byte.unsigned lfsr) 128 <= 255).
    { assert (Heq : Z.land (Byte.unsigned lfsr) 128 = if Z.testbit (Byte.unsigned lfsr) 7 then 128 else 0).
      { apply Z.bits_inj'. intros k Hk. rewrite Z.land_spec.
        destruct (Z.eq_dec k 7) as [-> | Hne].
        - destruct (Z.testbit (Byte.unsigned lfsr) 7); reflexivity.
        - change 128 with (2 ^ 7). rewrite Z.pow2_bits_false by lia.
          rewrite andb_false_r. destruct (Z.testbit (Byte.unsigned lfsr) 7);
          [rewrite Z.pow2_bits_false by lia; reflexivity | rewrite Z.bits_0; reflexivity]. }
      rewrite Heq. destruct (Z.testbit (Byte.unsigned lfsr) 7); lia. }
    set (rc' := if Z.eqb (Z.land (Byte.unsigned lfsr) 1) 0 then rc
                else Int64.xor rc (Int64.shl Int64.one (Int64.repr (Z.shiftl 1 (Z.of_nat j) - 1)))).
    set (le1 := if Z.eqb (Z.land (Byte.unsigned lfsr) 1) 0 then le
                else PTree.set _rc (Vlong rc') le).
    assert (Hs_rc : exec_stmt ge f_keccak_f1600 e
      (Sifthenelse (Ebinop Oand (Etempvar _lfsr tuchar) (Econst_int (Int.repr 1) tuint) tuint)
        (Sset _rc
          (Ebinop Oxor (Etempvar _rc tulong)
            (Ebinop Oshl (Ecast (Econst_int (Int.repr 1) tuint) tulong)
              (Ebinop Osub (Ebinop Oshl (Econst_int (Int.repr 1) tuint) (Etempvar _j tuint) tuint)
                           (Econst_int (Int.repr 1) tuint) tuint) tulong) tulong))
        Sskip)
      le m le1 m).
    { unfold le1, rc'. destruct (Z.eqb (Z.land (Byte.unsigned lfsr) 1) 0) eqn:E.
      - eapply exec_ifthenelse_false; [| | apply exec_skip].
        + eapply eval_u8_and_u32 with (y := 1); [change Int.max_unsigned with 4294967295; lia | apply eval_Etempvar; exact Hllfsr | reflexivity | apply eval_Econst_int | reflexivity].
        + simpl typeof. rewrite bool_val_u32_cond by (change Int.max_unsigned with 4294967295; lia). rewrite E. reflexivity.
      - eapply exec_ifthenelse_true.
        + eapply eval_u8_and_u32 with (y := 1); [change Int.max_unsigned with 4294967295; lia | apply eval_Etempvar; exact Hllfsr | reflexivity | apply eval_Econst_int | reflexivity].
        + simpl typeof. rewrite bool_val_u32_cond by (change Int.max_unsigned with 4294967295; lia). rewrite E. reflexivity.
        + apply exec_set. apply (eval_u64_binop e le m Oxor); [apply eval_Etempvar; exact Hlrc | reflexivity | | reflexivity].
          eapply eval_u64_shl; [left; reflexivity | lia | | reflexivity | | reflexivity].
          * replace Int64.one with (Int64.repr (Int.unsigned (Int.repr 1))) by reflexivity.
            eapply eval_cast_u32_to_u64; [apply eval_Econst_int | reflexivity].
          * eapply eval_u32_sub; [lia | change Int.max_unsigned with 4294967295; lia | | reflexivity | apply eval_Econst_int | reflexivity].
            eapply eval_u32_shl_z; [change Int.max_unsigned with 4294967295; lia | lia | apply eval_Econst_int | reflexivity | apply eval_Etempvar; exact Hlj | reflexivity]. }
    assert (Hle1_j : le1 ! _j = Some (Vint (Int.repr (Z.of_nat j))))
      by (unfold le1; destruct (Z.eqb (Z.land (Byte.unsigned lfsr) 1) 0); [exact Hlj | rewrite PTree.gso by neq_ident; exact Hlj]).
    assert (Hle1_lfsr : le1 ! _lfsr = Some (Vint (Int.repr (Byte.unsigned lfsr))))
      by (unfold le1; destruct (Z.eqb (Z.land (Byte.unsigned lfsr) 1) 0); [exact Hllfsr | rewrite PTree.gso by neq_ident; exact Hllfsr]).
    assert (Hle1_rc : le1 ! _rc = Some (Vlong rc'))
      by (unfold le1, rc'; destruct (Z.eqb (Z.land (Byte.unsigned lfsr) 1) 0); [exact Hlrc | rewrite PTree.gss; reflexivity]).
    set (fb := if Z.eqb (Z.land (Byte.unsigned lfsr) 128) 0 then 0 else 113).
    set (le2 := PTree.set _t'1 (Vint (Int.repr fb)) le1).
    assert (Hs_fb : exec_stmt ge f_keccak_f1600 e
      (Sifthenelse (Ebinop Oand (Etempvar _lfsr tuchar) (Econst_int (Int.repr 128) tuint) tuint)
        (Sset _t'1 (Ecast (Econst_int (Int.repr 113) tuint) tuint))
        (Sset _t'1 (Ecast (Econst_int (Int.repr 0) tuint) tuint)))
      le1 m le2 m).
    { unfold le2, fb. destruct (Z.eqb (Z.land (Byte.unsigned lfsr) 128) 0) eqn:E.
      - eapply exec_ifthenelse_false.
        + eapply eval_u8_and_u32 with (y := 128); [change Int.max_unsigned with 4294967295; lia | apply eval_Etempvar; exact Hle1_lfsr | reflexivity | apply eval_Econst_int | reflexivity].
        + simpl typeof. rewrite bool_val_u32_cond by (change Int.max_unsigned with 4294967295; lia). rewrite E. reflexivity.
        + apply exec_set. eapply eval_cast_u32_to_u32; [apply eval_Econst_int | reflexivity].
      - eapply exec_ifthenelse_true.
        + eapply eval_u8_and_u32 with (y := 128); [change Int.max_unsigned with 4294967295; lia | apply eval_Etempvar; exact Hle1_lfsr | reflexivity | apply eval_Econst_int | reflexivity].
        + simpl typeof. rewrite bool_val_u32_cond by (change Int.max_unsigned with 4294967295; lia). rewrite E. reflexivity.
        + apply exec_set. eapply eval_cast_u32_to_u32; [apply eval_Econst_int | reflexivity]. }
    set (lfsr' := lfsr_step lfsr).
    set (le3 := PTree.set _lfsr (Vint (Int.repr (Byte.unsigned lfsr'))) le2).
    set (le4 := PTree.set _j (Vint (Int.repr (Z.of_nat (S j)))) le3).
    assert (Hsh1_b : 0 <= Z.shiftl (Byte.unsigned lfsr) 1 <= Int.max_signed).
    { rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. change Int.max_signed with 2147483647. lia. }
    assert (Hfb_b : 0 <= fb <= Int.max_unsigned)
      by (unfold fb; destruct (Z.eqb (Z.land (Byte.unsigned lfsr) 128) 0); change Int.max_unsigned with 4294967295; lia).
    destruct (IH (S j) rc' lfsr' le4 m ltac:(lia)
                ltac:(unfold le4; rewrite PTree.gss; reflexivity)
                ltac:(unfold le4, le3, le2; rewrite !PTree.gso by neq_ident; exact Hle1_rc)
                ltac:(unfold le4, le3; rewrite PTree.gso, PTree.gss by neq_ident; reflexivity))
      as [le' [Hloop [Hpres [Hrc' Hlfsr']]]].
    cbn [keccak_rc_loop]. fold rc' lfsr'.
    exists le'. splits; [| | exact Hrc' | exact Hlfsr'].
    + eapply exec_for_iter with (le1 := le3) (m1 := m) (le2 := le4) (m2 := m).
      * eapply (eval_u32_cmp e le m Olt) with (x := Z.of_nat j) (y := 7);
          [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
           apply eval_Etempvar; exact Hlj | reflexivity | apply eval_Econst_int | reflexivity | left; reflexivity].
      * cbv beta iota. rewrite (proj2 (Z.ltb_lt (Z.of_nat j) 7) ltac:(lia)). apply bool_val_of_bool.
      * eapply exec_seq; [exact Hs_rc |].
        eapply exec_seq; [exact Hs_fb |].
        unfold le3, lfsr', lfsr_step. fold fb.
        apply exec_set.
        eapply eval_cast_u8_to_u8; [| reflexivity].
        eapply eval_cast_u32_to_u8; [| reflexivity].
        eapply eval_tint_xor_u32; [exact Hsh1_b | exact Hfb_b | | reflexivity | apply eval_Etempvar; unfold le2; rewrite PTree.gss; reflexivity | reflexivity].
        eapply eval_u8_shl_u32_tint; [lia | apply eval_Etempvar; unfold le2; rewrite PTree.gso by neq_ident; exact Hle1_lfsr | reflexivity | apply eval_Econst_int | reflexivity].
      * unfold le4. replace (Z.of_nat (S j)) with (Z.of_nat j + 1) by lia.
        apply exec_set.
        eapply eval_u32_add;
          [right; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
           apply eval_Etempvar; unfold le3, le2; rewrite !PTree.gso by neq_ident; exact Hle1_j | reflexivity |
           apply eval_Econst_int | reflexivity].
      * exact Hloop.
    + intros id Hid. rewrite Hpres by exact Hid.
      unfold le4, le3, le2, le1.
      destruct Hid as [-> | ->]; destruct (Z.eqb (Z.land (Byte.unsigned lfsr) 1) 0);
        rewrite !PTree.gso by neq_ident; reflexivity.
Qed.

(* Step 2g: outer 24-round loop *)
Local Opaque keccak_rhopi_loop.

Lemma keccak_rhopi_loop_24_eq_spec : forall a,
  length a = 25%nat ->
  keccak_rhopi_loop 1%nat 24%nat 1%nat 0%nat (keccak_rhopi_r_at (1 - 1)%nat) (nth_i64 a 1) a =
  keccak_pi (keccak_rho a).
Proof.
  intros a Hlen.
  assert (Hr : keccak_rhopi_r_at (1 - 1)%nat = 0) by reflexivity.
  rewrite Hr.
  exact (keccak_rhopi_impl_eq_spec a Hlen).
Qed.

Lemma keccak_rounds_clight_loop : forall ba bc bd steps rnd a le m,
  ba <> bc -> ba <> bd -> bc <> bd ->
  (rnd + steps = 24)%nat ->
  length a = 25%nat ->
  writable_region m ba 0 200 ->
  writable_region m bc 0 40 ->
  writable_region m bd 0 40 ->
  words64_at m ba 0 a ->
  le ! _rnd = Some (Vint (Int.repr (Z.of_nat rnd))) ->
  le ! _lfsr = Some (Vint (Int.repr (Byte.unsigned (keccak_lfsr_after rnd Byte.one)))) ->
  exists le' m',
    exec_stmt ge f_keccak_f1600 (e_keccak ba bc bd)
      (match fn_body f_keccak_f1600 with
       | Ssequence _ (Ssequence _ (Ssequence (Ssequence _ loop_stmt) _)) => loop_stmt
       | _ => Sskip
       end)
      le m le' m' /\
    le' ! _s = le ! _s /\
    words64_at m' ba 0 (keccak_rounds_spec rnd steps a) /\
    mem_frame (fun b _ => b <> ba /\ b <> bc /\ b <> bd) m m'.
Proof.
  intros ba bc bd steps.
  set (e := e_keccak ba bc bd).
  induction steps as [|steps IH]; intros rnd a le m Hne_ac Hne_ad Hne_cd Hsum Halen Hwra Hwrc Hwrd Hwa Hlrnd Hllfsr.
  - assert (Hr24 : rnd = 24%nat) by lia. subst rnd.
    cbn [keccak_rounds_spec].
    exists le, m. splits; [| reflexivity | exact Hwa | apply mem_frame_refl].
    cbn [fn_body f_keccak_f1600].
    eapply exec_for_done.
    + eapply (eval_u32_cmp e le m Olt) with (x := 24) (y := 24);
        [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
         apply eval_Etempvar; exact Hlrnd | reflexivity | apply eval_Econst_int | reflexivity | left; reflexivity].
    + apply bool_val_of_bool.
  - assert (Hrlt : (rnd < 24)%nat) by lia.
    set (le_rcr := PTree.set _r (Vint (Int.repr 0)) (PTree.set _rc (Vlong Int64.zero) le)).
    (* Theta C *)
    destruct (keccak_theta_C_loop ba bc bd a 5%nat 0%nat (PTree.set _x (Vint (Int.repr 0)) le_rcr) m
                Hne_ac Halen eq_refl Hwrc Hwa (words64_at_nil m bc 0 ltac:(exists 0; lia))
                ltac:(rewrite PTree.gss; reflexivity))
      as [le_c [m_c [HthC [Hp_c [Hwc_c Hf_c]]]]].
    assert (Hwa_c : words64_at m_c ba 0 a) by (eapply mem_frame_words64_at; [exact Hf_c | intros p _; left; exact Hne_ac | exact Hwa]).
    assert (Hwra_c : writable_region m_c ba 0 200) by (eapply mem_frame_writable_region; [exact Hf_c | eapply valid_block_of_writable; [exact Hwra | lia] | exact Hwra]).
    assert (Hwrc_c : writable_region m_c bc 0 40) by (eapply mem_frame_writable_region; [exact Hf_c | eapply valid_block_of_writable; [exact Hwrc | lia] | exact Hwrc]).
    assert (Hwrd_c : writable_region m_c bd 0 40) by (eapply mem_frame_writable_region; [exact Hf_c | eapply valid_block_of_writable; [exact Hwrd | lia] | exact Hwrd]).
    (* Theta D (5 slots) *)
    destruct (keccak_theta_D_slot ba bc bd a 0%nat 4%nat 1%nat _t'25 _t'26 _t'27 nil le_c m_c
                Hne_cd ltac:(lia) ltac:(lia) ltac:(lia) eq_refl eq_refl ltac:(neq_ident) ltac:(neq_ident) ltac:(neq_ident)
                Hwrd_c Hwc_c (words64_at_nil m_c bd 0 ltac:(exists 0; lia)) eq_refl)
      as [le_d0 [m_d0 [Hd0 [Hp_d0 [Hwc_d0 [Hwd_d0 [Hwrd_d0 Hf_d0]]]]]]].
    destruct (keccak_theta_D_slot ba bc bd a 1%nat 0%nat 2%nat _t'22 _t'23 _t'24 _ le_d0 m_d0
                Hne_cd ltac:(lia) ltac:(lia) ltac:(lia) eq_refl eq_refl ltac:(neq_ident) ltac:(neq_ident) ltac:(neq_ident)
                Hwrd_d0 Hwc_d0 Hwd_d0 eq_refl)
      as [le_d1 [m_d1 [Hd1 [Hp_d1 [Hwc_d1 [Hwd_d1 [Hwrd_d1 Hf_d1]]]]]]].
    destruct (keccak_theta_D_slot ba bc bd a 2%nat 1%nat 3%nat _t'19 _t'20 _t'21 _ le_d1 m_d1
                Hne_cd ltac:(lia) ltac:(lia) ltac:(lia) eq_refl eq_refl ltac:(neq_ident) ltac:(neq_ident) ltac:(neq_ident)
                Hwrd_d1 Hwc_d1 Hwd_d1 eq_refl)
      as [le_d2 [m_d2 [Hd2 [Hp_d2 [Hwc_d2 [Hwd_d2 [Hwrd_d2 Hf_d2]]]]]]].
    destruct (keccak_theta_D_slot ba bc bd a 3%nat 2%nat 4%nat _t'16 _t'17 _t'18 _ le_d2 m_d2
                Hne_cd ltac:(lia) ltac:(lia) ltac:(lia) eq_refl eq_refl ltac:(neq_ident) ltac:(neq_ident) ltac:(neq_ident)
                Hwrd_d2 Hwc_d2 Hwd_d2 eq_refl)
      as [le_d3 [m_d3 [Hd3 [Hp_d3 [Hwc_d3 [Hwd_d3 [Hwrd_d3 Hf_d3]]]]]]].
    destruct (keccak_theta_D_slot ba bc bd a 4%nat 3%nat 0%nat _t'13 _t'14 _t'15 _ le_d3 m_d3
                Hne_cd ltac:(lia) ltac:(lia) ltac:(lia) eq_refl eq_refl ltac:(neq_ident) ltac:(neq_ident) ltac:(neq_ident)
                Hwrd_d3 Hwc_d3 Hwd_d3 eq_refl)
      as [le_d4 [m_d4 [Hd4 [Hp_d4 [_ [Hwd_d4 [Hwrd_d4 Hf_d4]]]]]]].
    assert (Hf_d : mem_frame (outside_range bd 0 40) m_c m_d4)
      by (eapply mem_frame_trans; [exact Hf_d0 | eapply mem_frame_trans; [exact Hf_d1 | eapply mem_frame_trans; [exact Hf_d2 | eapply mem_frame_trans; [exact Hf_d3 | exact Hf_d4]]]]).
    assert (Hwa_d : words64_at m_d4 ba 0 a) by (eapply mem_frame_words64_at; [exact Hf_d | intros p _; left; exact Hne_ad | exact Hwa_c]).
    assert (Hwra_d : writable_region m_d4 ba 0 200) by (eapply mem_frame_writable_region; [exact Hf_d | eapply valid_block_of_writable; [exact Hwra_c | lia] | exact Hwra_c]).
    assert (Hwrc_d : writable_region m_d4 bc 0 40) by (eapply mem_frame_writable_region; [exact Hf_d | eapply valid_block_of_writable; [exact Hwrc_c | lia] | exact Hwrc_c]).
    (* Theta apply *)
    destruct (keccak_theta_apply_loop ba bc bd a 5%nat 0%nat (PTree.set _y (Vint (Int.repr 0)) le_d4) m_d4
                Hne_ad Halen eq_refl Hwra_d Hwa_d Hwd_d4 ltac:(rewrite PTree.gss; reflexivity))
      as [le_th [m_th [HthA [Hp_th [Hwa_th Hf_th]]]]].
    assert (Hwra_th : writable_region m_th ba 0 200) by (eapply mem_frame_writable_region; [exact Hf_th | eapply valid_block_of_writable; [exact Hwra_d | lia] | exact Hwra_d]).
    assert (Hwrc_th : writable_region m_th bc 0 40) by (eapply mem_frame_writable_region; [exact Hf_th | eapply valid_block_of_writable; [exact Hwrc_d | lia] | exact Hwrc_d]).
    assert (Hwrd_th : writable_region m_th bd 0 40) by (eapply mem_frame_writable_region; [exact Hf_th | eapply valid_block_of_writable; [exact Hwrd_d4 | lia] | exact Hwrd_d4]).
    (* Check preserved temps in le_th *)
    assert (Hp_to_th : forall id, id = _s \/ id = _lfsr \/ id = _rnd \/ id = _rc \/ id = _r -> le_th ! id = le_rcr ! id).
    { intros id Hid. rewrite Hp_th by exact Hid.
      destruct Hid as [->|[->|[->|[->| ->]]]];
        rewrite PTree.gso by neq_ident;
        rewrite Hp_d4, Hp_d3, Hp_d2, Hp_d1, Hp_d0 by neq_ident;
        rewrite Hp_c by auto; rewrite PTree.gso by neq_ident; reflexivity. }
    (* Rho + Pi *)
    remember (keccak_theta a) as a_th eqn:Ha_th in *.
    assert (Ha_th_len : length a_th = 25%nat) by (rewrite Ha_th; apply keccak_theta_length).
    set (le_rp0 := PTree.set _cur (Vlong (nth_i64 a_th 1))
                     (PTree.set _y (Vint (Int.repr 0))
                       (PTree.set _x (Vint (Int.repr 1)) le_th))).
    destruct (keccak_rhopi_clight_loop ba bc bd 24%nat 1%nat 1%nat 0%nat (nth_i64 a_th 1) a_th
                (PTree.set _t (Vint (Int.repr 1)) le_rp0) m_th
                ltac:(lia) eq_refl ltac:(lia) ltac:(lia) Ha_th_len Hwra_th Hwa_th
                ltac:(rewrite PTree.gss; reflexivity)
                ltac:(unfold le_rp0; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity)
                ltac:(unfold le_rp0; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity)
                ltac:(unfold le_rp0; rewrite !PTree.gso by neq_ident; rewrite Hp_to_th by auto; unfold le_rcr; rewrite PTree.gss; reflexivity)
                ltac:(unfold le_rp0; rewrite PTree.gso, PTree.gss by neq_ident; reflexivity))
      as [le_rp [m_rp [Hrp [Hp_rp [Hwa_rp Hf_rp]]]]].
    rewrite keccak_rhopi_loop_24_eq_spec in Hwa_rp by exact Ha_th_len.
    assert (Hwra_rp : writable_region m_rp ba 0 200) by (eapply mem_frame_writable_region; [exact Hf_rp | eapply valid_block_of_writable; [exact Hwra_th | lia] | exact Hwra_th]).
    assert (Hwrc_rp : writable_region m_rp bc 0 40) by (eapply mem_frame_writable_region; [exact Hf_rp | eapply valid_block_of_writable; [exact Hwrc_th | lia] | exact Hwrc_th]).
    assert (Hwrd_rp : writable_region m_rp bd 0 40) by (eapply mem_frame_writable_region; [exact Hf_rp | eapply valid_block_of_writable; [exact Hwrd_th | lia] | exact Hwrd_th]).
    (* Chi *)
    remember (keccak_pi (keccak_rho a_th)) as a_rp eqn:Ha_rp in *.
    assert (Ha_rp_len : length a_rp = 25%nat) by (rewrite Ha_rp; apply keccak_pi_length).
    destruct (keccak_chi_loop ba bc bd a_rp 5%nat 0%nat (PTree.set _y (Vint (Int.repr 0)) le_rp) m_rp
                Ha_rp_len eq_refl Hwra_rp Hwa_rp ltac:(rewrite PTree.gss; reflexivity))
      as [le_chi [m_chi [Hchi [Hp_chi [Hwa_chi Hf_chi]]]]].
    assert (Hwra_chi : writable_region m_chi ba 0 200) by (eapply mem_frame_writable_region; [exact Hf_chi | eapply valid_block_of_writable; [exact Hwra_rp | lia] | exact Hwra_rp]).
    assert (Hwrc_chi : writable_region m_chi bc 0 40) by (eapply mem_frame_writable_region; [exact Hf_chi | eapply valid_block_of_writable; [exact Hwrc_rp | lia] | exact Hwrc_rp]).
    assert (Hwrd_chi : writable_region m_chi bd 0 40) by (eapply mem_frame_writable_region; [exact Hf_chi | eapply valid_block_of_writable; [exact Hwrd_rp | lia] | exact Hwrd_rp]).
    assert (Hp_to_chi : forall id, id = _s \/ id = _lfsr \/ id = _rnd \/ id = _rc -> le_chi ! id = le_rcr ! id).
    { intros id Hid. rewrite Hp_chi by exact Hid.
      destruct Hid as [->|[->|[->| ->]]];
        rewrite PTree.gso by neq_ident; rewrite Hp_rp by auto;
        unfold le_rp0; rewrite !PTree.gso by neq_ident; apply Hp_to_th; auto. }
    (* Iota LFSR *)
    destruct (keccak_iota_lfsr_loop ba bc bd 7%nat 0%nat Int64.zero (keccak_lfsr_after rnd Byte.one)
                (PTree.set _j (Vint (Int.repr 0)) le_chi) m_chi eq_refl
                ltac:(rewrite PTree.gss; reflexivity)
                ltac:(rewrite PTree.gso by neq_ident; rewrite Hp_to_chi by auto; unfold le_rcr; rewrite PTree.gso, PTree.gss by neq_ident; reflexivity)
                ltac:(rewrite PTree.gso by neq_ident; rewrite Hp_to_chi by auto; unfold le_rcr; rewrite !PTree.gso by neq_ident; exact Hllfsr))
      as [le_io [Hio [Hp_io [Hrc_io Hlfsr_io]]]].
    rewrite keccak_rc_at_round in Hrc_io by exact Hrlt.
    rewrite keccak_lfsr_after_S in Hlfsr_io.
    (* a[0] ^= rc *)
    remember (keccak_chi a_rp) as a_chi eqn:Ha_chi in *.
    assert (Ha_chi_len : length a_chi = 25%nat) by (rewrite Ha_chi; apply keccak_chi_length).
    set (a0_new := Int64.xor (nth_i64 a_chi 0) (nth_i64 KECCAK_RC rnd)).
    destruct (writable_store_exists Mint64 m_chi ba 0 (Vlong a0_new)) as [m_end Hst_end];
      [exists 0; lia | eapply writable_subrange; [exact Hwra_chi | lia | change (size_chunk Mint64) with 8; lia] |].
    assert (Hf_end : mem_frame (outside_range ba 0 200) m_chi m_end)
      by (eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst_end)]; change (size_chunk Mint64) with 8; lia).
    assert (Hwra_end : writable_region m_end ba 0 200) by (eapply mem_frame_writable_region; [exact Hf_end | eapply valid_block_of_writable; [exact Hwra_chi | lia] | exact Hwra_chi]).
    assert (Hwrc_end : writable_region m_end bc 0 40) by (eapply mem_frame_writable_region; [exact Hf_end | eapply valid_block_of_writable; [exact Hwrc_chi | lia] | exact Hwrc_chi]).
    assert (Hwrd_end : writable_region m_end bd 0 40) by (eapply mem_frame_writable_region; [exact Hf_end | eapply valid_block_of_writable; [exact Hwrd_chi | lia] | exact Hwrd_chi]).
    assert (Hwa_end : words64_at m_end ba 0 (keccak_round_spec a rnd)).
    { replace (keccak_round_spec a rnd) with (upd_nth a_chi 0 a0_new)
        by (unfold keccak_round_spec, keccak_iota, a0_new; rewrite <- Ha_th, <- Ha_rp, <- Ha_chi; reflexivity).
      eapply words64_at_store; [lia | exact Hwa_chi | exact Hst_end]. }
    assert (Hf_step : mem_frame (fun b _ => b <> ba /\ b <> bc /\ b <> bd) m m_end).
    { eapply mem_frame_trans; [eapply mem_frame_weaken; [| exact Hf_c]; intros b p [_ [H _]]; left; exact H |].
      eapply mem_frame_trans; [eapply mem_frame_weaken; [| exact Hf_d]; intros b p [_ [_ H]]; left; exact H |].
      eapply mem_frame_trans; [eapply mem_frame_weaken; [| exact Hf_th]; intros b p [H _]; left; exact H |].
      eapply mem_frame_trans; [eapply mem_frame_weaken; [| exact Hf_rp]; intros b p [H _]; left; exact H |].
      eapply mem_frame_trans; [eapply mem_frame_weaken; [| exact Hf_chi]; intros b p [H _]; left; exact H |].
      eapply mem_frame_weaken; [| exact Hf_end]; intros b p [H _]; left; exact H. }
    set (le_a0 := PTree.set _t'2 (Vlong (nth_i64 a_chi 0)) le_io).
    set (le_next := PTree.set _rnd (Vint (Int.repr (Z.of_nat (S rnd)))) le_a0).
    assert (Hle_io_rnd : le_io ! _rnd = Some (Vint (Int.repr (Z.of_nat rnd)))).
    { rewrite Hp_io by auto. rewrite PTree.gso by neq_ident.
      rewrite Hp_to_chi by auto. unfold le_rcr. rewrite !PTree.gso by neq_ident. exact Hlrnd. }
    assert (Hle_io_s : le_io ! _s = le ! _s).
    { rewrite Hp_io by auto. rewrite PTree.gso by neq_ident.
      rewrite Hp_to_chi by auto. unfold le_rcr. rewrite !PTree.gso by neq_ident. reflexivity. }
    destruct (IH (S rnd) (keccak_round_spec a rnd) le_next m_end
                Hne_ac Hne_ad Hne_cd ltac:(lia) (keccak_round_spec_length a rnd)
                Hwra_end Hwrc_end Hwrd_end Hwa_end
                ltac:(unfold le_next; rewrite PTree.gss; reflexivity)
                ltac:(unfold le_next, le_a0; rewrite !PTree.gso by neq_ident; exact Hlfsr_io))
      as [le' [m' [Hloop [Hs' [Hwa' Hf_rest]]]]].
    cbn [keccak_rounds_spec].
    exists le', m'. splits; [| | exact Hwa' | eapply mem_frame_trans; eauto].
    + cbn [fn_body f_keccak_f1600].
      eapply exec_for_iter with (le1 := le_a0) (m1 := m_end) (le2 := le_next) (m2 := m_end).
      * eapply (eval_u32_cmp e le m Olt) with (x := Z.of_nat rnd) (y := 24);
          [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
           apply eval_Etempvar; exact Hlrnd | reflexivity | apply eval_Econst_int | reflexivity | left; reflexivity].
      * cbv beta iota. rewrite (proj2 (Z.ltb_lt (Z.of_nat rnd) 24) ltac:(lia)). apply bool_val_of_bool.
      * eapply exec_seq; [apply exec_set; change Int64.zero with (Int64.repr (Int.unsigned (Int.repr 0))); eapply eval_cast_u32_to_u64; [apply eval_Econst_int | reflexivity] |].
        eapply exec_seq with (le1 := le_rcr) (m1 := m); [unfold le_rcr; apply exec_set; apply eval_Econst_int |].
        eapply exec_seq; [eapply exec_seq; [apply exec_set; apply eval_Econst_int | exact HthC] |].
        eapply exec_seq; [exact Hd0 |].
        eapply exec_seq; [exact Hd1 |].
        eapply exec_seq; [exact Hd2 |].
        eapply exec_seq; [exact Hd3 |].
        eapply exec_seq; [exact Hd4 |].
        eapply exec_seq; [eapply exec_seq; [apply exec_set; apply eval_Econst_int | exact HthA] |].
        eapply exec_seq; [apply exec_set; apply eval_Econst_int |].
        eapply exec_seq; [apply exec_set; apply eval_Econst_int |].
        eapply exec_seq with (le1 := le_rp0) (m1 := m_th).
        { unfold le_rp0. apply exec_set. eapply eval_deref_load_u64 with (b := ba) (ofs := 0 + 8 * 1);
            [eapply eval_ptr_add_u64_u32; [right; exists 25; reflexivity | right; reflexivity | change Int.max_signed with 2147483647; lia |
                                           apply eval_var_local_array; apply e_keccak_a | reflexivity | apply eval_Econst_int | reflexivity]
            | change Ptrofs.max_unsigned with 18446744073709551615; lia
            | change (0 + 8 * 1) with (0 + 8 * Z.of_nat 1); eapply words64_at_load'; [exact Hwa_th | lia]]. }
        eapply exec_seq; [eapply exec_seq; [apply exec_set; apply eval_Econst_int | exact Hrp] |].
        eapply exec_seq; [eapply exec_seq; [apply exec_set; apply eval_Econst_int | exact Hchi] |].
        eapply exec_seq; [eapply exec_seq; [apply exec_set; apply eval_Econst_int | exact Hio] |].
        eapply exec_seq.
        { unfold le_a0. apply exec_set.
          eapply eval_deref_load_u64 with (b := ba) (ofs := 0 + 8 * 0);
            [eapply eval_ptr_add_u64_u32; [right; exists 25; reflexivity | right; reflexivity | change Int.max_signed with 2147483647; lia |
                                           apply eval_var_local_array; apply e_keccak_a | reflexivity | apply eval_Econst_int | reflexivity]
            | change Ptrofs.max_unsigned with 18446744073709551615; lia
            | change (0 + 8 * 0) with (0 + 8 * Z.of_nat 0); eapply words64_at_load'; [exact Hwa_chi | lia]]. }
        eapply exec_assign_deref_u64 with (b := ba) (ofs := 0 + 8 * 0) (v := a0_new);
          [eapply eval_ptr_add_u64_u32; [right; exists 25; reflexivity | right; reflexivity | change Int.max_signed with 2147483647; lia |
                                         apply eval_var_local_array; apply e_keccak_a | reflexivity | apply eval_Econst_int | reflexivity]
          | change Ptrofs.max_unsigned with 18446744073709551615; lia
          | unfold a0_new; apply (eval_u64_binop e le_a0 m_chi Oxor);
              [apply eval_Etempvar; unfold le_a0; rewrite PTree.gss; reflexivity | reflexivity |
               apply eval_Etempvar; unfold le_a0; rewrite PTree.gso by neq_ident; exact Hrc_io | reflexivity]
          | reflexivity | exact Hst_end].
      * unfold le_next. replace (Z.of_nat (S rnd)) with (Z.of_nat rnd + 1) by lia.
        apply exec_set.
        eapply eval_u32_add;
          [right; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
           apply eval_Etempvar; unfold le_a0; rewrite PTree.gso by neq_ident; exact Hle_io_rnd | reflexivity |
           apply eval_Econst_int | reflexivity].
      * exact Hloop.
    + rewrite Hs'. unfold le_next, le_a0. rewrite !PTree.gso by neq_ident. exact Hle_io_s.
Qed.

Local Opaque keccak_rounds_spec.

Lemma keccak_f1600_correct : forall m bs os s,
  memcpy_spec ge ->
  (8 | os) ->
  0 <= os -> os + 200 <= Ptrofs.max_unsigned ->
  length s = 25%nat ->
  writable_region m bs os 200 ->
  words64_at m bs os s ->
  exists m',
    exec_call_cc ge (Internal f_keccak_f1600) [Vptr bs (Ptrofs.repr os)] m Vundef m' /\
    words64_at m' bs os (keccak_f1600_spec s) /\
    mem_frame (outside_range bs os 200) m m'.
Proof.
  intros m bs os s Hmc Hal Hos1 Hos2 Hslen Hwrs Hws.
  assert (Hvb_s : Mem.valid_block m bs) by (eapply valid_block_of_writable; [exact Hwrs | lia]).
  destruct (Mem.alloc m 0 (sizeof ge (tarray tulong 25))) as [m1 ba] eqn:Ha1.
  destruct (Mem.alloc m1 0 (sizeof ge (tarray tulong 5))) as [m2 bc] eqn:Ha2.
  destruct (Mem.alloc m2 0 (sizeof ge (tarray tulong 5))) as [m3 bd] eqn:Ha3.
  change (sizeof ge (tarray tulong 25)) with 200 in Ha1.
  change (sizeof ge (tarray tulong 5)) with 40 in Ha2, Ha3.
  assert (Hnf_a : ~ Mem.valid_block m ba) by (eapply Mem.fresh_block_alloc; eauto).
  assert (Hnf_c1 : ~ Mem.valid_block m1 bc) by (eapply Mem.fresh_block_alloc; eauto).
  assert (Hnf_d2 : ~ Mem.valid_block m2 bd) by (eapply Mem.fresh_block_alloc; eauto).
  assert (Hnf_c : ~ Mem.valid_block m bc) by (intro H; apply Hnf_c1; eapply Mem.valid_block_alloc; eauto).
  assert (Hnf_d : ~ Mem.valid_block m bd) by (intro H; apply Hnf_d2; eapply Mem.valid_block_alloc; [exact Ha2 | eapply Mem.valid_block_alloc; eauto]).
  assert (Hva1 : Mem.valid_block m1 ba) by (eapply Mem.valid_new_block; eauto).
  assert (Hva2 : Mem.valid_block m2 ba) by (eapply Mem.valid_block_alloc; eauto).
  assert (Hva3 : Mem.valid_block m3 ba) by (eapply Mem.valid_block_alloc; eauto).
  assert (Hvc2 : Mem.valid_block m2 bc) by (eapply Mem.valid_new_block; eauto).
  assert (Hvc3 : Mem.valid_block m3 bc) by (eapply Mem.valid_block_alloc; eauto).
  assert (Hvd3 : Mem.valid_block m3 bd) by (eapply Mem.valid_new_block; eauto).
  assert (Hne_ac : ba <> bc) by (intro Heq; subst; contradiction).
  assert (Hne_ad : ba <> bd) by (intro Heq; subst; contradiction).
  assert (Hne_cd : bc <> bd) by (intro Heq; subst; contradiction).
  assert (Hne_as : ba <> bs) by (intro Heq; subst; contradiction).
  assert (Hne_cs : bc <> bs) by (intro Heq; subst; contradiction).
  assert (Hne_ds : bd <> bs) by (intro Heq; subst; contradiction).
  assert (Hfa3 : Mem.range_perm m3 ba 0 200 Cur Freeable).
  { intros p Hp. eapply Mem.perm_alloc_1; [exact Ha3 | eapply Mem.perm_alloc_1; [exact Ha2 | eapply alloc_freeable; eauto]]. }
  assert (Hfc3 : Mem.range_perm m3 bc 0 40 Cur Freeable).
  { intros p Hp. eapply Mem.perm_alloc_1; [exact Ha3 | eapply alloc_freeable; eauto]. }
  assert (Hfd3 : Mem.range_perm m3 bd 0 40 Cur Freeable) by (eapply alloc_freeable; eauto).
  assert (Hwra3 : writable_region m3 ba 0 200) by (intros p Hp; apply Mem.perm_implies with Freeable; [apply Hfa3; exact Hp | constructor]).
  assert (Hwrc3 : writable_region m3 bc 0 40) by (intros p Hp; apply Mem.perm_implies with Freeable; [apply Hfc3; exact Hp | constructor]).
  assert (Hwrd3 : writable_region m3 bd 0 40) by (intros p Hp; apply Mem.perm_implies with Freeable; [apply Hfd3; exact Hp | constructor]).
  assert (Hall_f : mem_frame (fun b _ => b <> ba /\ b <> bc /\ b <> bd) m m3).
  { eapply mem_frame_trans; [eapply mem_frame_weaken; [| eapply mem_frame_alloc; exact Ha1]; intros b p [H _]; exact H |].
    eapply mem_frame_trans; [eapply mem_frame_weaken; [| eapply mem_frame_alloc; exact Ha2]; intros b p [_ [H _]]; exact H |].
    eapply mem_frame_weaken; [| eapply mem_frame_alloc; exact Ha3]; intros b p [_ [_ H]]; exact H. }
  assert (Hws3 : words64_at m3 bs os s) by (eapply mem_frame_words64_at; [exact Hall_f | intros p _; repeat split; congruence | exact Hws]).
  assert (Hwrs3 : writable_region m3 bs os 200) by (eapply mem_frame_writable_region; [exact Hall_f | exact Hvb_s | exact Hwrs]).
  assert (Hvb_s3 : Mem.valid_block m3 bs) by (eapply mem_frame_valid_block; [exact Hall_f | exact Hvb_s]).
  (* memcpy(a, s, 200) *)
  destruct (writable_storebytes_exists m3 ba 0 (encode_i64_list s)) as [m4 Hsb4].
  { rewrite encode_i64_list_length, Hslen. exact Hwra3. }
  assert (Hf34 : mem_frame (outside_range ba 0 200) m3 m4).
  { pose proof (mem_frame_storebytes _ _ _ _ _ Hsb4) as H. rewrite encode_i64_list_length, Hslen in H. exact H. }
  assert (Hwa4 : words64_at m4 ba 0 s) by (eapply words64_at_storebytes; [exists 0; lia | exact Hsb4]).
  assert (Hwra4 : writable_region m4 ba 0 200) by (eapply mem_frame_writable_region; [exact Hf34 | exact Hva3 | exact Hwra3]).
  assert (Hwrc4 : writable_region m4 bc 0 40) by (eapply mem_frame_writable_region; [exact Hf34 | exact Hvc3 | exact Hwrc3]).
  assert (Hwrd4 : writable_region m4 bd 0 40) by (eapply mem_frame_writable_region; [exact Hf34 | exact Hvd3 | exact Hwrd3]).
  (* 24 rounds *)
  set (le0 := PTree.set _s (Vptr bs (Ptrofs.repr os)) (create_undef_temps (fn_temps f_keccak_f1600))).
  set (le1 := PTree.set _lfsr (Vint (Int.repr (Byte.unsigned Byte.one))) le0).
  destruct (keccak_rounds_clight_loop ba bc bd 24%nat 0%nat s (PTree.set _rnd (Vint (Int.repr 0)) le1) m4
              Hne_ac Hne_ad Hne_cd eq_refl Hslen Hwra4 Hwrc4 Hwrd4 Hwa4
              ltac:(rewrite PTree.gss; reflexivity)
              ltac:(rewrite PTree.gso by neq_ident; unfold le1; rewrite PTree.gss; reflexivity))
    as [le2 [m5 [Hrounds [Hle2_s [Hwa5 Hf45]]]]].
  change (keccak_rounds_spec 0 24 s) with (keccak_f1600_spec s) in Hwa5.
  assert (Hf35 : mem_frame (fun b _ => b <> ba /\ b <> bc /\ b <> bd) m3 m5).
  { eapply mem_frame_trans; [eapply mem_frame_weaken; [| exact Hf34]; intros b p [H _]; left; exact H | exact Hf45]. }
  assert (Hwrs5 : writable_region m5 bs os 200) by (eapply mem_frame_writable_region; [exact Hf35 | exact Hvb_s3 | exact Hwrs3]).
  (* memcpy(s, a, 200) *)
  destruct (writable_storebytes_exists m5 bs os (encode_i64_list (keccak_f1600_spec s))) as [m6 Hsb6].
  { rewrite encode_i64_list_length, (keccak_f1600_spec_length s Hslen). exact Hwrs5. }
  assert (Hf56 : mem_frame (outside_range bs os 200) m5 m6).
  { pose proof (mem_frame_storebytes _ _ _ _ _ Hsb6) as H. rewrite encode_i64_list_length, (keccak_f1600_spec_length s Hslen) in H. exact H. }
  assert (Hf36 : mem_frame (fun b ofs => b <> ba /\ b <> bc /\ b <> bd /\ outside_range bs os 200 b ofs) m3 m6).
  { eapply mem_frame_trans;
      [eapply mem_frame_weaken; [| exact Hf35]; intros b p (H1 & H2 & H3 & _); auto
      | eapply mem_frame_weaken; [| exact Hf56]; intros b p (_ & _ & _ & H4); exact H4]. }
  (* Free bc, ba, bd in PTree.elements order *)
  destruct (mem_frame_free_exists _ m3 m6 bc 40 Hf36 Hvc3 Hfc3) as [m7 Hfr1].
  assert (Hva7 : Mem.valid_block m7 ba) by (eapply Mem.valid_block_free_1; [exact Hfr1 | eapply mem_frame_valid_block; [exact Hf36 | exact Hva3]]).
  assert (Hfa7 : Mem.range_perm m7 ba 0 200 Cur Freeable).
  { intros p Hp. eapply Mem.perm_free_1; [exact Hfr1 | left; exact Hne_ac |].
    destruct Hf36 as [_ [_ Hpm]]. rewrite Hpm by exact Hva3. apply Hfa3; exact Hp. }
  destruct (Mem.range_perm_free m7 ba 0 200 Hfa7) as [m8 Hfr2].
  assert (Hfd8 : Mem.range_perm m8 bd 0 40 Cur Freeable).
  { intros p Hp. eapply Mem.perm_free_1; [exact Hfr2 | left; congruence |].
    eapply Mem.perm_free_1; [exact Hfr1 | left; congruence |].
    destruct Hf36 as [_ [_ Hpm]]. rewrite Hpm by exact Hvd3. apply Hfd3; exact Hp. }
  destruct (Mem.range_perm_free m8 bd 0 40 Hfd8) as [m9 Hfr3].
  assert (Hf_end : mem_frame (outside_range bs os 200) m m9).
  { eapply mem_frame_alloc3_free3;
      [exact Ha1 | exact Ha2 | exact Ha3 | exact Hf36 |
       exact Hnf_c | exact Hnf_a | exact Hnf_d | exact Hfr1 | exact Hfr2 | exact Hfr3]. }
  assert (Hws6 : words64_at m6 bs os (keccak_f1600_spec s)) by (eapply words64_at_storebytes; [exact Hal | exact Hsb6]).
  assert (Hws9 : words64_at m9 bs os (keccak_f1600_spec s)).
  { split; [exact Hal |].
    eapply Mem.loadbytes_unchanged_on;
      [eapply Mem.free_unchanged_on with (P := fun b _ => b <> bd); [exact Hfr3 | intros i _ H; exact (H eq_refl)] | intros p _; congruence |].
    eapply Mem.loadbytes_unchanged_on;
      [eapply Mem.free_unchanged_on with (P := fun b _ => b <> ba); [exact Hfr2 | intros i _ H; exact (H eq_refl)] | intros p _; congruence |].
    eapply Mem.loadbytes_unchanged_on;
      [eapply Mem.free_unchanged_on with (P := fun b _ => b <> bc); [exact Hfr1 | intros i _ H; exact (H eq_refl)] | intros p _; congruence |].
    destruct Hws6; exact H0. }
  exists m9. splits; [| exact Hws9 | exact Hf_end].
  eapply exec_fn_void with (e := e_keccak ba bc bd) (m_entry := m3) (le0 := le0) (le1 := le2) (m1 := m6).
  - apply list_norepet_ident_b_sound; vm_compute; reflexivity.
  - apply list_norepet_ident_b_sound; vm_compute; reflexivity.
  - apply list_disjoint_ident_b_sound; vm_compute; reflexivity.
  - unfold e_keccak. eapply alloc_3vars; [exact Ha1 | exact Ha2 | exact Ha3].
  - reflexivity.
  - unfold f_keccak_f1600; cbn [fn_body].
    eapply exec_seq with (le1 := le1) (m1 := m3).
    { unfold le1. apply exec_set. change Byte.one with (Byte.repr 1).
      eapply eval_cast_u32_to_u8; [apply eval_Econst_int | reflexivity]. }
    eapply exec_seq with (le1 := le1) (m1 := m4).
    { eapply exec_call_memcpy with
        (bdst := ba) (odst := 0) (bsrc := bs) (osrc := os) (sz := 200) (bytes := encode_i64_list s);
        [exact Hmc | apply e_keccak_memcpy |
         apply eval_var_local_array; apply e_keccak_a | right; right; exists tulong, 25; reflexivity |
         apply eval_Etempvar; unfold le1, le0; rewrite PTree.gso, PTree.gss by neq_ident; reflexivity | right; left; reflexivity |
         left; split; [change 200 with (8 * 25); apply eval_sizeof_array_u64; lia | reflexivity] |
         change Ptrofs.max_unsigned with 18446744073709551615; lia | lia |
         change Int64.max_unsigned with 18446744073709551615; lia |
         left; congruence | destruct Hws3 as [_ Hlb]; rewrite Hslen in Hlb; exact Hlb | exact Hsb4]. }
    eapply exec_seq with (le1 := le2) (m1 := m5).
    { eapply exec_seq; [apply exec_set; apply eval_Econst_int | exact Hrounds]. }
    eapply exec_call_memcpy with
      (bdst := bs) (odst := os) (bsrc := ba) (osrc := 0) (sz := 200) (bytes := encode_i64_list (keccak_f1600_spec s));
      [exact Hmc | apply e_keccak_memcpy |
       apply eval_Etempvar; rewrite Hle2_s; unfold le1, le0; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | right; left; reflexivity |
       apply eval_var_local_array; apply e_keccak_a | right; right; exists tulong, 25; reflexivity |
       left; split; [change 200 with (8 * 25); apply eval_sizeof_array_u64; lia | reflexivity] |
       lia | change Ptrofs.max_unsigned with 18446744073709551615; lia |
       change Int64.max_unsigned with 18446744073709551615; lia |
       left; exact Hne_as | destruct Hwa5 as [_ Hlb]; rewrite (keccak_f1600_spec_length s Hslen) in Hlb; exact Hlb | exact Hsb6].
  - unfold e_keccak. eapply free_3vars_keccak; [exact Hfr1 | exact Hfr2 | exact Hfr3].
Qed.

(* ---- 3. f_sha3_512_init refinement ---- *)

Lemma sha3_512_init_correct : forall m bc oc,
  memset_spec ge ->
  (8 | oc) ->
  0 <= oc -> oc + 208 <= Ptrofs.max_unsigned ->
  writable_region m bc oc 208 ->
  exists m',
    exec_call_cc ge (Internal f_sha3_512_init) [Vptr bc (Ptrofs.repr oc)] m Vundef m' /\
    sha3_ctx_at m' bc oc sha3_st_init /\
    mem_frame (outside_range bc oc 208) m m'.
Proof.
  intros m bc oc Hms Hal Ho1 Ho2 Hwr.
  destruct ge_field_193 as [co [Hco [Hfs Hfpos]]].
  assert (Hvb_c : Mem.valid_block m bc) by (eapply valid_block_of_writable; [exact Hwr | lia]).
  destruct (writable_storebytes_exists m bc oc (List.repeat (Byte Byte.zero) 200%nat)) as [m1 Hsb1].
  { rewrite repeat_length. eapply writable_subrange; [exact Hwr | lia | lia]. }
  assert (Hf1 : mem_frame (outside_range bc oc 208) m m1).
  { eapply mem_frame_outside_sub; [| | apply (mem_frame_storebytes _ _ _ _ _ Hsb1)]; [lia | rewrite repeat_length; lia]. }
  assert (Hwr1 : writable_region m1 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf1 | exact Hvb_c | exact Hwr]).
  destruct (writable_store_exists Mint32 m1 bc (oc + 200) (Vint (Int.repr 0))) as [m2 Hst2].
  { change (align_chunk Mint32) with 4. apply Z.divide_add_r; [eapply Z.divide_trans; [exists 2; reflexivity | exact Hal] | exists 50; lia]. }
  { eapply writable_subrange; [exact Hwr1 | lia | change (size_chunk Mint32) with 4; lia]. }
  assert (Hf2 : mem_frame (outside_range bc (oc + 200) 4) m1 m2) by (apply (mem_frame_store _ _ _ _ _ _ Hst2)).
  assert (Hf12 : mem_frame (outside_range bc oc 208) m m2)
    by (eapply mem_frame_trans; [exact Hf1 | eapply mem_frame_outside_sub; [| | exact Hf2]; lia]).
  set (le0 := PTree.set _c (Vptr bc (Ptrofs.repr oc)) (create_undef_temps (fn_temps f_sha3_512_init))).
  exists m2. splits.
  - eapply exec_fn_void_novars with (le0 := le0) (le1 := le0);
      [reflexivity | apply list_norepet_ident_b_sound; vm_compute; reflexivity
      | apply list_disjoint_ident_b_sound; vm_compute; reflexivity | reflexivity |].
    unfold f_sha3_512_init; cbn [fn_body].
    eapply exec_seq with (le1 := le0) (m1 := m1).
    + eapply exec_call_memset with (bdst := bc) (odst := oc + 0) (c := Int.repr 0) (sz := 200);
        [exact Hms | apply PTree.gempty |
         eapply eval_field_array; [reflexivity | exact Hco | exact Hfs] |
         right; right; exists tulong, 25; reflexivity |
         apply eval_Econst_int | reflexivity |
         left; split; [change 200 with (8 * 25); apply eval_sizeof_array_u64; lia | reflexivity] |
         lia | change Int64.max_unsigned with 18446744073709551615; lia |
         rewrite Z.add_0_r; exact Hsb1].
    + eapply exec_assign_field_u32;
        [reflexivity | exact Hco | exact Hfpos | lia | apply eval_Econst_int | reflexivity | exact Hst2].
  - unfold sha3_ctx_at, sha3_st_init. cbn [s3_s s3_pos].
    splits; try assumption; try reflexivity; try lia.
    + eapply mem_frame_valid_block; [exact Hf12 | exact Hvb_c].
    + eapply mem_frame_writable_region; [exact Hf12 | exact Hvb_c | exact Hwr].
    + eapply mem_frame_words64_at; [exact Hf2 | intros p Hp; right; left; change (length sha3_zeros) with 25%nat in Hp; lia |].
      eapply words64_at_storebytes; [exact Hal | unfold sha3_zeros; rewrite encode_i64_list_zeros; exact Hsb1].
    + unfold u32_at; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst2); reflexivity.
  - exact Hf12.
Qed.

(* ---- 4. f_sha3_512_update refinement ---- *)

Lemma exec_seq_then_break : forall g f e s1 s2 le m le1 m1 le2 m2,
  exec_stmt g f e s1 le m le1 m1 ->
  exec_stmt_break g f e s2 le1 m1 le2 m2 ->
  exec_stmt_break g f e (Ssequence s1 s2) le m le2 m2.
Proof.
  intros g f e s1 s2 le m le1 m1 le2 m2 H1 H2 k.
  eapply star_left; [apply step_seq | | reflexivity].
  eapply star_trans; [apply H1 | | reflexivity].
  eapply star_left; [apply step_skip_seq | apply H2 | reflexivity].
Qed.

(* Loop 1: while (off < n && c->pos > 0u) *)
Lemma sha3_update_loop1 : forall bc oc bp op chunk rem off st le m,
  memcpy_spec ge ->
  sha3_ctx_at m bc oc st ->
  0 <= op -> op + Z.of_nat (length chunk) <= Ptrofs.max_unsigned ->
  Z.of_nat (length chunk) <= Int.max_unsigned ->
  bytes_at m bp op chunk ->
  range_disjoint bc oc 208 bp op (Z.of_nat (length chunk)) ->
  (off + rem = length chunk)%nat ->
  le ! _c = Some (Vptr bc (Ptrofs.repr oc)) ->
  le ! _p = Some (Vptr bp (Ptrofs.repr op)) ->
  le ! _n = Some (Vint (Int.repr (Z.of_nat (length chunk)))) ->
  le ! _off = Some (Vint (Int.repr (Z.of_nat off))) ->
  exists off' st' le' m',
    exec_stmt ge f_sha3_512_update empty_env
      (match fn_body f_sha3_512_update with
       | Ssequence _ (Ssequence l1 _) => l1
       | _ => Sskip
       end)
      le m le' m' /\
    (off <= off' <= length chunk)%nat /\
    (off' = length chunk \/ s3_pos st' = 0%nat) /\
    st' = sha3_st_update st (slice chunk off (off' - off)%nat) /\
    sha3_ctx_at m' bc oc st' /\
    bytes_at m' bp op chunk /\
    le' ! _c = Some (Vptr bc (Ptrofs.repr oc)) /\
    le' ! _p = Some (Vptr bp (Ptrofs.repr op)) /\
    le' ! _n = Some (Vint (Int.repr (Z.of_nat (length chunk)))) /\
    le' ! _off = Some (Vint (Int.repr (Z.of_nat off'))) /\
    mem_frame (outside_range bc oc 208) m m'.
Proof.
  intros bc oc bp op chunk rem.
  induction rem as [|rem IH]; intros off st le m Hmc Hctx Hop1 Hop2 Hnmax Hbytes Hrd Hsum Hlc Hlp Hln Hloff.
  - (* off = length chunk: off < n is false -> t'1 = 0 -> break *)
    assert (Hoff_eq : off = length chunk) by lia.
    set (le1 := PTree.set _t'1 (Vint (Int.repr 0)) le).
    exists off, st, le1, m. splits; try assumption; try lia.
    + cbn [fn_body f_sha3_512_update].
      apply exec_loop_break. apply exec_seq_break.
      eapply exec_seq_then_break with (le1 := le1) (m1 := m).
      * eapply exec_ifthenelse_false.
        -- eapply (eval_u32_cmp empty_env le m Olt) with (x := Z.of_nat off) (y := Z.of_nat (length chunk));
             [lia | lia | apply eval_Etempvar; exact Hloff | reflexivity | apply eval_Etempvar; exact Hln | reflexivity | left; reflexivity].
        -- cbv beta iota. rewrite (proj2 (Z.ltb_ge (Z.of_nat off) (Z.of_nat (length chunk))) ltac:(lia)). apply bool_val_of_bool.
        -- unfold le1. apply exec_set. apply eval_Econst_int.
      * eapply exec_ifthenelse_false_break; [apply eval_Etempvar; unfold le1; rewrite PTree.gss; reflexivity | reflexivity | apply exec_break].
    + replace (off - off)%nat with 0%nat by lia. unfold slice; rewrite firstn_O; reflexivity.
    + unfold le1; rewrite PTree.gso by neq_ident; exact Hlc.
    + unfold le1; rewrite PTree.gso by neq_ident; exact Hlp.
    + unfold le1; rewrite PTree.gso by neq_ident; exact Hln.
    + unfold le1; rewrite PTree.gso by neq_ident; exact Hloff.
    + apply mem_frame_refl.
  - (* off < length chunk *)
    assert (Hoff_lt : (off < length chunk)%nat) by lia.
    destruct Hctx as (Hal & Hoc1 & Hoc2 & Hvb_c & Hwr & Hslen & Hposlt & Hws & Hpos).
    destruct ge_field_193 as [co [Hco [Hfs Hfpos]]].
    destruct (Nat.eq_dec (s3_pos st) 0) as [Hpos0 | Hpos_gt].
    + (* pos = 0: exit loop *)
      set (le1 := PTree.set _t'1 (Val.of_bool false)
                    (PTree.set _t'19 (Vint (Int.repr 0)) le)).
      exists off, st, le1, m. splits; try assumption; try lia.
      * cbn [fn_body f_sha3_512_update].
        apply exec_loop_break. apply exec_seq_break.
        eapply exec_seq_then_break with (le1 := le1) (m1 := m).
        -- eapply exec_ifthenelse_true.
           ++ eapply (eval_u32_cmp empty_env le m Olt) with (x := Z.of_nat off) (y := Z.of_nat (length chunk));
                [lia | lia | apply eval_Etempvar; exact Hloff | reflexivity | apply eval_Etempvar; exact Hln | reflexivity | left; reflexivity].
           ++ cbv beta iota. rewrite (proj2 (Z.ltb_lt (Z.of_nat off) (Z.of_nat (length chunk))) ltac:(lia)). apply bool_val_of_bool.
           ++ eapply exec_seq.
              ** apply exec_set. eapply eval_field_load_u32; [exact Hlc | exact Hco | exact Hfpos | lia | rewrite Hpos0 in Hpos; exact Hpos].
              ** unfold le1. apply exec_set.
                 eapply eval_cast_bool_to_tbool; [| reflexivity].
                 eapply (eval_u32_cmp empty_env _ m Ogt) with (x := 0) (y := 0);
                   [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
                    apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity | apply eval_Econst_int | reflexivity | right; right; left; reflexivity].
        -- eapply exec_ifthenelse_false_break; [apply eval_Etempvar; unfold le1; rewrite PTree.gss; reflexivity | reflexivity | apply exec_break].
      * replace (off - off)%nat with 0%nat by lia. unfold slice; rewrite firstn_O; reflexivity.
      * unfold sha3_ctx_at; splits; assumption.
      * unfold le1; rewrite !PTree.gso by neq_ident; exact Hlc.
      * unfold le1; rewrite !PTree.gso by neq_ident; exact Hlp.
      * unfold le1; rewrite !PTree.gso by neq_ident; exact Hln.
      * unfold le1; rewrite !PTree.gso by neq_ident; exact Hloff.
      * apply mem_frame_refl.
    + (* pos > 0 and off < n: absorb 1 byte *)
      set (pos0 := s3_pos st) in *.
      set (lane := (pos0 / 8)%nat).
      set (sh_nat := ((pos0 mod 8) * 8)%nat).
      assert (Hlane_lt : (lane < 9)%nat) by (unfold lane; apply Nat.Div0.div_lt_upper_bound; lia).
      assert (Hsh_lt : (sh_nat < 64)%nat) by (unfold sh_nat; pose proof (Nat.mod_upper_bound pos0 8 ltac:(lia)); lia).
      set (b := nth_byte chunk off).
      set (old_lane := nth_i64 (s3_s st) lane).
      set (new_lane := Int64.xor old_lane (Int64.shl (byte_to_i64 b) (Int64.repr (Z.of_nat sh_nat)))).
      set (s1 := sha3_xor_byte (s3_s st) pos0 b).
      assert (Hs1_eq : s1 = upd_nth (s3_s st) lane new_lane) by reflexivity.
      destruct (writable_store_exists Mint64 m bc (oc + 8 * Z.of_nat lane) (Vlong new_lane)) as [m1 Hst_s];
        [change (align_chunk Mint64) with 8; apply Z.divide_add_r; [exact Hal | exists (Z.of_nat lane); lia]
        | eapply writable_subrange; [exact Hwr | lia | change (size_chunk Mint64) with 8; lia] |].
      assert (Hf1 : mem_frame (outside_range bc (oc + 8 * Z.of_nat lane) 8) m m1) by (apply (mem_frame_store _ _ _ _ _ _ Hst_s)).
      assert (Hf1_208 : mem_frame (outside_range bc oc 208) m m1) by (eapply mem_frame_outside_sub; [| | exact Hf1]; lia).
      assert (Hwr1 : writable_region m1 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf1_208 | exact Hvb_c | exact Hwr]).
      assert (Hvb_c1 : Mem.valid_block m1 bc) by (eapply mem_frame_valid_block; [exact Hf1_208 | exact Hvb_c]).
      assert (Hws1 : words64_at m1 bc oc s1) by (rewrite Hs1_eq; eapply words64_at_store; [lia | exact Hws | exact Hst_s]).
      assert (Hpos1_pre : u32_at m1 bc (oc + 200) (Int.repr (Z.of_nat pos0)))
        by (eapply mem_frame_u32_at; [exact Hf1 | intros p Hp; right; right; lia | exact Hpos]).
      destruct (writable_store_exists Mint32 m1 bc (oc + 200) (Vint (Int.repr (Z.of_nat (S pos0))))) as [m2 Hst_p];
        [change (align_chunk Mint32) with 4; apply Z.divide_add_r; [eapply Z.divide_trans; [exists 2; reflexivity | exact Hal] | exists 50; lia]
        | eapply writable_subrange; [exact Hwr1 | lia | change (size_chunk Mint32) with 4; lia] |].
      assert (Hf2 : mem_frame (outside_range bc (oc + 200) 4) m1 m2) by (apply (mem_frame_store _ _ _ _ _ _ Hst_p)).
      assert (Hf2_208 : mem_frame (outside_range bc oc 208) m1 m2) by (eapply mem_frame_outside_sub; [| | exact Hf2]; lia).
      assert (Hf02 : mem_frame (outside_range bc oc 208) m m2) by (eapply mem_frame_trans; eauto).
      assert (Hwr2 : writable_region m2 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf02 | exact Hvb_c | exact Hwr]).
      assert (Hvb_c2 : Mem.valid_block m2 bc) by (eapply mem_frame_valid_block; [exact Hf02 | exact Hvb_c]).
      assert (Hws2 : words64_at m2 bc oc s1)
        by (eapply mem_frame_words64_at; [exact Hf2 | intros p Hp; right; left; unfold s1 in Hp; rewrite sha3_xor_byte_length, Hslen in Hp; lia | exact Hws1]).
      set (le_cond := PTree.set _t'1 (Val.of_bool true) (PTree.set _t'19 (Vint (Int.repr (Z.of_nat pos0))) le)).
      set (le_off := PTree.set _off (Vint (Int.repr (Z.of_nat (S off)))) (PTree.set _t'2 (Vint (Int.repr (Z.of_nat off))) le_cond)).
      set (le_xor := PTree.set _t'18 (Vint (Int.repr (Z.of_nat pos0)))
                       (PTree.set _t'17 (Vint (Int.repr (Byte.unsigned b)))
                         (PTree.set _t'16 (Vlong old_lane)
                           (PTree.set _t'15 (Vint (Int.repr (Z.of_nat pos0)))
                             (PTree.set _t'14 (Vint (Int.repr (Z.of_nat pos0))) le_off))))).
      set (le_inc := PTree.set _t'3 (Vint (Int.repr (Z.of_nat (S pos0))))
                       (PTree.set _t'13 (Vint (Int.repr (Z.of_nat pos0))) le_xor)).
      (* Split on S pos0 = 72 vs S pos0 < 72 *)
      assert (Hafter_if : exists m3,
        exec_stmt ge f_sha3_512_update empty_env
          (Sifthenelse (Ebinop Oeq (Etempvar _t'3 tuint) (Econst_int (Int.repr 72) tuint) tint)
            (Ssequence
              (Scall None (Evar _keccak_f1600 (Tfunction ((tptr tulong) :: nil) tvoid cc_default))
                ((Efield (Ederef (Etempvar _c (tptr (Tstruct __193 noattr))) (Tstruct __193 noattr)) _s (tarray tulong 25)) :: nil))
              (Sassign (Efield (Ederef (Etempvar _c (tptr (Tstruct __193 noattr))) (Tstruct __193 noattr)) _pos tuint)
                       (Econst_int (Int.repr 0) tuint)))
            Sskip)
          le_inc m2 le_inc m3 /\
        sha3_ctx_at m3 bc oc (sha3_st_step_byte st b) /\
        mem_frame (outside_range bc oc 208) m2 m3).
      { unfold sha3_st_step_byte. fold pos0 s1.
        destruct (Nat.eq_dec (S pos0) 72) as [H72 | Hlt72].
        - rewrite (proj2 (Nat.eqb_eq (S pos0) 72) H72).
          destruct find_funct_keccak_f1600 as [bk [Hsym_k Hfun_k]].
          destruct (keccak_f1600_correct m2 bc oc s1 Hmc Hal Hoc1 ltac:(lia)
                      ltac:(unfold s1; rewrite sha3_xor_byte_length; exact Hslen)
                      ltac:(eapply writable_subrange; [exact Hwr2 | lia | lia]) Hws2)
            as [m2k [Hkcall [Hws2k Hf2k]]].
          assert (Hf2k_208 : mem_frame (outside_range bc oc 208) m2 m2k) by (eapply mem_frame_outside_sub; [| | exact Hf2k]; lia).
          assert (Hwr2k : writable_region m2k bc oc 208) by (eapply mem_frame_writable_region; [exact Hf2k_208 | exact Hvb_c2 | exact Hwr2]).
          destruct (writable_store_exists Mint32 m2k bc (oc + 200) (Vint (Int.repr 0))) as [m3 Hst0];
            [change (align_chunk Mint32) with 4; apply Z.divide_add_r; [eapply Z.divide_trans; [exists 2; reflexivity | exact Hal] | exists 50; lia]
            | eapply writable_subrange; [exact Hwr2k | lia | change (size_chunk Mint32) with 4; lia] |].
          assert (Hf_p0 : mem_frame (outside_range bc (oc + 200) 4) m2k m3) by (apply (mem_frame_store _ _ _ _ _ _ Hst0)).
          assert (Hf23 : mem_frame (outside_range bc oc 208) m2 m3)
            by (eapply mem_frame_trans; [exact Hf2k_208 | eapply mem_frame_outside_sub; [| | exact Hf_p0]; lia]).
          exists m3. splits.
          + eapply exec_ifthenelse_true.
            * eapply (eval_u32_cmp empty_env le_inc m2 Oeq) with (x := Z.of_nat (S pos0)) (y := 72);
                [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
                 apply eval_Etempvar; unfold le_inc; rewrite PTree.gss; reflexivity | reflexivity |
                 apply eval_Econst_int | reflexivity | right; right; right; right; reflexivity].
            * cbv beta iota. rewrite (proj2 (Z.eqb_eq (Z.of_nat (S pos0)) 72) ltac:(lia)). apply bool_val_of_bool.
            * eapply exec_seq with (le1 := le_inc) (m1 := m2k).
              -- eapply exec_call_stmt_cc with (vf := Vptr bk Ptrofs.zero) (vargs := [Vptr bc (Ptrofs.repr (oc + 0))]) (vres := Vundef);
                   [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym_k] |
                    econstructor; [eapply eval_field_array; [unfold le_inc, le_xor, le_off, le_cond; rewrite !PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfs] | reflexivity | constructor] |
                    exact Hfun_k | reflexivity | rewrite Z.add_0_r; exact Hkcall].
              -- eapply exec_assign_field_u32;
                   [unfold le_inc, le_xor, le_off, le_cond; rewrite !PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfpos | lia | apply eval_Econst_int | reflexivity | exact Hst0].
          + unfold sha3_ctx_at; cbn [s3_s s3_pos]; splits; try assumption; try lia.
            * eapply mem_frame_valid_block; [exact Hf23 | exact Hvb_c2].
            * eapply mem_frame_writable_region; [exact Hf23 | exact Hvb_c2 | exact Hwr2].
            * apply keccak_f1600_spec_length; unfold s1; rewrite sha3_xor_byte_length; exact Hslen.
            * eapply mem_frame_words64_at; [exact Hf_p0 | intros p Hp; right; left; rewrite keccak_f1600_spec_length in Hp by (unfold s1; rewrite sha3_xor_byte_length; exact Hslen); lia | exact Hws2k].
            * unfold u32_at; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst0); reflexivity.
          + exact Hf23.
        - rewrite (proj2 (Nat.eqb_neq (S pos0) 72) Hlt72).
          exists m2. splits.
          + eapply exec_ifthenelse_false; [| | apply exec_skip].
            * eapply (eval_u32_cmp empty_env le_inc m2 Oeq) with (x := Z.of_nat (S pos0)) (y := 72);
                [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
                 apply eval_Etempvar; unfold le_inc; rewrite PTree.gss; reflexivity | reflexivity |
                 apply eval_Econst_int | reflexivity | right; right; right; right; reflexivity].
            * cbv beta iota. rewrite (proj2 (Z.eqb_neq (Z.of_nat (S pos0)) 72) ltac:(lia)). apply bool_val_of_bool.
          + unfold sha3_ctx_at; cbn [s3_s s3_pos]; splits; try assumption; try lia.
            * unfold s1; rewrite sha3_xor_byte_length; exact Hslen.
            * unfold u32_at; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_p); reflexivity.
          + apply mem_frame_refl. }
      destruct Hafter_if as [m3 [Hif3 [Hctx3 Hf23]]].
      assert (Hf03 : mem_frame (outside_range bc oc 208) m m3) by (eapply mem_frame_trans; eauto).
      assert (Hbytes3 : bytes_at m3 bp op chunk)
        by (eapply mem_frame_bytes_at; [exact Hf03 | intros p Hp; eapply range_disjoint_outside; [exact Hrd | exact Hp] | exact Hbytes]).
      destruct (IH (S off) (sha3_st_step_byte st b) le_inc m3 Hmc Hctx3 Hop1 Hop2 Hnmax Hbytes3 Hrd ltac:(lia)
                  ltac:(unfold le_inc, le_xor, le_off, le_cond; rewrite !PTree.gso by neq_ident; exact Hlc)
                  ltac:(unfold le_inc, le_xor, le_off, le_cond; rewrite !PTree.gso by neq_ident; exact Hlp)
                  ltac:(unfold le_inc, le_xor, le_off, le_cond; rewrite !PTree.gso by neq_ident; exact Hln)
                  ltac:(unfold le_inc, le_xor, le_off; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity))
        as [off' [st' [le' [m' (Hloop & Hoff' & Hexit & Hst' & Hctx' & Hbytes' & Hlc' & Hlp' & Hln' & Hloff' & Hf3')]]]].
      exists off', st', le', m'. splits; try assumption; try lia.
      * cbn [fn_body f_sha3_512_update].
        eapply exec_loop_continue with (le1 := le_inc) (m1 := m3) (le2 := le_inc) (m2 := m3); [| apply exec_skip | exact Hloop].
        eapply exec_seq with (le1 := le_cond) (m1 := m).
        -- eapply exec_seq with (le1 := le_cond) (m1 := m).
           ++ eapply exec_ifthenelse_true.
              ** eapply (eval_u32_cmp empty_env le m Olt) with (x := Z.of_nat off) (y := Z.of_nat (length chunk));
                   [lia | lia | apply eval_Etempvar; exact Hloff | reflexivity | apply eval_Etempvar; exact Hln | reflexivity | left; reflexivity].
              ** cbv beta iota. rewrite (proj2 (Z.ltb_lt (Z.of_nat off) (Z.of_nat (length chunk))) ltac:(lia)). apply bool_val_of_bool.
              ** eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [exact Hlc | exact Hco | exact Hfpos | lia | exact Hpos] |].
                 unfold le_cond. apply exec_set. eapply eval_cast_bool_to_tbool; [| reflexivity].
                 replace true with (Z.ltb 0 (Z.of_nat pos0)) by (apply (proj2 (Z.ltb_lt 0 (Z.of_nat pos0))); lia).
                 eapply (eval_u32_cmp empty_env _ m Ogt) with (x := Z.of_nat pos0) (y := 0);
                   [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
                    apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity | apply eval_Econst_int | reflexivity | right; right; left; reflexivity].
           ++ eapply exec_ifthenelse_true; [apply eval_Etempvar; unfold le_cond; rewrite PTree.gss; reflexivity | reflexivity | apply exec_skip].
        -- eapply exec_seq with (le1 := le_xor) (m1 := m1).
           ++ eapply exec_seq with (le1 := le_off) (m1 := m).
              ** eapply exec_seq; [apply exec_set; apply eval_Etempvar; unfold le_cond; rewrite !PTree.gso by neq_ident; exact Hloff |].
                 unfold le_off. apply exec_set. replace (Z.of_nat (S off)) with (Z.of_nat off + 1) by lia.
                 eapply eval_u32_add; [right; reflexivity | lia | change Int.max_signed with 2147483647; lia |
                                       apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity | apply eval_Econst_int | reflexivity].
              ** unfold le_xor.
                 eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [unfold le_off, le_cond; rewrite !PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfpos | lia | exact Hpos] |].
                 eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [unfold le_off, le_cond; rewrite !PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfpos | lia | exact Hpos] |].
                 eapply exec_seq.
                 { apply exec_set. eapply eval_deref_load_u64 with (b := bc) (ofs := oc + 0 + 8 * Z.of_nat lane).
                   - eapply eval_ptr_add_u64_u32;
                       [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
                        eapply eval_field_array; [unfold le_off, le_cond; rewrite !PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfs] | reflexivity |
                        unfold lane; rewrite <- z_shiftr_3_div8; eapply eval_u32_shr_z;
                          [change Int.max_unsigned with 4294967295; lia | lia | apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity | apply eval_Econst_int | reflexivity] | reflexivity].
                   - lia.
                   - rewrite Z.add_0_r. eapply words64_at_load'; [exact Hws | lia]. }
                 eapply exec_seq.
                 { apply exec_set. eapply eval_deref_load_u8 with (b := bp) (ofs := op + Z.of_nat off);
                     [eapply eval_ptr_add_u8_uint;
                        [left; reflexivity | lia | apply eval_Etempvar; unfold le_off, le_cond; rewrite !PTree.gso by neq_ident; exact Hlp | reflexivity |
                         apply eval_Etempvar; unfold le_off; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity]
                     | lia | apply bytes_at_load_u8; [exact Hoff_lt | exact Hbytes]]. }
                 eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [unfold le_off, le_cond; rewrite !PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfpos | lia | exact Hpos] |].
                 eapply exec_assign_deref_u64 with (b := bc) (ofs := oc + 0 + 8 * Z.of_nat lane) (v := new_lane).
                 --- eapply eval_ptr_add_u64_u32;
                       [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
                        eapply eval_field_array; [unfold le_off, le_cond; rewrite !PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfs] | reflexivity |
                        unfold lane; rewrite <- z_shiftr_3_div8; eapply eval_u32_shr_z;
                          [change Int.max_unsigned with 4294967295; lia | lia | apply eval_Etempvar; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity | apply eval_Econst_int | reflexivity] | reflexivity].
                 --- lia.
                 --- unfold new_lane. apply (eval_u64_binop empty_env _ m Oxor);
                       [apply eval_Etempvar; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity | | reflexivity].
                     eapply eval_u64_shl; [left; reflexivity | lia | eapply eval_cast_u8_to_u64; [apply eval_Etempvar; rewrite PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity] | reflexivity | | reflexivity].
                     unfold sh_nat. rewrite Nat2Z.inj_mul, <- z_land_7_mod8.
                     eapply eval_u32_mul;
                       [change Int.max_unsigned with 4294967295; rewrite z_land_7_mod8; pose proof (Nat.mod_upper_bound pos0 8 ltac:(lia)); lia |
                        change Int.max_unsigned with 4294967295; lia |
                        eapply eval_u32_and_z; [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
                                                apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity | apply eval_Econst_int | reflexivity] |
                        reflexivity | apply eval_Econst_int | reflexivity].
                 --- reflexivity.
                 --- rewrite Z.add_0_r. exact Hst_s.
           ++ eapply exec_seq with (le1 := le_inc) (m1 := m2); [| exact Hif3].
              eapply exec_seq with (le1 := le_inc) (m1 := m1).
              ** eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [unfold le_xor, le_off, le_cond; rewrite !PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfpos | lia | exact Hpos1_pre] |].
                 unfold le_inc. apply exec_set. eapply eval_cast_u32_to_u32; [| reflexivity].
                 replace (Z.of_nat (S pos0)) with (Z.of_nat pos0 + 1) by lia.
                 eapply eval_u32_add; [right; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
                                       apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity | apply eval_Econst_int | reflexivity].
              ** eapply exec_assign_field_u32;
                   [unfold le_inc, le_xor, le_off, le_cond; rewrite !PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfpos | lia |
                    apply eval_Etempvar; unfold le_inc; rewrite PTree.gss; reflexivity | reflexivity | exact Hst_p].
      * rewrite Hst'.
        replace (slice chunk off (off' - off)%nat) with ([b] ++ slice chunk (S off) (off' - S off)%nat).
        -- rewrite sha3_st_update_app. reflexivity.
        -- replace (off' - off)%nat with (1 + (off' - S off))%nat by lia.
           rewrite slice_split. f_equal; [| f_equal; lia].
           apply nth_ext with (d := Byte.zero) (d' := Byte.zero); [rewrite slice_length by lia; reflexivity |].
           intros j Hj. simpl in Hj. destruct j; [| lia].
           rewrite nth_slice by lia. unfold b, nth_byte. rewrite Nat.add_0_r. reflexivity.
      * eapply mem_frame_trans; eauto.
Qed.

(* Inner 9-lane XOR loop inside sha3_512_update Loop 2 *)
Lemma sha3_update_9lanes_clight : forall bc oc bp op chunk off rem k s le m,
  (8 | oc) -> 0 <= oc -> oc + 208 <= Ptrofs.max_unsigned ->
  0 <= op -> op + Z.of_nat (length chunk) <= Ptrofs.max_unsigned ->
  Z.of_nat (length chunk) <= Int.max_unsigned ->
  (off + 72 <= length chunk)%nat ->
  (k + rem = 9)%nat ->
  length s = 25%nat ->
  range_disjoint bc oc 208 bp op (Z.of_nat (length chunk)) ->
  writable_region m bc oc 208 ->
  words64_at m bc oc s ->
  bytes_at m bp op chunk ->
  le ! _c = Some (Vptr bc (Ptrofs.repr oc)) ->
  le ! _p = Some (Vptr bp (Ptrofs.repr op)) ->
  le ! _off = Some (Vint (Int.repr (Z.of_nat off))) ->
  le ! _k = Some (Vint (Int.repr (Z.of_nat k))) ->
  exists le' m',
    exec_stmt ge f_sha3_512_update empty_env
      (Sloop
        (Ssequence
          (Sifthenelse (Ebinop Olt (Etempvar _k tuint) (Econst_int (Int.repr 9) tuint) tint)
            Sskip Sbreak)
          (Ssequence
            (Scall (Some _t'4)
              (Evar _rd_le64_h (Tfunction ((tptr tuchar) :: nil) tulong cc_default))
              ((Ebinop Oadd (Ebinop Oadd (Etempvar _p (tptr tuchar)) (Etempvar _off tuint) (tptr tuchar))
                            (Ebinop Omul (Econst_int (Int.repr 8) tuint) (Etempvar _k tuint) tuint) (tptr tuchar)) :: nil))
            (Ssequence
              (Sset _t'12
                (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar _c (tptr (Tstruct __193 noattr))) (Tstruct __193 noattr)) _s (tarray tulong 25))
                                     (Etempvar _k tuint) (tptr tulong)) tulong))
              (Sassign
                (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar _c (tptr (Tstruct __193 noattr))) (Tstruct __193 noattr)) _s (tarray tulong 25))
                                     (Etempvar _k tuint) (tptr tulong)) tulong)
                (Ebinop Oxor (Etempvar _t'12 tulong) (Etempvar _t'4 tulong) tulong)))))
        (Sset _k (Ebinop Oadd (Etempvar _k tuint) (Econst_int (Int.repr 1) tint) tuint)))
      le m le' m' /\
    (forall id, id = _c \/ id = _p \/ id = _n \/ id = _off -> le' ! id = le ! id) /\
    words64_at m' bc oc (sha3_xor_9lanes_loop s (slice chunk off 72%nat) k rem) /\
    mem_frame (outside_range bc oc 200) m m'.
Proof.
  intros bc oc bp op chunk off rem.
  induction rem as [|rem IH]; intros k s le m Hal Hoc1 Hoc2 Hop1 Hop2 Hnmax Hoff72 Hsum Hslen Hrd Hwr Hws Hbytes Hlc Hlp Hloff Hlk.
  - assert (Hk9 : k = 9%nat) by lia. subst k.
    cbn [sha3_xor_9lanes_loop].
    exists le, m. splits; [| auto | exact Hws | apply mem_frame_refl].
    eapply exec_for_done.
    + eapply (eval_u32_cmp empty_env le m Olt) with (x := 9) (y := 9);
        [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
         apply eval_Etempvar; exact Hlk | reflexivity | apply eval_Econst_int | reflexivity | left; reflexivity].
    + apply bool_val_of_bool.
  - assert (Hklt : (k < 9)%nat) by lia.
    destruct ge_field_193 as [co [Hco [Hfs _]]].
    destruct find_funct_rd_le64_h as [brdl [Hsym_rdl Hfun_rdl]].
    set (blk := slice chunk off 72%nat).
    set (sl8 := slice blk (8 * k)%nat 8%nat).
    assert (Hsl8_eq : sl8 = slice chunk (off + 8 * k)%nat 8%nat).
    { unfold sl8, blk, slice. rewrite skipn_firstn_comm, skipn_skipn, firstn_firstn.
      replace (Nat.min 8 (72 - 8 * k)) with 8%nat by lia.
      rewrite Nat.add_comm. reflexivity. }
    assert (Hsl8_len : length sl8 = 8%nat) by (rewrite Hsl8_eq; apply slice_length; lia).
    assert (Hsl8_bytes : bytes_at m bp (op + Z.of_nat off + 8 * Z.of_nat k) sl8).
    { rewrite Hsl8_eq. replace (op + Z.of_nat off + 8 * Z.of_nat k) with (op + Z.of_nat (off + 8 * k)) by lia.
      apply bytes_at_slice; [lia | exact Hbytes]. }
    set (wk := le64_of_bytes sl8).
    set (oldk := nth_i64 s k).
    set (newk := Int64.xor oldk wk).
    destruct (writable_store_exists Mint64 m bc (oc + 8 * Z.of_nat k) (Vlong newk)) as [m1 Hst1];
      [change (align_chunk Mint64) with 8; apply Z.divide_add_r; [exact Hal | exists (Z.of_nat k); lia]
      | eapply writable_subrange; [exact Hwr | lia | change (size_chunk Mint64) with 8; lia] |].
    assert (Hf1 : mem_frame (outside_range bc oc 200) m m1)
      by (eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst1)]; change (size_chunk Mint64) with 8; lia).
    assert (Hwr1 : writable_region m1 bc oc 208)
      by (eapply mem_frame_writable_region; [exact Hf1 | eapply valid_block_of_writable; [exact Hwr | lia] | exact Hwr]).
    assert (Hws1 : words64_at m1 bc oc (sha3_xor_lane s k wk))
      by (unfold sha3_xor_lane; eapply words64_at_store; [lia | exact Hws | exact Hst1]).
    assert (Hbytes1 : bytes_at m1 bp op chunk).
    { eapply mem_frame_bytes_at; [exact Hf1 | | exact Hbytes].
      intros p Hp. eapply range_disjoint_outside; [| exact Hp]; eapply range_disjoint_sub; [exact Hrd | lia | lia | lia | lia]. }
    set (le1 := PTree.set _t'12 (Vlong oldk) (PTree.set _t'4 (Vlong wk) le)).
    set (le2 := PTree.set _k (Vint (Int.repr (Z.of_nat (S k)))) le1).
    destruct (IH (S k) (sha3_xor_lane s k wk) le2 m1 Hal Hoc1 Hoc2 Hop1 Hop2 Hnmax Hoff72 ltac:(lia)
                ltac:(rewrite sha3_xor_lane_length; exact Hslen) Hrd Hwr1 Hws1 Hbytes1
                ltac:(unfold le2, le1; rewrite !PTree.gso by neq_ident; exact Hlc)
                ltac:(unfold le2, le1; rewrite !PTree.gso by neq_ident; exact Hlp)
                ltac:(unfold le2, le1; rewrite !PTree.gso by neq_ident; exact Hloff)
                ltac:(unfold le2; rewrite PTree.gss; reflexivity))
      as [le' [m' [Hloop [Hpres [Hws' Hf2]]]]].
    cbn [sha3_xor_9lanes_loop]. fold blk sl8 wk.
    exists le', m'. splits; [| | exact Hws' | eapply mem_frame_trans; eauto].
    + eapply exec_for_iter with (le1 := le1) (m1 := m1) (le2 := le2) (m2 := m1).
      * eapply (eval_u32_cmp empty_env le m Olt) with (x := Z.of_nat k) (y := 9);
          [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
           apply eval_Etempvar; exact Hlk | reflexivity | apply eval_Econst_int | reflexivity | left; reflexivity].
      * cbv beta iota. rewrite (proj2 (Z.ltb_lt (Z.of_nat k) 9) ltac:(lia)). apply bool_val_of_bool.
      * eapply exec_seq with (le1 := PTree.set _t'4 (Vlong wk) le) (m1 := m).
        -- eapply exec_call_stmt_cc with
             (vf := Vptr brdl Ptrofs.zero)
             (vargs := [Vptr bp (Ptrofs.repr (op + Z.of_nat off + 8 * Z.of_nat k))])
             (vres := Vlong wk).
           ++ reflexivity.
           ++ eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym_rdl].
           ++ eapply eval_Econs with (v1 := Vptr bp (Ptrofs.repr (op + Z.of_nat off + 8 * Z.of_nat k))); [| reflexivity | constructor].
              eapply eval_ptr_add_u8_uint;
                [left; reflexivity | change Int.max_unsigned with 4294967295; lia | | reflexivity | | reflexivity].
              ** eapply eval_ptr_add_u8_uint;
                   [left; reflexivity | lia | apply eval_Etempvar; exact Hlp | reflexivity | apply eval_Etempvar; exact Hloff | reflexivity].
              ** eapply eval_u32_mul;
                   [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
                    apply eval_Econst_int | reflexivity | apply eval_Etempvar; exact Hlk | reflexivity].
           ++ exact Hfun_rdl.
           ++ reflexivity.
           ++ apply rd_le64_h_correct; [lia | lia | exact Hsl8_len | exact Hsl8_bytes].
        -- eapply exec_seq with (le1 := le1) (m1 := m).
           ++ unfold le1. apply exec_set.
              eapply eval_deref_load_u64 with (b := bc) (ofs := oc + 0 + 8 * Z.of_nat k);
                [eapply eval_ptr_add_u64_u32;
                   [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
                    eapply eval_field_array; [rewrite PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfs] | reflexivity |
                    apply eval_Etempvar; rewrite PTree.gso by neq_ident; exact Hlk | reflexivity]
                | lia | rewrite Z.add_0_r; eapply words64_at_load'; [exact Hws | lia]].
           ++ eapply exec_assign_deref_u64 with (b := bc) (ofs := oc + 0 + 8 * Z.of_nat k) (v := newk);
                [eapply eval_ptr_add_u64_u32;
                   [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
                    eapply eval_field_array; [unfold le1; rewrite !PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfs] | reflexivity |
                    apply eval_Etempvar; unfold le1; rewrite !PTree.gso by neq_ident; exact Hlk | reflexivity]
                | lia
                | unfold newk; apply (eval_u64_binop empty_env le1 m Oxor);
                    [apply eval_Etempvar; unfold le1; rewrite PTree.gss; reflexivity | reflexivity |
                     apply eval_Etempvar; unfold le1; rewrite PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity]
                | reflexivity | rewrite Z.add_0_r; exact Hst1].
      * unfold le2. replace (Z.of_nat (S k)) with (Z.of_nat k + 1) by lia.
        apply exec_set.
        eapply eval_u32_add;
          [right; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
           apply eval_Etempvar; unfold le1; rewrite !PTree.gso by neq_ident; exact Hlk | reflexivity |
           apply eval_Econst_int | reflexivity].
      * exact Hloop.
    + intros id Hid. rewrite Hpres by exact Hid.
      unfold le2, le1. destruct Hid as [->|[->|[->| ->]]]; rewrite !PTree.gso by neq_ident; reflexivity.
Qed.

(* Loop 2: while (n - off >= 72u) *)
Lemma sha3_update_loop2 : forall bc oc bp op chunk off s le m,
  memcpy_spec ge ->
  (8 | oc) -> 0 <= oc -> oc + 208 <= Ptrofs.max_unsigned ->
  0 <= op -> op + Z.of_nat (length chunk) <= Ptrofs.max_unsigned ->
  Z.of_nat (length chunk) <= Int.max_unsigned ->
  range_disjoint bc oc 208 bp op (Z.of_nat (length chunk)) ->
  (off <= length chunk)%nat ->
  length s = 25%nat ->
  writable_region m bc oc 208 ->
  words64_at m bc oc s ->
  u32_at m bc (oc + 200) (Int.repr 0) ->
  bytes_at m bp op chunk ->
  le ! _c = Some (Vptr bc (Ptrofs.repr oc)) ->
  le ! _p = Some (Vptr bp (Ptrofs.repr op)) ->
  le ! _n = Some (Vint (Int.repr (Z.of_nat (length chunk)))) ->
  le ! _off = Some (Vint (Int.repr (Z.of_nat off))) ->
  let blks := split_blocks 72%nat (skipn off chunk) in
  let off_end := (off + 72 * length blks)%nat in
  exists le' m',
    exec_stmt ge f_sha3_512_update empty_env
      (match fn_body f_sha3_512_update with
       | Ssequence _ (Ssequence _ (Ssequence l2 _)) => l2
       | _ => Sskip
       end)
      le m le' m' /\
    (off_end <= length chunk)%nat /\
    (length chunk - off_end < 72)%nat /\
    sha3_ctx_at m' bc oc (sha3_st_update {| s3_s := s; s3_pos := 0%nat |} (slice chunk off (off_end - off)%nat)) /\
    s3_pos (sha3_st_update {| s3_s := s; s3_pos := 0%nat |} (slice chunk off (off_end - off)%nat)) = 0%nat /\
    bytes_at m' bp op chunk /\
    le' ! _c = Some (Vptr bc (Ptrofs.repr oc)) /\
    le' ! _p = Some (Vptr bp (Ptrofs.repr op)) /\
    le' ! _n = Some (Vint (Int.repr (Z.of_nat (length chunk)))) /\
    le' ! _off = Some (Vint (Int.repr (Z.of_nat off_end))) /\
    mem_frame (outside_range bc oc 200) m m'.
Proof.
  intros bc oc bp op chunk.
  set (n := length chunk).
  intros off s le m.
  remember (length (split_blocks 72%nat (skipn off chunk))) as k eqn:Hk.
  revert off s le m Hk.
  induction k as [|k IH]; intros off s le m Hk Hmc Hal Hoc1 Hoc2 Hop1 Hop2 Hnmax Hrd Hoff Hslen Hwr Hws Hpos Hbytes Hlc Hlp Hln Hloff;
    fold n in Hnmax, Hoff, Hop2.
  - destruct (split_blocks 72%nat (skipn off chunk)) as [|b bs] eqn:Esp; [| simpl in Hk; lia].
    assert (Hlt : (n - off < 72)%nat).
    { destruct (Nat.lt_ge_cases (n - off) 72) as [Hlt | Hge]; [exact Hlt |].
      exfalso.
      pose proof (split_blocks_cons_skipn byte 72%nat chunk off ltac:(lia) ltac:(unfold n in *; lia)) as Hc.
      rewrite Esp in Hc. discriminate. }
    cbv zeta. simpl length. rewrite Nat.mul_0_r, Nat.add_0_r, Nat.sub_diag.
    unfold slice; rewrite firstn_O; cbn [sha3_st_update fold_left s3_pos].
    exists le, m. splits; try assumption; try lia.
    + cbn [fn_body f_sha3_512_update].
      eapply exec_while_done.
      * eapply (eval_u32_cmp empty_env le m Oge) with (x := Z.of_nat n - Z.of_nat off) (y := 72);
          [lia | change Int.max_unsigned with 4294967295; lia |
           eapply eval_u32_sub with (x := Z.of_nat n) (y := Z.of_nat off);
             [lia | lia | apply eval_Etempvar; exact Hln | reflexivity | apply eval_Etempvar; exact Hloff | reflexivity] |
           reflexivity | apply eval_Econst_int | reflexivity | right; right; right; left; reflexivity].
      * cbv beta iota. rewrite (proj2 (Z.leb_gt 72 (Z.of_nat n - Z.of_nat off)) ltac:(lia)). apply bool_val_of_bool.
    + unfold sha3_ctx_at; cbn [s3_s s3_pos Z.of_nat]; splits; try assumption; try lia.
      eapply valid_block_of_writable; [exact Hwr | lia].
    + apply mem_frame_refl.
  - assert (Hge : (off + 72 <= n)%nat).
    { destruct (Nat.le_gt_cases (off + 72) n) as [Hle | Hgt]; [exact Hle |].
      exfalso.
      rewrite split_blocks_short in Hk by (rewrite ?length_skipn; unfold n in *; lia).
      simpl in Hk; lia. }
    pose proof (split_blocks_cons_skipn byte 72%nat chunk off ltac:(lia) ltac:(unfold n in *; lia)) as Hcons.
    rewrite Hcons.
    assert (Hk' : k = length (split_blocks 72%nat (skipn (off + 72) chunk)))
      by (rewrite Hcons in Hk; simpl in Hk; lia).
    destruct ge_field_193 as [co [Hco [Hfs _]]].
    destruct find_funct_keccak_f1600 as [bk [Hsym_k Hfun_k]].
    destruct (sha3_update_9lanes_clight bc oc bp op chunk off 9%nat 0%nat s
                (PTree.set _k (Vint (Int.repr 0)) le) m
                Hal Hoc1 Hoc2 Hop1 Hop2 Hnmax ltac:(unfold n in *; lia) eq_refl Hslen Hrd Hwr Hws Hbytes
                ltac:(rewrite PTree.gso by neq_ident; exact Hlc)
                ltac:(rewrite PTree.gso by neq_ident; exact Hlp)
                ltac:(rewrite PTree.gso by neq_ident; exact Hloff)
                ltac:(rewrite PTree.gss; reflexivity))
      as [le1 [m1 [H9l [Hp1 [Hws1 Hf1]]]]].
    rewrite sha3_xor_9lanes_eq_block72 in Hws1 by exact Hslen.
    assert (Hvb_c : Mem.valid_block m bc) by (eapply valid_block_of_writable; [exact Hwr | lia]).
    assert (Hwr1 : writable_region m1 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf1 | exact Hvb_c | exact Hwr]).
    assert (Hvb_c1 : Mem.valid_block m1 bc) by (eapply mem_frame_valid_block; [exact Hf1 | exact Hvb_c]).
    set (blk := slice chunk off 72%nat).
    set (s1 := sha3_xor_block72 s blk).
    destruct (keccak_f1600_correct m1 bc oc s1 Hmc Hal Hoc1 ltac:(lia)
                (sha3_xor_block72_length s blk)
                ltac:(eapply writable_subrange; [exact Hwr1 | lia | lia]) Hws1)
      as [m2 [Hkcall [Hws2 Hf2]]].
    assert (Hf02 : mem_frame (outside_range bc oc 200) m m2) by (eapply mem_frame_trans; eauto).
    assert (Hwr2 : writable_region m2 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf02 | exact Hvb_c | exact Hwr]).
    assert (Hpos2 : u32_at m2 bc (oc + 200) (Int.repr 0))
      by (eapply mem_frame_u32_at; [exact Hf02 | intros p Hp; right; right; lia | exact Hpos]).
    assert (Hbytes2 : bytes_at m2 bp op chunk).
    { eapply mem_frame_bytes_at; [exact Hf02 | | exact Hbytes].
      intros p Hp. eapply range_disjoint_outside; [| exact Hp]; eapply range_disjoint_sub; [exact Hrd | lia | lia | lia | lia]. }
    assert (Hle1_c : le1 ! _c = Some (Vptr bc (Ptrofs.repr oc))) by (rewrite Hp1 by auto; rewrite PTree.gso by neq_ident; exact Hlc).
    assert (Hle1_p : le1 ! _p = Some (Vptr bp (Ptrofs.repr op))) by (rewrite Hp1 by auto; rewrite PTree.gso by neq_ident; exact Hlp).
    assert (Hle1_n : le1 ! _n = Some (Vint (Int.repr (Z.of_nat n)))) by (rewrite Hp1 by auto; rewrite PTree.gso by neq_ident; exact Hln).
    assert (Hle1_off : le1 ! _off = Some (Vint (Int.repr (Z.of_nat off)))) by (rewrite Hp1 by auto; rewrite PTree.gso by neq_ident; exact Hloff).
    set (le2 := PTree.set _off (Vint (Int.repr (Z.of_nat (off + 72)))) le1).
    destruct (IH (off + 72)%nat (keccak_f1600_spec s1) le2 m2 Hk'
                Hmc Hal Hoc1 Hoc2 Hop1 Hop2 Hnmax Hrd ltac:(unfold n in *; lia)
                (keccak_f1600_spec_length s1 (sha3_xor_block72_length s blk))
                Hwr2 Hws2 Hpos2 Hbytes2
                ltac:(unfold le2; rewrite PTree.gso by neq_ident; exact Hle1_c)
                ltac:(unfold le2; rewrite PTree.gso by neq_ident; exact Hle1_p)
                ltac:(unfold le2; rewrite PTree.gso by neq_ident; exact Hle1_n)
                ltac:(unfold le2; rewrite PTree.gss; reflexivity))
      as [le' [m' (Hloop & Hoff' & Hlt' & Hctx' & Hpos' & Hbytes' & Hlc' & Hlp' & Hln' & Hloff' & Hf_rest)]].
    cbv zeta. simpl length.
    set (k_tail := length (split_blocks 72 (skipn (off + 72) chunk))) in *.
    replace (off + 72 * S k_tail)%nat with (off + 72 + 72 * k_tail)%nat by lia.
    assert (Hsl_eq : slice chunk off (off + 72 + 72 * k_tail - off)%nat =
                     blk ++ slice chunk (off + 72)%nat (off + 72 + 72 * k_tail - (off + 72))%nat).
    { replace (off + 72 + 72 * k_tail - off)%nat with (72 + (off + 72 + 72 * k_tail - (off + 72)))%nat by lia.
      apply slice_split. }
    assert (Hst_eq :
      sha3_st_update {| s3_s := s; s3_pos := 0%nat |} (slice chunk off (off + 72 + 72 * k_tail - off)%nat) =
      sha3_st_update {| s3_s := keccak_f1600_spec s1; s3_pos := 0%nat |}
        (slice chunk (off + 72)%nat (off + 72 + 72 * k_tail - (off + 72))%nat)).
    { rewrite Hsl_eq, sha3_st_update_app. f_equal.
      apply sha3_st_update_block72_any; [exact Hslen | apply slice_length; unfold n in *; lia]. }
    rewrite Hst_eq.
    exists le', m'. splits; try assumption; [| eapply mem_frame_trans; eauto].
    cbn [fn_body f_sha3_512_update].
    eapply exec_while_iter with (le1 := le2) (m1 := m2).
    + eapply (eval_u32_cmp empty_env le m Oge) with (x := Z.of_nat n - Z.of_nat off) (y := 72);
        [lia | change Int.max_unsigned with 4294967295; lia |
         eapply eval_u32_sub with (x := Z.of_nat n) (y := Z.of_nat off);
           [lia | lia | apply eval_Etempvar; exact Hln | reflexivity | apply eval_Etempvar; exact Hloff | reflexivity] |
         reflexivity | apply eval_Econst_int | reflexivity | right; right; right; left; reflexivity].
    + cbv beta iota. rewrite (proj2 (Z.leb_le 72 (Z.of_nat n - Z.of_nat off)) ltac:(lia)). apply bool_val_of_bool.
    + eapply exec_seq with (le1 := le1) (m1 := m1).
      * eapply exec_seq; [apply exec_set; apply eval_Econst_int | exact H9l].
      * eapply exec_seq with (le1 := le1) (m1 := m2).
        -- eapply exec_call_stmt_cc with (vf := Vptr bk Ptrofs.zero) (vargs := [Vptr bc (Ptrofs.repr (oc + 0))]) (vres := Vundef);
             [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym_k] |
              econstructor; [eapply eval_field_array; [exact Hle1_c | exact Hco | exact Hfs] | reflexivity | constructor] |
              exact Hfun_k | reflexivity | rewrite Z.add_0_r; exact Hkcall].
        -- unfold le2. replace (Z.of_nat (off + 72)) with (Z.of_nat off + 72) by lia.
           apply exec_set.
           eapply eval_u32_add;
             [left; reflexivity | lia | change Int.max_signed with 2147483647; lia |
              apply eval_Etempvar; exact Hle1_off | reflexivity | apply eval_Econst_int | reflexivity].
    + exact Hloop.
Qed.

(* Loop 3: while (off < n) with s3_pos st + (n - off) < 72 *)
Lemma sha3_update_loop3 : forall bc oc bp op chunk rem off st le m,
  sha3_ctx_at m bc oc st ->
  0 <= op -> op + Z.of_nat (length chunk) <= Ptrofs.max_unsigned ->
  Z.of_nat (length chunk) <= Int.max_unsigned ->
  bytes_at m bp op chunk ->
  range_disjoint bc oc 208 bp op (Z.of_nat (length chunk)) ->
  (off + rem = length chunk)%nat ->
  (s3_pos st + rem < 72)%nat ->
  le ! _c = Some (Vptr bc (Ptrofs.repr oc)) ->
  le ! _p = Some (Vptr bp (Ptrofs.repr op)) ->
  le ! _n = Some (Vint (Int.repr (Z.of_nat (length chunk)))) ->
  le ! _off = Some (Vint (Int.repr (Z.of_nat off))) ->
  exists le' m',
    exec_stmt ge f_sha3_512_update empty_env
      (match fn_body f_sha3_512_update with
       | Ssequence _ (Ssequence _ (Ssequence _ l3)) => l3
       | _ => Sskip
       end)
      le m le' m' /\
    sha3_ctx_at m' bc oc (sha3_st_update st (slice chunk off rem)) /\
    mem_frame (outside_range bc oc 208) m m'.
Proof.
  intros bc oc bp op chunk rem.
  induction rem as [|rem IH]; intros off st le m Hctx Hop1 Hop2 Hnmax Hbytes Hrd Hsum Hpos_rem Hlc Hlp Hln Hloff.
  - assert (Hoff_eq : off = length chunk) by lia.
    unfold slice; rewrite firstn_O; cbn [sha3_st_update fold_left].
    exists le, m. splits; [| exact Hctx | apply mem_frame_refl].
    cbn [fn_body f_sha3_512_update].
    eapply exec_while_done.
    + eapply (eval_u32_cmp empty_env le m Olt) with (x := Z.of_nat off) (y := Z.of_nat (length chunk));
        [lia | lia | apply eval_Etempvar; exact Hloff | reflexivity | apply eval_Etempvar; exact Hln | reflexivity | left; reflexivity].
    + cbv beta iota. rewrite (proj2 (Z.ltb_ge (Z.of_nat off) (Z.of_nat (length chunk))) ltac:(lia)). apply bool_val_of_bool.
  - assert (Hoff_lt : (off < length chunk)%nat) by lia.
    destruct Hctx as (Hal & Hoc1 & Hoc2 & Hvb_c & Hwr & Hslen & Hposlt & Hws & Hpos).
    destruct ge_field_193 as [co [Hco [Hfs Hfpos]]].
    set (pos0 := s3_pos st) in *.
    set (lane := (pos0 / 8)%nat).
    set (sh_nat := ((pos0 mod 8) * 8)%nat).
    assert (Hlane_lt : (lane < 9)%nat) by (unfold lane; apply Nat.Div0.div_lt_upper_bound; lia).
    assert (Hsh_lt : (sh_nat < 64)%nat) by (unfold sh_nat; pose proof (Nat.mod_upper_bound pos0 8 ltac:(lia)); lia).
    set (b := nth_byte chunk off).
    set (old_lane := nth_i64 (s3_s st) lane).
    set (new_lane := Int64.xor old_lane (Int64.shl (byte_to_i64 b) (Int64.repr (Z.of_nat sh_nat)))).
    set (s1 := sha3_xor_byte (s3_s st) pos0 b).
    assert (Hs1_eq : s1 = upd_nth (s3_s st) lane new_lane) by reflexivity.
    destruct (writable_store_exists Mint64 m bc (oc + 8 * Z.of_nat lane) (Vlong new_lane)) as [m1 Hst_s];
      [change (align_chunk Mint64) with 8; apply Z.divide_add_r; [exact Hal | exists (Z.of_nat lane); lia]
      | eapply writable_subrange; [exact Hwr | lia | change (size_chunk Mint64) with 8; lia] |].
    assert (Hf1 : mem_frame (outside_range bc (oc + 8 * Z.of_nat lane) 8) m m1) by (apply (mem_frame_store _ _ _ _ _ _ Hst_s)).
    assert (Hf1_208 : mem_frame (outside_range bc oc 208) m m1) by (eapply mem_frame_outside_sub; [| | exact Hf1]; lia).
    assert (Hwr1 : writable_region m1 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf1_208 | exact Hvb_c | exact Hwr]).
    assert (Hvb_c1 : Mem.valid_block m1 bc) by (eapply mem_frame_valid_block; [exact Hf1_208 | exact Hvb_c]).
    assert (Hws1 : words64_at m1 bc oc s1) by (rewrite Hs1_eq; eapply words64_at_store; [lia | exact Hws | exact Hst_s]).
    assert (Hpos1_pre : u32_at m1 bc (oc + 200) (Int.repr (Z.of_nat pos0)))
      by (eapply mem_frame_u32_at; [exact Hf1 | intros p Hp; right; right; lia | exact Hpos]).
    destruct (writable_store_exists Mint32 m1 bc (oc + 200) (Vint (Int.repr (Z.of_nat (S pos0))))) as [m2 Hst_p];
      [change (align_chunk Mint32) with 4; apply Z.divide_add_r; [eapply Z.divide_trans; [exists 2; reflexivity | exact Hal] | exists 50; lia]
      | eapply writable_subrange; [exact Hwr1 | lia | change (size_chunk Mint32) with 4; lia] |].
    assert (Hf2 : mem_frame (outside_range bc (oc + 200) 4) m1 m2) by (apply (mem_frame_store _ _ _ _ _ _ Hst_p)).
    assert (Hf2_208 : mem_frame (outside_range bc oc 208) m1 m2) by (eapply mem_frame_outside_sub; [| | exact Hf2]; lia).
    assert (Hf02 : mem_frame (outside_range bc oc 208) m m2) by (eapply mem_frame_trans; eauto).
    assert (Hwr2 : writable_region m2 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf02 | exact Hvb_c | exact Hwr]).
    assert (Hvb_c2 : Mem.valid_block m2 bc) by (eapply mem_frame_valid_block; [exact Hf02 | exact Hvb_c]).
    assert (Hws2 : words64_at m2 bc oc s1)
      by (eapply mem_frame_words64_at; [exact Hf2 | intros p Hp; right; left; unfold s1 in Hp; rewrite sha3_xor_byte_length, Hslen in Hp; lia | exact Hws1]).
    assert (Hbytes2 : bytes_at m2 bp op chunk)
      by (eapply mem_frame_bytes_at; [exact Hf02 | intros p Hp; eapply range_disjoint_outside; [exact Hrd | exact Hp] | exact Hbytes]).
    set (st1 := sha3_st_step_byte st b).
    assert (Hst1_eq : st1 = {| s3_s := s1; s3_pos := S pos0 |}).
    { unfold st1, sha3_st_step_byte. fold pos0 s1.
      rewrite (proj2 (Nat.eqb_neq (S pos0) 72) ltac:(lia)). reflexivity. }
    assert (Hctx2 : sha3_ctx_at m2 bc oc st1).
    { rewrite Hst1_eq. unfold sha3_ctx_at. cbn [s3_s s3_pos].
      splits; try assumption; try lia.
      - unfold s1; rewrite sha3_xor_byte_length; exact Hslen.
      - unfold u32_at; rewrite (Mem.load_store_same _ _ _ _ _ _ Hst_p); reflexivity. }
    set (le_off := PTree.set _off (Vint (Int.repr (Z.of_nat (S off)))) (PTree.set _t'5 (Vint (Int.repr (Z.of_nat off))) le)).
    set (le_xor := PTree.set _t'11 (Vint (Int.repr (Z.of_nat pos0)))
                     (PTree.set _t'10 (Vint (Int.repr (Byte.unsigned b)))
                       (PTree.set _t'9 (Vlong old_lane)
                         (PTree.set _t'8 (Vint (Int.repr (Z.of_nat pos0)))
                           (PTree.set _t'7 (Vint (Int.repr (Z.of_nat pos0))) le_off))))).
    set (le_inc := PTree.set _t'6 (Vint (Int.repr (Z.of_nat pos0))) le_xor).
    destruct (IH (S off) st1 le_inc m2 Hctx2 Hop1 Hop2 Hnmax Hbytes2 Hrd ltac:(lia)
                ltac:(rewrite Hst1_eq; cbn [s3_pos]; lia)
                ltac:(unfold le_inc, le_xor, le_off; rewrite !PTree.gso by neq_ident; exact Hlc)
                ltac:(unfold le_inc, le_xor, le_off; rewrite !PTree.gso by neq_ident; exact Hlp)
                ltac:(unfold le_inc, le_xor, le_off; rewrite !PTree.gso by neq_ident; exact Hln)
                ltac:(unfold le_inc, le_xor, le_off; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity))
      as [le' [m' [Hloop [Hctx' Hf_rest]]]].
    assert (Hsl_eq : slice chunk off (S rem) = [b] ++ slice chunk (S off) rem).
    { replace (S rem) with (1 + rem)%nat by lia. rewrite slice_split.
      f_equal; [| f_equal; lia].
      apply nth_ext with (d := Byte.zero) (d' := Byte.zero); [rewrite slice_length by lia; reflexivity |].
      intros j Hj. rewrite slice_length in Hj by lia. destruct j; [| lia].
      rewrite nth_slice by lia. unfold b, nth_byte. rewrite Nat.add_0_r. reflexivity. }
    rewrite Hsl_eq, sha3_st_update_app.
    exists le', m'. splits; [| exact Hctx' | eapply mem_frame_trans; eauto].
    cbn [fn_body f_sha3_512_update].
    eapply exec_while_iter with (le1 := le_inc) (m1 := m2).
    + eapply (eval_u32_cmp empty_env le m Olt) with (x := Z.of_nat off) (y := Z.of_nat (length chunk));
        [lia | lia | apply eval_Etempvar; exact Hloff | reflexivity | apply eval_Etempvar; exact Hln | reflexivity | left; reflexivity].
    + cbv beta iota. rewrite (proj2 (Z.ltb_lt (Z.of_nat off) (Z.of_nat (length chunk))) ltac:(lia)). apply bool_val_of_bool.
    + eapply exec_seq with (le1 := le_xor) (m1 := m1).
      * eapply exec_seq with (le1 := le_off) (m1 := m).
        -- eapply exec_seq; [apply exec_set; apply eval_Etempvar; exact Hloff |].
           unfold le_off. apply exec_set. replace (Z.of_nat (S off)) with (Z.of_nat off + 1) by lia.
           eapply eval_u32_add; [right; reflexivity | lia | change Int.max_signed with 2147483647; lia |
                                 apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity | apply eval_Econst_int | reflexivity].
        -- unfold le_xor.
           eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [unfold le_off; rewrite !PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfpos | lia | exact Hpos] |].
           eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [unfold le_off; rewrite !PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfpos | lia | exact Hpos] |].
           eapply exec_seq.
           { apply exec_set. eapply eval_deref_load_u64 with (b := bc) (ofs := oc + 0 + 8 * Z.of_nat lane).
             - eapply eval_ptr_add_u64_u32;
                 [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
                  eapply eval_field_array; [unfold le_off; rewrite !PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfs] | reflexivity |
                  unfold lane; rewrite <- z_shiftr_3_div8; eapply eval_u32_shr_z;
                    [change Int.max_unsigned with 4294967295; lia | lia | apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity | apply eval_Econst_int | reflexivity] | reflexivity].
             - lia.
             - rewrite Z.add_0_r. eapply words64_at_load'; [exact Hws | lia]. }
           eapply exec_seq.
           { apply exec_set. eapply eval_deref_load_u8 with (b := bp) (ofs := op + Z.of_nat off);
               [eapply eval_ptr_add_u8_uint;
                  [left; reflexivity | lia | apply eval_Etempvar; unfold le_off; rewrite !PTree.gso by neq_ident; exact Hlp | reflexivity |
                   apply eval_Etempvar; unfold le_off; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity]
               | lia | apply bytes_at_load_u8; [exact Hoff_lt | exact Hbytes]]. }
           eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [unfold le_off; rewrite !PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfpos | lia | exact Hpos] |].
           eapply exec_assign_deref_u64 with (b := bc) (ofs := oc + 0 + 8 * Z.of_nat lane) (v := new_lane).
           ++ eapply eval_ptr_add_u64_u32;
                [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
                 eapply eval_field_array; [unfold le_off; rewrite !PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfs] | reflexivity |
                 unfold lane; rewrite <- z_shiftr_3_div8; eapply eval_u32_shr_z;
                   [change Int.max_unsigned with 4294967295; lia | lia | apply eval_Etempvar; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity | apply eval_Econst_int | reflexivity] | reflexivity].
           ++ lia.
           ++ unfold new_lane. apply (eval_u64_binop empty_env _ m Oxor);
                [apply eval_Etempvar; rewrite !PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity | | reflexivity].
              eapply eval_u64_shl; [left; reflexivity | lia | eapply eval_cast_u8_to_u64; [apply eval_Etempvar; rewrite PTree.gso, PTree.gss by neq_ident; reflexivity | reflexivity] | reflexivity | | reflexivity].
              unfold sh_nat. rewrite Nat2Z.inj_mul, <- z_land_7_mod8.
              eapply eval_u32_mul;
                [change Int.max_unsigned with 4294967295; rewrite z_land_7_mod8; pose proof (Nat.mod_upper_bound pos0 8 ltac:(lia)); lia |
                 change Int.max_unsigned with 4294967295; lia |
                 eapply eval_u32_and_z; [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
                                         apply eval_Etempvar; rewrite PTree.gss; reflexivity | reflexivity | apply eval_Econst_int | reflexivity] |
                 reflexivity | apply eval_Econst_int | reflexivity].
           ++ reflexivity.
           ++ rewrite Z.add_0_r. exact Hst_s.
      * eapply exec_seq; [unfold le_inc; apply exec_set; eapply eval_field_load_u32; [unfold le_xor, le_off; rewrite !PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfpos | lia | exact Hpos1_pre] |].
        eapply exec_assign_field_u32;
          [unfold le_inc, le_xor, le_off; rewrite !PTree.gso by neq_ident; exact Hlc | exact Hco | exact Hfpos | lia | | reflexivity | exact Hst_p].
        replace (Z.of_nat (S pos0)) with (Z.of_nat pos0 + 1) by lia.
        eapply eval_u32_add; [right; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
                              apply eval_Etempvar; unfold le_inc; rewrite PTree.gss; reflexivity | reflexivity | apply eval_Econst_int | reflexivity].
    + exact Hloop.
Qed.

Lemma sha3_512_update_correct : forall m bc oc bp op st chunk,
  memcpy_spec ge ->
  sha3_ctx_at m bc oc st ->
  0 <= op -> op + Z.of_nat (length chunk) <= Ptrofs.max_unsigned ->
  Z.of_nat (length chunk) <= Int.max_unsigned ->
  bytes_at m bp op chunk ->
  range_disjoint bc oc 208 bp op (Z.of_nat (length chunk)) ->
  exists m',
    exec_call_cc ge (Internal f_sha3_512_update)
      [Vptr bc (Ptrofs.repr oc); Vptr bp (Ptrofs.repr op); Vint (Int.repr (Z.of_nat (length chunk)))]
      m Vundef m' /\
    sha3_ctx_at m' bc oc (sha3_st_update st chunk) /\
    mem_frame (outside_range bc oc 208) m m'.
Proof.
  intros m bc oc bp op st chunk Hmc Hctx Hop1 Hop2 Hnmax Hbytes Hrd.
  set (n := length chunk).
  set (le0 := PTree.set _n (Vint (Int.repr (Z.of_nat n)))
                (PTree.set _p (Vptr bp (Ptrofs.repr op))
                  (PTree.set _c (Vptr bc (Ptrofs.repr oc))
                    (create_undef_temps (fn_temps f_sha3_512_update))))).
  set (le_init := PTree.set _off (Vint (Int.repr 0)) le0).
  destruct (sha3_update_loop1 bc oc bp op chunk n 0%nat st le_init m Hmc Hctx Hop1 Hop2 Hnmax Hbytes Hrd eq_refl
              ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity))
    as [off1 [st1 [le1 [m1 (Hl1 & Hoff1 & Hexit1 & Hst1 & Hctx1 & Hbytes1 & Hlc1 & Hlp1 & Hln1 & Hloff1 & Hf1)]]]].
  destruct Hexit1 as [Hoff1_eq | Hpos1_0].
  - (* Loop 1 already consumed all of chunk -> Loops 2 & 3 exit immediately *)
    assert (Hst1_all : st1 = sha3_st_update st chunk).
    { rewrite Hst1, Hoff1_eq, Nat.sub_0_r. unfold slice; rewrite skipn_O, firstn_all. reflexivity. }
    exists m1. splits; [| rewrite <- Hst1_all; exact Hctx1 | exact Hf1].
    eapply exec_fn_void_novars with (le0 := le0) (le1 := le1);
      [reflexivity | apply list_norepet_ident_b_sound; vm_compute; reflexivity
      | apply list_disjoint_ident_b_sound; vm_compute; reflexivity | reflexivity |].
    unfold f_sha3_512_update; cbn [fn_body].
    eapply exec_seq with (le1 := le_init) (m1 := m); [unfold le_init; apply exec_set; apply eval_Econst_int |].
    eapply exec_seq with (le1 := le1) (m1 := m1); [exact Hl1 |].
    eapply exec_seq with (le1 := le1) (m1 := m1).
    + eapply exec_while_done.
      * eapply (eval_u32_cmp empty_env le1 m1 Oge) with (x := Z.of_nat n - Z.of_nat off1) (y := 72);
          [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
           eapply eval_u32_sub with (x := Z.of_nat n) (y := Z.of_nat off1);
             [lia | lia | apply eval_Etempvar; exact Hln1 | reflexivity | apply eval_Etempvar; exact Hloff1 | reflexivity] |
           reflexivity | apply eval_Econst_int | reflexivity | right; right; right; left; reflexivity].
      * cbv beta iota. rewrite (proj2 (Z.leb_gt 72 (Z.of_nat n - Z.of_nat off1)) ltac:(lia)). apply bool_val_of_bool.
    + eapply exec_while_done.
      * eapply (eval_u32_cmp empty_env le1 m1 Olt) with (x := Z.of_nat off1) (y := Z.of_nat n);
          [lia | lia | apply eval_Etempvar; exact Hloff1 | reflexivity | apply eval_Etempvar; exact Hln1 | reflexivity | left; reflexivity].
      * cbv beta iota. rewrite (proj2 (Z.ltb_ge (Z.of_nat off1) (Z.of_nat n)) ltac:(lia)). apply bool_val_of_bool.
  - (* s3_pos st1 = 0 -> run Loop 2 then Loop 3 *)
    destruct Hctx1 as (Hal & Hoc1 & Hoc2 & Hvb_c1 & Hwr1 & Hslen1 & _ & Hws1 & Hpos1).
    destruct st1 as [s1 pos1]; cbn [s3_s s3_pos] in *. subst pos1.
    destruct (sha3_update_loop2 bc oc bp op chunk off1 s1 le1 m1 Hmc Hal Hoc1 Hoc2 Hop1 Hop2 Hnmax Hrd ltac:(lia)
                Hslen1 Hwr1 Hws1 Hpos1 Hbytes1 Hlc1 Hlp1 Hln1 Hloff1)
      as [le2 [m2 (Hl2 & Hoff2 & Hlt2 & Hctx2 & Hpos2 & Hbytes2 & Hlc2 & Hlp2 & Hln2 & Hloff2 & Hf2)]].
    set (off2 := (off1 + 72 * length (split_blocks 72 (skipn off1 chunk)))%nat) in *.
    set (st2 := sha3_st_update {| s3_s := s1; s3_pos := 0%nat |} (slice chunk off1 (off2 - off1)%nat)) in *.
    destruct (sha3_update_loop3 bc oc bp op chunk (n - off2)%nat off2 st2 le2 m2
                Hctx2 Hop1 Hop2 Hnmax Hbytes2 Hrd ltac:(lia) ltac:(rewrite Hpos2; lia)
                Hlc2 Hlp2 Hln2 Hloff2)
      as [le3 [m3 [Hl3 [Hctx3 Hf3]]]].
    assert (Hst_all : sha3_st_update st2 (slice chunk off2 (n - off2)%nat) = sha3_st_update st chunk).
    { unfold st2. rewrite Hst1. rewrite <- !sha3_st_update_app. f_equal.
      rewrite Nat.sub_0_r, app_assoc.
      replace (slice chunk 0 off1 ++ slice chunk off1 (off2 - off1)) with (slice chunk 0 off2)
        by (replace off2 with (off1 + (off2 - off1))%nat at 1 by lia; rewrite slice_split; reflexivity).
      replace (slice chunk 0 off2 ++ slice chunk off2 (n - off2)) with (slice chunk 0 n)
        by (replace n with (off2 + (n - off2))%nat at 1 by lia; rewrite slice_split; reflexivity).
      unfold slice; rewrite skipn_O; apply firstn_all. }
    rewrite Hst_all in Hctx3.
    exists m3. splits; [| exact Hctx3 |].
    + eapply exec_fn_void_novars with (le0 := le0) (le1 := le3);
        [reflexivity | apply list_norepet_ident_b_sound; vm_compute; reflexivity
        | apply list_disjoint_ident_b_sound; vm_compute; reflexivity | reflexivity |].
      unfold f_sha3_512_update; cbn [fn_body].
      eapply exec_seq with (le1 := le_init) (m1 := m); [unfold le_init; apply exec_set; apply eval_Econst_int |].
      eapply exec_seq with (le1 := le1) (m1 := m1); [exact Hl1 |].
      eapply exec_seq with (le1 := le2) (m1 := m2); [exact Hl2 | exact Hl3].
    + eapply mem_frame_trans; [exact Hf1 |].
      eapply mem_frame_trans; [eapply mem_frame_outside_sub; [| | exact Hf2]; lia | exact Hf3].
Qed.

(* ---- 5. f_sha3_512_final refinement ---- *)

Lemma sha3_final_out_loop : forall bc oc bout oout s rem i le m,
  0 <= oc -> oc + 208 <= Ptrofs.max_unsigned ->
  0 <= oout -> oout + 64 <= Ptrofs.max_unsigned ->
  (i + rem = 64)%nat ->
  length s = 25%nat ->
  range_disjoint bc oc 208 bout oout 64 ->
  writable_region m bout oout 64 ->
  words64_at m bc oc s ->
  bytes_at m bout oout (firstn i (sha3_squeeze_64 s)) ->
  le ! _c = Some (Vptr bc (Ptrofs.repr oc)) ->
  le ! _out = Some (Vptr bout (Ptrofs.repr oout)) ->
  le ! _i = Some (Vint (Int.repr (Z.of_nat i))) ->
  exists le' m',
    exec_stmt ge f_sha3_512_final empty_env
      (Sloop
        (Ssequence
          (Sifthenelse (Ebinop Olt (Etempvar _i tuint) (Econst_int (Int.repr 64) tuint) tint)
            Sskip Sbreak)
          (Ssequence
            (Sset _t'1
              (Ederef
                (Ebinop Oadd
                  (Efield (Ederef (Etempvar _c (tptr (Tstruct __193 noattr))) (Tstruct __193 noattr)) _s (tarray tulong 25))
                  (Ebinop Oshr (Etempvar _i tuint) (Econst_int (Int.repr 3) tuint) tuint) (tptr tulong)) tulong))
            (Sassign
              (Ederef (Ebinop Oadd (Etempvar _out (tptr tuchar)) (Etempvar _i tuint) (tptr tuchar)) tuchar)
              (Ecast
                (Ebinop Oshr (Etempvar _t'1 tulong)
                  (Ebinop Omul (Ebinop Oand (Etempvar _i tuint) (Econst_int (Int.repr 7) tuint) tuint)
                               (Econst_int (Int.repr 8) tuint) tuint) tulong) tuchar))))
        (Sset _i (Ebinop Oadd (Etempvar _i tuint) (Econst_int (Int.repr 1) tint) tuint)))
      le m le' m' /\
    bytes_at m' bout oout (sha3_squeeze_64 s) /\
    mem_frame (outside_range bout oout 64) m m'.
Proof.
  intros bc oc bout oout s rem.
  induction rem as [|rem IH]; intros i le m Hoc1 Hoc2 Hout1 Hout2 Hsum Hslen Hrd Hwr Hws Hbytes Hlc Hlout Hli.
  - assert (Hi64 : i = 64%nat) by lia. subst i.
    rewrite firstn_all2 in Hbytes by (rewrite sha3_squeeze_64_length by exact Hslen; lia).
    exists le, m. splits; [| exact Hbytes | apply mem_frame_refl].
    eapply exec_for_done.
    + eapply (eval_u32_cmp empty_env le m Olt) with (x := 64) (y := 64);
        [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
         apply eval_Etempvar; exact Hli | reflexivity | apply eval_Econst_int | reflexivity | left; reflexivity].
    + apply bool_val_of_bool.
  - assert (Hilt : (i < 64)%nat) by lia.
    destruct ge_field_193 as [co [Hco [Hfs _]]].
    set (lane := (i / 8)%nat).
    set (sh_nat := ((i mod 8) * 8)%nat).
    assert (Hlane_lt : (lane < 8)%nat) by (unfold lane; apply Nat.Div0.div_lt_upper_bound; lia).
    assert (Hsh_lt : (sh_nat < 64)%nat) by (unfold sh_nat; pose proof (Nat.mod_upper_bound i 8 ltac:(lia)); lia).
    set (w := nth_i64 s lane).
    set (bval := Int.zero_ext 8 (Int.repr (Int64.unsigned (Int64.shru w (Int64.repr (Z.of_nat sh_nat)))))).
    destruct (writable_store_exists Mint8unsigned m bout (oout + Z.of_nat i) (Vint bval)) as [m1 Hst1];
      [simpl; apply Z.divide_1_l | eapply writable_subrange; [exact Hwr | lia | change (size_chunk Mint8unsigned) with 1; lia] |].
    assert (Hf1 : mem_frame (outside_range bout oout 64) m m1)
      by (eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst1)]; change (size_chunk Mint8unsigned) with 1; lia).
    assert (Hwr1 : writable_region m1 bout oout 64)
      by (eapply mem_frame_writable_region; [exact Hf1 | eapply valid_block_of_writable; [exact Hwr | lia] | exact Hwr]).
    assert (Hws1 : words64_at m1 bc oc s).
    { eapply mem_frame_words64_at; [exact Hf1 | | exact Hws].
      intros p Hp. eapply range_disjoint_outside; [apply range_disjoint_sym; exact Hrd | lia]. }
    assert (Hbytes1 : bytes_at m1 bout oout (firstn (S i) (sha3_squeeze_64 s))).
    { rewrite (firstn_S_nth byte (sha3_squeeze_64 s) i Byte.zero) by (rewrite sha3_squeeze_64_length by exact Hslen; lia).
      replace (nth i (sha3_squeeze_64 s) Byte.zero) with (Byte.repr (Int.unsigned bval)).
      - eapply bytes_at_store_u8_extend; [exact Hbytes |].
        rewrite length_firstn, sha3_squeeze_64_length by exact Hslen.
        replace (Nat.min i 64) with i by lia. exact Hst1.
      - unfold bval. rewrite int_zero_ext_8_byte. symmetry.
        apply nth_sha3_squeeze_64; [exact Hslen | exact Hilt]. }
    set (le1 := PTree.set _t'1 (Vlong w) le).
    set (le2 := PTree.set _i (Vint (Int.repr (Z.of_nat (S i)))) le1).
    destruct (IH (S i) le2 m1 Hoc1 Hoc2 Hout1 Hout2 ltac:(lia) Hslen Hrd Hwr1 Hws1 Hbytes1
                ltac:(unfold le2, le1; rewrite !PTree.gso by neq_ident; exact Hlc)
                ltac:(unfold le2, le1; rewrite !PTree.gso by neq_ident; exact Hlout)
                ltac:(unfold le2; rewrite PTree.gss; reflexivity))
      as [le' [m' [Hloop [Hb' Hf2]]]].
    exists le', m'. splits; [| exact Hb' | eapply mem_frame_trans; eauto].
    eapply exec_for_iter with (le1 := le1) (m1 := m1) (le2 := le2) (m2 := m1).
    + eapply (eval_u32_cmp empty_env le m Olt) with (x := Z.of_nat i) (y := 64);
        [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
         apply eval_Etempvar; exact Hli | reflexivity | apply eval_Econst_int | reflexivity | left; reflexivity].
    + cbv beta iota. rewrite (proj2 (Z.ltb_lt (Z.of_nat i) 64) ltac:(lia)). apply bool_val_of_bool.
    + eapply exec_seq with (le1 := le1) (m1 := m).
      * unfold le1. apply exec_set.
        eapply eval_deref_load_u64 with (b := bc) (ofs := oc + 0 + 8 * Z.of_nat lane).
        -- eapply eval_ptr_add_u64_u32;
             [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
              eapply eval_field_array; [exact Hlc | exact Hco | exact Hfs] | reflexivity |
              unfold lane; rewrite <- z_shiftr_3_div8; eapply eval_u32_shr_z;
                [change Int.max_unsigned with 4294967295; lia | lia | apply eval_Etempvar; exact Hli | reflexivity | apply eval_Econst_int | reflexivity] | reflexivity].
        -- lia.
        -- rewrite Z.add_0_r. eapply words64_at_load'; [exact Hws | lia].
      * eapply exec_assign_deref_u8 with (b := bout) (ofs := oout + Z.of_nat i) (v := bval) (ty2 := tuchar).
        -- eapply eval_ptr_add_u8_uint;
             [left; reflexivity | change Int.max_unsigned with 4294967295; lia |
              apply eval_Etempvar; unfold le1; rewrite PTree.gso by neq_ident; exact Hlout | reflexivity |
              apply eval_Etempvar; unfold le1; rewrite PTree.gso by neq_ident; exact Hli | reflexivity].
        -- lia.
        -- unfold bval. eapply eval_cast_u64_to_u8; [| reflexivity].
           eapply eval_u64_shr; [left; reflexivity | lia | apply eval_Etempvar; unfold le1; rewrite PTree.gss; reflexivity | reflexivity | | reflexivity].
           unfold sh_nat. rewrite Nat2Z.inj_mul, <- z_land_7_mod8.
           eapply eval_u32_mul;
             [change Int.max_unsigned with 4294967295; rewrite z_land_7_mod8; pose proof (Nat.mod_upper_bound i 8 ltac:(lia)); lia |
              change Int.max_unsigned with 4294967295; lia |
              eapply eval_u32_and_z; [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
                                      apply eval_Etempvar; unfold le1; rewrite PTree.gso by neq_ident; exact Hli | reflexivity | apply eval_Econst_int | reflexivity] |
              reflexivity | apply eval_Econst_int | reflexivity].
        -- left; reflexivity.
        -- reflexivity.
        -- unfold bval. rewrite int_zero_ext_8_idem. exact Hst1.
    + unfold le2. replace (Z.of_nat (S i)) with (Z.of_nat i + 1) by lia.
      apply exec_set.
      eapply eval_u32_add;
        [right; reflexivity | change Int.max_unsigned with 4294967295; lia | change Int.max_signed with 2147483647; lia |
         apply eval_Etempvar; unfold le1; rewrite PTree.gso by neq_ident; exact Hli | reflexivity |
         apply eval_Econst_int | reflexivity].
    + exact Hloop.
Qed.

Lemma sha3_512_final_correct : forall m bc oc bout oout st,
  memcpy_spec ge ->
  sha3_ctx_at m bc oc st ->
  0 <= oout -> oout + 64 <= Ptrofs.max_unsigned ->
  writable_region m bout oout 64 ->
  range_disjoint bc oc 208 bout oout 64 ->
  exists m',
    exec_call_cc ge (Internal f_sha3_512_final)
      [Vptr bc (Ptrofs.repr oc); Vptr bout (Ptrofs.repr oout)] m Vundef m' /\
    bytes_at m' bout oout (sha3_st_final st) /\
    mem_frame (fun b p => outside_range bc oc 208 b p /\ outside_range bout oout 64 b p) m m'.
Proof.
  intros m bc oc bout oout st Hmc Hctx Hout1 Hout2 Hwr_out Hrd.
  destruct Hctx as (Hal & Hoc1 & Hoc2 & Hvb_c & Hwr_c & Hslen & Hposlt & Hws & Hpos).
  destruct ge_field_193 as [co [Hco [Hfs Hfpos]]].
  destruct find_funct_keccak_f1600 as [bk [Hsym_k Hfun_k]].
  set (pos0 := s3_pos st) in *.
  set (lane := (pos0 / 8)%nat).
  set (sh_nat := ((pos0 mod 8) * 8)%nat).
  assert (Hlane_lt : (lane < 9)%nat) by (unfold lane; apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Hsh_lt : (sh_nat < 64)%nat) by (unfold sh_nat; pose proof (Nat.mod_upper_bound pos0 8 ltac:(lia)); lia).
  (* Step 1: c->s[pos >> 3] ^= (0x06 << ((pos & 7) * 8)) *)
  set (old_lane := nth_i64 (s3_s st) lane).
  set (new_lane := Int64.xor old_lane (Int64.shl (byte_to_i64 (Byte.repr 6)) (Int64.repr (Z.of_nat sh_nat)))).
  set (s1 := sha3_xor_byte (s3_s st) pos0 (Byte.repr 6)).
  assert (Hs1_len : length s1 = 25%nat) by (unfold s1; rewrite sha3_xor_byte_length; exact Hslen).
  destruct (writable_store_exists Mint64 m bc (oc + 8 * Z.of_nat lane) (Vlong new_lane)) as [m1 Hst1];
    [change (align_chunk Mint64) with 8; apply Z.divide_add_r; [exact Hal | exists (Z.of_nat lane); lia]
    | eapply writable_subrange; [exact Hwr_c | lia | change (size_chunk Mint64) with 8; lia] |].
  assert (Hf1 : mem_frame (outside_range bc oc 200) m m1)
    by (eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst1)]; change (size_chunk Mint64) with 8; lia).
  assert (Hwr_c1 : writable_region m1 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf1 | exact Hvb_c | exact Hwr_c]).
  assert (Hws1 : words64_at m1 bc oc s1) by (unfold s1, sha3_xor_byte, sha3_xor_lane; eapply words64_at_store; [lia | exact Hws | exact Hst1]).
  (* Step 2: c->s[8] ^= (0x80 << 56) *)
  set (old8 := nth_i64 s1 8).
  set (new8 := Int64.xor old8 (Int64.shl (Int64.repr 128) (Int64.repr 56))).
  set (s2 := sha3_xor_lane s1 8%nat (Int64.shl (Int64.repr 128) (Int64.repr 56))).
  assert (Hs2_len : length s2 = 25%nat) by (unfold s2; rewrite sha3_xor_lane_length; exact Hs1_len).
  destruct (writable_store_exists Mint64 m1 bc (oc + 8 * 8) (Vlong new8)) as [m2 Hst2];
    [change (align_chunk Mint64) with 8; apply Z.divide_add_r; [exact Hal | exists 8; lia]
    | eapply writable_subrange; [exact Hwr_c1 | lia | change (size_chunk Mint64) with 8; lia] |].
  assert (Hf2 : mem_frame (outside_range bc oc 200) m1 m2)
    by (eapply mem_frame_outside_sub; [| | apply (mem_frame_store _ _ _ _ _ _ Hst2)]; change (size_chunk Mint64) with 8; lia).
  assert (Hf02 : mem_frame (outside_range bc oc 200) m m2) by (eapply mem_frame_trans; eauto).
  assert (Hwr_c2 : writable_region m2 bc oc 208) by (eapply mem_frame_writable_region; [exact Hf02 | exact Hvb_c | exact Hwr_c]).
  assert (Hws2 : words64_at m2 bc oc s2) by (unfold s2, sha3_xor_lane; eapply words64_at_store; [lia | exact Hws1 | exact Hst2]).
  (* Step 3: keccak_f1600(c->s) *)
  destruct (keccak_f1600_correct m2 bc oc s2 Hmc Hal Hoc1 ltac:(lia) Hs2_len
              ltac:(eapply writable_subrange; [exact Hwr_c2 | lia | lia]) Hws2)
    as [m3 [Hkcall [Hws3 Hf3]]].
  assert (Hf03 : mem_frame (outside_range bc oc 200) m m3) by (eapply mem_frame_trans; eauto).
  assert (Hwr_out3 : writable_region m3 bout oout 64)
    by (eapply mem_frame_writable_region; [exact Hf03 | eapply valid_block_of_writable; [exact Hwr_out | lia] | exact Hwr_out]).
  (* Step 4: squeeze 64 bytes into out *)
  set (le0 := PTree.set _out (Vptr bout (Ptrofs.repr oout))
                (PTree.set _c (Vptr bc (Ptrofs.repr oc))
                  (create_undef_temps (fn_temps f_sha3_512_final)))).
  set (le1 := PTree.set _t'6 (Vint (Int.repr (Z.of_nat pos0)))
                (PTree.set _t'5 (Vlong old_lane)
                  (PTree.set _t'4 (Vint (Int.repr (Z.of_nat pos0)))
                    (PTree.set _t'3 (Vint (Int.repr (Z.of_nat pos0))) le0)))).
  set (le2 := PTree.set _t'2 (Vlong old8) le1).
  set (le3 := PTree.set _i (Vint (Int.repr 0)) le2).
  destruct (sha3_final_out_loop bc oc bout oout (keccak_f1600_spec s2) 64%nat 0%nat le3 m3
              Hoc1 Hoc2 Hout1 Hout2 eq_refl (keccak_f1600_spec_length s2 Hs2_len) Hrd Hwr_out3 Hws3
              (bytes_at_nil m3 bout oout)
              ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity))
    as [le_end [m_end [Hout_loop [Hb_out Hf_out]]]].
  exists m_end. splits; [| exact Hb_out |].
  - eapply exec_fn_void_novars with (le0 := le0) (le1 := le_end);
      [reflexivity | apply list_norepet_ident_b_sound; vm_compute; reflexivity
      | apply list_disjoint_ident_b_sound; vm_compute; reflexivity | reflexivity |].
    unfold f_sha3_512_final; cbn [fn_body].
    eapply exec_seq with (le1 := le1) (m1 := m1).
    { unfold le1.
      eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [reflexivity | exact Hco | exact Hfpos | lia | exact Hpos] |].
      eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [reflexivity | exact Hco | exact Hfpos | lia | exact Hpos] |].
      eapply exec_seq.
      { apply exec_set. eapply eval_deref_load_u64 with (b := bc) (ofs := oc + 0 + 8 * Z.of_nat lane).
        - eapply eval_ptr_add_u64_u32;
            [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
             eapply eval_field_array; [reflexivity | exact Hco | exact Hfs] | reflexivity |
             unfold lane; rewrite <- z_shiftr_3_div8; eapply eval_u32_shr_z;
               [change Int.max_unsigned with 4294967295; lia | lia | apply eval_Etempvar; reflexivity | reflexivity | apply eval_Econst_int | reflexivity] | reflexivity].
        - lia.
        - rewrite Z.add_0_r. eapply words64_at_load'; [exact Hws | lia]. }
      eapply exec_seq; [apply exec_set; eapply eval_field_load_u32; [reflexivity | exact Hco | exact Hfpos | lia | exact Hpos] |].
      eapply exec_assign_deref_u64 with (b := bc) (ofs := oc + 0 + 8 * Z.of_nat lane) (v := new_lane).
      - eapply eval_ptr_add_u64_u32;
          [right; exists 25; reflexivity | left; reflexivity | change Int.max_signed with 2147483647; lia |
           eapply eval_field_array; [reflexivity | exact Hco | exact Hfs] | reflexivity |
           unfold lane; rewrite <- z_shiftr_3_div8; eapply eval_u32_shr_z;
             [change Int.max_unsigned with 4294967295; lia | lia | apply eval_Etempvar; reflexivity | reflexivity | apply eval_Econst_int | reflexivity] | reflexivity].
      - lia.
      - unfold new_lane. apply (eval_u64_binop empty_env _ m Oxor); [apply eval_Etempvar; reflexivity | reflexivity | | reflexivity].
        eapply eval_u64_shl; [left; reflexivity | lia | | reflexivity | | reflexivity].
        + replace (byte_to_i64 (Byte.repr 6)) with (Int64.repr (Int.unsigned (Int.repr 6))) by (vm_compute; reflexivity).
          eapply eval_cast_u32_to_u64; [apply eval_Econst_int | reflexivity].
        + unfold sh_nat. rewrite Nat2Z.inj_mul, <- z_land_7_mod8.
          eapply eval_u32_mul;
            [change Int.max_unsigned with 4294967295; rewrite z_land_7_mod8; pose proof (Nat.mod_upper_bound pos0 8 ltac:(lia)); lia |
             change Int.max_unsigned with 4294967295; lia |
             eapply eval_u32_and_z; [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
                                     apply eval_Etempvar; reflexivity | reflexivity | apply eval_Econst_int | reflexivity] |
             reflexivity | apply eval_Econst_int | reflexivity].
      - reflexivity.
      - rewrite Z.add_0_r. exact Hst1. }
    eapply exec_seq with (le1 := le2) (m1 := m2).
    { unfold le2.
      eapply exec_seq.
      - apply exec_set. eapply eval_deref_load_u64 with (b := bc) (ofs := oc + 0 + 8 * 8);
          [eapply eval_ptr_add_u64_u32; [right; exists 25; reflexivity | right; reflexivity | change Int.max_signed with 2147483647; lia |
                                         eapply eval_field_array; [reflexivity | exact Hco | exact Hfs] | reflexivity | apply eval_Econst_int | reflexivity]
          | lia | rewrite Z.add_0_r; change (oc + 8 * 8) with (oc + 8 * Z.of_nat 8); eapply words64_at_load'; [exact Hws1 | lia]].
      - eapply exec_assign_deref_u64 with (b := bc) (ofs := oc + 0 + 8 * 8) (v := new8);
          [eapply eval_ptr_add_u64_u32; [right; exists 25; reflexivity | right; reflexivity | change Int.max_signed with 2147483647; lia |
                                         eapply eval_field_array; [reflexivity | exact Hco | exact Hfs] | reflexivity | apply eval_Econst_int | reflexivity]
          | lia
          | unfold new8; apply (eval_u64_binop empty_env _ m1 Oxor); [apply eval_Etempvar; reflexivity | reflexivity | | reflexivity];
            eapply eval_u64_shl; [left; reflexivity | lia |
                                  replace (Int64.repr 128) with (Int64.repr (Int.unsigned (Int.repr 128))) by (vm_compute; reflexivity);
                                  eapply eval_cast_u32_to_u64; [apply eval_Econst_int | reflexivity] | reflexivity | apply eval_Econst_int | reflexivity]
          | reflexivity | rewrite Z.add_0_r; exact Hst2]. }
    eapply exec_seq with (le1 := le2) (m1 := m3).
    { eapply exec_call_stmt_cc with (vf := Vptr bk Ptrofs.zero) (vargs := [Vptr bc (Ptrofs.repr (oc + 0))]) (vres := Vundef);
        [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym_k] |
         econstructor; [eapply eval_field_array; [reflexivity | exact Hco | exact Hfs] | reflexivity | constructor] |
         exact Hfun_k | reflexivity | rewrite Z.add_0_r; exact Hkcall]. }
    eapply exec_seq with (le1 := le3) (m1 := m3); [unfold le3; apply exec_set; apply eval_Econst_int | exact Hout_loop].
  - eapply mem_frame_trans.
    + eapply mem_frame_weaken; [| exact Hf03]. intros b p [H1 _].
      destruct H1 as [Hne | [Hlt | Hge]]; [left; exact Hne | right; left; lia | right; right; lia].
    + eapply mem_frame_weaken; [| exact Hf_out]. intros b p [_ H2]. exact H2.
Qed.
