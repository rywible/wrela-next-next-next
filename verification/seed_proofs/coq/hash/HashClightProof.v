(* HashClightProof.v: Top-level CompCert Clight.step2 verification of
   core/seed/hash.c (hv2_init, hv2_update, hv2_final, hv2_hash, plus
   streaming SHA-512, SHA3-512, and HashV2 refinement theorems against
   FIPS 180-4 SHA-512 and FIPS 202 SHA3-512). *)

From Coq Require Import List ZArith Bool Lia String.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory
                             Globalenvs Events Smallstep Ctypes Cop Clight Clightdefs.
Require Import ByteOps Sha512Spec Sha3Spec HashV2Spec hash_clight ClightMem ClightUtil
               Sha512Clight Sha3Clight.
Import ListNotations.

Open Scope Z_scope.

(* ---- Pure state helper for empty-chunk update ---- *)

Lemma sha512_st_update_nil : forall st,
  (length (s512_buf st) < 128)%nat ->
  sha512_st_update st nil = st.
Proof.
  intros [h buf nb] Hlen.
  unfold sha512_st_update; cbn [s512_h s512_buf s512_nb length] in *.
  rewrite app_nil_r, split_blocks_short by lia.
  cbn [sha512_compress_blocks fold_left length Nat.mul skipn].
  change (Z.of_nat 0) with 0. change (Int64.repr 0) with Int64.zero.
  rewrite Int64.add_zero. reflexivity.
Qed.

Lemma sha3_st_update_nil : forall st,
  sha3_st_update st nil = st.
Proof. intros st. reflexivity. Qed.

Lemma hv2_st_update_nil : forall st,
  (length (s512_buf (hv2_s512 st)) < 128)%nat ->
  hv2_st_update st nil = st.
Proof.
  intros [s512 s3] Hlen. unfold hv2_st_update; cbn [hv2_s512 hv2_s3] in *.
  rewrite sha512_st_update_nil by exact Hlen. reflexivity.
Qed.

(* ---- 1. f_hv2_init refinement ---- *)

Theorem hv2_init_correct : forall m bh oh vtag tag,
  memcpy_spec ge ->
  memset_spec ge ->
  hash_globals_valid m ->
  disjoint_from_globals bh ->
  (8 | oh) -> 0 <= oh -> oh + 416 <= Ptrofs.max_unsigned ->
  writable_region m bh oh 416 ->
  Z.of_nat (length tag) <= Int.max_unsigned ->
  (tag = nil \/
   exists btag otag,
     vtag = Vptr btag (Ptrofs.repr otag) /\
     0 <= otag /\ otag + Z.of_nat (length tag) <= Ptrofs.max_unsigned /\
     bytes_at m btag otag tag /\
     range_disjoint bh oh 416 btag otag (Z.of_nat (length tag))) ->
  exists m',
    exec_call_cc ge (Internal f_hv2_init)
      [Vptr bh (Ptrofs.repr oh); vtag; Vint (Int.repr (Z.of_nat (length tag)))]
      m Vundef m' /\
    hv2_ctx_at m' bh oh (hv2_st_init tag) /\
    mem_frame (outside_range bh oh 416) m m'.
Proof.
  intros m bh oh vtag tag Hmc Hms Hg Hdisj Hal Hoh1 Hoh2 Hwr Hlenmax Htag.
  destruct ge_field_195 as [co [Hco [Hfs512 Hfs3]]].
  destruct find_funct_sha512_init as [bf512i [Hsym512i Hfun512i]].
  destruct find_funct_sha3_512_init as [bf3i [Hsym3i Hfun3i]].
  assert (Hvb_h : Mem.valid_block m bh) by (eapply valid_block_of_writable; [exact Hwr | lia]).
  (* Call sha512_init(&h->s512) *)
  destruct (sha512_init_correct m bh oh Hmc Hg Hdisj Hal Hoh1 ltac:(lia)
              ltac:(eapply writable_subrange; [exact Hwr | lia | lia]))
    as [m1 [Hcall512i [Hctx512_1 Hf1]]].
  assert (Hf1_416 : mem_frame (outside_range bh oh 416) m m1) by (eapply mem_frame_outside_sub; [| | exact Hf1]; lia).
  assert (Hwr1 : writable_region m1 bh oh 416) by (eapply mem_frame_writable_region; [exact Hf1_416 | exact Hvb_h | exact Hwr]).
  assert (Hvb_h1 : Mem.valid_block m1 bh) by (eapply mem_frame_valid_block; [exact Hf1_416 | exact Hvb_h]).
  (* Call sha3_512_init(&h->s3) *)
  assert (Hal208 : (8 | oh + 208)) by (apply Z.divide_add_r; [exact Hal | exists 26; lia]).
  destruct (sha3_512_init_correct m1 bh (oh + 208) Hms Hal208 ltac:(lia) ltac:(lia)
              ltac:(eapply writable_subrange; [exact Hwr1 | lia | lia]))
    as [m2 [Hcall3i [Hctx3_2 Hf2]]].
  assert (Hf2_416 : mem_frame (outside_range bh oh 416) m1 m2) by (eapply mem_frame_outside_sub; [| | exact Hf2]; lia).
  assert (Hf02 : mem_frame (outside_range bh oh 416) m m2) by (eapply mem_frame_trans; eauto).
  assert (Hctx512_2 : sha512_ctx_at m2 bh oh sha512_st_init)
    by (eapply mem_frame_sha512_ctx_at; [exact Hf2 | intros p Hp; right; left; lia | exact Hctx512_1]).
  assert (Hg2 : hash_globals_valid m2) by (eapply mem_frame_preserves_globals_outside; [exact Hf02 | exact Hdisj | exact Hg]).
  set (le0 := PTree.set _tag_len (Vint (Int.repr (Z.of_nat (length tag))))
                (PTree.set _tag vtag
                  (PTree.set _h (Vptr bh (Ptrofs.repr oh))
                    (create_undef_temps (fn_temps f_hv2_init))))).
  assert (Hinit_both : exec_stmt ge f_hv2_init empty_env
    (Ssequence
      (Scall None (Evar _sha512_init (Tfunction ((tptr (Tstruct __191 noattr)) :: nil) tvoid cc_default))
        ((Eaddrof (Efield (Ederef (Etempvar _h (tptr (Tstruct __195 noattr))) (Tstruct __195 noattr)) _s512 (Tstruct __191 noattr)) (tptr (Tstruct __191 noattr))) :: nil))
      (Scall None (Evar _sha3_512_init (Tfunction ((tptr (Tstruct __193 noattr)) :: nil) tvoid cc_default))
        ((Eaddrof (Efield (Ederef (Etempvar _h (tptr (Tstruct __195 noattr))) (Tstruct __195 noattr)) _s3 (Tstruct __193 noattr)) (tptr (Tstruct __193 noattr))) :: nil)))
    le0 m le0 m2).
  { eapply exec_seq with (le1 := le0) (m1 := m1).
    - eapply exec_call_stmt_cc with (vf := Vptr bf512i Ptrofs.zero) (vargs := [Vptr bh (Ptrofs.repr (oh + 0))]) (vres := Vundef);
        [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym512i] |
         econstructor; [eapply eval_field_addrof; [reflexivity | exact Hco | exact Hfs512] | reflexivity | constructor] |
         exact Hfun512i | reflexivity | rewrite Z.add_0_r; exact Hcall512i].
    - eapply exec_call_stmt_cc with (vf := Vptr bf3i Ptrofs.zero) (vargs := [Vptr bh (Ptrofs.repr (oh + 208))]) (vres := Vundef);
        [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym3i] |
         econstructor; [eapply eval_field_addrof; [reflexivity | exact Hco | exact Hfs3] | reflexivity | constructor] |
         exact Hfun3i | reflexivity | exact Hcall3i]. }
  destruct (Nat.eq_dec (length tag) 0) as [Hlen0 | Hlen_gt].
  - (* tag = nil *)
    assert (Hnil : tag = nil) by (destruct tag; [reflexivity | simpl in Hlen0; lia]).
    subst tag.
    exists m2. splits.
    + eapply exec_fn_void_novars with (le0 := le0) (le1 := le0);
        [reflexivity | apply list_norepet_ident_b_sound; vm_compute; reflexivity
        | apply list_disjoint_ident_b_sound; vm_compute; reflexivity | reflexivity |].
      unfold f_hv2_init; cbn [fn_body].
      eapply exec_seq with (le1 := le0) (m1 := m1).
      { eapply exec_call_stmt_cc with (vf := Vptr bf512i Ptrofs.zero) (vargs := [Vptr bh (Ptrofs.repr (oh + 0))]) (vres := Vundef);
          [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym512i] |
           econstructor; [eapply eval_field_addrof; [reflexivity | exact Hco | exact Hfs512] | reflexivity | constructor] |
           exact Hfun512i | reflexivity | rewrite Z.add_0_r; exact Hcall512i]. }
      eapply exec_seq with (le1 := le0) (m1 := m2).
      { eapply exec_call_stmt_cc with (vf := Vptr bf3i Ptrofs.zero) (vargs := [Vptr bh (Ptrofs.repr (oh + 208))]) (vres := Vundef);
          [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym3i] |
           econstructor; [eapply eval_field_addrof; [reflexivity | exact Hco | exact Hfs3] | reflexivity | constructor] |
           exact Hfun3i | reflexivity | exact Hcall3i]. }
      eapply exec_ifthenelse_false; [| | apply exec_skip].
      * eapply (eval_u32_cmp empty_env le0 m2 Ogt) with (x := 0) (y := 0);
          [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
           apply eval_Etempvar; reflexivity | reflexivity | apply eval_Econst_int | reflexivity | right; right; left; reflexivity].
      * apply bool_val_of_bool.
    + unfold hv2_ctx_at, hv2_st_init; cbn [hv2_s512 hv2_s3].
      rewrite sha512_st_update_nil by (cbn [s512_buf sha512_st_init length]; lia).
      splits; assumption.
    + exact Hf02.
  - (* length tag > 0 *)
    destruct Htag as [Hnil | [btag [otag (Hvtag & Hot1 & Hot2 & Hbytes & Hrd)]]];
      [subst tag; simpl in Hlen_gt; lia |].
    subst vtag.
    destruct find_funct_sha512_update as [bf512u [Hsym512u Hfun512u]].
    destruct find_funct_sha3_512_update as [bf3u [Hsym3u Hfun3u]].
    assert (Hbytes2 : bytes_at m2 btag otag tag)
      by (eapply mem_frame_bytes_at; [exact Hf02 | intros p Hp; eapply range_disjoint_outside; [exact Hrd | exact Hp] | exact Hbytes]).
    destruct (sha512_update_correct m2 bh oh btag otag sha512_st_init tag
                Hmc Hg2 Hdisj Hctx512_2 Hot1 Hot2 Hlenmax Hbytes2
                ltac:(eapply range_disjoint_sub; [exact Hrd | lia | lia | lia | lia]))
      as [m3 [Hcall512u [Hctx512_3 Hf3]]].
    assert (Hf3_416 : mem_frame (outside_range bh oh 416) m2 m3) by (eapply mem_frame_outside_sub; [| | exact Hf3]; lia).
    assert (Hctx3_3 : sha3_ctx_at m3 bh (oh + 208) sha3_st_init)
      by (eapply mem_frame_sha3_ctx_at; [exact Hf3 | intros p Hp; right; right; lia | exact Hctx3_2]).
    assert (Hbytes3 : bytes_at m3 btag otag tag)
      by (eapply mem_frame_bytes_at; [exact Hf3_416 | intros p Hp; eapply range_disjoint_outside; [exact Hrd | exact Hp] | exact Hbytes2]).
    destruct (sha3_512_update_correct m3 bh (oh + 208) btag otag sha3_st_init tag
                Hmc Hctx3_3 Hot1 Hot2 Hlenmax Hbytes3
                ltac:(eapply range_disjoint_sub; [exact Hrd | lia | lia | lia | lia]))
      as [m4 [Hcall3u [Hctx3_4 Hf4]]].
    assert (Hf4_416 : mem_frame (outside_range bh oh 416) m3 m4) by (eapply mem_frame_outside_sub; [| | exact Hf4]; lia).
    assert (Hctx512_4 : sha512_ctx_at m4 bh oh (sha512_st_update sha512_st_init tag))
      by (eapply mem_frame_sha512_ctx_at; [exact Hf4 | intros p Hp; right; left; lia | exact Hctx512_3]).
    assert (Hf04 : mem_frame (outside_range bh oh 416) m m4)
      by (eapply mem_frame_trans; [exact Hf02 | eapply mem_frame_trans; [exact Hf3_416 | exact Hf4_416]]).
    exists m4. splits.
    + eapply exec_fn_void_novars with (le0 := le0) (le1 := le0);
        [reflexivity | apply list_norepet_ident_b_sound; vm_compute; reflexivity
        | apply list_disjoint_ident_b_sound; vm_compute; reflexivity | reflexivity |].
      unfold f_hv2_init; cbn [fn_body].
      eapply exec_seq with (le1 := le0) (m1 := m1).
      { eapply exec_call_stmt_cc with (vf := Vptr bf512i Ptrofs.zero) (vargs := [Vptr bh (Ptrofs.repr (oh + 0))]) (vres := Vundef);
          [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym512i] |
           econstructor; [eapply eval_field_addrof; [reflexivity | exact Hco | exact Hfs512] | reflexivity | constructor] |
           exact Hfun512i | reflexivity | rewrite Z.add_0_r; exact Hcall512i]. }
      eapply exec_seq with (le1 := le0) (m1 := m2).
      { eapply exec_call_stmt_cc with (vf := Vptr bf3i Ptrofs.zero) (vargs := [Vptr bh (Ptrofs.repr (oh + 208))]) (vres := Vundef);
          [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym3i] |
           econstructor; [eapply eval_field_addrof; [reflexivity | exact Hco | exact Hfs3] | reflexivity | constructor] |
           exact Hfun3i | reflexivity | exact Hcall3i]. }
      eapply exec_ifthenelse_true.
      * eapply (eval_u32_cmp empty_env le0 m2 Ogt) with (x := Z.of_nat (length tag)) (y := 0);
          [lia | change Int.max_unsigned with 4294967295; lia |
           apply eval_Etempvar; reflexivity | reflexivity | apply eval_Econst_int | reflexivity | right; right; left; reflexivity].
      * cbv beta iota. rewrite (proj2 (Z.ltb_lt 0 (Z.of_nat (length tag))) ltac:(lia)). apply bool_val_of_bool.
      * eapply exec_seq with (le1 := le0) (m1 := m3).
        -- eapply exec_call_stmt_cc with
             (vf := Vptr bf512u Ptrofs.zero)
             (vargs := [Vptr bh (Ptrofs.repr (oh + 0)); Vptr btag (Ptrofs.repr otag); Vint (Int.repr (Z.of_nat (length tag)))])
             (vres := Vundef);
             [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym512u] |
              econstructor; [eapply eval_field_addrof; [reflexivity | exact Hco | exact Hfs512] | reflexivity |
              econstructor; [apply eval_Etempvar; reflexivity | reflexivity |
              econstructor; [apply eval_Etempvar; reflexivity | reflexivity | constructor]]] |
              exact Hfun512u | reflexivity | rewrite Z.add_0_r; exact Hcall512u].
        -- eapply exec_call_stmt_cc with
             (vf := Vptr bf3u Ptrofs.zero)
             (vargs := [Vptr bh (Ptrofs.repr (oh + 208)); Vptr btag (Ptrofs.repr otag); Vint (Int.repr (Z.of_nat (length tag)))])
             (vres := Vundef);
             [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym3u] |
              econstructor; [eapply eval_field_addrof; [reflexivity | exact Hco | exact Hfs3] | reflexivity |
              econstructor; [apply eval_Etempvar; reflexivity | reflexivity |
              econstructor; [apply eval_Etempvar; reflexivity | reflexivity | constructor]]] |
              exact Hfun3u | reflexivity | exact Hcall3u].
    + unfold hv2_ctx_at, hv2_st_init; cbn [hv2_s512 hv2_s3]. splits; assumption.
    + exact Hf04.
Qed.

(* ---- 2. f_hv2_update refinement ---- *)

Theorem hv2_update_correct : forall m bh oh vp st chunk,
  memcpy_spec ge ->
  hash_globals_valid m ->
  disjoint_from_globals bh ->
  hv2_ctx_at m bh oh st ->
  Z.of_nat (length chunk) <= Int.max_unsigned ->
  (chunk = nil \/
   exists bp op,
     vp = Vptr bp (Ptrofs.repr op) /\
     0 <= op /\ op + Z.of_nat (length chunk) <= Ptrofs.max_unsigned /\
     bytes_at m bp op chunk /\
     range_disjoint bh oh 416 bp op (Z.of_nat (length chunk))) ->
  exists m',
    exec_call_cc ge (Internal f_hv2_update)
      [Vptr bh (Ptrofs.repr oh); vp; Vint (Int.repr (Z.of_nat (length chunk)))]
      m Vundef m' /\
    hv2_ctx_at m' bh oh (hv2_st_update st chunk) /\
    mem_frame (outside_range bh oh 416) m m'.
Proof.
  intros m bh oh vp st chunk Hmc Hg Hdisj Hctx Hlenmax Hchunk.
  destruct Hctx as (Hal & Hoh1 & Hoh2 & Hctx512 & Hctx3).
  destruct ge_field_195 as [co [Hco [Hfs512 Hfs3]]].
  set (le0 := PTree.set _n (Vint (Int.repr (Z.of_nat (length chunk))))
                (PTree.set _p vp
                  (PTree.set _h (Vptr bh (Ptrofs.repr oh))
                    (create_undef_temps (fn_temps f_hv2_update))))).
  destruct (Nat.eq_dec (length chunk) 0) as [Hlen0 | Hlen_gt].
  - assert (Hnil : chunk = nil) by (destruct chunk; [reflexivity | simpl in Hlen0; lia]).
    subst chunk.
    assert (Hbuflen : (length (s512_buf (hv2_s512 st)) < 128)%nat) by (destruct Hctx512 as (_&_&_&_&_&_&H&_); exact H).
    rewrite hv2_st_update_nil by exact Hbuflen.
    exists m. splits; [| unfold hv2_ctx_at; splits; assumption | apply mem_frame_refl].
    eapply exec_fn_void_novars with (le0 := le0) (le1 := le0);
      [reflexivity | apply list_norepet_ident_b_sound; vm_compute; reflexivity
      | apply list_disjoint_ident_b_sound; vm_compute; reflexivity | reflexivity |].
    unfold f_hv2_update; cbn [fn_body].
    eapply exec_ifthenelse_false; [| | apply exec_skip].
    + eapply (eval_u32_cmp empty_env le0 m Ogt) with (x := 0) (y := 0);
        [change Int.max_unsigned with 4294967295; lia | change Int.max_unsigned with 4294967295; lia |
         apply eval_Etempvar; reflexivity | reflexivity | apply eval_Econst_int | reflexivity | right; right; left; reflexivity].
    + apply bool_val_of_bool.
  - destruct Hchunk as [Hnil | [bp [op (Hvp & Hop1 & Hop2 & Hbytes & Hrd)]]];
      [subst chunk; simpl in Hlen_gt; lia |].
    subst vp.
    destruct find_funct_sha512_update as [bf512u [Hsym512u Hfun512u]].
    destruct find_funct_sha3_512_update as [bf3u [Hsym3u Hfun3u]].
    destruct (sha512_update_correct m bh oh bp op (hv2_s512 st) chunk
                Hmc Hg Hdisj Hctx512 Hop1 Hop2 Hlenmax Hbytes
                ltac:(eapply range_disjoint_sub; [exact Hrd | lia | lia | lia | lia]))
      as [m1 [Hcall512u [Hctx512_1 Hf1]]].
    assert (Hf1_416 : mem_frame (outside_range bh oh 416) m m1) by (eapply mem_frame_outside_sub; [| | exact Hf1]; lia).
    assert (Hctx3_1 : sha3_ctx_at m1 bh (oh + 208) (hv2_s3 st))
      by (eapply mem_frame_sha3_ctx_at; [exact Hf1 | intros p Hp; right; right; lia | exact Hctx3]).
    assert (Hbytes1 : bytes_at m1 bp op chunk)
      by (eapply mem_frame_bytes_at; [exact Hf1_416 | intros p Hp; eapply range_disjoint_outside; [exact Hrd | exact Hp] | exact Hbytes]).
    destruct (sha3_512_update_correct m1 bh (oh + 208) bp op (hv2_s3 st) chunk
                Hmc Hctx3_1 Hop1 Hop2 Hlenmax Hbytes1
                ltac:(eapply range_disjoint_sub; [exact Hrd | lia | lia | lia | lia]))
      as [m2 [Hcall3u [Hctx3_2 Hf2]]].
    assert (Hf2_416 : mem_frame (outside_range bh oh 416) m1 m2) by (eapply mem_frame_outside_sub; [| | exact Hf2]; lia).
    assert (Hctx512_2 : sha512_ctx_at m2 bh oh (sha512_st_update (hv2_s512 st) chunk))
      by (eapply mem_frame_sha512_ctx_at; [exact Hf2 | intros p Hp; right; left; lia | exact Hctx512_1]).
    exists m2. splits; [| unfold hv2_ctx_at, hv2_st_update; cbn [hv2_s512 hv2_s3]; splits; assumption | eapply mem_frame_trans; eauto].
    eapply exec_fn_void_novars with (le0 := le0) (le1 := le0);
      [reflexivity | apply list_norepet_ident_b_sound; vm_compute; reflexivity
      | apply list_disjoint_ident_b_sound; vm_compute; reflexivity | reflexivity |].
    unfold f_hv2_update; cbn [fn_body].
    eapply exec_ifthenelse_true.
    + eapply (eval_u32_cmp empty_env le0 m Ogt) with (x := Z.of_nat (length chunk)) (y := 0);
        [lia | change Int.max_unsigned with 4294967295; lia |
         apply eval_Etempvar; reflexivity | reflexivity | apply eval_Econst_int | reflexivity | right; right; left; reflexivity].
    + cbv beta iota. rewrite (proj2 (Z.ltb_lt 0 (Z.of_nat (length chunk))) ltac:(lia)). apply bool_val_of_bool.
    + eapply exec_seq with (le1 := le0) (m1 := m1).
      * eapply exec_call_stmt_cc with
          (vf := Vptr bf512u Ptrofs.zero)
          (vargs := [Vptr bh (Ptrofs.repr (oh + 0)); Vptr bp (Ptrofs.repr op); Vint (Int.repr (Z.of_nat (length chunk)))])
          (vres := Vundef);
          [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym512u] |
           econstructor; [eapply eval_field_addrof; [reflexivity | exact Hco | exact Hfs512] | reflexivity |
           econstructor; [apply eval_Etempvar; reflexivity | reflexivity |
           econstructor; [apply eval_Etempvar; reflexivity | reflexivity | constructor]]] |
           exact Hfun512u | reflexivity | rewrite Z.add_0_r; exact Hcall512u].
      * eapply exec_call_stmt_cc with
          (vf := Vptr bf3u Ptrofs.zero)
          (vargs := [Vptr bh (Ptrofs.repr (oh + 208)); Vptr bp (Ptrofs.repr op); Vint (Int.repr (Z.of_nat (length chunk)))])
          (vres := Vundef);
          [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym3u] |
           econstructor; [eapply eval_field_addrof; [reflexivity | exact Hco | exact Hfs3] | reflexivity |
           econstructor; [apply eval_Etempvar; reflexivity | reflexivity |
           econstructor; [apply eval_Etempvar; reflexivity | reflexivity | constructor]]] |
           exact Hfun3u | reflexivity | exact Hcall3u].
Qed.

(* ---- 3. f_hv2_final refinement ---- *)

Theorem hv2_final_correct : forall m bh oh bout oout st,
  memcpy_spec ge ->
  memset_spec ge ->
  hash_globals_valid m ->
  disjoint_from_globals bh ->
  hv2_ctx_at m bh oh st ->
  0 <= oout -> oout + 128 <= Ptrofs.max_unsigned ->
  writable_region m bout oout 128 ->
  range_disjoint bh oh 416 bout oout 128 ->
  exists m',
    exec_call_cc ge (Internal f_hv2_final)
      [Vptr bh (Ptrofs.repr oh); Vptr bout (Ptrofs.repr oout)]
      m Vundef m' /\
    bytes_at m' bout oout (hv2_st_final st) /\
    mem_frame (fun b p => outside_range bh oh 416 b p /\ outside_range bout oout 128 b p) m m'.
Proof.
  intros m bh oh bout oout st Hmc Hms Hg Hdisj Hctx Hout1 Hout2 Hwr_out Hrd.
  destruct Hctx as (Hal & Hoh1 & Hoh2 & Hctx512 & Hctx3).
  destruct ge_field_195 as [co [Hco [Hfs512 Hfs3]]].
  destruct find_funct_sha512_final as [bf512f [Hsym512f Hfun512f]].
  destruct find_funct_sha3_512_final as [bf3f [Hsym3f Hfun3f]].
  assert (Hvb_out : Mem.valid_block m bout) by (eapply valid_block_of_writable; [exact Hwr_out | lia]).
  (* Call sha512_final(&h->s512, out) *)
  destruct (sha512_final_correct m bh oh bout oout (hv2_s512 st)
              Hms Hg Hdisj Hctx512 Hout1 ltac:(lia)
              ltac:(eapply writable_subrange; [exact Hwr_out | lia | lia])
              ltac:(eapply range_disjoint_sub; [exact Hrd | lia | lia | lia | lia]))
    as [m1 [Hcall512f [Hb512_1 Hf1]]].
  assert (Hf1_big : mem_frame (fun b p => outside_range bh oh 416 b p /\ outside_range bout oout 128 b p) m m1).
  { eapply mem_frame_weaken; [| exact Hf1].
    intros b p [H1 H2]. split.
    - destruct H1 as [Hne | [Hlt | Hge]]; [left; exact Hne | right; left; lia | right; right; lia].
    - destruct H2 as [Hne | [Hlt | Hge]]; [left; exact Hne | right; left; lia | right; right; lia]. }
  assert (Hctx3_1 : sha3_ctx_at m1 bh (oh + 208) (hv2_s3 st)).
  { eapply mem_frame_sha3_ctx_at; [exact Hf1 | | exact Hctx3].
    intros p Hp. split; [right; right; lia | eapply range_disjoint_outside; [| exact Hp]; apply range_disjoint_sym; eapply range_disjoint_sub; [exact Hrd | lia | lia | lia | lia]]. }
  assert (Hwr_out1 : writable_region m1 bout oout 128)
    by (eapply mem_frame_writable_region; [exact Hf1_big | exact Hvb_out | exact Hwr_out]).
  (* Call sha3_512_final(&h->s3, out + 64) *)
  destruct (sha3_512_final_correct m1 bh (oh + 208) bout (oout + 64) (hv2_s3 st)
              Hmc Hctx3_1 ltac:(lia) ltac:(lia)
              ltac:(eapply writable_subrange; [exact Hwr_out1 | lia | lia])
              ltac:(eapply range_disjoint_sub; [exact Hrd | lia | lia | lia | lia]))
    as [m2 [Hcall3f [Hb3_2 Hf2]]].
  assert (Hf2_big : mem_frame (fun b p => outside_range bh oh 416 b p /\ outside_range bout oout 128 b p) m1 m2).
  { eapply mem_frame_weaken; [| exact Hf2].
    intros b p [H1 H2]. split.
    - destruct H1 as [Hne | [Hlt | Hge]]; [left; exact Hne | right; left; lia | right; right; lia].
    - destruct H2 as [Hne | [Hlt | Hge]]; [left; exact Hne | right; left; lia | right; right; lia]. }
  assert (Hlen512 : length (sha512_st_final (hv2_s512 st)) = 64%nat).
  { unfold sha512_st_final, sha512_words_to_bytes.
    assert (Hhlen : length (s512_h (hv2_s512 st)) = 8%nat) by (destruct Hctx512 as (_&_&_&_&_&H&_); exact H).
    assert (Hgen : forall blks h, length h = 8%nat -> length (flat_map be64_to_bytes (firstn 8 (sha512_compress_blocks h blks))) = 64%nat).
    { assert (Hcb : forall blks h, length h = 8%nat -> length (sha512_compress_blocks h blks) = 8%nat).
      { induction blks as [|b bs IH]; intros h Hh; simpl; [exact Hh | apply IH, sha512_compress_spec_length]. }
      intros blks h Hh. pose proof (Hcb blks h Hh) as Hl.
      rewrite firstn_all2 by lia.
      destruct (sha512_compress_blocks h blks) as [|h0 [|h1 [|h2 [|h3 [|h4 [|h5 [|h6 [|h7 [|]]]]]]]]];
        simpl in Hl; try lia; reflexivity. }
    apply Hgen; exact Hhlen. }
  assert (Hb_out : bytes_at m2 bout oout (hv2_st_final st)).
  { unfold hv2_st_final. apply bytes_at_app. split.
    - eapply mem_frame_bytes_at; [exact Hf2 | | exact Hb512_1].
      intros p Hp. rewrite Hlen512 in Hp. split.
      + eapply range_disjoint_outside; [| exact Hp]; eapply range_disjoint_sub; [exact Hrd | lia | lia | lia | lia].
      + right; left; lia.
    - rewrite Hlen512. exact Hb3_2. }
  set (le0 := PTree.set _out (Vptr bout (Ptrofs.repr oout))
                (PTree.set _h (Vptr bh (Ptrofs.repr oh))
                  (create_undef_temps (fn_temps f_hv2_final)))).
  exists m2. splits; [| exact Hb_out | eapply mem_frame_trans; eauto].
  eapply exec_fn_void_novars with (le0 := le0) (le1 := le0);
    [reflexivity | apply list_norepet_ident_b_sound; vm_compute; reflexivity
    | apply list_disjoint_ident_b_sound; vm_compute; reflexivity | reflexivity |].
  unfold f_hv2_final; cbn [fn_body].
  eapply exec_seq with (le1 := le0) (m1 := m1).
  - eapply exec_call_stmt_cc with
      (vf := Vptr bf512f Ptrofs.zero)
      (vargs := [Vptr bh (Ptrofs.repr (oh + 0)); Vptr bout (Ptrofs.repr oout)])
      (vres := Vundef);
      [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym512f] |
       econstructor; [eapply eval_field_addrof; [reflexivity | exact Hco | exact Hfs512] | reflexivity |
       econstructor; [apply eval_Etempvar; reflexivity | reflexivity | constructor]] |
       exact Hfun512f | reflexivity | rewrite Z.add_0_r; exact Hcall512f].
  - eapply exec_call_stmt_cc with
      (vf := Vptr bf3f Ptrofs.zero)
      (vargs := [Vptr bh (Ptrofs.repr (oh + 208)); Vptr bout (Ptrofs.repr (oout + 64))])
      (vres := Vundef);
      [reflexivity | eapply eval_var_global_fun; [apply PTree.gempty | exact Hsym3f] |
       econstructor; [eapply eval_field_addrof; [reflexivity | exact Hco | exact Hfs3] | reflexivity |
       eapply eval_Econs with (v1 := Vptr bout (Ptrofs.repr (oout + 64)));
         [eapply eval_ptr_add_u8_uint;
            [left; reflexivity | change Int.max_unsigned with 4294967295; lia |
             apply eval_Etempvar; reflexivity | reflexivity | apply eval_Econst_int | reflexivity]
         | reflexivity | constructor]] |
       exact Hfun3f | reflexivity | exact Hcall3f].
Qed.

(* ---- 4. f_hv2_hash END-TO-END ONE-SHOT REFINEMENT THEOREM ---- *)

Theorem hv2_hash_correct : forall m vtag tag vp msg bout oout,
  memcpy_spec ge ->
  memset_spec ge ->
  hash_globals_valid m ->
  Z.of_nat (length tag) <= Int.max_unsigned ->
  ((tag = nil /\ (vtag = Vlong Int64.zero \/ exists b o, vtag = Vptr b o)) \/
   exists btag otag,
     vtag = Vptr btag (Ptrofs.repr otag) /\
     0 <= otag /\ otag + Z.of_nat (length tag) <= Ptrofs.max_unsigned /\
     bytes_at m btag otag tag) ->
  Z.of_nat (length msg) <= Int.max_unsigned ->
  ((msg = nil /\ (vp = Vlong Int64.zero \/ exists b o, vp = Vptr b o)) \/
   exists bp op,
     vp = Vptr bp (Ptrofs.repr op) /\
     0 <= op /\ op + Z.of_nat (length msg) <= Ptrofs.max_unsigned /\
     bytes_at m bp op msg) ->
  0 <= oout -> oout + 128 <= Ptrofs.max_unsigned ->
  writable_region m bout oout 128 ->
  exists m',
    exec_call_cc ge (Internal f_hv2_hash)
      [vtag; Vint (Int.repr (Z.of_nat (length tag)));
       vp; Vint (Int.repr (Z.of_nat (length msg)));
       Vptr bout (Ptrofs.repr oout)]
      m Vundef m' /\
    bytes_at m' bout oout (hv2_spec tag msg) /\
    mem_frame (outside_range bout oout 128) m m'.
Proof.
  intros m vtag tag vp msg bout oout Hmc Hms Hg Htag_max Htag Hmsg_max Hmsg Hout1 Hout2 Hwr_out.
  destruct find_funct_hv2_init as [bfi [Hsymi Hfuni]].
  destruct find_funct_hv2_update as [bfu [Hsymu Hfunu]].
  destruct find_funct_hv2_final as [bff [Hsymf Hfunf]].
  destruct (Mem.alloc m 0 (sizeof ge (Tstruct __195 noattr))) as [m0 bh] eqn:Hall.
  rewrite ge_sizeof_195 in Hall.
  assert (Hbh_fresh : ~ Mem.valid_block m bh) by (eapply Mem.fresh_block_alloc; eauto).
  assert (Hvb_h0 : Mem.valid_block m0 bh) by (eapply Mem.valid_new_block; eauto).
  assert (Hwr_h0 : writable_region m0 bh 0 416) by (eapply alloc_writable; eauto).
  assert (Hfr_h0 : Mem.range_perm m0 bh 0 416 Cur Freeable) by (eapply alloc_freeable; eauto).
  assert (Hall_f : mem_frame (fun b _ => b <> bh) m m0)
    by (eapply mem_frame_alloc; exact Hall).
  assert (Hdisj_h : disjoint_from_globals bh).
  { destruct Hg as [[bH0 [HsH0 HwH0]] [bK [HsK HwK]]].
    split; intros bg Hsg Heq; subst bg.
    - rewrite HsH0 in Hsg; inversion Hsg; subst.
      apply Hbh_fresh; eapply valid_block_of_words64_at; [exact HwH0 | change (length SHA512_H0_spec) with 8%nat; lia].
    - rewrite HsK in Hsg; inversion Hsg; subst.
      apply Hbh_fresh; eapply valid_block_of_words64_at; [exact HwK | change (length SHA512_K_spec) with 80%nat; lia]. }
  assert (Hg0 : hash_globals_valid m0).
  { eapply mem_frame_hash_globals_valid; [exact Hall_f | | | exact Hg];
      intros bg Hsg p _; destruct Hdisj_h as [HH0 HK]; symmetry; [exact (HH0 bg Hsg) | exact (HK bg Hsg)]. }
  assert (Hvb_out : Mem.valid_block m bout) by (eapply valid_block_of_writable; [exact Hwr_out | lia]).
  assert (Hbh_ne_out : bh <> bout) by (intro Heq; subst; contradiction).
  assert (Hwr_out0 : writable_region m0 bout oout 128) by (eapply mem_frame_writable_region; [exact Hall_f | exact Hvb_out | exact Hwr_out]).
  assert (Htag_ptr : vtag = Vlong Int64.zero \/ exists b o, vtag = Vptr b o).
  { destruct Htag as [[_ Hp] | [btag [otag [Hv _]]]]; [exact Hp | right; exists btag, (Ptrofs.repr otag); exact Hv]. }
  assert (Hmsg_ptr : vp = Vlong Int64.zero \/ exists b o, vp = Vptr b o).
  { destruct Hmsg as [[_ Hp] | [bp [op [Hv _]]]]; [exact Hp | right; exists bp, (Ptrofs.repr op); exact Hv]. }
  (* Prepare tag hypothesis in m0 *)
  assert (Htag0 : tag = nil \/
    exists btag otag,
      vtag = Vptr btag (Ptrofs.repr otag) /\
      0 <= otag /\ otag + Z.of_nat (length tag) <= Ptrofs.max_unsigned /\
      bytes_at m0 btag otag tag /\
      range_disjoint bh 0 416 btag otag (Z.of_nat (length tag))).
  { destruct (Nat.eq_dec (length tag) 0) as [H0 | Hgt].
    - left; destruct tag; [reflexivity | simpl in H0; lia].
    - destruct Htag as [[Hnil _] | [btag [otag (Hv & Ho1 & Ho2 & Hb)]]]; [subst; simpl in Hgt; lia |].
      assert (Hvb_t : Mem.valid_block m btag) by (eapply valid_block_of_bytes_at; [exact Hb | lia]).
      assert (Hne_t : bh <> btag) by (intro Heq; subst; contradiction).
      right; exists btag, otag; splits; try assumption; [| left; exact Hne_t].
      eapply mem_frame_bytes_at; [exact Hall_f | intros p _; congruence | exact Hb]. }
  (* Call hv2_init(&h, tag, tag_len) *)
  destruct (hv2_init_correct m0 bh 0 vtag tag Hmc Hms Hg0 Hdisj_h ltac:(exists 0; lia) ltac:(lia)
              ltac:(change Ptrofs.max_unsigned with 18446744073709551615; lia) Hwr_h0 Htag_max Htag0)
    as [m1 [Hcall_i [Hctx1 Hf1]]].
  assert (Hg1 : hash_globals_valid m1) by (eapply mem_frame_preserves_globals_outside; [exact Hf1 | exact Hdisj_h | exact Hg0]).
  (* Prepare msg hypothesis in m1 *)
  assert (Hmsg1 : msg = nil \/
    exists bp op,
      vp = Vptr bp (Ptrofs.repr op) /\
      0 <= op /\ op + Z.of_nat (length msg) <= Ptrofs.max_unsigned /\
      bytes_at m1 bp op msg /\
      range_disjoint bh 0 416 bp op (Z.of_nat (length msg))).
  { destruct (Nat.eq_dec (length msg) 0) as [H0 | Hgt].
    - left; destruct msg; [reflexivity | simpl in H0; lia].
    - destruct Hmsg as [[Hnil _] | [bp [op (Hv & Ho1 & Ho2 & Hb)]]]; [subst; simpl in Hgt; lia |].
      assert (Hvb_p : Mem.valid_block m bp) by (eapply valid_block_of_bytes_at; [exact Hb | lia]).
      assert (Hne_p : bh <> bp) by (intro Heq; subst; contradiction).
      right; exists bp, op; splits; try assumption; [| left; exact Hne_p].
      eapply mem_frame_bytes_at; [exact Hf1 | intros p _; left; congruence |].
      eapply mem_frame_bytes_at; [exact Hall_f | intros p _; congruence | exact Hb]. }
  (* Call hv2_update(&h, p, n) *)
  destruct (hv2_update_correct m1 bh 0 vp (hv2_st_init tag) msg Hmc Hg1 Hdisj_h Hctx1 Hmsg_max Hmsg1)
    as [m2 [Hcall_u [Hctx2 Hf2]]].
  assert (Hf02 : mem_frame (outside_range bh 0 416) m0 m2) by (eapply mem_frame_trans; eauto).
  assert (Hg2 : hash_globals_valid m2) by (eapply mem_frame_preserves_globals_outside; [exact Hf02 | exact Hdisj_h | exact Hg0]).
  assert (Hwr_out2 : writable_region m2 bout oout 128)
    by (eapply mem_frame_writable_region; [exact Hf02 | eapply mem_frame_valid_block; [exact Hall_f | exact Hvb_out] | exact Hwr_out0]).
  (* Call hv2_final(&h, out) *)
  destruct (hv2_final_correct m2 bh 0 bout oout (hv2_st_update (hv2_st_init tag) msg)
              Hmc Hms Hg2 Hdisj_h Hctx2 Hout1 Hout2 Hwr_out2 ltac:(left; exact Hbh_ne_out))
    as [m3 [Hcall_f [Hb_out3 Hf3]]].
  assert (Hf03 : mem_frame (fun b ofs => b <> bh /\ outside_range bout oout 128 b ofs) m0 m3).
  { eapply mem_frame_trans.
    - eapply mem_frame_weaken; [| exact Hf02]; intros b p [Hne _]; left; exact Hne.
    - eapply mem_frame_weaken; [| exact Hf3]; intros b p [Hne Ho]; split; [left; exact Hne | exact Ho]. }
  (* Free stack HashV2 h *)
  destruct (mem_frame_free_exists _ m0 m3 bh 416 Hf03 Hvb_h0 Hfr_h0) as [m_end Hfree].
  assert (Hf_end : mem_frame (outside_range bout oout 128) m m_end)
    by (eapply mem_frame_alloc_free; [exact Hall | exact Hf03 | exact Hfree]).
  assert (Hspec_eq : hv2_st_final (hv2_st_update (hv2_st_init tag) msg) = hv2_spec tag msg).
  { rewrite hv2_st_init_eq, hv2_st_update_eq, hv2_st_final_eq. reflexivity. }
  rewrite Hspec_eq in Hb_out3.
  assert (Hb_end : bytes_at m_end bout oout (hv2_spec tag msg)).
  { unfold bytes_at in *.
    eapply Mem.loadbytes_unchanged_on;
      [eapply Mem.free_unchanged_on with (P := fun b _ => b <> bh); [exact Hfree | intros i _ H; exact (H eq_refl)]
      | intros p _; congruence | exact Hb_out3]. }
  set (e := PTree.set _h (bh, Tstruct __195 noattr) empty_env).
  set (le0 := PTree.set _out (Vptr bout (Ptrofs.repr oout))
                (PTree.set _n (Vint (Int.repr (Z.of_nat (length msg))))
                  (PTree.set _p vp
                    (PTree.set _tag_len (Vint (Int.repr (Z.of_nat (length tag))))
                      (PTree.set _tag vtag
                        (create_undef_temps (fn_temps f_hv2_hash))))))).
  exists m_end. splits; [| exact Hb_end | exact Hf_end].
  eapply exec_fn_void with (e := e) (m_entry := m0) (le0 := le0) (le1 := le0) (m1 := m3).
  - apply list_norepet_ident_b_sound; vm_compute; reflexivity.
  - apply list_norepet_ident_b_sound; vm_compute; reflexivity.
  - apply list_disjoint_ident_b_sound; vm_compute; reflexivity.
  - apply alloc_1var. rewrite ge_sizeof_195. exact Hall.
  - reflexivity.
  - unfold f_hv2_hash; cbn [fn_body].
    eapply exec_seq with (le1 := le0) (m1 := m1).
    { eapply exec_call_stmt_cc with
        (vf := Vptr bfi Ptrofs.zero)
        (vargs := [Vptr bh Ptrofs.zero; vtag; Vint (Int.repr (Z.of_nat (length tag)))])
        (vres := Vundef);
        [reflexivity | eapply eval_var_global_fun; [unfold e; rewrite PTree.gso by neq_ident; apply PTree.gempty | exact Hsymi] |
         econstructor; [eapply eval_var_local_addrof; unfold e; rewrite PTree.gss; reflexivity | reflexivity |
         econstructor; [apply eval_Etempvar; reflexivity |
                        destruct Htag_ptr as [-> | [b [o ->]]]; reflexivity |
         econstructor; [apply eval_Etempvar; reflexivity | reflexivity | constructor]]] |
         exact Hfuni | reflexivity | exact Hcall_i]. }
    eapply exec_seq with (le1 := le0) (m1 := m2).
    { eapply exec_call_stmt_cc with
        (vf := Vptr bfu Ptrofs.zero)
        (vargs := [Vptr bh Ptrofs.zero; vp; Vint (Int.repr (Z.of_nat (length msg)))])
        (vres := Vundef);
        [reflexivity | eapply eval_var_global_fun; [unfold e; rewrite PTree.gso by neq_ident; apply PTree.gempty | exact Hsymu] |
         econstructor; [eapply eval_var_local_addrof; unfold e; rewrite PTree.gss; reflexivity | reflexivity |
         econstructor; [apply eval_Etempvar; reflexivity |
                        destruct Hmsg_ptr as [-> | [b [o ->]]]; reflexivity |
         econstructor; [apply eval_Etempvar; reflexivity | reflexivity | constructor]]] |
         exact Hfunu | reflexivity | exact Hcall_u]. }
    eapply exec_call_stmt_cc with
      (vf := Vptr bff Ptrofs.zero)
      (vargs := [Vptr bh Ptrofs.zero; Vptr bout (Ptrofs.repr oout)])
      (vres := Vundef);
      [reflexivity | eapply eval_var_global_fun; [unfold e; rewrite PTree.gso by neq_ident; apply PTree.gempty | exact Hsymf] |
       econstructor; [eapply eval_var_local_addrof; unfold e; rewrite PTree.gss; reflexivity | reflexivity |
       econstructor; [apply eval_Etempvar; reflexivity | reflexivity | constructor]] |
       exact Hfunf | reflexivity | exact Hcall_f].
  - apply free_1var. rewrite ge_sizeof_195. exact Hfree.
Qed.

(* ---- 5. Multi-chunk streaming Clight refinement theorems ---- *)

Inductive hv2_update_trace (bh : block) (oh : Z)
  : list (val * list byte) -> mem -> Hv2State -> mem -> Hv2State -> Prop :=
| hv2_tr_nil : forall m st,
    hv2_update_trace bh oh nil m st m st
| hv2_tr_cons : forall vp chunk rest m0 m1 m2 st0 st2,
    exec_call_cc ge (Internal f_hv2_update)
      [Vptr bh (Ptrofs.repr oh); vp; Vint (Int.repr (Z.of_nat (length chunk)))]
      m0 Vundef m1 ->
    hv2_ctx_at m1 bh oh (hv2_st_update st0 chunk) ->
    mem_frame (outside_range bh oh 416) m0 m1 ->
    hv2_update_trace bh oh rest m1 (hv2_st_update st0 chunk) m2 st2 ->
    hv2_update_trace bh oh ((vp, chunk) :: rest) m0 st0 m2 st2.

Definition chunks_valid_for_hv2 (m : mem) (bh : block) (oh : Z) (chunks : list (val * list byte)) : Prop :=
  Forall (fun '(vp, chunk) =>
    Z.of_nat (length chunk) <= Int.max_unsigned /\
    (chunk = nil \/
     exists bp op,
       vp = Vptr bp (Ptrofs.repr op) /\
       0 <= op /\ op + Z.of_nat (length chunk) <= Ptrofs.max_unsigned /\
       bytes_at m bp op chunk /\
       range_disjoint bh oh 416 bp op (Z.of_nat (length chunk)))) chunks.

Lemma chunks_valid_preserved : forall m m' bh oh chunks,
  mem_frame (outside_range bh oh 416) m m' ->
  chunks_valid_for_hv2 m bh oh chunks ->
  chunks_valid_for_hv2 m' bh oh chunks.
Proof.
  intros m m' bh oh chunks Hf Hval.
  eapply Forall_impl; [| exact Hval].
  intros [vp chunk] [Hmax Hc]. split; [exact Hmax |].
  destruct Hc as [Hnil | [bp [op (Hvp & Ho1 & Ho2 & Hb & Hrd)]]]; [left; exact Hnil |].
  right; exists bp, op; splits; try assumption.
  eapply mem_frame_bytes_at; [exact Hf | intros p Hp; eapply range_disjoint_outside; [exact Hrd | exact Hp] | exact Hb].
Qed.

Theorem hv2_streaming_correct : forall m0 bh oh vtag tag chunks bout oout,
  memcpy_spec ge ->
  memset_spec ge ->
  hash_globals_valid m0 ->
  disjoint_from_globals bh ->
  (8 | oh) -> 0 <= oh -> oh + 416 <= Ptrofs.max_unsigned ->
  writable_region m0 bh oh 416 ->
  Z.of_nat (length tag) <= Int.max_unsigned ->
  (tag = nil \/
   exists btag otag,
     vtag = Vptr btag (Ptrofs.repr otag) /\
     0 <= otag /\ otag + Z.of_nat (length tag) <= Ptrofs.max_unsigned /\
     bytes_at m0 btag otag tag /\
     range_disjoint bh oh 416 btag otag (Z.of_nat (length tag))) ->
  chunks_valid_for_hv2 m0 bh oh chunks ->
  0 <= oout -> oout + 128 <= Ptrofs.max_unsigned ->
  writable_region m0 bout oout 128 ->
  range_disjoint bh oh 416 bout oout 128 ->
  exists m1 m2 m3,
    exec_call_cc ge (Internal f_hv2_init)
      [Vptr bh (Ptrofs.repr oh); vtag; Vint (Int.repr (Z.of_nat (length tag)))]
      m0 Vundef m1 /\
    hv2_update_trace bh oh chunks m1 (hv2_st_init tag) m2
      (fold_left hv2_st_update (map snd chunks) (hv2_st_init tag)) /\
    exec_call_cc ge (Internal f_hv2_final)
      [Vptr bh (Ptrofs.repr oh); Vptr bout (Ptrofs.repr oout)]
      m2 Vundef m3 /\
    bytes_at m3 bout oout (hv2_spec tag (concat (map snd chunks))) /\
    mem_frame (fun b p => outside_range bh oh 416 b p /\ outside_range bout oout 128 b p) m0 m3.
Proof.
  intros m0 bh oh vtag tag chunks bout oout
         Hmc Hms Hg0 Hdisj Hal Hoh1 Hoh2 Hwr_h Htag_max Htag Hchunks Hout1 Hout2 Hwr_out Hrd_out.
  destruct (hv2_init_correct m0 bh oh vtag tag Hmc Hms Hg0 Hdisj Hal Hoh1 Hoh2 Hwr_h Htag_max Htag)
    as [m1 [Hcall_i [Hctx1 Hf01]]].
  assert (Hloop : forall cs m st,
    hash_globals_valid m ->
    hv2_ctx_at m bh oh st ->
    chunks_valid_for_hv2 m bh oh cs ->
    exists m',
      hv2_update_trace bh oh cs m st m' (fold_left hv2_st_update (map snd cs) st) /\
      hv2_ctx_at m' bh oh (fold_left hv2_st_update (map snd cs) st) /\
      hash_globals_valid m' /\
      mem_frame (outside_range bh oh 416) m m').
  { induction cs as [|[vp chunk] rest IH]; intros m st Hg Hctx Hval; simpl.
    - exists m. splits; [constructor | exact Hctx | exact Hg | apply mem_frame_refl].
    - unfold chunks_valid_for_hv2 in Hval; inversion Hval as [| ? ? Hhd Hrest]; subst; destruct Hhd as [Hmax Hc].
      destruct (hv2_update_correct m bh oh vp st chunk Hmc Hg Hdisj Hctx Hmax Hc)
        as [m_next [Hcall_u [Hctx_n Hf_n]]].
      assert (Hg_n : hash_globals_valid m_next)
        by (eapply mem_frame_preserves_globals_outside; [exact Hf_n | exact Hdisj | exact Hg]).
      assert (Hrest_n : chunks_valid_for_hv2 m_next bh oh rest)
        by (eapply chunks_valid_preserved; [exact Hf_n | exact Hrest]).
      destruct (IH m_next (hv2_st_update st chunk) Hg_n Hctx_n Hrest_n)
        as [m' [Htr' [Hctx' [Hg' Hf']]]].
      exists m'. splits; [| exact Hctx' | exact Hg' | eapply mem_frame_trans; eauto].
      econstructor; [exact Hcall_u | exact Hctx_n | exact Hf_n | exact Htr']. }
  assert (Hg1 : hash_globals_valid m1) by (eapply mem_frame_preserves_globals_outside; [exact Hf01 | exact Hdisj | exact Hg0]).
  assert (Hchunks1 : chunks_valid_for_hv2 m1 bh oh chunks) by (eapply chunks_valid_preserved; [exact Hf01 | exact Hchunks]).
  destruct (Hloop chunks m1 (hv2_st_init tag) Hg1 Hctx1 Hchunks1) as [m2 [Htr [Hctx2 [Hg2 Hf12]]]].
  assert (Hf02 : mem_frame (outside_range bh oh 416) m0 m2) by (eapply mem_frame_trans; eauto).
  assert (Hwr_out2 : writable_region m2 bout oout 128)
    by (eapply mem_frame_writable_region; [exact Hf02 | eapply valid_block_of_writable; [exact Hwr_out | lia] | exact Hwr_out]).
  destruct (hv2_final_correct m2 bh oh bout oout _ Hmc Hms Hg2 Hdisj Hctx2 Hout1 Hout2 Hwr_out2 Hrd_out)
    as [m3 [Hcall_f [Hb_out Hf23]]].
  rewrite hv2_stream_eq_spec in Hb_out.
  exists m1, m2, m3. splits; try assumption.
  eapply mem_frame_trans; [eapply mem_frame_weaken; [| exact Hf02]; intros b p [H1 _]; exact H1 | exact Hf23].
Qed.

(* ---- 5b. Standalone SHA-512 and SHA3-512 streaming Clight theorems ---- *)

Inductive sha512_update_trace (bc : block) (oc : Z)
  : list (block * Z * list byte) -> mem -> Sha512State -> mem -> Sha512State -> Prop :=
| sha512_tr_nil : forall m st,
    sha512_update_trace bc oc nil m st m st
| sha512_tr_cons : forall bp op chunk rest m0 m1 m2 st0 st2,
    exec_call_cc ge (Internal f_sha512_update)
      [Vptr bc (Ptrofs.repr oc); Vptr bp (Ptrofs.repr op); Vint (Int.repr (Z.of_nat (length chunk)))]
      m0 Vundef m1 ->
    sha512_ctx_at m1 bc oc (sha512_st_update st0 chunk) ->
    mem_frame (outside_range bc oc 208) m0 m1 ->
    sha512_update_trace bc oc rest m1 (sha512_st_update st0 chunk) m2 st2 ->
    sha512_update_trace bc oc ((bp, op, chunk) :: rest) m0 st0 m2 st2.

Definition chunks_valid_for_ctx (m : mem) (bc : block) (oc : Z) (chunks : list (block * Z * list byte)) : Prop :=
  Forall (fun '(bp, op, chunk) =>
    0 <= op /\ op + Z.of_nat (length chunk) <= Ptrofs.max_unsigned /\
    Z.of_nat (length chunk) <= Int.max_unsigned /\
    bytes_at m bp op chunk /\
    range_disjoint bc oc 208 bp op (Z.of_nat (length chunk))) chunks.

Lemma chunks_valid_ctx_preserved : forall m m' bc oc chunks,
  mem_frame (outside_range bc oc 208) m m' ->
  chunks_valid_for_ctx m bc oc chunks ->
  chunks_valid_for_ctx m' bc oc chunks.
Proof.
  intros m m' bc oc chunks Hf Hval.
  eapply Forall_impl; [| exact Hval].
  intros [[bp op] chunk] (Ho1 & Ho2 & Hmax & Hb & Hrd).
  splits; try assumption.
  eapply mem_frame_bytes_at; [exact Hf | intros p Hp; eapply range_disjoint_outside; [exact Hrd | exact Hp] | exact Hb].
Qed.

Theorem sha512_streaming_correct : forall m0 bc oc chunks bout oout,
  memcpy_spec ge ->
  memset_spec ge ->
  hash_globals_valid m0 ->
  disjoint_from_globals bc ->
  (8 | oc) -> 0 <= oc -> oc + 208 <= Ptrofs.max_unsigned ->
  writable_region m0 bc oc 208 ->
  chunks_valid_for_ctx m0 bc oc chunks ->
  0 <= oout -> oout + 64 <= Ptrofs.max_unsigned ->
  writable_region m0 bout oout 64 ->
  range_disjoint bc oc 208 bout oout 64 ->
  exists m1 m2 m3,
    exec_call_cc ge (Internal f_sha512_init) [Vptr bc (Ptrofs.repr oc)] m0 Vundef m1 /\
    sha512_update_trace bc oc chunks m1 sha512_st_init m2
      (fold_left sha512_st_update (map snd chunks) sha512_st_init) /\
    exec_call_cc ge (Internal f_sha512_final)
      [Vptr bc (Ptrofs.repr oc); Vptr bout (Ptrofs.repr oout)] m2 Vundef m3 /\
    bytes_at m3 bout oout (sha512_spec (concat (map snd chunks))) /\
    mem_frame (fun b p => outside_range bc oc 208 b p /\ outside_range bout oout 64 b p) m0 m3.
Proof.
  intros m0 bc oc chunks bout oout Hmc Hms Hg0 Hdisj Hal Hoc1 Hoc2 Hwr_c Hchunks Hout1 Hout2 Hwr_out Hrd_out.
  destruct (sha512_init_correct m0 bc oc Hmc Hg0 Hdisj Hal Hoc1 Hoc2 Hwr_c)
    as [m1 [Hcall_i [Hctx1 Hf01]]].
  assert (Hloop : forall cs m st,
    hash_globals_valid m ->
    sha512_ctx_at m bc oc st ->
    chunks_valid_for_ctx m bc oc cs ->
    exists m',
      sha512_update_trace bc oc cs m st m' (fold_left sha512_st_update (map snd cs) st) /\
      sha512_ctx_at m' bc oc (fold_left sha512_st_update (map snd cs) st) /\
      hash_globals_valid m' /\
      mem_frame (outside_range bc oc 208) m m').
  { induction cs as [|[[bp op] chunk] rest IH]; intros m st Hg Hctx Hval; simpl.
    - exists m. splits; [constructor | exact Hctx | exact Hg | apply mem_frame_refl].
    - unfold chunks_valid_for_ctx in Hval; inversion Hval as [| ? ? Hhd Hrest]; subst; destruct Hhd as (Ho1 & Ho2 & Hmax & Hb & Hrd).
      destruct (sha512_update_correct m bc oc bp op st chunk Hmc Hg Hdisj Hctx Ho1 Ho2 Hmax Hb Hrd)
        as [m_n [Hcall_u [Hctx_n Hf_n]]].
      assert (Hg_n : hash_globals_valid m_n) by (eapply mem_frame_preserves_globals_outside; [exact Hf_n | exact Hdisj | exact Hg]).
      assert (Hrest_n : chunks_valid_for_ctx m_n bc oc rest) by (eapply chunks_valid_ctx_preserved; [exact Hf_n | exact Hrest]).
      destruct (IH m_n (sha512_st_update st chunk) Hg_n Hctx_n Hrest_n) as [m' [Htr' [Hctx' [Hg' Hf']]]].
      exists m'. splits; [| exact Hctx' | exact Hg' | eapply mem_frame_trans; eauto].
      econstructor; [exact Hcall_u | exact Hctx_n | exact Hf_n | exact Htr']. }
  assert (Hg1 : hash_globals_valid m1) by (eapply mem_frame_preserves_globals_outside; [exact Hf01 | exact Hdisj | exact Hg0]).
  assert (Hchunks1 : chunks_valid_for_ctx m1 bc oc chunks) by (eapply chunks_valid_ctx_preserved; [exact Hf01 | exact Hchunks]).
  destruct (Hloop chunks m1 sha512_st_init Hg1 Hctx1 Hchunks1) as [m2 [Htr [Hctx2 [Hg2 Hf12]]]].
  assert (Hf02 : mem_frame (outside_range bc oc 208) m0 m2) by (eapply mem_frame_trans; eauto).
  assert (Hwr_out2 : writable_region m2 bout oout 64)
    by (eapply mem_frame_writable_region; [exact Hf02 | eapply valid_block_of_writable; [exact Hwr_out | lia] | exact Hwr_out]).
  destruct (sha512_final_correct m2 bc oc bout oout _ Hms Hg2 Hdisj Hctx2 Hout1 Hout2 Hwr_out2 Hrd_out)
    as [m3 [Hcall_f [Hb_out Hf23]]].
  rewrite sha512_stream_eq_spec in Hb_out.
  exists m1, m2, m3. splits; try assumption.
  eapply mem_frame_trans; [eapply mem_frame_weaken; [| exact Hf02]; intros b p [H1 _]; exact H1 | exact Hf23].
Qed.

Inductive sha3_512_update_trace (bc : block) (oc : Z)
  : list (block * Z * list byte) -> mem -> Sha3State -> mem -> Sha3State -> Prop :=
| sha3_tr_nil : forall m st,
    sha3_512_update_trace bc oc nil m st m st
| sha3_tr_cons : forall bp op chunk rest m0 m1 m2 st0 st2,
    exec_call_cc ge (Internal f_sha3_512_update)
      [Vptr bc (Ptrofs.repr oc); Vptr bp (Ptrofs.repr op); Vint (Int.repr (Z.of_nat (length chunk)))]
      m0 Vundef m1 ->
    sha3_ctx_at m1 bc oc (sha3_st_update st0 chunk) ->
    mem_frame (outside_range bc oc 208) m0 m1 ->
    sha3_512_update_trace bc oc rest m1 (sha3_st_update st0 chunk) m2 st2 ->
    sha3_512_update_trace bc oc ((bp, op, chunk) :: rest) m0 st0 m2 st2.

Theorem sha3_512_streaming_correct : forall m0 bc oc chunks bout oout,
  memcpy_spec ge ->
  memset_spec ge ->
  (8 | oc) -> 0 <= oc -> oc + 208 <= Ptrofs.max_unsigned ->
  writable_region m0 bc oc 208 ->
  chunks_valid_for_ctx m0 bc oc chunks ->
  0 <= oout -> oout + 64 <= Ptrofs.max_unsigned ->
  writable_region m0 bout oout 64 ->
  range_disjoint bc oc 208 bout oout 64 ->
  exists m1 m2 m3,
    exec_call_cc ge (Internal f_sha3_512_init) [Vptr bc (Ptrofs.repr oc)] m0 Vundef m1 /\
    sha3_512_update_trace bc oc chunks m1 sha3_st_init m2
      (fold_left sha3_st_update (map snd chunks) sha3_st_init) /\
    exec_call_cc ge (Internal f_sha3_512_final)
      [Vptr bc (Ptrofs.repr oc); Vptr bout (Ptrofs.repr oout)] m2 Vundef m3 /\
    bytes_at m3 bout oout (sha3_512_spec (concat (map snd chunks))) /\
    mem_frame (fun b p => outside_range bc oc 208 b p /\ outside_range bout oout 64 b p) m0 m3.
Proof.
  intros m0 bc oc chunks bout oout Hmc Hms Hal Hoc1 Hoc2 Hwr_c Hchunks Hout1 Hout2 Hwr_out Hrd_out.
  destruct (sha3_512_init_correct m0 bc oc Hms Hal Hoc1 Hoc2 Hwr_c)
    as [m1 [Hcall_i [Hctx1 Hf01]]].
  assert (Hloop : forall cs m st,
    sha3_ctx_at m bc oc st ->
    chunks_valid_for_ctx m bc oc cs ->
    exists m',
      sha3_512_update_trace bc oc cs m st m' (fold_left sha3_st_update (map snd cs) st) /\
      sha3_ctx_at m' bc oc (fold_left sha3_st_update (map snd cs) st) /\
      mem_frame (outside_range bc oc 208) m m').
  { induction cs as [|[[bp op] chunk] rest IH]; intros m st Hctx Hval; simpl.
    - exists m. splits; [constructor | exact Hctx | apply mem_frame_refl].
    - unfold chunks_valid_for_ctx in Hval; inversion Hval as [| ? ? Hhd Hrest]; subst; destruct Hhd as (Ho1 & Ho2 & Hmax & Hb & Hrd).
      destruct (sha3_512_update_correct m bc oc bp op st chunk Hmc Hctx Ho1 Ho2 Hmax Hb Hrd)
        as [m_n [Hcall_u [Hctx_n Hf_n]]].
      assert (Hrest_n : chunks_valid_for_ctx m_n bc oc rest) by (eapply chunks_valid_ctx_preserved; [exact Hf_n | exact Hrest]).
      destruct (IH m_n (sha3_st_update st chunk) Hctx_n Hrest_n) as [m' [Htr' [Hctx' Hf']]].
      exists m'. splits; [| exact Hctx' | eapply mem_frame_trans; eauto].
      econstructor; [exact Hcall_u | exact Hctx_n | exact Hf_n | exact Htr']. }
  assert (Hchunks1 : chunks_valid_for_ctx m1 bc oc chunks) by (eapply chunks_valid_ctx_preserved; [exact Hf01 | exact Hchunks]).
  destruct (Hloop chunks m1 sha3_st_init Hctx1 Hchunks1) as [m2 [Htr [Hctx2 Hf12]]].
  assert (Hf02 : mem_frame (outside_range bc oc 208) m0 m2) by (eapply mem_frame_trans; eauto).
  assert (Hwr_out2 : writable_region m2 bout oout 64)
    by (eapply mem_frame_writable_region; [exact Hf02 | eapply valid_block_of_writable; [exact Hwr_out | lia] | exact Hwr_out]).
  destruct (sha3_512_final_correct m2 bc oc bout oout _ Hmc Hctx2 Hout1 Hout2 Hwr_out2 Hrd_out)
    as [m3 [Hcall_f [Hb_out Hf23]]].
  rewrite sha3_512_stream_eq_spec in Hb_out.
  exists m1, m2, m3. splits; try assumption.
  eapply mem_frame_trans; [eapply mem_frame_weaken; [| exact Hf02]; intros b p [H1 _]; exact H1 | exact Hf23].
Qed.

(* ---- 6. Direct Clight NIST FIPS 180-4 & FIPS 202 vector corollary ---- *)

Corollary hv2_hash_nist_abc : forall m vp bout oout,
  memcpy_spec ge ->
  memset_spec ge ->
  hash_globals_valid m ->
  (exists bp op,
     vp = Vptr bp (Ptrofs.repr op) /\
     0 <= op /\ op + 3 <= Ptrofs.max_unsigned /\
     bytes_at m bp op (ascii_to_bytes "abc"%string)) ->
  0 <= oout -> oout + 128 <= Ptrofs.max_unsigned ->
  writable_region m bout oout 128 ->
  exists m',
    exec_call_cc ge (Internal f_hv2_hash)
      [Vlong Int64.zero; Vint (Int.repr 0); vp; Vint (Int.repr 3); Vptr bout (Ptrofs.repr oout)]
      m Vundef m' /\
    bytes_at m' bout oout
      (hex_to_bytes
         ("ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a" ++
          "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f" ++
          "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e" ++
          "10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0")%string) /\
    mem_frame (outside_range bout oout 128) m m'.
Proof.
  intros m vp bout oout Hmc Hms Hg Hmsg Hout1 Hout2 Hwr.
  destruct (hv2_hash_correct m (Vlong Int64.zero) nil vp (ascii_to_bytes "abc"%string) bout oout
              Hmc Hms Hg ltac:(simpl; change Int.max_unsigned with 4294967295; lia) (or_introl (conj eq_refl (or_introl eq_refl)))
              ltac:(simpl; change Int.max_unsigned with 4294967295; lia) (or_intror Hmsg)
              Hout1 Hout2 Hwr)
    as [m' [Hcall [Hb Hf]]].
  exists m'. splits; [exact Hcall | | exact Hf].
  unfold hv2_spec in Hb. rewrite app_nil_l in Hb.
  rewrite sha512_nist_abc, sha3_512_nist_abc in Hb.
  exact Hb.
Qed.
