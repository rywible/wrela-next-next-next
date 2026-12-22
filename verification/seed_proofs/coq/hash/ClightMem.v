(* ClightMem.v: CompCert Clight memory predicates, framing, globalenv lookup,
   and continuation-polymorphic Clight.step2 execution lemmas for core/seed/hash.c. *)

From Coq Require Import List ZArith Bool Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory
                             Globalenvs Events Smallstep Ctypes Cop Clight Clightdefs.
Require Import ByteOps Sha512Spec Sha3Spec HashV2Spec hash_clight.
Import ListNotations.

Open Scope Z_scope.

(* ---- Global environment of hash_clight.prog ---- *)
Definition ge : Clight.genv := Clight.globalenv hash_clight.prog.

(* ---- C99 standard library specifications for external memcpy & memset ---- *)
Definition memcpy_sig : AST.signature :=
  mksignature (AST.Xptr :: AST.Xptr :: AST.Xlong :: nil) AST.Xptr cc_default.

Definition memset_sig : AST.signature :=
  mksignature (AST.Xptr :: AST.Xint :: AST.Xlong :: nil) AST.Xptr cc_default.

Definition memcpy_spec (g : Clight.genv) : Prop :=
  forall bdst odst bsrc osrc sz m bytes m',
    0 <= sz <= Int64.max_unsigned ->
    (bsrc <> bdst \/
     Ptrofs.unsigned osrc + sz <= Ptrofs.unsigned odst \/
     Ptrofs.unsigned odst + sz <= Ptrofs.unsigned osrc) ->
    Mem.loadbytes m bsrc (Ptrofs.unsigned osrc) sz = Some bytes ->
    Mem.storebytes m bdst (Ptrofs.unsigned odst) bytes = Some m' ->
    external_call (EF_external "memcpy" memcpy_sig) g
      (Vptr bdst odst :: Vptr bsrc osrc :: Vlong (Int64.repr sz) :: nil)
      m E0 (Vptr bdst odst) m'.

Definition memset_spec (g : Clight.genv) : Prop :=
  forall bdst odst c sz m m',
    0 <= sz <= Int64.max_unsigned ->
    Mem.storebytes m bdst (Ptrofs.unsigned odst)
      (List.repeat (Byte (Byte.repr (Int.unsigned c))) (Z.to_nat sz)) = Some m' ->
    external_call (EF_external "memset" memset_sig) g
      (Vptr bdst odst :: Vint c :: Vlong (Int64.repr sz) :: nil)
      m E0 (Vptr bdst odst) m'.

(* ---- Memory representation predicates ---- *)
Definition writable_region (m : mem) (b : block) (ofs sz : Z) : Prop :=
  Mem.range_perm m b ofs (ofs + sz) Cur Writable.

Definition readable_region (m : mem) (b : block) (ofs sz : Z) : Prop :=
  Mem.range_perm m b ofs (ofs + sz) Cur Readable.

Definition bytes_at (m : mem) (b : block) (ofs : Z) (bs : list byte) : Prop :=
  Mem.loadbytes m b ofs (Z.of_nat (length bs)) = Some (inj_bytes bs).

Fixpoint encode_i64_list (ws : list int64) : list memval :=
  match ws with
  | nil => nil
  | w :: rest => encode_val Mint64 (Vlong w) ++ encode_i64_list rest
  end.

Lemma encode_i64_list_length : forall ws,
  length (encode_i64_list ws) = (8 * length ws)%nat.
Proof.
  induction ws as [|w rest IH]; cbn [encode_i64_list length]; [reflexivity |].
  rewrite length_app, encode_val_length, IH.
  change (size_chunk_nat Mint64) with 8%nat. lia.
Qed.

Lemma encode_i64_list_app : forall ws1 ws2,
  encode_i64_list (ws1 ++ ws2) = encode_i64_list ws1 ++ encode_i64_list ws2.
Proof.
  induction ws1 as [|w rest IH]; intros ws2; simpl; [reflexivity |].
  rewrite IH, app_assoc. reflexivity.
Qed.

Lemma encode_val_i64_zero :
  encode_val Mint64 (Vlong Int64.zero) = List.repeat (Byte Byte.zero) 8%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma encode_i64_list_zeros : forall n,
  encode_i64_list (List.repeat Int64.zero n) = List.repeat (Byte Byte.zero) (8 * n)%nat.
Proof.
  induction n as [|n IH]; cbn [List.repeat encode_i64_list]; [reflexivity |].
  rewrite encode_val_i64_zero, IH.
  replace (8 * S n)%nat with (8 + 8 * n)%nat by lia.
  rewrite repeat_app. reflexivity.
Qed.

Definition words64_at (m : mem) (b : block) (ofs : Z) (ws : list int64) : Prop :=
  (8 | ofs) /\
  Mem.loadbytes m b ofs (8 * Z.of_nat (length ws)) = Some (encode_i64_list ws).

Definition u32_at (m : mem) (b : block) (ofs : Z) (v : int) : Prop :=
  Mem.load Mint32 m b ofs = Some (Vint v).

Definition u64_at (m : mem) (b : block) (ofs : Z) (v : int64) : Prop :=
  Mem.load Mint64 m b ofs = Some (Vlong v).

(* ---- Read-only global tables SHA512_H0 and SHA512_K ---- *)
Definition hash_globals_valid (m : mem) : Prop :=
  (exists bH0, Genv.find_symbol ge _SHA512_H0 = Some bH0 /\
               words64_at m bH0 0 SHA512_H0_spec) /\
  (exists bK,  Genv.find_symbol ge _SHA512_K = Some bK /\
               words64_at m bK 0 SHA512_K_spec).

(* ---- Context representations matching hash_clight.v struct layouts ----
   Sha512Ctx (__191): size=208, align=8; _h@0 (64B), _buf@64 (128B), _pos@192 (4B), _nb@200 (8B)
   Sha3Ctx   (__193): size=208, align=8; _s@0 (200B), _pos@200 (4B)
   HashV2    (__195): size=416, align=8; _s512@0 (208B), _s3@208 (208B) *)

Definition sha512_ctx_at (m : mem) (bc : block) (oc : Z) (st : Sha512State) : Prop :=
  (8 | oc) /\ 0 <= oc /\ oc + 208 <= Ptrofs.max_unsigned /\
  Mem.valid_block m bc /\
  writable_region m bc oc 208 /\
  length (s512_h st) = 8%nat /\
  (length (s512_buf st) < 128)%nat /\
  words64_at m bc oc (s512_h st) /\
  bytes_at m bc (oc + 64) (s512_buf st) /\
  u32_at m bc (oc + 192) (Int.repr (Z.of_nat (length (s512_buf st)))) /\
  u64_at m bc (oc + 200) (s512_nb st).

Definition sha3_ctx_at (m : mem) (bc : block) (oc : Z) (st : Sha3State) : Prop :=
  (8 | oc) /\ 0 <= oc /\ oc + 208 <= Ptrofs.max_unsigned /\
  Mem.valid_block m bc /\
  writable_region m bc oc 208 /\
  length (s3_s st) = 25%nat /\
  (s3_pos st < 72)%nat /\
  words64_at m bc oc (s3_s st) /\
  u32_at m bc (oc + 200) (Int.repr (Z.of_nat (s3_pos st))).

Definition hv2_ctx_at (m : mem) (bh : block) (oh : Z) (st : Hv2State) : Prop :=
  (8 | oh) /\ 0 <= oh /\ oh + 416 <= Ptrofs.max_unsigned /\
  sha512_ctx_at m bh oh (hv2_s512 st) /\
  sha3_ctx_at m bh (oh + 208) (hv2_s3 st).

(* Disjointness of two memory intervals [o1, o1+n1) and [o2, o2+n2) *)
Definition range_disjoint (b1 : block) (o1 n1 : Z) (b2 : block) (o2 n2 : Z) : Prop :=
  b1 <> b2 \/ o1 + n1 <= o2 \/ o2 + n2 <= o1.

Definition outside_range (b0 : block) (o0 sz : Z) (b : block) (ofs : Z) : Prop :=
  b <> b0 \/ ofs < o0 \/ ofs >= o0 + sz.

(* ---- Framing predicate ---- *)
Definition mem_frame (P : block -> Z -> Prop) (m m' : mem) : Prop :=
  Mem.unchanged_on P m m' /\
  Ple (Mem.nextblock m) (Mem.nextblock m') /\
  (forall b ofs k p, Mem.valid_block m b -> (Mem.perm m' b ofs k p <-> Mem.perm m b ofs k p)).

Lemma mem_frame_refl : forall P m, mem_frame P m m.
Proof.
  intros P m. split; [apply Mem.unchanged_on_refl |].
  split; [apply Ple_refl | intros; tauto].
Qed.

Lemma mem_frame_trans : forall P m1 m2 m3,
  mem_frame P m1 m2 ->
  mem_frame P m2 m3 ->
  mem_frame P m1 m3.
Proof.
  intros P m1 m2 m3 [Hu1 [Hn1 Hp1]] [Hu2 [Hn2 Hp2]].
  split; [eapply Mem.unchanged_on_trans; eauto |].
  split; [eapply Ple_trans; eauto |].
  intros b ofs k p Hv.
  assert (Hv2 : Mem.valid_block m2 b) by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; eauto).
  rewrite Hp2 by exact Hv2. apply Hp1; exact Hv.
Qed.

Lemma mem_frame_weaken : forall (P Q : block -> Z -> Prop) m m',
  (forall b ofs, Q b ofs -> P b ofs) ->
  mem_frame P m m' ->
  mem_frame Q m m'.
Proof.
  intros P Q m m' Himp [Hu [Hn Hp]].
  split; [eapply Mem.unchanged_on_implies; eauto | split; auto].
Qed.

Lemma mem_frame_store : forall chunk m b ofs v m',
  Mem.store chunk m b ofs v = Some m' ->
  mem_frame (outside_range b ofs (size_chunk chunk)) m m'.
Proof.
  intros chunk m b ofs v m' Hst.
  split.
  - eapply Mem.store_unchanged_on; eauto.
    intros i Hi [Hne | [Hlt | Hge]]; try contradiction; lia.
  - split.
    + rewrite (Mem.nextblock_store _ _ _ _ _ _ Hst). apply Ple_refl.
    + intros b' ofs' k p _. split; [eapply Mem.perm_store_2; eauto | eapply Mem.perm_store_1; eauto].
Qed.

Lemma mem_frame_storebytes : forall m b ofs bytes m',
  Mem.storebytes m b ofs bytes = Some m' ->
  mem_frame (outside_range b ofs (Z.of_nat (length bytes))) m m'.
Proof.
  intros m b ofs bytes m' Hst.
  split.
  - eapply Mem.storebytes_unchanged_on; eauto.
    intros i Hi [Hne | [Hlt | Hge]]; try contradiction; lia.
  - split.
    + rewrite (Mem.nextblock_storebytes _ _ _ _ _ Hst). apply Ple_refl.
    + intros b' ofs' k p _. split; [eapply Mem.perm_storebytes_2; eauto | eapply Mem.perm_storebytes_1; eauto].
Qed.

Lemma mem_frame_valid_block : forall P m m' b,
  mem_frame P m m' ->
  Mem.valid_block m b ->
  Mem.valid_block m' b.
Proof.
  intros P m m' b [_ [Hn _]] Hv.
  unfold Mem.valid_block in *. eapply Plt_Ple_trans; eauto.
Qed.

Lemma mem_frame_writable_region : forall P m m' b ofs sz,
  mem_frame P m m' ->
  Mem.valid_block m b ->
  writable_region m b ofs sz ->
  writable_region m' b ofs sz.
Proof.
  intros P m m' b ofs sz [_ [_ Hp]] Hv Hw p Hr.
  rewrite Hp by exact Hv. apply Hw; exact Hr.
Qed.

Lemma mem_frame_bytes_at : forall P m m' b ofs bs,
  mem_frame P m m' ->
  (forall p, ofs <= p < ofs + Z.of_nat (length bs) -> P b p) ->
  bytes_at m b ofs bs ->
  bytes_at m' b ofs bs.
Proof.
  intros P m m' b ofs bs [Hu _] HP Hb.
  unfold bytes_at in *.
  eapply Mem.loadbytes_unchanged_on; eauto.
Qed.

Lemma mem_frame_words64_at : forall P m m' b ofs ws,
  mem_frame P m m' ->
  (forall p, ofs <= p < ofs + 8 * Z.of_nat (length ws) -> P b p) ->
  words64_at m b ofs ws ->
  words64_at m' b ofs ws.
Proof.
  intros P m m' b ofs ws [Hu _] HP [Hal Hlb].
  split; [exact Hal |].
  eapply Mem.loadbytes_unchanged_on; eauto.
Qed.

Lemma mem_frame_u32_at : forall P m m' b ofs v,
  mem_frame P m m' ->
  (forall p, ofs <= p < ofs + 4 -> P b p) ->
  u32_at m b ofs v ->
  u32_at m' b ofs v.
Proof.
  intros P m m' b ofs v [Hu _] HP Hld.
  unfold u32_at in *.
  eapply Mem.load_unchanged_on; eauto.
Qed.

Lemma mem_frame_u64_at : forall P m m' b ofs v,
  mem_frame P m m' ->
  (forall p, ofs <= p < ofs + 8 -> P b p) ->
  u64_at m b ofs v ->
  u64_at m' b ofs v.
Proof.
  intros P m m' b ofs v [Hu _] HP Hld.
  unfold u64_at in *.
  eapply Mem.load_unchanged_on; eauto.
Qed.

Lemma mem_frame_sha512_ctx_at : forall P m m' bc oc st,
  mem_frame P m m' ->
  (forall p, oc <= p < oc + 208 -> P bc p) ->
  sha512_ctx_at m bc oc st ->
  sha512_ctx_at m' bc oc st.
Proof.
  intros P m m' bc oc st Hf HP (Hal & Ho1 & Ho2 & Hv & Hw & Hh & Hb & Hwords & Hbytes & Hpos & Hnb).
  repeat split; try assumption.
  - eapply mem_frame_valid_block; eauto.
  - eapply mem_frame_writable_region; eauto.
  - eapply mem_frame_words64_at; eauto. intros p Hp. apply HP. lia.
  - eapply mem_frame_bytes_at; eauto. intros p Hp. apply HP. lia.
  - eapply mem_frame_u32_at; eauto. intros p Hp. apply HP. lia.
  - eapply mem_frame_u64_at; eauto. intros p Hp. apply HP. lia.
Qed.

Lemma mem_frame_sha3_ctx_at : forall P m m' bc oc st,
  mem_frame P m m' ->
  (forall p, oc <= p < oc + 208 -> P bc p) ->
  sha3_ctx_at m bc oc st ->
  sha3_ctx_at m' bc oc st.
Proof.
  intros P m m' bc oc st Hf HP (Hal & Ho1 & Ho2 & Hv & Hw & Hs & Hpos_lt & Hwords & Hpos).
  repeat split; try assumption.
  - eapply mem_frame_valid_block; eauto.
  - eapply mem_frame_writable_region; eauto.
  - eapply mem_frame_words64_at; eauto. intros p Hp. apply HP. lia.
  - eapply mem_frame_u32_at; eauto. intros p Hp. apply HP. lia.
Qed.

Lemma mem_frame_alloc_free : forall P m sz m1 b1 m2 m3,
  Mem.alloc m 0 sz = (m1, b1) ->
  mem_frame (fun b ofs => b <> b1 /\ P b ofs) m1 m2 ->
  Mem.free m2 b1 0 sz = Some m3 ->
  mem_frame P m m3.
Proof.
  intros P m sz m1 b1 m2 m3 Hall [Hu2 [Hn2 Hp2]] Hfr.
  assert (Hb1_nv : ~ Mem.valid_block m b1) by (eapply Mem.fresh_block_alloc; eauto).
  assert (Hb1_eq : b1 = Mem.nextblock m) by (eapply Mem.alloc_result; eauto).
  assert (Hn1 : Mem.nextblock m1 = Pos.succ (Mem.nextblock m)) by (eapply Mem.nextblock_alloc; eauto).
  assert (Hn3 : Mem.nextblock m3 = Mem.nextblock m2) by (eapply Mem.nextblock_free; eauto).
  assert (Hframe01 : Mem.unchanged_on P m m1) by (eapply Mem.alloc_unchanged_on; eauto).
  assert (Hframe23 : Mem.unchanged_on (fun b ofs => b <> b1 /\ P b ofs) m2 m3).
  { eapply Mem.free_unchanged_on; eauto. intros i _ [Hne _]. contradiction. }
  split.
  - constructor.
    + rewrite Hn3. eapply Ple_trans; [| exact Hn2]. rewrite Hn1. apply Ple_succ.
    + intros b ofs k p HP Hv.
      assert (Hne : b <> b1) by (intro Heq; subst; contradiction).
      assert (Hv1 : Mem.valid_block m1 b) by (eapply Mem.valid_block_alloc; eauto).
      assert (Hv2 : Mem.valid_block m2 b) by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; eauto).
      transitivity (Mem.perm m2 b ofs k p).
      * transitivity (Mem.perm m1 b ofs k p).
        -- eapply Mem.unchanged_on_perm; eauto.
        -- symmetry; apply Hp2; exact Hv1.
      * split; [intro Hpm; eapply Mem.perm_free_1; [exact Hfr | left; exact Hne | exact Hpm]
               | eapply Mem.perm_free_3; exact Hfr].
    + intros b ofs HP Hr.
      assert (Hne : b <> b1) by (intro Heq; subst; apply Hb1_nv; eapply Mem.perm_valid_block; eauto).
      assert (Hv : Mem.valid_block m b) by (eapply Mem.perm_valid_block; eauto).
      assert (Hv1 : Mem.valid_block m1 b) by (eapply Mem.valid_block_alloc; eauto).
      assert (Hr1 : Mem.perm m1 b ofs Cur Readable) by (eapply Mem.perm_alloc_1; eauto).
      assert (Hr2 : Mem.perm m2 b ofs Cur Readable) by (apply Hp2; auto).
      transitivity (ZMap.get ofs (Mem.mem_contents m2) !! b).
      * eapply Mem.unchanged_on_contents; [exact Hframe23 | split; auto | exact Hr2].
      * transitivity (ZMap.get ofs (Mem.mem_contents m1) !! b).
        -- eapply Mem.unchanged_on_contents; [exact Hu2 | split; auto | exact Hr1].
        -- eapply Mem.unchanged_on_contents; [exact Hframe01 | exact HP | exact Hr].
  - split.
    + rewrite Hn3. eapply Ple_trans; [| exact Hn2]. rewrite Hn1. apply Ple_succ.
    + intros b ofs k p Hv.
      assert (Hne : b <> b1) by (intro Heq; subst; contradiction).
      assert (Hv1 : Mem.valid_block m1 b) by (eapply Mem.valid_block_alloc; eauto).
      split; intro Hp.
      * apply (Mem.perm_free_3 _ _ _ _ _ Hfr) in Hp.
        apply Hp2 in Hp; [| exact Hv1].
        eapply Mem.perm_alloc_4; eauto.
      * eapply Mem.perm_free_1; [exact Hfr | left; exact Hne |].
        apply Hp2; [exact Hv1 |].
        eapply Mem.perm_alloc_1; eauto.
Qed.

Lemma mem_frame_hash_globals_valid : forall P m m',
  mem_frame P m m' ->
  (forall bH0, Genv.find_symbol ge _SHA512_H0 = Some bH0 -> forall p, 0 <= p < 64 -> P bH0 p) ->
  (forall bK,  Genv.find_symbol ge _SHA512_K  = Some bK  -> forall p, 0 <= p < 640 -> P bK p) ->
  hash_globals_valid m ->
  hash_globals_valid m'.
Proof.
  intros P m m' Hf HH0 HK [[bH0 [HsH0 HwH0]] [bK [HsK HwK]]].
  split.
  - exists bH0; split; [exact HsH0 |].
    eapply mem_frame_words64_at; [exact Hf | | exact HwH0].
    intros p Hp. eapply HH0; eauto.
  - exists bK; split; [exact HsK |].
    eapply mem_frame_words64_at; [exact Hf | | exact HwK].
    intros p Hp. eapply HK; eauto.
Qed.

(* ---- Low-level load/store bridges for bytes_at and words64_at ---- *)

Lemma inj_bytes_app : forall l1 l2,
  inj_bytes (l1 ++ l2) = inj_bytes l1 ++ inj_bytes l2.
Proof.
  induction l1 as [|h t IH]; intros l2; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma inj_bytes_length : forall l,
  length (inj_bytes l) = length l.
Proof.
  induction l; simpl; auto.
Qed.

Lemma inj_bytes_repeat : forall b n,
  inj_bytes (List.repeat b n) = List.repeat (Byte b) n.
Proof.
  intros b n. induction n as [|n IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma bytes_at_nil : forall m b ofs,
  bytes_at m b ofs nil.
Proof.
  intros m b ofs. unfold bytes_at. simpl. apply Mem.loadbytes_empty. lia.
Qed.

Lemma app_inj_length : forall (A : Type) (l1 l2 r1 r2 : list A),
  length l1 = length r1 ->
  l1 ++ l2 = r1 ++ r2 ->
  l1 = r1 /\ l2 = r2.
Proof.
  induction l1 as [|x xs IH]; intros l2 [|y ys] r2 Hl Ha; simpl in *; try lia.
  - auto.
  - inversion Ha; subst. destruct (IH l2 ys r2 ltac:(lia) H1) as [-> ->]. auto.
Qed.

Lemma bytes_at_app : forall m b ofs bs1 bs2,
  bytes_at m b ofs (bs1 ++ bs2) <->
  bytes_at m b ofs bs1 /\ bytes_at m b (ofs + Z.of_nat (length bs1)) bs2.
Proof.
  intros m b ofs bs1 bs2. unfold bytes_at.
  rewrite length_app, Nat2Z.inj_add, inj_bytes_app.
  split.
  - intros Hlb.
    destruct (Mem.loadbytes_split m b ofs (Z.of_nat (length bs1)) (Z.of_nat (length bs2))
                (inj_bytes bs1 ++ inj_bytes bs2) Hlb ltac:(lia) ltac:(lia))
      as [v1 [v2 [H1 [H2 Happ]]]].
    pose proof (Mem.loadbytes_length _ _ _ _ _ H1) as Hl1.
    rewrite Nat2Z.id in Hl1.
    destruct (app_inj_length _ v1 v2 (inj_bytes bs1) (inj_bytes bs2)
                ltac:(rewrite inj_bytes_length; exact Hl1) (eq_sym Happ)) as [-> ->].
    split; assumption.
  - intros [H1 H2]. eapply Mem.loadbytes_concat; eauto; lia.
Qed.

Lemma bytes_at_slice : forall m b ofs bs off len,
  (off + len <= length bs)%nat ->
  bytes_at m b ofs bs ->
  bytes_at m b (ofs + Z.of_nat off) (slice bs off len).
Proof.
  intros m b ofs bs off len Hle Hb.
  assert (Hdec : bs = firstn off bs ++ slice bs off len ++ skipn (off + len) bs).
  { unfold slice. rewrite <- (firstn_skipn off bs) at 1. f_equal.
    rewrite <- (firstn_skipn len (skipn off bs)) at 1.
    rewrite skipn_skipn, Nat.add_comm. reflexivity. }
  rewrite Hdec in Hb.
  apply bytes_at_app in Hb; destruct Hb as [_ Hb].
  apply bytes_at_app in Hb; destruct Hb as [Hsl _].
  rewrite length_firstn in Hsl.
  replace (Nat.min off (length bs)) with off in Hsl by lia.
  exact Hsl.
Qed.

Lemma bytes_at_load_u8 : forall m b ofs bs i,
  (i < length bs)%nat ->
  bytes_at m b ofs bs ->
  Mem.load Mint8unsigned m b (ofs + Z.of_nat i) =
  Some (Vint (Int.repr (Byte.unsigned (nth_byte bs i)))).
Proof.
  intros m b ofs bs i Hi Hb.
  pose proof (bytes_at_slice m b ofs bs i 1%nat ltac:(lia) Hb) as H1.
  assert (Hsl : slice bs i 1%nat = [nth_byte bs i]).
  { apply nth_ext with (d := Byte.zero) (d' := Byte.zero);
      [rewrite slice_length by lia; reflexivity |].
    intros j Hj. rewrite slice_length in Hj by lia.
    destruct j; [| lia].
    rewrite nth_slice by lia. unfold nth_byte. rewrite Nat.add_0_r. reflexivity. }
  rewrite Hsl in H1. unfold bytes_at in H1. simpl in H1.
  apply Mem.loadbytes_load with (chunk := Mint8unsigned) in H1;
    [| simpl; apply Z.divide_1_l].
  rewrite H1. f_equal.
  unfold decode_val, decode_int, rev_if_be. simpl.
  f_equal.
  pose proof (Byte.unsigned_range (nth_byte bs i)) as [Hlo Hhi].
  change Byte.modulus with 256 in Hhi.
  apply Int.same_bits_eq; intros k Hk.
  rewrite Int.bits_zero_ext by (change Int.zwordsize with 32 in Hk; lia).
  rewrite !Int.testbit_repr by exact Hk.
  destruct (zlt k 8); [destruct Archi.big_endian; simpl; f_equal; lia |].
  change Int.zwordsize with 32 in Hk.
  symmetry. destruct (Z.eq_dec (Byte.unsigned (nth_byte bs i)) 0) as [Hz|Hnz].
  - rewrite Hz. apply Z.bits_0.
  - apply Z.bits_above_log2; [lia |].
    assert (Z.log2 (Byte.unsigned (nth_byte bs i)) < 8)
      by (apply Z.log2_lt_pow2; [lia | change (2^8) with 256; lia]).
    lia.
Qed.

Lemma bytes_at_store_u8 : forall m b ofs bs i v m',
  (i < length bs)%nat ->
  bytes_at m b ofs bs ->
  Mem.store Mint8unsigned m b (ofs + Z.of_nat i) (Vint v) = Some m' ->
  bytes_at m' b ofs (upd_nth bs i (Byte.repr (Int.unsigned v))).
Proof.
  intros m b ofs bs i v m' Hi Hb Hst.
  assert (Hdec : bs = firstn i bs ++ [nth_byte bs i] ++ skipn (S i) bs).
  { rewrite <- (firstn_skipn i bs) at 1. f_equal.
    destruct (skipn i bs) as [|b0 l] eqn:E.
    - pose proof (length_skipn i bs) as Hl. rewrite E in Hl. simpl in Hl. lia.
    - assert (Hb0 : b0 = nth_byte bs i).
      { unfold nth_byte. rewrite <- (Nat.add_0_r i), <- nth_skipn, E. reflexivity. }
      assert (Hl0 : l = skipn (S i) bs).
      { replace (S i) with (1 + i)%nat by lia. rewrite <- skipn_skipn, E. reflexivity. }
      subst. reflexivity. }
  assert (Hupd : upd_nth bs i (Byte.repr (Int.unsigned v)) =
                 firstn i bs ++ [Byte.repr (Int.unsigned v)] ++ skipn (S i) bs).
  { apply nth_ext with (d := Byte.zero) (d' := Byte.zero).
    - rewrite upd_nth_length, !length_app, length_firstn, length_skipn. simpl. lia.
    - intros j Hj. rewrite upd_nth_length in Hj.
      destruct (Nat.lt_trichotomy j i) as [Hlt | [Heq | Hgt]].
      + rewrite nth_upd_nth_other by lia.
        rewrite app_nth1 by (rewrite length_firstn; lia).
        rewrite nth_firstn_lt by lia. reflexivity.
      + subst j. rewrite nth_upd_nth_same by lia.
        rewrite app_nth2 by (rewrite length_firstn; lia).
        rewrite length_firstn. replace (Nat.min i (length bs)) with i by lia.
        rewrite Nat.sub_diag. reflexivity.
      + rewrite nth_upd_nth_other by lia.
        rewrite app_nth2 by (rewrite length_firstn; lia).
        rewrite length_firstn. replace (Nat.min i (length bs)) with i by lia.
        destruct (j - i)%nat as [|k] eqn:Ek; [lia |].
        cbn [nth app]. rewrite nth_skipn. f_equal. lia. }
  rewrite Hdec in Hb.
  apply bytes_at_app in Hb; destruct Hb as [Hb1 Hb23].
  rewrite length_firstn in Hb23.
  replace (Nat.min i (length bs)) with i in Hb23 by lia.
  apply bytes_at_app in Hb23; destruct Hb23 as [_ Hb3].
  simpl length in Hb3.
  pose proof (mem_frame_store _ _ _ _ _ _ Hst) as Hf.
  change (size_chunk Mint8unsigned) with 1 in Hf.
  rewrite Hupd. apply bytes_at_app. split.
  - eapply mem_frame_bytes_at; [exact Hf | | exact Hb1].
    intros p Hp. rewrite length_firstn in Hp. right; left; lia.
  - rewrite length_firstn. replace (Nat.min i (length bs)) with i by lia.
    apply bytes_at_app. split.
    + unfold bytes_at. simpl length. simpl inj_bytes.
      apply Mem.store_storebytes in Hst.
      pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Hst) as Hlb.
      rewrite encode_val_length in Hlb. change (size_chunk_nat Mint8unsigned) with 1%nat in Hlb.
      simpl Z.of_nat in *. rewrite Hlb. reflexivity.
    + simpl length. eapply mem_frame_bytes_at; [exact Hf | | exact Hb3].
      intros p Hp. right; right; lia.
Qed.

Lemma bytes_at_store_u8_extend : forall m b ofs bs v m',
  bytes_at m b ofs bs ->
  Mem.store Mint8unsigned m b (ofs + Z.of_nat (length bs)) (Vint v) = Some m' ->
  bytes_at m' b ofs (bs ++ [Byte.repr (Int.unsigned v)]).
Proof.
  intros m b ofs bs v m' Hb Hst.
  pose proof (mem_frame_store _ _ _ _ _ _ Hst) as Hf.
  change (size_chunk Mint8unsigned) with 1 in Hf.
  apply bytes_at_app. split.
  - eapply mem_frame_bytes_at; [exact Hf | | exact Hb].
    intros p Hp. right; left; lia.
  - unfold bytes_at. simpl length. simpl inj_bytes.
    apply Mem.store_storebytes in Hst.
    pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Hst) as Hlb.
    rewrite encode_val_length in Hlb. change (size_chunk_nat Mint8unsigned) with 1%nat in Hlb.
    simpl Z.of_nat in *. rewrite Hlb. reflexivity.
Qed.

Lemma bytes_at_store_u8_single : forall m b ofs v m',
  Mem.store Mint8unsigned m b ofs (Vint v) = Some m' ->
  bytes_at m' b ofs [Byte.repr (Int.unsigned v)].
Proof.
  intros m b ofs v m' Hst.
  pose proof (bytes_at_store_u8_extend m b ofs nil v m' (bytes_at_nil m b ofs)) as H.
  simpl in H. rewrite Z.add_0_r in H. apply H; exact Hst.
Qed.

Lemma words64_at_app : forall m b ofs ws1 ws2,
  (8 | ofs) ->
  (words64_at m b ofs (ws1 ++ ws2) <->
   words64_at m b ofs ws1 /\ words64_at m b (ofs + 8 * Z.of_nat (length ws1)) ws2).
Proof.
  intros m b ofs ws1 ws2 Hal. unfold words64_at.
  rewrite length_app, Nat2Z.inj_add, Z.mul_add_distr_l, encode_i64_list_app.
  assert (Hal2 : (8 | ofs + 8 * Z.of_nat (length ws1))).
  { apply Z.divide_add_r; [exact Hal | exists (Z.of_nat (length ws1)); lia]. }
  split.
  - intros [_ Hlb].
    destruct (Mem.loadbytes_split m b ofs (8 * Z.of_nat (length ws1)) (8 * Z.of_nat (length ws2))
                (encode_i64_list ws1 ++ encode_i64_list ws2) Hlb ltac:(lia) ltac:(lia))
      as [v1 [v2 [H1 [H2 Happ]]]].
    pose proof (Mem.loadbytes_length _ _ _ _ _ H1) as Hl1.
    assert (Hl1' : length v1 = length (encode_i64_list ws1)).
    { rewrite encode_i64_list_length, Hl1. lia. }
    destruct (app_inj_length _ v1 v2 (encode_i64_list ws1) (encode_i64_list ws2) Hl1' (eq_sym Happ)) as [-> ->].
    repeat split; assumption.
  - intros [[_ H1] [_ H2]]. split; [exact Hal |].
    eapply Mem.loadbytes_concat; eauto; lia.
Qed.

Lemma decode_encode_i64 : forall x,
  decode_val Mint64 (encode_val Mint64 (Vlong x)) = Vlong x.
Proof.
  intros x. unfold decode_val, encode_val.
  simpl. rewrite proj_inj_bytes.
  rewrite decode_encode_int.
  f_equal.
  change (8 * Z.of_nat 8) with 64.
  change (two_p 64) with Int64.modulus.
  rewrite Z.mod_small by (apply Int64.unsigned_range).
  apply Int64.repr_unsigned.
Qed.

Lemma words64_at_load : forall m b ofs ws i,
  (i < length ws)%nat ->
  words64_at m b ofs ws ->
  Mem.load Mint64 m b (ofs + 8 * Z.of_nat i) = Some (Vlong (nth_i64 ws i)).
Proof.
  intros m b ofs ws i Hi [Hal Hlb].
  assert (Hdec : ws = firstn i ws ++ [nth_i64 ws i] ++ skipn (S i) ws).
  { rewrite <- (firstn_skipn i ws) at 1. f_equal.
    destruct (skipn i ws) as [|i0 l] eqn:E.
    - pose proof (length_skipn i ws) as Hl. rewrite E in Hl. simpl in Hl. lia.
    - assert (Hw0 : i0 = nth_i64 ws i).
      { unfold nth_i64. rewrite <- (Nat.add_0_r i), <- nth_skipn, E. reflexivity. }
      assert (Hl0 : l = skipn (S i) ws).
      { replace (S i) with (1 + i)%nat by lia. rewrite <- skipn_skipn, E. reflexivity. }
      subst. reflexivity. }
  assert (Hw : words64_at m b ofs ws) by (split; assumption).
  rewrite Hdec in Hw.
  apply words64_at_app in Hw; [destruct Hw as [_ Hw23] | exact Hal].
  rewrite length_firstn in Hw23. replace (Nat.min i (length ws)) with i in Hw23 by lia.
  apply words64_at_app in Hw23; [destruct Hw23 as [[Hal2 Hlb1] _] | apply Z.divide_add_r; [exact Hal | exists (Z.of_nat i); lia]].
  cbn [encode_i64_list length] in Hlb1.
  change (8 * Z.of_nat 1) with (size_chunk Mint64) in Hlb1.
  rewrite app_nil_r in Hlb1.
  apply Mem.loadbytes_load with (chunk := Mint64) in Hlb1;
    [| change (align_chunk Mint64) with 8; exact Hal2].
  rewrite Hlb1. f_equal. apply decode_encode_i64.
Qed.

Lemma words64_at_store : forall m b ofs ws i v m',
  (i < length ws)%nat ->
  words64_at m b ofs ws ->
  Mem.store Mint64 m b (ofs + 8 * Z.of_nat i) (Vlong v) = Some m' ->
  words64_at m' b ofs (upd_nth ws i v).
Proof.
  intros m b ofs ws i v m' Hi Hw Hst.
  assert (Hal : (8 | ofs)) by (destruct Hw; assumption).
  assert (Hdec : ws = firstn i ws ++ [nth_i64 ws i] ++ skipn (S i) ws).
  { rewrite <- (firstn_skipn i ws) at 1. f_equal.
    destruct (skipn i ws) as [|i0 l] eqn:E.
    - pose proof (length_skipn i ws) as Hl. rewrite E in Hl. simpl in Hl. lia.
    - assert (Hw0 : i0 = nth_i64 ws i).
      { unfold nth_i64. rewrite <- (Nat.add_0_r i), <- nth_skipn, E. reflexivity. }
      assert (Hl0 : l = skipn (S i) ws).
      { replace (S i) with (1 + i)%nat by lia. rewrite <- skipn_skipn, E. reflexivity. }
      subst. reflexivity. }
  assert (Hupd : upd_nth ws i v = firstn i ws ++ [v] ++ skipn (S i) ws).
  { apply nth_ext with (d := Int64.zero) (d' := Int64.zero).
    - rewrite upd_nth_length, !length_app, length_firstn, length_skipn. simpl. lia.
    - intros j Hj. rewrite upd_nth_length in Hj.
      destruct (Nat.lt_trichotomy j i) as [Hlt | [Heq | Hgt]].
      + rewrite nth_upd_nth_other by lia.
        rewrite app_nth1 by (rewrite length_firstn; lia).
        rewrite nth_firstn_lt by lia. reflexivity.
      + subst j. rewrite nth_upd_nth_same by lia.
        rewrite app_nth2 by (rewrite length_firstn; lia).
        rewrite length_firstn. replace (Nat.min i (length ws)) with i by lia.
        rewrite Nat.sub_diag. reflexivity.
      + rewrite nth_upd_nth_other by lia.
        rewrite app_nth2 by (rewrite length_firstn; lia).
        rewrite length_firstn. replace (Nat.min i (length ws)) with i by lia.
        destruct (j - i)%nat as [|k] eqn:Ek; [lia |].
        cbn [nth app]. rewrite nth_skipn. f_equal. lia. }
  rewrite Hdec in Hw.
  apply words64_at_app in Hw; [destruct Hw as [Hw1 Hw23] | exact Hal].
  rewrite length_firstn in Hw23. replace (Nat.min i (length ws)) with i in Hw23 by lia.
  assert (Hal_i : (8 | ofs + 8 * Z.of_nat i))
    by (apply Z.divide_add_r; [exact Hal | exists (Z.of_nat i); lia]).
  apply words64_at_app in Hw23; [destruct Hw23 as [_ Hw3] | exact Hal_i].
  simpl length in Hw3.
  pose proof (mem_frame_store _ _ _ _ _ _ Hst) as Hf.
  change (size_chunk Mint64) with 8 in Hf.
  rewrite Hupd. apply words64_at_app; [exact Hal |]. split.
  - eapply mem_frame_words64_at; [exact Hf | | exact Hw1].
    intros p Hp. rewrite length_firstn in Hp. right; left; lia.
  - rewrite length_firstn. replace (Nat.min i (length ws)) with i by lia.
    apply words64_at_app; [exact Hal_i |]. split.
    + split; [exact Hal_i |]. cbn [encode_i64_list length]. rewrite app_nil_r.
      apply Mem.store_storebytes in Hst.
      pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Hst) as Hlb.
      rewrite encode_val_length in Hlb. change (size_chunk_nat Mint64) with 8%nat in Hlb.
      exact Hlb.
    + simpl length. eapply mem_frame_words64_at; [exact Hf | | exact Hw3].
      intros p Hp. right; right; lia.
Qed.

Lemma words64_at_nil : forall m b ofs,
  (8 | ofs) ->
  words64_at m b ofs nil.
Proof.
  intros m b ofs Hal. split; [exact Hal |]. simpl. apply Mem.loadbytes_empty. lia.
Qed.

Lemma words64_at_store_extend : forall m b ofs ws v m',
  words64_at m b ofs ws ->
  Mem.store Mint64 m b (ofs + 8 * Z.of_nat (length ws)) (Vlong v) = Some m' ->
  words64_at m' b ofs (ws ++ [v]).
Proof.
  intros m b ofs ws v m' Hw Hst.
  assert (Hal : (8 | ofs)) by (destruct Hw; assumption).
  pose proof (mem_frame_store _ _ _ _ _ _ Hst) as Hf.
  change (size_chunk Mint64) with 8 in Hf.
  apply words64_at_app; [exact Hal |]. split.
  - eapply mem_frame_words64_at; [exact Hf | | exact Hw].
    intros p Hp. right; left; lia.
  - split; [apply Z.divide_add_r; [exact Hal | exists (Z.of_nat (length ws)); lia] |].
    cbn [encode_i64_list length]. rewrite app_nil_r.
    apply Mem.store_storebytes in Hst.
    pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Hst) as Hlb.
    rewrite encode_val_length in Hlb. change (size_chunk_nat Mint64) with 8%nat in Hlb.
    exact Hlb.
Qed.

Lemma writable_store_exists : forall chunk m b ofs v,
  (align_chunk chunk | ofs) ->
  writable_region m b ofs (size_chunk chunk) ->
  exists m', Mem.store chunk m b ofs v = Some m'.
Proof.
  intros chunk m b ofs v Hal Hw.
  destruct (Mem.valid_access_store m chunk b ofs v (conj Hw Hal)) as [m' Hm'].
  exists m'; exact Hm'.
Qed.

Lemma writable_storebytes_exists : forall m b ofs bytes,
  writable_region m b ofs (Z.of_nat (length bytes)) ->
  exists m', Mem.storebytes m b ofs bytes = Some m'.
Proof.
  intros m b ofs bytes Hw.
  destruct (Mem.range_perm_storebytes m b ofs bytes Hw) as [m' Hm'].
  exists m'; exact Hm'.
Qed.

Lemma writable_subrange : forall m b o1 sz1 o2 sz2,
  writable_region m b o1 sz1 ->
  o1 <= o2 ->
  o2 + sz2 <= o1 + sz1 ->
  writable_region m b o2 sz2.
Proof.
  intros m b o1 sz1 o2 sz2 Hw H1 H2 p Hp.
  apply Hw. lia.
Qed.

(* ---- Continuation-polymorphic Clight.step2 execution rules ---- *)

Definition exec_stmt (g : Clight.genv) (f : function) (e : env) (s : statement)
                     (le : temp_env) (m : mem) (le' : temp_env) (m' : mem) : Prop :=
  forall k, star Clight.step2 g (State f s k e le m) E0 (State f Sskip k e le' m').

Definition exec_stmt_break (g : Clight.genv) (f : function) (e : env) (s : statement)
                           (le : temp_env) (m : mem) (le' : temp_env) (m' : mem) : Prop :=
  forall k, star Clight.step2 g (State f s k e le m) E0 (State f Sbreak k e le' m').

Definition exec_call (g : Clight.genv) (fd : fundef) (vargs : list val) (m : mem)
                     (vres : val) (m' : mem) : Prop :=
  forall k, star Clight.step2 g (Callstate fd vargs k m) E0 (Returnstate vres k m').

Lemma exec_skip : forall g f e le m,
  exec_stmt g f e Sskip le m le m.
Proof. intros g f e le m k. apply star_refl. Qed.

Lemma exec_break : forall g f e le m,
  exec_stmt_break g f e Sbreak le m le m.
Proof. intros g f e le m k. apply star_refl. Qed.

Lemma exec_seq : forall g f e s1 s2 le m le1 m1 le2 m2,
  exec_stmt g f e s1 le m le1 m1 ->
  exec_stmt g f e s2 le1 m1 le2 m2 ->
  exec_stmt g f e (Ssequence s1 s2) le m le2 m2.
Proof.
  intros g f e s1 s2 le m le1 m1 le2 m2 H1 H2 k.
  eapply star_left; [apply step_seq | | reflexivity].
  eapply star_trans; [apply H1 | | reflexivity].
  eapply star_left; [apply step_skip_seq | apply H2 | reflexivity].
Qed.

Lemma exec_seq_break : forall g f e s1 s2 le m le1 m1,
  exec_stmt_break g f e s1 le m le1 m1 ->
  exec_stmt_break g f e (Ssequence s1 s2) le m le1 m1.
Proof.
  intros g f e s1 s2 le m le1 m1 H1 k.
  eapply star_left; [apply step_seq | | reflexivity].
  eapply star_trans; [apply H1 | | reflexivity].
  apply star_one. apply step_break_seq.
Qed.

Lemma exec_set : forall g f e id a le m v,
  eval_expr g e le m a v ->
  exec_stmt g f e (Sset id a) le m (PTree.set id v le) m.
Proof.
  intros g f e id a le m v He k.
  apply star_one. apply step_set; exact He.
Qed.

Lemma exec_assign : forall g f e a1 a2 le m loc ofs bf v2 v m',
  eval_lvalue g e le m a1 loc ofs bf ->
  eval_expr g e le m a2 v2 ->
  sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
  assign_loc g (typeof a1) m loc ofs bf v m' ->
  exec_stmt g f e (Sassign a1 a2) le m le m'.
Proof.
  intros g f e a1 a2 le m loc ofs bf v2 v m' Hl He Hc Ha k.
  apply star_one. eapply step_assign; eauto.
Qed.

Lemma exec_ifthenelse_true : forall g f e a s1 s2 le m v1 le' m',
  eval_expr g e le m a v1 ->
  bool_val v1 (typeof a) m = Some true ->
  exec_stmt g f e s1 le m le' m' ->
  exec_stmt g f e (Sifthenelse a s1 s2) le m le' m'.
Proof.
  intros g f e a s1 s2 le m v1 le' m' He Hb H1 k.
  eapply star_left; [eapply step_ifthenelse; eauto | apply H1 | reflexivity].
Qed.

Lemma exec_ifthenelse_false : forall g f e a s1 s2 le m v1 le' m',
  eval_expr g e le m a v1 ->
  bool_val v1 (typeof a) m = Some false ->
  exec_stmt g f e s2 le m le' m' ->
  exec_stmt g f e (Sifthenelse a s1 s2) le m le' m'.
Proof.
  intros g f e a s1 s2 le m v1 le' m' He Hb H2 k.
  eapply star_left; [eapply step_ifthenelse; eauto | apply H2 | reflexivity].
Qed.

Lemma exec_ifthenelse_true_break : forall g f e a s1 s2 le m v1 le' m',
  eval_expr g e le m a v1 ->
  bool_val v1 (typeof a) m = Some true ->
  exec_stmt_break g f e s1 le m le' m' ->
  exec_stmt_break g f e (Sifthenelse a s1 s2) le m le' m'.
Proof.
  intros g f e a s1 s2 le m v1 le' m' He Hb H1 k.
  eapply star_left; [eapply step_ifthenelse; eauto | apply H1 | reflexivity].
Qed.

Lemma exec_ifthenelse_false_break : forall g f e a s1 s2 le m v1 le' m',
  eval_expr g e le m a v1 ->
  bool_val v1 (typeof a) m = Some false ->
  exec_stmt_break g f e s2 le m le' m' ->
  exec_stmt_break g f e (Sifthenelse a s1 s2) le m le' m'.
Proof.
  intros g f e a s1 s2 le m v1 le' m' He Hb H2 k.
  eapply star_left; [eapply step_ifthenelse; eauto | apply H2 | reflexivity].
Qed.

Lemma exec_loop_break : forall g f e s1 s2 le m le1 m1,
  exec_stmt_break g f e s1 le m le1 m1 ->
  exec_stmt g f e (Sloop s1 s2) le m le1 m1.
Proof.
  intros g f e s1 s2 le m le1 m1 H1 k.
  eapply star_left; [apply step_loop | | reflexivity].
  eapply star_trans; [apply H1 | | reflexivity].
  apply star_one. apply step_break_loop1.
Qed.

Lemma exec_loop_continue : forall g f e s1 s2 le m le1 m1 le2 m2 le3 m3,
  exec_stmt g f e s1 le m le1 m1 ->
  exec_stmt g f e s2 le1 m1 le2 m2 ->
  exec_stmt g f e (Sloop s1 s2) le2 m2 le3 m3 ->
  exec_stmt g f e (Sloop s1 s2) le m le3 m3.
Proof.
  intros g f e s1 s2 le m le1 m1 le2 m2 le3 m3 H1 H2 H3 k.
  eapply star_left; [apply step_loop | | reflexivity].
  eapply star_trans; [apply H1 | | reflexivity].
  eapply star_left; [apply step_skip_or_continue_loop1; left; reflexivity | | reflexivity].
  eapply star_trans; [apply H2 | | reflexivity].
  eapply star_left; [apply step_skip_loop2 | apply H3 | reflexivity].
Qed.

Lemma exec_for_done : forall g f e cond body incr le m v1,
  eval_expr g e le m cond v1 ->
  bool_val v1 (typeof cond) m = Some false ->
  exec_stmt g f e (Sloop (Ssequence (Sifthenelse cond Sskip Sbreak) body) incr) le m le m.
Proof.
  intros g f e cond body incr le m v1 He Hb.
  apply exec_loop_break.
  apply exec_seq_break.
  eapply exec_ifthenelse_false_break; [exact He | exact Hb | apply exec_break].
Qed.

Lemma exec_for_iter : forall g f e cond body incr le m v1 le1 m1 le2 m2 le3 m3,
  eval_expr g e le m cond v1 ->
  bool_val v1 (typeof cond) m = Some true ->
  exec_stmt g f e body le m le1 m1 ->
  exec_stmt g f e incr le1 m1 le2 m2 ->
  exec_stmt g f e (Sloop (Ssequence (Sifthenelse cond Sskip Sbreak) body) incr) le2 m2 le3 m3 ->
  exec_stmt g f e (Sloop (Ssequence (Sifthenelse cond Sskip Sbreak) body) incr) le m le3 m3.
Proof.
  intros g f e cond body incr le m v1 le1 m1 le2 m2 le3 m3 He Hb Hbody Hincr Hrest.
  eapply exec_loop_continue; [| exact Hincr | exact Hrest].
  eapply exec_seq; [| exact Hbody].
  eapply exec_ifthenelse_true; [exact He | exact Hb | apply exec_skip].
Qed.

Lemma exec_call_stmt : forall g f e optid a al le m tyargs tyres cconv vf vargs fd vres m',
  classify_fun (typeof a) = fun_case_f tyargs tyres cconv ->
  eval_expr g e le m a vf ->
  eval_exprlist g e le m al tyargs vargs ->
  Genv.find_funct g vf = Some fd ->
  type_of_fundef fd = Tfunction tyargs tyres cconv ->
  exec_call g fd vargs m vres m' ->
  exec_stmt g f e (Scall optid a al) le m (set_opttemp optid vres le) m'.
Proof.
  intros g f e optid a al le m tyargs tyres cconv vf vargs fd vres m' Hcf He Hal Hfn Hty Hcall k.
  eapply star_left; [eapply step_call; eauto | | reflexivity].
  eapply star_trans; [apply Hcall | | reflexivity].
  apply star_one. apply step_returnstate.
Qed.

Lemma exec_ext_call : forall (g : Clight.genv) ef targs tres cconv vargs m vres m',
  external_call ef g vargs m E0 vres m' ->
  exec_call g (External ef targs tres cconv) vargs m vres m'.
Proof.
  intros g ef targs tres cconv vargs m vres m' Hext k.
  apply star_one. apply step_external_function. exact Hext.
Qed.

(* Note: in CompCert Clight, a function call continuation k ALWAYS satisfies
   is_call_cont k (either Kstop at top-level or Kcall at any call site). *)
Definition exec_call_cc (g : Clight.genv) (fd : fundef) (vargs : list val) (m : mem)
                        (vres : val) (m' : mem) : Prop :=
  forall k, is_call_cont k ->
    star Clight.step2 g (Callstate fd vargs k m) E0 (Returnstate vres k m').

Lemma exec_call_stmt_cc : forall g f e optid a al le m tyargs tyres cconv vf vargs fd vres m',
  classify_fun (typeof a) = fun_case_f tyargs tyres cconv ->
  eval_expr g e le m a vf ->
  eval_exprlist g e le m al tyargs vargs ->
  Genv.find_funct g vf = Some fd ->
  type_of_fundef fd = Tfunction tyargs tyres cconv ->
  exec_call_cc g fd vargs m vres m' ->
  exec_stmt g f e (Scall optid a al) le m (set_opttemp optid vres le) m'.
Proof.
  intros g f e optid a al le m tyargs tyres cconv vf vargs fd vres m' Hcf He Hal Hfn Hty Hcall k.
  eapply star_left; [eapply step_call; eauto | | reflexivity].
  eapply star_trans; [apply Hcall; simpl; exact I | | reflexivity].
  apply star_one. apply step_returnstate.
Qed.

Lemma exec_ext_call_cc : forall (g : Clight.genv) ef targs tres cconv vargs m vres m',
  external_call ef g vargs m E0 vres m' ->
  exec_call_cc g (External ef targs tres cconv) vargs m vres m'.
Proof.
  intros g ef targs tres cconv vargs m vres m' Hext k _.
  apply star_one. apply step_external_function. exact Hext.
Qed.

Lemma exec_fn_void : forall g f vargs m e m_entry le0 le1 m1 m_end,
  list_norepet (var_names (fn_vars f)) ->
  list_norepet (var_names (fn_params f)) ->
  list_disjoint (var_names (fn_params f)) (var_names (fn_temps f)) ->
  alloc_variables g empty_env m (fn_vars f) e m_entry ->
  bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le0 ->
  exec_stmt g f e (fn_body f) le0 m_entry le1 m1 ->
  Mem.free_list m1 (blocks_of_env g e) = Some m_end ->
  exec_call_cc g (Internal f) vargs m Vundef m_end.
Proof.
  intros g f vargs m e m_entry le0 le1 m1 m_end Hnv Hnp Hdisj Hall Hbind Hbody Hfree k Hk.
  eapply star_left.
  - apply step_internal_function. econstructor; eauto.
  - eapply star_trans; [apply Hbody | | reflexivity].
    apply star_one. eapply step_skip_call; eauto.
  - reflexivity.
Qed.

Lemma exec_fn_void_novars : forall g f vargs m le0 le1 m1,
  fn_vars f = nil ->
  list_norepet (var_names (fn_params f)) ->
  list_disjoint (var_names (fn_params f)) (var_names (fn_temps f)) ->
  bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le0 ->
  exec_stmt g f empty_env (fn_body f) le0 m le1 m1 ->
  exec_call_cc g (Internal f) vargs m Vundef m1.
Proof.
  intros g f vargs m le0 le1 m1 Hnv Hnp Hdisj Hbind Hbody.
  eapply exec_fn_void;
    [rewrite Hnv; constructor | exact Hnp | exact Hdisj |
     rewrite Hnv; constructor | exact Hbind | exact Hbody | reflexivity].
Qed.

Lemma exec_fn_return_novars : forall g f vargs m le0 s1 a le1 m1 v v',
  fn_vars f = nil ->
  fn_body f = Ssequence s1 (Sreturn (Some a)) ->
  list_norepet (var_names (fn_params f)) ->
  list_disjoint (var_names (fn_params f)) (var_names (fn_temps f)) ->
  bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le0 ->
  exec_stmt g f empty_env s1 le0 m le1 m1 ->
  eval_expr g empty_env le1 m1 a v ->
  sem_cast v (typeof a) (fn_return f) m1 = Some v' ->
  exec_call_cc g (Internal f) vargs m v' m1.
Proof.
  intros g f vargs m le0 s1 a le1 m1 v v' Hnv Hbd Hnp Hdisj Hbind Hs1 Ha Hcast k Hk.
  eapply star_left.
  - apply step_internal_function.
    econstructor; [rewrite Hnv; constructor | exact Hnp | exact Hdisj |
                   rewrite Hnv; constructor | exact Hbind].
  - rewrite Hbd.
    eapply star_left; [apply step_seq | | reflexivity].
    eapply star_trans; [apply Hs1 | | reflexivity].
    eapply star_left; [apply step_skip_seq | | reflexivity].
    apply star_one.
    assert (Hcc : call_cont k = k) by (destruct k; simpl in *; try contradiction; reflexivity).
    rewrite <- Hcc at 2.
    eapply step_return_1; [exact Ha | exact Hcast | reflexivity].
  - reflexivity.
Qed.

(* ---- Global environment lookup lemmas for hash_clight.prog ---- *)

Fixpoint ident_in_b (x : ident) (l : list ident) : bool :=
  match l with
  | nil => false
  | y :: rest => Pos.eqb x y || ident_in_b x rest
  end.

Lemma ident_in_b_false : forall x l,
  ident_in_b x l = false -> ~ In x l.
Proof.
  intros x l. induction l as [|y rest IH]; simpl; [tauto |].
  intros H [Heq | Hin].
  - subst y. rewrite Pos.eqb_refl in H. discriminate.
  - apply orb_false_iff in H as [_ H]. exact (IH H Hin).
Qed.

Fixpoint list_norepet_ident_b (l : list ident) : bool :=
  match l with
  | nil => true
  | x :: rest => negb (ident_in_b x rest) && list_norepet_ident_b rest
  end.

Lemma list_norepet_ident_b_sound : forall l,
  list_norepet_ident_b l = true -> list_norepet l.
Proof.
  induction l as [|x rest IH]; simpl; intros H; [constructor |].
  apply andb_true_iff in H as [H1 H2].
  apply negb_true_iff in H1.
  constructor; [apply ident_in_b_false; exact H1 | apply IH; exact H2].
Qed.

Lemma prog_defs_norepet : list_norepet (prog_defs_names hash_clight.prog).
Proof.
  apply list_norepet_ident_b_sound. vm_compute. reflexivity.
Qed.

Lemma find_def_in_prog : forall id g,
  In (id, g) (prog_defs hash_clight.prog) ->
  exists b, Genv.find_symbol ge id = Some b /\
            Genv.find_def ge b = Some g.
Proof.
  intros id g Hin.
  unfold ge, Clight.globalenv. simpl.
  apply (proj1 (Genv.find_def_symbol (program_of_program hash_clight.prog) id g)).
  apply prog_defmap_norepet.
  - exact prog_defs_norepet.
  - exact Hin.
Qed.

Lemma find_funct_in_prog : forall id fd,
  In (id, Gfun fd) (prog_defs hash_clight.prog) ->
  exists b, Genv.find_symbol ge id = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd.
Proof.
  intros id fd Hin.
  destruct (find_def_in_prog id (Gfun fd) Hin) as [b [Hs Hd]].
  exists b. split; [exact Hs |].
  unfold Genv.find_funct. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction].
  apply Genv.find_funct_ptr_iff. exact Hd.
Qed.

Lemma find_var_in_prog : forall id gv,
  In (id, Gvar gv) (prog_defs hash_clight.prog) ->
  exists b, Genv.find_symbol ge id = Some b /\
            Genv.find_var_info ge b = Some gv.
Proof.
  intros id gv Hin.
  destruct (find_def_in_prog id (Gvar gv) Hin) as [b [Hs Hd]].
  exists b. split; [exact Hs |].
  apply Genv.find_var_info_iff. exact Hd.
Qed.

Lemma bytes_of_init_data_list_i64 : forall F V (g : Genv.t F V) ws,
  Genv.bytes_of_init_data_list g (map Init_int64 ws) = encode_i64_list ws.
Proof.
  intros F V g ws.
  induction ws as [|w rest IH]; cbn [map Genv.bytes_of_init_data_list encode_i64_list]; [reflexivity |].
  rewrite IH. f_equal.
Qed.

Lemma init_data_list_size_i64 : forall ws,
  init_data_list_size (map Init_int64 ws) = 8 * Z.of_nat (length ws).
Proof.
  induction ws as [|w rest IH]; cbn [map init_data_list_size init_data_size length]; [lia |].
  rewrite IH, Nat2Z.inj_succ. lia.
Qed.

Fixpoint list_init_i64_eqb (l1 l2 : list init_data) : bool :=
  match l1, l2 with
  | nil, nil => true
  | Init_int64 x :: t1, Init_int64 y :: t2 => Int64.eq x y && list_init_i64_eqb t1 t2
  | _, _ => false
  end.

Lemma list_init_i64_eqb_eq : forall l1 l2,
  list_init_i64_eqb l1 l2 = true -> l1 = l2.
Proof.
  induction l1 as [|a t1 IH]; intros [|b t2] H;
    [reflexivity | discriminate | destruct a; discriminate |].
  destruct a; destruct b; simpl in H; try discriminate.
  apply andb_true_iff in H as [H1 H2].
  f_equal; [f_equal; apply Int64.same_if_eq; exact H1 | apply IH; exact H2].
Qed.

Lemma v_SHA512_H0_init_eq :
  gvar_init v_SHA512_H0 = map Init_int64 SHA512_H0_spec.
Proof.
  apply list_init_i64_eqb_eq. vm_compute. reflexivity.
Qed.

Lemma v_SHA512_K_init_eq :
  gvar_init v_SHA512_K = map Init_int64 SHA512_K_spec.
Proof.
  apply list_init_i64_eqb_eq. vm_compute. reflexivity.
Qed.

Fixpoint find_globdef {F V : Type} (id : ident) (l : list (ident * globdef F V)) : option (globdef F V) :=
  match l with
  | nil => None
  | (i, g) :: rest => if Pos.eqb i id then Some g else find_globdef id rest
  end.

Lemma find_globdef_In : forall {F V : Type} id (g : globdef F V) l,
  find_globdef id l = Some g -> In (id, g) l.
Proof.
  intros F V id g l. induction l as [|[i g0] rest IH]; simpl; intros H; [discriminate |].
  destruct (Pos.eqb i id) eqn:E.
  - apply Pos.eqb_eq in E. inversion H; subst. left; reflexivity.
  - right. exact (IH H).
Qed.

Lemma prog_defs_eq : prog_defs hash_clight.prog = global_definitions.
Proof. reflexivity. Qed.

Ltac prove_in_prog :=
  rewrite prog_defs_eq;
  apply find_globdef_In;
  unfold global_definitions;
  reflexivity.

Lemma ge_genv_eq : genv_genv ge = Genv.globalenv (program_of_program hash_clight.prog).
Proof. reflexivity. Qed.

Theorem init_mem_hash_globals_valid : forall m0,
  Genv.init_mem (program_of_program hash_clight.prog) = Some m0 ->
  hash_globals_valid m0.
Proof.
  intros m0 Hinit.
  split.
  - assert (Hin : In (_SHA512_H0, Gvar v_SHA512_H0) (prog_defs hash_clight.prog)) by prove_in_prog.
    destruct (find_var_in_prog _SHA512_H0 v_SHA512_H0 Hin) as [bH0 [Hs Hv]].
    exists bH0. split; [exact Hs |].
    rewrite ge_genv_eq in Hv.
    pose proof (Genv.init_mem_characterization _ _ Hv Hinit) as (_ & _ & _ & Hlb).
    specialize (Hlb eq_refl).
    rewrite v_SHA512_H0_init_eq in Hlb.
    rewrite init_data_list_size_i64, bytes_of_init_data_list_i64 in Hlb.
    split; [exists 0; lia | exact Hlb].
  - assert (Hin : In (_SHA512_K, Gvar v_SHA512_K) (prog_defs hash_clight.prog)) by prove_in_prog.
    destruct (find_var_in_prog _SHA512_K v_SHA512_K Hin) as [bK [Hs Hv]].
    exists bK. split; [exact Hs |].
    rewrite ge_genv_eq in Hv.
    pose proof (Genv.init_mem_characterization _ _ Hv Hinit) as (_ & _ & _ & Hlb).
    specialize (Hlb eq_refl).
    rewrite v_SHA512_K_init_eq in Hlb.
    rewrite init_data_list_size_i64, bytes_of_init_data_list_i64 in Hlb.
    split; [exists 0; lia | exact Hlb].
Qed.

(* ---- Concrete symbol & function lookup lemmas for hash_clight.prog ---- *)

Lemma find_funct_memcpy :
  exists b, Genv.find_symbol ge _memcpy = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) =
              Some (External (EF_external "memcpy" memcpy_sig)
                      ((tptr tvoid) :: (tptr tvoid) :: tulong :: nil)
                      (tptr tvoid) cc_default).
Proof. apply find_funct_in_prog. prove_in_prog. Qed.

Lemma find_funct_memset :
  exists b, Genv.find_symbol ge _memset = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) =
              Some (External (EF_external "memset" memset_sig)
                      ((tptr tvoid) :: tint :: tulong :: nil)
                      (tptr tvoid) cc_default).
Proof. apply find_funct_in_prog. prove_in_prog. Qed.

Lemma find_funct_rd_be64 :
  exists b, Genv.find_symbol ge _rd_be64 = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_rd_be64).
Proof. apply find_funct_in_prog. prove_in_prog. Qed.

Lemma find_funct_rd_le64_h :
  exists b, Genv.find_symbol ge _rd_le64_h = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_rd_le64_h).
Proof. apply find_funct_in_prog. prove_in_prog. Qed.

Lemma find_funct_wr_be64 :
  exists b, Genv.find_symbol ge _wr_be64 = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_wr_be64).
Proof. apply find_funct_in_prog. prove_in_prog. Qed.

Lemma find_funct_sha512_compress :
  exists b, Genv.find_symbol ge _sha512_compress = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_sha512_compress).
Proof. apply find_funct_in_prog. prove_in_prog. Qed.

Lemma find_funct_sha512_init :
  exists b, Genv.find_symbol ge _sha512_init = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_sha512_init).
Proof. apply find_funct_in_prog. prove_in_prog. Qed.

Lemma find_funct_sha512_update :
  exists b, Genv.find_symbol ge _sha512_update = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_sha512_update).
Proof. apply find_funct_in_prog. prove_in_prog. Qed.

Lemma find_funct_sha512_final :
  exists b, Genv.find_symbol ge _sha512_final = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_sha512_final).
Proof. apply find_funct_in_prog. prove_in_prog. Qed.

Lemma find_funct_keccak_f1600 :
  exists b, Genv.find_symbol ge _keccak_f1600 = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_keccak_f1600).
Proof. apply find_funct_in_prog. prove_in_prog. Qed.

Lemma find_funct_sha3_512_init :
  exists b, Genv.find_symbol ge _sha3_512_init = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_sha3_512_init).
Proof. apply find_funct_in_prog. prove_in_prog. Qed.

Lemma find_funct_sha3_512_update :
  exists b, Genv.find_symbol ge _sha3_512_update = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_sha3_512_update).
Proof. apply find_funct_in_prog. prove_in_prog. Qed.

Lemma find_funct_sha3_512_final :
  exists b, Genv.find_symbol ge _sha3_512_final = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_sha3_512_final).
Proof. apply find_funct_in_prog. prove_in_prog. Qed.

Lemma find_funct_hv2_init :
  exists b, Genv.find_symbol ge _hv2_init = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_hv2_init).
Proof. apply find_funct_in_prog. prove_in_prog. Qed.

Lemma find_funct_hv2_update :
  exists b, Genv.find_symbol ge _hv2_update = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_hv2_update).
Proof. apply find_funct_in_prog. prove_in_prog. Qed.

Lemma find_funct_hv2_final :
  exists b, Genv.find_symbol ge _hv2_final = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_hv2_final).
Proof. apply find_funct_in_prog. prove_in_prog. Qed.

Lemma find_funct_hv2_hash :
  exists b, Genv.find_symbol ge _hv2_hash = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_hv2_hash).
Proof. apply find_funct_in_prog. prove_in_prog. Qed.

(* ---- Concrete struct layout lemmas for ge ---- *)

Lemma ge_cenv_eq : genv_cenv ge = prog_comp_env hash_clight.prog.
Proof. reflexivity. Qed.

Lemma ge_sizeof_191 : sizeof ge (Tstruct __191 noattr) = 208.
Proof. change (sizeof ge) with (sizeof (prog_comp_env hash_clight.prog)). vm_compute. reflexivity. Qed.

Lemma ge_sizeof_193 : sizeof ge (Tstruct __193 noattr) = 208.
Proof. change (sizeof ge) with (sizeof (prog_comp_env hash_clight.prog)). vm_compute. reflexivity. Qed.

Lemma ge_sizeof_195 : sizeof ge (Tstruct __195 noattr) = 416.
Proof. change (sizeof ge) with (sizeof (prog_comp_env hash_clight.prog)). vm_compute. reflexivity. Qed.

Lemma ge_field_191 : exists co,
  (genv_cenv ge) ! __191 = Some co /\
  field_offset ge _h (co_members co) = Errors.OK (0, Full) /\
  field_offset ge _buf (co_members co) = Errors.OK (64, Full) /\
  field_offset ge _pos (co_members co) = Errors.OK (192, Full) /\
  field_offset ge _nb (co_members co) = Errors.OK (200, Full).
Proof.
  rewrite ge_cenv_eq.
  change (field_offset ge) with (field_offset (prog_comp_env hash_clight.prog)).
  destruct ((prog_comp_env hash_clight.prog) ! __191) as [co|] eqn:E;
    [exists co; repeat split; try reflexivity;
     assert (Hco : co = match (prog_comp_env hash_clight.prog) ! __191 with Some c => c | None => co end)
       by (rewrite E; reflexivity);
     rewrite Hco; vm_compute; reflexivity |].
  exfalso. vm_compute in E. discriminate.
Qed.

Lemma ge_field_193 : exists co,
  (genv_cenv ge) ! __193 = Some co /\
  field_offset ge _s (co_members co) = Errors.OK (0, Full) /\
  field_offset ge _pos (co_members co) = Errors.OK (200, Full).
Proof.
  rewrite ge_cenv_eq.
  change (field_offset ge) with (field_offset (prog_comp_env hash_clight.prog)).
  destruct ((prog_comp_env hash_clight.prog) ! __193) as [co|] eqn:E;
    [exists co; repeat split; try reflexivity;
     assert (Hco : co = match (prog_comp_env hash_clight.prog) ! __193 with Some c => c | None => co end)
       by (rewrite E; reflexivity);
     rewrite Hco; vm_compute; reflexivity |].
  exfalso. vm_compute in E. discriminate.
Qed.

Lemma ge_field_195 : exists co,
  (genv_cenv ge) ! __195 = Some co /\
  field_offset ge _s512 (co_members co) = Errors.OK (0, Full) /\
  field_offset ge _s3 (co_members co) = Errors.OK (208, Full).
Proof.
  rewrite ge_cenv_eq.
  change (field_offset ge) with (field_offset (prog_comp_env hash_clight.prog)).
  destruct ((prog_comp_env hash_clight.prog) ! __195) as [co|] eqn:E;
    [exists co; repeat split; try reflexivity;
     assert (Hco : co = match (prog_comp_env hash_clight.prog) ! __195 with Some c => c | None => co end)
       by (rewrite E; reflexivity);
     rewrite Hco; vm_compute; reflexivity |].
  exfalso. vm_compute in E. discriminate.
Qed.

(* ---- Reusable Clight expression evaluation & arithmetic lemmas ---- *)

Lemma int_add_repr_z : forall x y,
  Int.add (Int.repr x) (Int.repr y) = Int.repr (x + y).
Proof.
  intros x y. unfold Int.add. apply Int.eqm_samerepr.
  apply Int.eqm_add; apply Int.eqm_sym, Int.eqm_unsigned_repr.
Qed.

Lemma int_sub_repr_z : forall x y,
  Int.sub (Int.repr x) (Int.repr y) = Int.repr (x - y).
Proof.
  intros x y. unfold Int.sub. apply Int.eqm_samerepr.
  apply Int.eqm_sub; apply Int.eqm_sym, Int.eqm_unsigned_repr.
Qed.

Lemma int_mul_repr_z : forall x y,
  Int.mul (Int.repr x) (Int.repr y) = Int.repr (x * y).
Proof.
  intros x y. unfold Int.mul. apply Int.eqm_samerepr.
  apply Int.eqm_mult; apply Int.eqm_sym, Int.eqm_unsigned_repr.
Qed.

Lemma ptrofs_add_repr_z : forall x y,
  Ptrofs.add (Ptrofs.repr x) (Ptrofs.repr y) = Ptrofs.repr (x + y).
Proof.
  intros x y. unfold Ptrofs.add. apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_add; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Lemma ptrofs_mul_repr_z : forall x y,
  Ptrofs.mul (Ptrofs.repr x) (Ptrofs.repr y) = Ptrofs.repr (x * y).
Proof.
  intros x y. unfold Ptrofs.mul. apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_mult; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Lemma ptrofs_add_zero : forall x,
  Ptrofs.add (Ptrofs.repr x) (Ptrofs.repr 0) = Ptrofs.repr x.
Proof. intros. rewrite ptrofs_add_repr_z, Z.add_0_r. reflexivity. Qed.

Lemma eval_var_global_fun : forall e le m id b targs tres cconv,
  e ! id = None ->
  Genv.find_symbol ge id = Some b ->
  eval_expr ge e le m (Evar id (Tfunction targs tres cconv)) (Vptr b Ptrofs.zero).
Proof.
  intros e le m id b targs tres cconv He Hs.
  eapply eval_Elvalue.
  - eapply eval_Evar_global; eauto.
  - apply deref_loc_reference. reflexivity.
Qed.

Lemma eval_var_global_array : forall e le m id b ty n,
  e ! id = None ->
  Genv.find_symbol ge id = Some b ->
  eval_expr ge e le m (Evar id (tarray ty n)) (Vptr b Ptrofs.zero).
Proof.
  intros e le m id b ty n He Hs.
  eapply eval_Elvalue.
  - eapply eval_Evar_global; eauto.
  - apply deref_loc_reference. reflexivity.
Qed.

Lemma eval_var_local_array : forall e le m id b ty n,
  e ! id = Some (b, tarray ty n) ->
  eval_expr ge e le m (Evar id (tarray ty n)) (Vptr b Ptrofs.zero).
Proof.
  intros e le m id b ty n He.
  eapply eval_Elvalue.
  - eapply eval_Evar_local; eauto.
  - apply deref_loc_reference. reflexivity.
Qed.

Lemma eval_field_struct_lvalue : forall e le m a b ofs id att fld ty co delta,
  eval_expr ge e le m a (Vptr b (Ptrofs.repr ofs)) ->
  typeof a = Tstruct id att ->
  (genv_cenv ge) ! id = Some co ->
  field_offset ge fld (co_members co) = Errors.OK (delta, Full) ->
  eval_lvalue ge e le m (Efield a fld ty) b (Ptrofs.repr (ofs + delta)) Full.
Proof.
  intros e le m a b ofs id att fld ty co delta Ha Hty Hco Hfo.
  rewrite <- ptrofs_add_repr_z.
  eapply eval_Efield_struct; eauto.
Qed.

Lemma eval_deref_struct : forall e le m a b ofs id att,
  eval_expr ge e le m a (Vptr b ofs) ->
  eval_expr ge e le m (Ederef a (Tstruct id att)) (Vptr b ofs).
Proof.
  intros e le m a b ofs id att Ha.
  eapply eval_Elvalue.
  - apply eval_Ederef. exact Ha.
  - apply deref_loc_copy. reflexivity.
Qed.

Lemma eval_field_array : forall e le m id_p b ofs sid fld ty n co delta,
  le ! id_p = Some (Vptr b (Ptrofs.repr ofs)) ->
  (genv_cenv ge) ! sid = Some co ->
  field_offset ge fld (co_members co) = Errors.OK (delta, Full) ->
  eval_expr ge e le m
    (Efield (Ederef (Etempvar id_p (tptr (Tstruct sid noattr))) (Tstruct sid noattr))
            fld (tarray ty n))
    (Vptr b (Ptrofs.repr (ofs + delta))).
Proof.
  intros e le m id_p b ofs sid fld ty n co delta Hle Hco Hfo.
  eapply eval_Elvalue.
  - eapply eval_field_struct_lvalue;
      [apply eval_deref_struct, eval_Etempvar; exact Hle | reflexivity | exact Hco | exact Hfo].
  - apply deref_loc_reference. reflexivity.
Qed.

Lemma eval_field_addrof : forall e le m id_p b ofs sid fld fty co delta,
  le ! id_p = Some (Vptr b (Ptrofs.repr ofs)) ->
  (genv_cenv ge) ! sid = Some co ->
  field_offset ge fld (co_members co) = Errors.OK (delta, Full) ->
  eval_expr ge e le m
    (Eaddrof
      (Efield (Ederef (Etempvar id_p (tptr (Tstruct sid noattr))) (Tstruct sid noattr))
              fld fty)
      (tptr fty))
    (Vptr b (Ptrofs.repr (ofs + delta))).
Proof.
  intros e le m id_p b ofs sid fld fty co delta Hle Hco Hfo.
  apply eval_Eaddrof.
  eapply eval_field_struct_lvalue;
    [apply eval_deref_struct, eval_Etempvar; exact Hle | reflexivity | exact Hco | exact Hfo].
Qed.

Lemma eval_ptr_add_u8_u32 : forall e le m a1 a2 b ofs idx ty1 ty2,
  (ty1 = tptr tuchar \/ exists n, ty1 = tarray tuchar n) ->
  (ty2 = tuint \/ ty2 = tint) ->
  0 <= idx <= Int.max_signed ->
  eval_expr ge e le m a1 (Vptr b (Ptrofs.repr ofs)) ->
  typeof a1 = ty1 ->
  eval_expr ge e le m a2 (Vint (Int.repr idx)) ->
  typeof a2 = ty2 ->
  eval_expr ge e le m (Ebinop Oadd a1 a2 (tptr tuchar)) (Vptr b (Ptrofs.repr (ofs + idx))).
Proof.
  intros e le m a1 a2 b ofs idx ty1 ty2 Hty1 Hty2 Hidx Ha1 Ht1 Ha2 Ht2.
  eapply eval_Ebinop; [exact Ha1 | exact Ha2 |].
  rewrite Ht1, Ht2.
  destruct Hty1 as [-> | [n ->]]; destruct Hty2 as [-> | ->];
    [ change (sem_binary_operation ge Oadd (Vptr b (Ptrofs.repr ofs)) (tptr tuchar) (Vint (Int.repr idx)) tuint m)
        with (Some (Vptr b (Ptrofs.add (Ptrofs.repr ofs) (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.repr (Int.unsigned (Int.repr idx)))))))
    | change (sem_binary_operation ge Oadd (Vptr b (Ptrofs.repr ofs)) (tptr tuchar) (Vint (Int.repr idx)) tint m)
        with (Some (Vptr b (Ptrofs.add (Ptrofs.repr ofs) (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.repr (Int.signed (Int.repr idx)))))))
    | change (sem_binary_operation ge Oadd (Vptr b (Ptrofs.repr ofs)) (tarray tuchar n) (Vint (Int.repr idx)) tuint m)
        with (Some (Vptr b (Ptrofs.add (Ptrofs.repr ofs) (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.repr (Int.unsigned (Int.repr idx)))))))
    | change (sem_binary_operation ge Oadd (Vptr b (Ptrofs.repr ofs)) (tarray tuchar n) (Vint (Int.repr idx)) tint m)
        with (Some (Vptr b (Ptrofs.add (Ptrofs.repr ofs) (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.repr (Int.signed (Int.repr idx))))))) ];
    f_equal; f_equal;
    rewrite ptrofs_mul_repr_z, Z.mul_1_l;
    rewrite ?Int.unsigned_repr, ?Int.signed_repr;
    try apply ptrofs_add_repr_z;
    unfold Int.max_unsigned, Int.min_signed, Int.max_signed, Int.modulus, Int.half_modulus, Int.wordsize, Wordsize_32.wordsize in *;
    simpl in *; lia.
Qed.

Lemma eval_ptr_add_u8_uint : forall e le m a1 a2 b ofs idx ty1,
  (ty1 = tptr tuchar \/ exists n, ty1 = tarray tuchar n) ->
  0 <= idx <= Int.max_unsigned ->
  eval_expr ge e le m a1 (Vptr b (Ptrofs.repr ofs)) ->
  typeof a1 = ty1 ->
  eval_expr ge e le m a2 (Vint (Int.repr idx)) ->
  typeof a2 = tuint ->
  eval_expr ge e le m (Ebinop Oadd a1 a2 (tptr tuchar)) (Vptr b (Ptrofs.repr (ofs + idx))).
Proof.
  intros e le m a1 a2 b ofs idx ty1 Hty1 Hidx Ha1 Ht1 Ha2 Ht2.
  eapply eval_Ebinop; [exact Ha1 | exact Ha2 |].
  rewrite Ht1, Ht2.
  destruct Hty1 as [-> | [n ->]];
    [ change (sem_binary_operation ge Oadd (Vptr b (Ptrofs.repr ofs)) (tptr tuchar) (Vint (Int.repr idx)) tuint m)
        with (Some (Vptr b (Ptrofs.add (Ptrofs.repr ofs) (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.repr (Int.unsigned (Int.repr idx)))))))
    | change (sem_binary_operation ge Oadd (Vptr b (Ptrofs.repr ofs)) (tarray tuchar n) (Vint (Int.repr idx)) tuint m)
        with (Some (Vptr b (Ptrofs.add (Ptrofs.repr ofs) (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.repr (Int.unsigned (Int.repr idx))))))) ];
    f_equal; f_equal;
    rewrite ptrofs_mul_repr_z, Z.mul_1_l;
    rewrite Int.unsigned_repr by exact Hidx;
    apply ptrofs_add_repr_z.
Qed.

Lemma eval_ptr_add_u64_u32 : forall e le m a1 a2 b ofs idx ty1 ty2,
  (ty1 = tptr tulong \/ exists n, ty1 = tarray tulong n) ->
  (ty2 = tuint \/ ty2 = tint) ->
  0 <= idx <= Int.max_signed ->
  eval_expr ge e le m a1 (Vptr b (Ptrofs.repr ofs)) ->
  typeof a1 = ty1 ->
  eval_expr ge e le m a2 (Vint (Int.repr idx)) ->
  typeof a2 = ty2 ->
  eval_expr ge e le m (Ebinop Oadd a1 a2 (tptr tulong)) (Vptr b (Ptrofs.repr (ofs + 8 * idx))).
Proof.
  intros e le m a1 a2 b ofs idx ty1 ty2 Hty1 Hty2 Hidx Ha1 Ht1 Ha2 Ht2.
  eapply eval_Ebinop; [exact Ha1 | exact Ha2 |].
  rewrite Ht1, Ht2.
  destruct Hty1 as [-> | [n ->]]; destruct Hty2 as [-> | ->];
    [ change (sem_binary_operation ge Oadd (Vptr b (Ptrofs.repr ofs)) (tptr tulong) (Vint (Int.repr idx)) tuint m)
        with (Some (Vptr b (Ptrofs.add (Ptrofs.repr ofs) (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned (Int.repr idx)))))))
    | change (sem_binary_operation ge Oadd (Vptr b (Ptrofs.repr ofs)) (tptr tulong) (Vint (Int.repr idx)) tint m)
        with (Some (Vptr b (Ptrofs.add (Ptrofs.repr ofs) (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.signed (Int.repr idx)))))))
    | change (sem_binary_operation ge Oadd (Vptr b (Ptrofs.repr ofs)) (tarray tulong n) (Vint (Int.repr idx)) tuint m)
        with (Some (Vptr b (Ptrofs.add (Ptrofs.repr ofs) (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned (Int.repr idx)))))))
    | change (sem_binary_operation ge Oadd (Vptr b (Ptrofs.repr ofs)) (tarray tulong n) (Vint (Int.repr idx)) tint m)
        with (Some (Vptr b (Ptrofs.add (Ptrofs.repr ofs) (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.signed (Int.repr idx))))))) ];
    f_equal; f_equal;
    rewrite ?Int.unsigned_repr, ?Int.signed_repr;
    try (rewrite ptrofs_mul_repr_z; apply ptrofs_add_repr_z);
    unfold Int.max_unsigned, Int.min_signed, Int.max_signed, Int.modulus, Int.half_modulus, Int.wordsize, Wordsize_32.wordsize in *;
    simpl in *; lia.
Qed.

Lemma eval_deref_load_u8 : forall e le m a b ofs v,
  eval_expr ge e le m a (Vptr b (Ptrofs.repr ofs)) ->
  0 <= ofs <= Ptrofs.max_unsigned ->
  Mem.load Mint8unsigned m b ofs = Some (Vint v) ->
  eval_expr ge e le m (Ederef a tuchar) (Vint v).
Proof.
  intros e le m a b ofs v Ha Hofs Hld.
  eapply eval_Elvalue; [apply eval_Ederef; exact Ha |].
  eapply deref_loc_value; [reflexivity |].
  unfold Mem.loadv. rewrite Ptrofs.unsigned_repr by exact Hofs. exact Hld.
Qed.

Lemma eval_deref_load_u64 : forall e le m a b ofs v,
  eval_expr ge e le m a (Vptr b (Ptrofs.repr ofs)) ->
  0 <= ofs <= Ptrofs.max_unsigned ->
  Mem.load Mint64 m b ofs = Some (Vlong v) ->
  eval_expr ge e le m (Ederef a tulong) (Vlong v).
Proof.
  intros e le m a b ofs v Ha Hofs Hld.
  eapply eval_Elvalue; [apply eval_Ederef; exact Ha |].
  eapply deref_loc_value; [reflexivity |].
  unfold Mem.loadv. rewrite Ptrofs.unsigned_repr by exact Hofs. exact Hld.
Qed.

Lemma eval_cast_u8_to_u64 : forall e le m a b,
  eval_expr ge e le m a (Vint (Int.repr (Byte.unsigned b))) ->
  typeof a = tuchar ->
  eval_expr ge e le m (Ecast a tulong) (Vlong (byte_to_i64 b)).
Proof.
  intros e le m a b Ha Ht.
  eapply eval_Ecast; [exact Ha |].
  rewrite Ht. unfold sem_cast; simpl.
  f_equal. f_equal. unfold byte_to_i64.
  rewrite Int.unsigned_repr; [reflexivity |].
  pose proof (Byte.unsigned_range b) as [Hlo Hhi].
  change Byte.modulus with 256 in Hhi.
  change Int.max_unsigned with 4294967295. lia.
Qed.

Lemma eval_cast_u32_to_u64 : forall e le m a n,
  eval_expr ge e le m a (Vint n) ->
  typeof a = tuint ->
  eval_expr ge e le m (Ecast a tulong) (Vlong (Int64.repr (Int.unsigned n))).
Proof.
  intros e le m a n Ha Ht.
  eapply eval_Ecast; [exact Ha |].
  rewrite Ht. unfold sem_cast; simpl. reflexivity.
Qed.

Lemma eval_cast_u64_to_u8 : forall e le m a x,
  eval_expr ge e le m a (Vlong x) ->
  typeof a = tulong ->
  eval_expr ge e le m (Ecast a tuchar) (Vint (Int.zero_ext 8 (Int.repr (Int64.unsigned x)))).
Proof.
  intros e le m a x Ha Ht.
  eapply eval_Ecast; [exact Ha |].
  rewrite Ht. unfold sem_cast; simpl. reflexivity.
Qed.

Lemma int_zero_ext_8_byte : forall x,
  Byte.repr (Int.unsigned (Int.zero_ext 8 (Int.repr (Int64.unsigned x)))) = i64_to_byte x.
Proof.
  intros x. unfold i64_to_byte.
  rewrite Int.zero_ext_and by lia.
  change (two_p 8 - 1) with 255.
  unfold Int.and.
  rewrite (Int.unsigned_repr 255) by (change Int.max_unsigned with 4294967295; lia).
  rewrite Int.unsigned_repr.
  - apply Byte.eqm_samerepr. unfold Byte.eqm.
    rewrite Z.land_ones with (n := 8) by lia.
    change (2 ^ 8) with Byte.modulus.
    rewrite Int.unsigned_repr_eq.
    eapply Zbits.eqmod_trans; [apply Zbits.eqmod_sym, Zbits.eqmod_mod; change Byte.modulus with 256; lia |].
    eapply Zbits.eqmod_divides;
      [apply Zbits.eqmod_sym, Zbits.eqmod_mod; change Int.modulus with 4294967296; lia |
       exists (2 ^ 24); reflexivity].
  - change Int.max_unsigned with 4294967295.
    assert (H : 0 <= Z.land (Int.unsigned (Int.repr (Int64.unsigned x))) 255 <= 255).
    { rewrite Z.land_ones with (n := 8) by lia.
      pose proof (Z.mod_pos_bound (Int.unsigned (Int.repr (Int64.unsigned x))) (2 ^ 8) ltac:(lia)).
      change (2 ^ 8) with 256 in *. lia. }
    lia.
Qed.

Lemma eval_u64_shl : forall e le m a1 a2 x s ty2,
  (ty2 = tuint \/ ty2 = tint) ->
  0 <= s < 64 ->
  eval_expr ge e le m a1 (Vlong x) ->
  typeof a1 = tulong ->
  eval_expr ge e le m a2 (Vint (Int.repr s)) ->
  typeof a2 = ty2 ->
  eval_expr ge e le m (Ebinop Oshl a1 a2 tulong) (Vlong (Int64.shl x (Int64.repr s))).
Proof.
  intros e le m a1 a2 x s ty2 Hty2 Hs Ha1 Ht1 Ha2 Ht2.
  eapply eval_Ebinop; [exact Ha1 | exact Ha2 |].
  rewrite Ht1, Ht2.
  destruct Hty2 as [-> | ->];
    unfold sem_binary_operation, sem_shl, sem_shift; simpl;
    unfold Int.ltu;
    rewrite (Int.unsigned_repr s) by (change Int.max_unsigned with 4294967295; lia);
    change (Int.unsigned Int64.iwordsize') with 64;
    (destruct (zlt s 64); [reflexivity | lia]).
Qed.

Lemma eval_u64_shr : forall e le m a1 a2 x s ty2,
  (ty2 = tuint \/ ty2 = tint) ->
  0 <= s < 64 ->
  eval_expr ge e le m a1 (Vlong x) ->
  typeof a1 = tulong ->
  eval_expr ge e le m a2 (Vint (Int.repr s)) ->
  typeof a2 = ty2 ->
  eval_expr ge e le m (Ebinop Oshr a1 a2 tulong) (Vlong (Int64.shru x (Int64.repr s))).
Proof.
  intros e le m a1 a2 x s ty2 Hty2 Hs Ha1 Ht1 Ha2 Ht2.
  eapply eval_Ebinop; [exact Ha1 | exact Ha2 |].
  rewrite Ht1, Ht2.
  destruct Hty2 as [-> | ->];
    unfold sem_binary_operation, sem_shr, sem_shift; simpl;
    unfold Int.ltu;
    rewrite (Int.unsigned_repr s) by (change Int.max_unsigned with 4294967295; lia);
    change (Int.unsigned Int64.iwordsize') with 64;
    (destruct (zlt s 64); [reflexivity | lia]).
Qed.

Lemma eval_u64_binop : forall e le m op a1 a2 x y,
  eval_expr ge e le m a1 (Vlong x) ->
  typeof a1 = tulong ->
  eval_expr ge e le m a2 (Vlong y) ->
  typeof a2 = tulong ->
  match op with
  | Oadd => eval_expr ge e le m (Ebinop op a1 a2 tulong) (Vlong (Int64.add x y))
  | Oor  => eval_expr ge e le m (Ebinop op a1 a2 tulong) (Vlong (Int64.or x y))
  | Oand => eval_expr ge e le m (Ebinop op a1 a2 tulong) (Vlong (Int64.and x y))
  | Oxor => eval_expr ge e le m (Ebinop op a1 a2 tulong) (Vlong (Int64.xor x y))
  | _ => True
  end.
Proof.
  intros e le m op a1 a2 x y Ha1 Ht1 Ha2 Ht2.
  destruct op; try exact I;
    (eapply eval_Ebinop; [exact Ha1 | exact Ha2 | rewrite Ht1, Ht2; reflexivity]).
Qed.

Lemma eval_u64_not : forall e le m a x,
  eval_expr ge e le m a (Vlong x) ->
  typeof a = tulong ->
  eval_expr ge e le m (Eunop Onotint a tulong) (Vlong (Int64.not x)).
Proof.
  intros e le m a x Ha Ht.
  eapply eval_Eunop; [exact Ha | rewrite Ht; reflexivity].
Qed.

Lemma eval_ror64_expr : forall e le m a1 a2 a_r x r,
  1 <= r <= 63 ->
  eval_expr ge e le m a1 (Vlong x) -> typeof a1 = tulong ->
  eval_expr ge e le m a2 (Vlong x) -> typeof a2 = tulong ->
  eval_expr ge e le m a_r (Vint (Int.repr r)) -> typeof a_r = tuint ->
  eval_expr ge e le m
    (Ebinop Oor
      (Ebinop Oshr a1 a_r tulong)
      (Ebinop Oshl a2 (Ebinop Osub (Econst_int (Int.repr 64) tuint) a_r tuint) tulong)
      tulong)
    (Vlong (ror64 x r)).
Proof.
  intros e le m a1 a2 a_r x r Hr Ha1 Ht1 Ha2 Ht2 Har Htr.
  unfold ror64.
  replace (Z.eqb r 0) with false by (symmetry; apply Z.eqb_neq; lia).
  apply (eval_u64_binop e le m Oor); [| reflexivity | | reflexivity].
  - eapply eval_u64_shr; [left; reflexivity | lia | exact Ha1 | exact Ht1 | exact Har | exact Htr].
  - eapply eval_u64_shl; [left; reflexivity | lia | exact Ha2 | exact Ht2 | | reflexivity].
    eapply eval_Ebinop; [apply eval_Econst_int | exact Har |].
    simpl typeof. rewrite Htr.
    change (sem_binary_operation ge Osub (Vint (Int.repr 64)) tuint (Vint (Int.repr r)) tuint m)
      with (Some (Vint (Int.sub (Int.repr 64) (Int.repr r)))).
    rewrite int_sub_repr_z. reflexivity.
Qed.

Lemma eval_rol64_expr : forall e le m a1 a2 a_r x r,
  1 <= r <= 63 ->
  eval_expr ge e le m a1 (Vlong x) -> typeof a1 = tulong ->
  eval_expr ge e le m a2 (Vlong x) -> typeof a2 = tulong ->
  eval_expr ge e le m a_r (Vint (Int.repr r)) -> typeof a_r = tuint ->
  eval_expr ge e le m
    (Ebinop Oor
      (Ebinop Oshl a1 a_r tulong)
      (Ebinop Oshr a2 (Ebinop Osub (Econst_int (Int.repr 64) tuint) a_r tuint) tulong)
      tulong)
    (Vlong (rol64 x r)).
Proof.
  intros e le m a1 a2 a_r x r Hr Ha1 Ht1 Ha2 Ht2 Har Htr.
  unfold rol64.
  replace (Z.eqb r 0) with false by (symmetry; apply Z.eqb_neq; lia).
  apply (eval_u64_binop e le m Oor); [| reflexivity | | reflexivity].
  - eapply eval_u64_shl; [left; reflexivity | lia | exact Ha1 | exact Ht1 | exact Har | exact Htr].
  - eapply eval_u64_shr; [left; reflexivity | lia | exact Ha2 | exact Ht2 | | reflexivity].
    eapply eval_Ebinop; [apply eval_Econst_int | exact Har |].
    simpl typeof. rewrite Htr.
    change (sem_binary_operation ge Osub (Vint (Int.repr 64)) tuint (Vint (Int.repr r)) tuint m)
      with (Some (Vint (Int.sub (Int.repr 64) (Int.repr r)))).
    rewrite int_sub_repr_z. reflexivity.
Qed.

Lemma eval_u32_add : forall e le m a1 a2 x y ty2,
  (ty2 = tuint \/ ty2 = tint) ->
  0 <= x <= Int.max_unsigned ->
  0 <= y <= Int.max_signed ->
  eval_expr ge e le m a1 (Vint (Int.repr x)) -> typeof a1 = tuint ->
  eval_expr ge e le m a2 (Vint (Int.repr y)) -> typeof a2 = ty2 ->
  eval_expr ge e le m (Ebinop Oadd a1 a2 tuint) (Vint (Int.repr (x + y))).
Proof.
  intros e le m a1 a2 x y ty2 Hty2 Hx Hy Ha1 Ht1 Ha2 Ht2.
  eapply eval_Ebinop; [exact Ha1 | exact Ha2 |].
  rewrite Ht1, Ht2.
  destruct Hty2 as [-> | ->];
    [ change (sem_binary_operation ge Oadd (Vint (Int.repr x)) tuint (Vint (Int.repr y)) tuint m)
        with (Some (Vint (Int.add (Int.repr x) (Int.repr y))))
    | change (sem_binary_operation ge Oadd (Vint (Int.repr x)) tuint (Vint (Int.repr y)) tint m)
        with (Some (Vint (Int.add (Int.repr x) (Int.repr y)))) ];
    rewrite int_add_repr_z; reflexivity.
Qed.

Lemma eval_u32_sub : forall e le m a1 a2 x y,
  0 <= y <= x -> x <= Int.max_unsigned ->
  eval_expr ge e le m a1 (Vint (Int.repr x)) -> typeof a1 = tuint ->
  eval_expr ge e le m a2 (Vint (Int.repr y)) -> typeof a2 = tuint ->
  eval_expr ge e le m (Ebinop Osub a1 a2 tuint) (Vint (Int.repr (x - y))).
Proof.
  intros e le m a1 a2 x y Hxy Hx Ha1 Ht1 Ha2 Ht2.
  eapply eval_Ebinop; [exact Ha1 | exact Ha2 |].
  rewrite Ht1, Ht2.
  change (sem_binary_operation ge Osub (Vint (Int.repr x)) tuint (Vint (Int.repr y)) tuint m)
    with (Some (Vint (Int.sub (Int.repr x) (Int.repr y)))).
  rewrite int_sub_repr_z. reflexivity.
Qed.

Lemma eval_u32_mul : forall e le m a1 a2 x y,
  0 <= x <= Int.max_unsigned ->
  0 <= y <= Int.max_unsigned ->
  eval_expr ge e le m a1 (Vint (Int.repr x)) -> typeof a1 = tuint ->
  eval_expr ge e le m a2 (Vint (Int.repr y)) -> typeof a2 = tuint ->
  eval_expr ge e le m (Ebinop Omul a1 a2 tuint) (Vint (Int.repr (x * y))).
Proof.
  intros e le m a1 a2 x y Hx Hy Ha1 Ht1 Ha2 Ht2.
  eapply eval_Ebinop; [exact Ha1 | exact Ha2 |].
  rewrite Ht1, Ht2.
  change (sem_binary_operation ge Omul (Vint (Int.repr x)) tuint (Vint (Int.repr y)) tuint m)
    with (Some (Vint (Int.mul (Int.repr x) (Int.repr y)))).
  rewrite int_mul_repr_z. reflexivity.
Qed.

Lemma eval_u32_cmp : forall e le m op a1 a2 x y,
  0 <= x <= Int.max_unsigned ->
  0 <= y <= Int.max_unsigned ->
  eval_expr ge e le m a1 (Vint (Int.repr x)) -> typeof a1 = tuint ->
  eval_expr ge e le m a2 (Vint (Int.repr y)) -> typeof a2 = tuint ->
  let b := match op with
           | Olt => Z.ltb x y
           | Ole => Z.leb x y
           | Ogt => Z.ltb y x
           | Oge => Z.leb y x
           | Oeq => Z.eqb x y
           | _ => false
           end in
  (op = Olt \/ op = Ole \/ op = Ogt \/ op = Oge \/ op = Oeq) ->
  eval_expr ge e le m (Ebinop op a1 a2 tint) (Val.of_bool b).
Proof.
  intros e le m op a1 a2 x y Hx Hy Ha1 Ht1 Ha2 Ht2 b Hop.
  destruct Hop as [->|[->|[->|[->| ->]]]];
    eapply eval_Ebinop; try exact Ha1; try exact Ha2;
    rewrite Ht1, Ht2.
  - change (sem_binary_operation ge Olt (Vint (Int.repr x)) tuint (Vint (Int.repr y)) tuint m)
      with (Some (Val.of_bool (Int.ltu (Int.repr x) (Int.repr y)))).
    f_equal. f_equal. unfold b, Int.ltu.
    rewrite !Int.unsigned_repr by assumption.
    destruct (zlt x y); [rewrite (proj2 (Z.ltb_lt x y) l); reflexivity | rewrite (proj2 (Z.ltb_ge x y) ltac:(lia)); reflexivity].
  - change (sem_binary_operation ge Ole (Vint (Int.repr x)) tuint (Vint (Int.repr y)) tuint m)
      with (Some (Val.of_bool (negb (Int.ltu (Int.repr y) (Int.repr x))))).
    f_equal. f_equal. unfold b, Int.ltu.
    rewrite !Int.unsigned_repr by assumption.
    destruct (zlt y x); [simpl; rewrite (proj2 (Z.leb_gt x y) l); reflexivity | simpl; rewrite (proj2 (Z.leb_le x y) ltac:(lia)); reflexivity].
  - change (sem_binary_operation ge Ogt (Vint (Int.repr x)) tuint (Vint (Int.repr y)) tuint m)
      with (Some (Val.of_bool (Int.ltu (Int.repr y) (Int.repr x)))).
    f_equal. f_equal. unfold b, Int.ltu.
    rewrite !Int.unsigned_repr by assumption.
    destruct (zlt y x); [rewrite (proj2 (Z.ltb_lt y x) l); reflexivity | rewrite (proj2 (Z.ltb_ge y x) ltac:(lia)); reflexivity].
  - change (sem_binary_operation ge Oge (Vint (Int.repr x)) tuint (Vint (Int.repr y)) tuint m)
      with (Some (Val.of_bool (negb (Int.ltu (Int.repr x) (Int.repr y))))).
    f_equal. f_equal. unfold b, Int.ltu.
    rewrite !Int.unsigned_repr by assumption.
    destruct (zlt x y); [simpl; rewrite (proj2 (Z.leb_gt y x) l); reflexivity | simpl; rewrite (proj2 (Z.leb_le y x) ltac:(lia)); reflexivity].
  - change (sem_binary_operation ge Oeq (Vint (Int.repr x)) tuint (Vint (Int.repr y)) tuint m)
      with (Some (Val.of_bool (Int.eq (Int.repr x) (Int.repr y)))).
    f_equal. f_equal. unfold b, Int.eq.
    rewrite !Int.unsigned_repr by assumption.
    destruct (zeq x y); [subst; rewrite Z.eqb_refl; reflexivity | rewrite (proj2 (Z.eqb_neq x y) n); reflexivity].
Qed.

Lemma bool_val_of_bool : forall b m,
  bool_val (Val.of_bool b) tint m = Some b.
Proof.
  intros [] m; reflexivity.
Qed.

(* ---- Generic memcpy & memset call wrappers ---- *)
Lemma exec_call_memcpy : forall f e a_dst a_src a_sz le m bdst odst bsrc osrc sz bytes m',
  memcpy_spec ge ->
  e ! _memcpy = None ->
  eval_expr ge e le m a_dst (Vptr bdst (Ptrofs.repr odst)) ->
  (typeof a_dst = tptr tuchar \/ typeof a_dst = tptr tulong \/
   exists ty n, typeof a_dst = tarray ty n) ->
  eval_expr ge e le m a_src (Vptr bsrc (Ptrofs.repr osrc)) ->
  (typeof a_src = tptr tuchar \/ typeof a_src = tptr tulong \/
   exists ty n, typeof a_src = tarray ty n) ->
  ((eval_expr ge e le m a_sz (Vlong (Int64.repr sz)) /\ typeof a_sz = tulong) \/
   (eval_expr ge e le m a_sz (Vint (Int.repr sz)) /\ typeof a_sz = tuint /\ 0 <= sz <= Int.max_unsigned)) ->
  0 <= odst <= Ptrofs.max_unsigned ->
  0 <= osrc <= Ptrofs.max_unsigned ->
  0 <= sz <= Int64.max_unsigned ->
  range_disjoint bsrc osrc sz bdst odst sz ->
  Mem.loadbytes m bsrc osrc sz = Some bytes ->
  Mem.storebytes m bdst odst bytes = Some m' ->
  exec_stmt ge f e
    (Scall None
      (Evar _memcpy (Tfunction ((tptr tvoid) :: (tptr tvoid) :: tulong :: nil)
                      (tptr tvoid) cc_default))
      (a_dst :: a_src :: a_sz :: nil))
    le m le m'.
Proof.
  intros f e a_dst a_src a_sz le m bdst odst bsrc osrc sz bytes m'
         Hmc Henv Hdst Htd Hsrc Hts Hsz Hod Hos Hszr Hdisj Hlb Hsb.
  destruct find_funct_memcpy as [bmc [Hsym Hfun]].
  eapply exec_call_stmt_cc with
    (vf := Vptr bmc Ptrofs.zero)
    (vargs := Vptr bdst (Ptrofs.repr odst) :: Vptr bsrc (Ptrofs.repr osrc) :: Vlong (Int64.repr sz) :: nil)
    (vres := Vptr bdst (Ptrofs.repr odst)).
  - reflexivity.
  - eapply eval_var_global_fun; eauto.
  - econstructor; [exact Hdst | destruct Htd as [-> | [-> | [ty [n ->]]]]; reflexivity |].
    econstructor; [exact Hsrc | destruct Hts as [-> | [-> | [ty [n ->]]]]; reflexivity |].
    destruct Hsz as [[He Ht] | [He [Ht Hszu]]].
    + econstructor; [exact He | rewrite Ht; reflexivity | constructor].
    + econstructor; [exact He | rewrite Ht; unfold sem_cast; simpl; rewrite Int.unsigned_repr by exact Hszu; reflexivity | constructor].
  - exact Hfun.
  - reflexivity.
  - apply exec_ext_call_cc.
    apply Hmc with (bytes := bytes);
      rewrite ?Ptrofs.unsigned_repr by assumption; assumption.
Qed.

Lemma exec_call_memset : forall f e a_dst a_val a_sz le m bdst odst c sz m',
  memset_spec ge ->
  e ! _memset = None ->
  eval_expr ge e le m a_dst (Vptr bdst (Ptrofs.repr odst)) ->
  (typeof a_dst = tptr tuchar \/ typeof a_dst = tptr tulong \/
   exists ty n, typeof a_dst = tarray ty n) ->
  eval_expr ge e le m a_val (Vint c) ->
  typeof a_val = tint ->
  ((eval_expr ge e le m a_sz (Vlong (Int64.repr sz)) /\ typeof a_sz = tulong) \/
   (eval_expr ge e le m a_sz (Vint (Int.repr sz)) /\ typeof a_sz = tuint /\ 0 <= sz <= Int.max_unsigned)) ->
  0 <= odst <= Ptrofs.max_unsigned ->
  0 <= sz <= Int64.max_unsigned ->
  Mem.storebytes m bdst odst (List.repeat (Byte (Byte.repr (Int.unsigned c))) (Z.to_nat sz)) = Some m' ->
  exec_stmt ge f e
    (Scall None
      (Evar _memset (Tfunction ((tptr tvoid) :: tint :: tulong :: nil)
                      (tptr tvoid) cc_default))
      (a_dst :: a_val :: a_sz :: nil))
    le m le m'.
Proof.
  intros f e a_dst a_val a_sz le m bdst odst c sz m'
         Hms Henv Hdst Htd Hval Htv Hsz Hod Hszr Hsb.
  destruct find_funct_memset as [bms [Hsym Hfun]].
  eapply exec_call_stmt_cc with
    (vf := Vptr bms Ptrofs.zero)
    (vargs := Vptr bdst (Ptrofs.repr odst) :: Vint c :: Vlong (Int64.repr sz) :: nil)
    (vres := Vptr bdst (Ptrofs.repr odst)).
  - reflexivity.
  - eapply eval_var_global_fun; eauto.
  - econstructor; [exact Hdst | destruct Htd as [-> | [-> | [ty [n ->]]]]; reflexivity |].
    econstructor; [exact Hval | rewrite Htv; reflexivity |].
    destruct Hsz as [[He Ht] | [He [Ht Hszu]]].
    + econstructor; [exact He | rewrite Ht; reflexivity | constructor].
    + econstructor; [exact He | rewrite Ht; unfold sem_cast; simpl; rewrite Int.unsigned_repr by exact Hszu; reflexivity | constructor].
  - exact Hfun.
  - reflexivity.
  - apply exec_ext_call_cc.
    apply Hms; rewrite ?Ptrofs.unsigned_repr by assumption; assumption.
Qed.


(* ---- Additional Clight helpers for struct fields, stores, sizeof, and local vars ---- *)

Lemma eval_field_load_u32 : forall e le m id_p b ofs sid fld co delta v,
  le ! id_p = Some (Vptr b (Ptrofs.repr ofs)) ->
  (genv_cenv ge) ! sid = Some co ->
  field_offset ge fld (co_members co) = Errors.OK (delta, Full) ->
  0 <= ofs + delta <= Ptrofs.max_unsigned ->
  u32_at m b (ofs + delta) v ->
  eval_expr ge e le m
    (Efield (Ederef (Etempvar id_p (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fld tuint)
    (Vint v).
Proof.
  intros e le m id_p b ofs sid fld co delta v Hle Hco Hfo Hr Hld.
  eapply eval_Elvalue.
  - eapply eval_field_struct_lvalue;
      [apply eval_deref_struct, eval_Etempvar; exact Hle | reflexivity | exact Hco | exact Hfo].
  - eapply deref_loc_value; [reflexivity |].
    unfold Mem.loadv. rewrite Ptrofs.unsigned_repr by exact Hr. exact Hld.
Qed.

Lemma eval_field_load_u64 : forall e le m id_p b ofs sid fld co delta v,
  le ! id_p = Some (Vptr b (Ptrofs.repr ofs)) ->
  (genv_cenv ge) ! sid = Some co ->
  field_offset ge fld (co_members co) = Errors.OK (delta, Full) ->
  0 <= ofs + delta <= Ptrofs.max_unsigned ->
  u64_at m b (ofs + delta) v ->
  eval_expr ge e le m
    (Efield (Ederef (Etempvar id_p (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fld tulong)
    (Vlong v).
Proof.
  intros e le m id_p b ofs sid fld co delta v Hle Hco Hfo Hr Hld.
  eapply eval_Elvalue.
  - eapply eval_field_struct_lvalue;
      [apply eval_deref_struct, eval_Etempvar; exact Hle | reflexivity | exact Hco | exact Hfo].
  - eapply deref_loc_value; [reflexivity |].
    unfold Mem.loadv. rewrite Ptrofs.unsigned_repr by exact Hr. exact Hld.
Qed.

Lemma exec_assign_field_u32 : forall f e le m id_p b ofs sid fld co delta a v m',
  le ! id_p = Some (Vptr b (Ptrofs.repr ofs)) ->
  (genv_cenv ge) ! sid = Some co ->
  field_offset ge fld (co_members co) = Errors.OK (delta, Full) ->
  0 <= ofs + delta <= Ptrofs.max_unsigned ->
  eval_expr ge e le m a (Vint v) ->
  typeof a = tuint ->
  Mem.store Mint32 m b (ofs + delta) (Vint v) = Some m' ->
  exec_stmt ge f e
    (Sassign
      (Efield (Ederef (Etempvar id_p (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fld tuint)
      a)
    le m le m'.
Proof.
  intros f e le m id_p b ofs sid fld co delta a v m' Hle Hco Hfo Hr Ha Ht Hst.
  eapply exec_assign.
  - eapply eval_field_struct_lvalue;
      [apply eval_deref_struct, eval_Etempvar; exact Hle | reflexivity | exact Hco | exact Hfo].
  - exact Ha.
  - rewrite Ht. reflexivity.
  - eapply assign_loc_value; [reflexivity |].
    unfold Mem.storev. rewrite Ptrofs.unsigned_repr by exact Hr. exact Hst.
Qed.

Lemma exec_assign_field_u64 : forall f e le m id_p b ofs sid fld co delta a v m',
  le ! id_p = Some (Vptr b (Ptrofs.repr ofs)) ->
  (genv_cenv ge) ! sid = Some co ->
  field_offset ge fld (co_members co) = Errors.OK (delta, Full) ->
  0 <= ofs + delta <= Ptrofs.max_unsigned ->
  eval_expr ge e le m a (Vlong v) ->
  typeof a = tulong ->
  Mem.store Mint64 m b (ofs + delta) (Vlong v) = Some m' ->
  exec_stmt ge f e
    (Sassign
      (Efield (Ederef (Etempvar id_p (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fld tulong)
      a)
    le m le m'.
Proof.
  intros f e le m id_p b ofs sid fld co delta a v m' Hle Hco Hfo Hr Ha Ht Hst.
  eapply exec_assign.
  - eapply eval_field_struct_lvalue;
      [apply eval_deref_struct, eval_Etempvar; exact Hle | reflexivity | exact Hco | exact Hfo].
  - exact Ha.
  - rewrite Ht. reflexivity.
  - eapply assign_loc_value; [reflexivity |].
    unfold Mem.storev. rewrite Ptrofs.unsigned_repr by exact Hr. exact Hst.
Qed.

Lemma exec_assign_field_u64_from_u32 : forall f e le m id_p b ofs sid fld co delta a n m',
  le ! id_p = Some (Vptr b (Ptrofs.repr ofs)) ->
  (genv_cenv ge) ! sid = Some co ->
  field_offset ge fld (co_members co) = Errors.OK (delta, Full) ->
  0 <= ofs + delta <= Ptrofs.max_unsigned ->
  eval_expr ge e le m a (Vint n) ->
  typeof a = tuint ->
  Mem.store Mint64 m b (ofs + delta) (Vlong (Int64.repr (Int.unsigned n))) = Some m' ->
  exec_stmt ge f e
    (Sassign
      (Efield (Ederef (Etempvar id_p (tptr (Tstruct sid noattr))) (Tstruct sid noattr)) fld tulong)
      a)
    le m le m'.
Proof.
  intros f e le m id_p b ofs sid fld co delta a n m' Hle Hco Hfo Hr Ha Ht Hst.
  eapply exec_assign.
  - eapply eval_field_struct_lvalue;
      [apply eval_deref_struct, eval_Etempvar; exact Hle | reflexivity | exact Hco | exact Hfo].
  - exact Ha.
  - rewrite Ht. reflexivity.
  - eapply assign_loc_value; [reflexivity |].
    unfold Mem.storev. rewrite Ptrofs.unsigned_repr by exact Hr. exact Hst.
Qed.

Lemma exec_assign_deref_u8 : forall f e le m ap a b ofs v ty2 m',
  eval_expr ge e le m ap (Vptr b (Ptrofs.repr ofs)) ->
  0 <= ofs <= Ptrofs.max_unsigned ->
  eval_expr ge e le m a (Vint v) ->
  (ty2 = tuchar \/ ty2 = tuint) ->
  typeof a = ty2 ->
  Mem.store Mint8unsigned m b ofs (Vint (Int.zero_ext 8 v)) = Some m' ->
  exec_stmt ge f e (Sassign (Ederef ap tuchar) a) le m le m'.
Proof.
  intros f e le m ap a b ofs v ty2 m' Hap Hr Ha Hty2 Ht Hst.
  eapply exec_assign; [apply eval_Ederef; exact Hap | exact Ha | |].
  - rewrite Ht. destruct Hty2 as [-> | ->]; reflexivity.
  - eapply assign_loc_value; [reflexivity |].
    unfold Mem.storev. rewrite Ptrofs.unsigned_repr by exact Hr. exact Hst.
Qed.

Lemma exec_assign_deref_u64 : forall f e le m ap a b ofs v m',
  eval_expr ge e le m ap (Vptr b (Ptrofs.repr ofs)) ->
  0 <= ofs <= Ptrofs.max_unsigned ->
  eval_expr ge e le m a (Vlong v) ->
  typeof a = tulong ->
  Mem.store Mint64 m b ofs (Vlong v) = Some m' ->
  exec_stmt ge f e (Sassign (Ederef ap tulong) a) le m le m'.
Proof.
  intros f e le m ap a b ofs v m' Hap Hr Ha Ht Hst.
  eapply exec_assign; [apply eval_Ederef; exact Hap | exact Ha | rewrite Ht; reflexivity |].
  eapply assign_loc_value; [reflexivity |].
  unfold Mem.storev. rewrite Ptrofs.unsigned_repr by exact Hr. exact Hst.
Qed.

Lemma eval_sizeof_array_u64 : forall e le m n,
  0 <= n ->
  eval_expr ge e le m (Esizeof (tarray tulong n) tulong) (Vlong (Int64.repr (8 * n))).
Proof.
  intros e le m n Hn.
  replace (Vlong (Int64.repr (8 * n)))
    with (Vptrofs (Ptrofs.repr (sizeof ge (tarray tulong n)))).
  - apply eval_Esizeof.
  - unfold Vptrofs. change Archi.ptr64 with true.
    change (sizeof ge (tarray tulong n)) with (8 * Z.max 0 n).
    rewrite Z.max_r by lia.
    unfold Ptrofs.to_int64.
    f_equal. apply Int64.eqm_samerepr.
    change Int64.eqm with Ptrofs.eqm.
    apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Lemma list_disjoint_ident_b_sound : forall l1 l2,
  forallb (fun x => negb (ident_in_b x l2)) l1 = true ->
  list_disjoint l1 l2.
Proof.
  intros l1 l2 H x y Hx Hy.
  rewrite forallb_forall in H.
  specialize (H x Hx). apply negb_true_iff in H.
  apply ident_in_b_false in H. intro Heq. subst. contradiction.
Qed.

Lemma alloc_1var : forall m id ty m1 b1,
  Mem.alloc m 0 (sizeof ge ty) = (m1, b1) ->
  alloc_variables ge empty_env m ((id, ty) :: nil) (PTree.set id (b1, ty) empty_env) m1.
Proof.
  intros m id ty m1 b1 Hall.
  econstructor; [exact Hall | constructor].
Qed.

Lemma ptree_elements_singleton : forall (A : Type) id (v : A),
  PTree.elements (PTree.set id v (PTree.empty A)) = [(id, v)].
Proof.
  intros A id v.
  destruct (PTree.elements (PTree.set id v (PTree.empty A))) as [|[k1 v1] [|[k2 v2] rest]] eqn:E.
  - exfalso. pose proof (PTree.elements_correct (PTree.set id v (PTree.empty A)) id (PTree.gss id v (PTree.empty A))) as Hin.
    rewrite E in Hin. exact Hin.
  - assert (H1 : (PTree.set id v (PTree.empty A)) ! k1 = Some v1).
    { apply PTree.elements_complete. rewrite E. left; reflexivity. }
    destruct (Pos.eq_dec k1 id) as [-> | Hne].
    + rewrite PTree.gss in H1. inversion H1; subst. reflexivity.
    + rewrite PTree.gso, PTree.gempty in H1 by exact Hne. discriminate.
  - exfalso.
    assert (H1 : (PTree.set id v (PTree.empty A)) ! k1 = Some v1)
      by (apply PTree.elements_complete; rewrite E; left; reflexivity).
    assert (H2 : (PTree.set id v (PTree.empty A)) ! k2 = Some v2)
      by (apply PTree.elements_complete; rewrite E; right; left; reflexivity).
    assert (Hk1 : k1 = id).
    { destruct (Pos.eq_dec k1 id); auto. rewrite PTree.gso, PTree.gempty in H1 by auto. discriminate. }
    assert (Hk2 : k2 = id).
    { destruct (Pos.eq_dec k2 id); auto. rewrite PTree.gso, PTree.gempty in H2 by auto. discriminate. }
    pose proof (PTree.elements_keys_norepet (PTree.set id v (PTree.empty A))) as Hnr.
    rewrite E in Hnr. simpl in Hnr. inversion Hnr; subst. apply H3. left; reflexivity.
Qed.

Lemma free_1var : forall m id b ty m',
  Mem.free m b 0 (sizeof ge ty) = Some m' ->
  Mem.free_list m (blocks_of_env ge (PTree.set id (b, ty) empty_env)) = Some m'.
Proof.
  intros m id b ty m' Hfr.
  unfold blocks_of_env. rewrite ptree_elements_singleton.
  cbn [map block_of_binding Mem.free_list].
  rewrite Hfr. reflexivity.
Qed.

Lemma alloc_writable : forall m sz m1 b1,
  Mem.alloc m 0 sz = (m1, b1) ->
  writable_region m1 b1 0 sz.
Proof.
  intros m sz m1 b1 Hall p Hp.
  apply Mem.perm_implies with (p1 := Freeable); [| constructor].
  eapply Mem.perm_alloc_2; eauto.
Qed.

Lemma alloc_freeable : forall m sz m1 b1,
  Mem.alloc m 0 sz = (m1, b1) ->
  Mem.range_perm m1 b1 0 sz Cur Freeable.
Proof.
  intros m sz m1 b1 Hall p Hp.
  eapply Mem.perm_alloc_2; eauto.
Qed.

Lemma mem_frame_free_exists : forall P m1 m2 b sz,
  mem_frame P m1 m2 ->
  Mem.valid_block m1 b ->
  Mem.range_perm m1 b 0 sz Cur Freeable ->
  exists m3, Mem.free m2 b 0 sz = Some m3.
Proof.
  intros P m1 m2 b sz [_ [_ Hp]] Hv Hfr.
  destruct (Mem.range_perm_free m2 b 0 sz) as [m3 Hm3].
  - intros p Hr. rewrite Hp by exact Hv. apply Hfr; exact Hr.
  - exists m3; exact Hm3.
Qed.

(* Convenient shorthand for non-aliasing with both read-only globals *)
Definition disjoint_from_globals (b : block) : Prop :=
  (forall bH0, Genv.find_symbol ge _SHA512_H0 = Some bH0 -> b <> bH0) /\
  (forall bK,  Genv.find_symbol ge _SHA512_K  = Some bK  -> b <> bK).

Lemma mem_frame_preserves_globals_outside : forall m m' b ofs sz,
  mem_frame (outside_range b ofs sz) m m' ->
  disjoint_from_globals b ->
  hash_globals_valid m ->
  hash_globals_valid m'.
Proof.
  intros m m' b ofs sz Hf [HH0 HK] Hg.
  eapply mem_frame_hash_globals_valid; [exact Hf | | | exact Hg].
  - intros bg Hsg p _. left. symmetry. exact (HH0 bg Hsg).
  - intros bg Hsg p _. left. symmetry. exact (HK bg Hsg).
Qed.

Lemma byte_unsigned_zero_ext_8 : forall b,
  Int.zero_ext 8 (Int.repr (Byte.unsigned b)) = Int.repr (Byte.unsigned b).
Proof.
  intros b.
  pose proof (Byte.unsigned_range b) as [Hlo Hhi].
  change Byte.modulus with 256 in Hhi.
  apply Int.same_bits_eq; intros k Hk.
  rewrite Int.bits_zero_ext by (change Int.zwordsize with 32 in Hk; lia).
  rewrite Int.testbit_repr by exact Hk.
  destruct (zlt k 8); [reflexivity |].
  change Int.zwordsize with 32 in Hk.
  symmetry. destruct (Z.eq_dec (Byte.unsigned b) 0) as [Hz | Hnz].
  - rewrite Hz. apply Z.bits_0.
  - apply Z.bits_above_log2; [lia |].
    assert (Z.log2 (Byte.unsigned b) < 8)
      by (apply Z.log2_lt_pow2; [lia | change (2^8) with 256; lia]).
    lia.
Qed.

(* ---- Additional bitwise/shift/mod/cast/while/local-var helpers ---- *)

Lemma eval_u32_and : forall e le m a1 a2 x y,
  0 <= x <= Int.max_unsigned ->
  0 <= y <= Int.max_unsigned ->
  eval_expr ge e le m a1 (Vint (Int.repr x)) ->
  typeof a1 = tuint ->
  eval_expr ge e le m a2 (Vint (Int.repr y)) ->
  typeof a2 = tuint ->
  eval_expr ge e le m (Ebinop Oand a1 a2 tuint) (Vint (Int.and (Int.repr x) (Int.repr y))).
Proof.
  intros e le m a1 a2 x y Hx Hy H1 Ht1 H2 Ht2.
  eapply eval_Ebinop; [exact H1 | exact H2 |].
  rewrite Ht1, Ht2. reflexivity.
Qed.

Lemma eval_u32_and_z : forall e le m a1 a2 x y,
  0 <= x <= Int.max_unsigned ->
  0 <= y <= Int.max_unsigned ->
  eval_expr ge e le m a1 (Vint (Int.repr x)) ->
  typeof a1 = tuint ->
  eval_expr ge e le m a2 (Vint (Int.repr y)) ->
  typeof a2 = tuint ->
  eval_expr ge e le m (Ebinop Oand a1 a2 tuint) (Vint (Int.repr (Z.land x y))).
Proof.
  intros e le m a1 a2 x y Hx Hy H1 Ht1 H2 Ht2.
  replace (Int.repr (Z.land x y)) with (Int.and (Int.repr x) (Int.repr y)).
  - eapply eval_u32_and; eauto.
  - unfold Int.and. rewrite !Int.unsigned_repr by assumption. reflexivity.
Qed.

Lemma eval_u32_shr_z : forall e le m a1 a2 x s,
  0 <= x <= Int.max_unsigned ->
  0 <= s < 32 ->
  eval_expr ge e le m a1 (Vint (Int.repr x)) ->
  typeof a1 = tuint ->
  eval_expr ge e le m a2 (Vint (Int.repr s)) ->
  typeof a2 = tuint ->
  eval_expr ge e le m (Ebinop Oshr a1 a2 tuint) (Vint (Int.repr (Z.shiftr x s))).
Proof.
  intros e le m a1 a2 x s Hx Hs H1 Ht1 H2 Ht2.
  eapply eval_Ebinop; [exact H1 | exact H2 |].
  rewrite Ht1, Ht2.
  change (sem_binary_operation ge Oshr (Vint (Int.repr x)) tuint (Vint (Int.repr s)) tuint m)
    with (if Int.ltu (Int.repr s) Int.iwordsize
          then Some (Vint (Int.shru (Int.repr x) (Int.repr s)))
          else None).
  unfold Int.ltu.
  rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295 in *; lia).
  change (Int.unsigned Int.iwordsize) with 32.
  rewrite zlt_true by lia.
  f_equal; f_equal. unfold Int.shru.
  rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295 in *; lia).
  reflexivity.
Qed.

Lemma eval_u32_shl_z : forall e le m a1 a2 x s,
  0 <= x <= Int.max_unsigned ->
  0 <= s < 32 ->
  eval_expr ge e le m a1 (Vint (Int.repr x)) ->
  typeof a1 = tuint ->
  eval_expr ge e le m a2 (Vint (Int.repr s)) ->
  typeof a2 = tuint ->
  eval_expr ge e le m (Ebinop Oshl a1 a2 tuint) (Vint (Int.repr (Z.shiftl x s))).
Proof.
  intros e le m a1 a2 x s Hx Hs H1 Ht1 H2 Ht2.
  eapply eval_Ebinop; [exact H1 | exact H2 |].
  rewrite Ht1, Ht2.
  change (sem_binary_operation ge Oshl (Vint (Int.repr x)) tuint (Vint (Int.repr s)) tuint m)
    with (if Int.ltu (Int.repr s) Int.iwordsize
          then Some (Vint (Int.shl (Int.repr x) (Int.repr s)))
          else None).
  unfold Int.ltu.
  rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295 in *; lia).
  change (Int.unsigned Int.iwordsize) with 32.
  rewrite zlt_true by lia.
  f_equal; f_equal. unfold Int.shl.
  rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295 in *; lia).
  reflexivity.
Qed.

Lemma eval_u32_mod_z : forall e le m a1 a2 x y,
  0 <= x <= Int.max_unsigned ->
  0 < y <= Int.max_unsigned ->
  eval_expr ge e le m a1 (Vint (Int.repr x)) ->
  typeof a1 = tuint ->
  eval_expr ge e le m a2 (Vint (Int.repr y)) ->
  typeof a2 = tuint ->
  eval_expr ge e le m (Ebinop Omod a1 a2 tuint) (Vint (Int.repr (x mod y))).
Proof.
  intros e le m a1 a2 x y Hx Hy H1 Ht1 H2 Ht2.
  eapply eval_Ebinop; [exact H1 | exact H2 |].
  rewrite Ht1, Ht2.
  change (sem_binary_operation ge Omod (Vint (Int.repr x)) tuint (Vint (Int.repr y)) tuint m)
    with (if Int.eq (Int.repr y) Int.zero
          then None
          else Some (Vint (Int.modu (Int.repr x) (Int.repr y)))).
  unfold Int.eq.
  rewrite Int.unsigned_repr by lia.
  change (Int.unsigned Int.zero) with 0.
  rewrite zeq_false by lia.
  f_equal; f_equal. unfold Int.modu.
  rewrite !Int.unsigned_repr by lia. reflexivity.
Qed.

Lemma eval_u8_and_u32 : forall e le m a1 a2 (b : byte) y,
  0 <= y <= Int.max_unsigned ->
  eval_expr ge e le m a1 (Vint (Int.repr (Byte.unsigned b))) ->
  typeof a1 = tuchar ->
  eval_expr ge e le m a2 (Vint (Int.repr y)) ->
  typeof a2 = tuint ->
  eval_expr ge e le m (Ebinop Oand a1 a2 tuint) (Vint (Int.repr (Z.land (Byte.unsigned b) y))).
Proof.
  intros e le m a1 a2 b y Hy H1 Ht1 H2 Ht2.
  pose proof (Byte.unsigned_range b) as Hb. change Byte.modulus with 256 in Hb.
  eapply eval_Ebinop; [exact H1 | exact H2 |].
  rewrite Ht1, Ht2.
  change (sem_binary_operation ge Oand (Vint (Int.repr (Byte.unsigned b))) tuchar (Vint (Int.repr y)) tuint m)
    with (Some (Vint (Int.and (Int.repr (Byte.unsigned b)) (Int.repr y)))).
  f_equal; f_equal. unfold Int.and.
  rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295 in *; lia).
  reflexivity.
Qed.

Lemma eval_u8_shl_u32_tint : forall e le m a1 a2 (b : byte) s,
  0 <= s < 23 ->
  eval_expr ge e le m a1 (Vint (Int.repr (Byte.unsigned b))) ->
  typeof a1 = tuchar ->
  eval_expr ge e le m a2 (Vint (Int.repr s)) ->
  typeof a2 = tuint ->
  eval_expr ge e le m (Ebinop Oshl a1 a2 tint)
    (Vint (Int.repr (Z.shiftl (Byte.unsigned b) s))).
Proof.
  intros e le m a1 a2 b s Hs H1 Ht1 H2 Ht2.
  pose proof (Byte.unsigned_range b) as Hb. change Byte.modulus with 256 in Hb.
  eapply eval_Ebinop; [exact H1 | exact H2 |].
  rewrite Ht1, Ht2.
  change (sem_binary_operation ge Oshl (Vint (Int.repr (Byte.unsigned b))) tuchar (Vint (Int.repr s)) tuint m)
    with (if Int.ltu (Int.repr s) Int.iwordsize
          then Some (Vint (Int.shl (Int.repr (Byte.unsigned b)) (Int.repr s)))
          else None).
  unfold Int.ltu.
  rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295 in *; lia).
  change (Int.unsigned Int.iwordsize) with 32.
  rewrite zlt_true by lia.
  f_equal; f_equal. unfold Int.shl.
  rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295 in *; lia).
  reflexivity.
Qed.

Lemma eval_tint_xor_u32 : forall e le m a1 a2 x y,
  0 <= x <= Int.max_signed ->
  0 <= y <= Int.max_unsigned ->
  eval_expr ge e le m a1 (Vint (Int.repr x)) ->
  typeof a1 = tint ->
  eval_expr ge e le m a2 (Vint (Int.repr y)) ->
  typeof a2 = tuint ->
  eval_expr ge e le m (Ebinop Oxor a1 a2 tuint) (Vint (Int.repr (Z.lxor x y))).
Proof.
  intros e le m a1 a2 x y Hx Hy H1 Ht1 H2 Ht2.
  eapply eval_Ebinop; [exact H1 | exact H2 |].
  rewrite Ht1, Ht2.
  change (sem_binary_operation ge Oxor (Vint (Int.repr x)) tint (Vint (Int.repr y)) tuint m)
    with (Some (Vint (Int.xor (Int.repr x) (Int.repr y)))).
  f_equal; f_equal. unfold Int.xor.
  rewrite !Int.unsigned_repr by (change Int.max_signed with 2147483647 in *; change Int.max_unsigned with 4294967295 in *; lia).
  reflexivity.
Qed.

Lemma eval_cast_u32_to_u8 : forall e le m a x,
  eval_expr ge e le m a (Vint (Int.repr x)) ->
  typeof a = tuint ->
  eval_expr ge e le m (Ecast a tuchar) (Vint (Int.repr (Byte.unsigned (Byte.repr x)))).
Proof.
  intros e le m a x Ha Ht.
  eapply eval_Ecast; [exact Ha |].
  rewrite Ht.
  change (sem_cast (Vint (Int.repr x)) tuint tuchar m)
    with (Some (Vint (Int.zero_ext 8 (Int.repr x)))).
  f_equal; f_equal.
  apply Int.same_bits_eq; intros k Hk.
  rewrite Int.bits_zero_ext by (change Int.zwordsize with 32 in Hk; lia).
  rewrite !Int.testbit_repr by exact Hk.
  destruct (zlt k 8) as [Hlt | Hge].
  - rewrite <- Byte.testbit_repr with (i := k) by (change Byte.zwordsize with 8; lia).
    unfold Byte.testbit. reflexivity.
  - pose proof (Byte.unsigned_range (Byte.repr x)) as [Hlo Hhi].
    change Byte.modulus with 256 in Hhi.
    change Int.zwordsize with 32 in Hk.
    symmetry. destruct (Z.eq_dec (Byte.unsigned (Byte.repr x)) 0) as [Hz | Hnz].
    + rewrite Hz. apply Z.bits_0.
    + apply Z.bits_above_log2; [lia |].
      assert (Z.log2 (Byte.unsigned (Byte.repr x)) < 8)
        by (apply Z.log2_lt_pow2; [lia | change (2^8) with 256; lia]).
      lia.
Qed.

Lemma eval_cast_u8_to_u8 : forall e le m a (b : byte),
  eval_expr ge e le m a (Vint (Int.repr (Byte.unsigned b))) ->
  typeof a = tuchar ->
  eval_expr ge e le m (Ecast a tuchar) (Vint (Int.repr (Byte.unsigned b))).
Proof.
  intros e le m a b Ha Ht.
  eapply eval_Ecast; [exact Ha |].
  rewrite Ht.
  change (sem_cast (Vint (Int.repr (Byte.unsigned b))) tuchar tuchar m)
    with (Some (Vint (Int.zero_ext 8 (Int.repr (Byte.unsigned b))))).
  rewrite byte_unsigned_zero_ext_8. reflexivity.
Qed.

Lemma eval_cast_u32_to_u32 : forall e le m a v,
  eval_expr ge e le m a (Vint v) ->
  typeof a = tuint ->
  eval_expr ge e le m (Ecast a tuint) (Vint v).
Proof.
  intros e le m a v Ha Ht.
  eapply eval_Ecast; [exact Ha |].
  rewrite Ht. reflexivity.
Qed.

Lemma eval_cast_bool_to_tbool : forall e le m a b,
  eval_expr ge e le m a (Val.of_bool b) ->
  typeof a = tint ->
  eval_expr ge e le m (Ecast a tbool) (Val.of_bool b).
Proof.
  intros e le m a b Ha Ht.
  eapply eval_Ecast; [exact Ha |].
  rewrite Ht. destruct b; reflexivity.
Qed.

Lemma bool_val_u32_cond : forall x m,
  0 <= x <= Int.max_unsigned ->
  bool_val (Vint (Int.repr x)) tuint m = Some (negb (Z.eqb x 0)).
Proof.
  intros x m Hx.
  unfold bool_val. simpl. unfold Int.eq.
  rewrite Int.unsigned_repr by exact Hx.
  change (Int.unsigned Int.zero) with 0.
  destruct (zeq x 0) as [-> | Hne]; simpl.
  - reflexivity.
  - destruct (Z.eqb_spec x 0); [lia | reflexivity].
Qed.

Lemma exec_while_done : forall g f e cond body le m v1,
  eval_expr g e le m cond v1 ->
  bool_val v1 (typeof cond) m = Some false ->
  exec_stmt g f e (Swhile cond body) le m le m.
Proof.
  intros g f e cond body le m v1 Hc Hb.
  eapply exec_for_done; eauto.
Qed.

Lemma exec_while_iter : forall g f e cond body le m v1 le1 m1 le2 m2,
  eval_expr g e le m cond v1 ->
  bool_val v1 (typeof cond) m = Some true ->
  exec_stmt g f e body le m le1 m1 ->
  exec_stmt g f e (Swhile cond body) le1 m1 le2 m2 ->
  exec_stmt g f e (Swhile cond body) le m le2 m2.
Proof.
  intros g f e cond body le m v1 le1 m1 le2 m2 Hc Hb Hbody Hrest.
  eapply exec_for_iter; [exact Hc | exact Hb | exact Hbody | apply exec_skip | exact Hrest].
Qed.

Lemma eval_var_local_addrof : forall e le m id b ty,
  e ! id = Some (b, ty) ->
  eval_expr ge e le m (Eaddrof (Evar id ty) (tptr ty)) (Vptr b Ptrofs.zero).
Proof.
  intros e le m id b ty He.
  apply eval_Eaddrof. eapply eval_Evar_local. exact He.
Qed.

(* 3-variable stack allocation and freeing for f_keccak_f1600 (_a, _c, _d) *)
Lemma alloc_3vars : forall m id1 ty1 id2 ty2 id3 ty3 m1 b1 m2 b2 m3 b3,
  Mem.alloc m 0 (sizeof ge ty1) = (m1, b1) ->
  Mem.alloc m1 0 (sizeof ge ty2) = (m2, b2) ->
  Mem.alloc m2 0 (sizeof ge ty3) = (m3, b3) ->
  alloc_variables ge empty_env m ((id1, ty1) :: (id2, ty2) :: (id3, ty3) :: nil)
    (PTree.set id3 (b3, ty3) (PTree.set id2 (b2, ty2) (PTree.set id1 (b1, ty1) empty_env))) m3.
Proof.
  intros m id1 ty1 id2 ty2 id3 ty3 m1 b1 m2 b2 m3 b3 H1 H2 H3.
  econstructor; [exact H1 |].
  econstructor; [exact H2 |].
  econstructor; [exact H3 |].
  constructor.
Qed.

Lemma mem_frame_alloc3_free3 : forall P m sz1 sz2 sz3 m1 b1 m2 b2 m3 b3 m4 bf1 sf1 bf2 sf2 bf3 sf3 m5 m6 m7,
  Mem.alloc m 0 sz1 = (m1, b1) ->
  Mem.alloc m1 0 sz2 = (m2, b2) ->
  Mem.alloc m2 0 sz3 = (m3, b3) ->
  mem_frame (fun b ofs => b <> b1 /\ b <> b2 /\ b <> b3 /\ P b ofs) m3 m4 ->
  ~ Mem.valid_block m bf1 ->
  ~ Mem.valid_block m bf2 ->
  ~ Mem.valid_block m bf3 ->
  Mem.free m4 bf1 0 sf1 = Some m5 ->
  Mem.free m5 bf2 0 sf2 = Some m6 ->
  Mem.free m6 bf3 0 sf3 = Some m7 ->
  mem_frame P m m7.
Proof.
  intros P m sz1 sz2 sz3 m1 b1 m2 b2 m3 b3 m4 bf1 sf1 bf2 sf2 bf3 sf3 m5 m6 m7
         Ha1 Ha2 Ha3 [Hu34 [Hn34 Hp34]] Hnf1 Hnf2 Hnf3 Hf1 Hf2 Hf3.
  assert (Hb1_nv : ~ Mem.valid_block m b1) by (eapply Mem.fresh_block_alloc; eauto).
  assert (Hb2_nv : ~ Mem.valid_block m1 b2) by (eapply Mem.fresh_block_alloc; eauto).
  assert (Hb3_nv : ~ Mem.valid_block m2 b3) by (eapply Mem.fresh_block_alloc; eauto).
  assert (Hb2_nvm : ~ Mem.valid_block m b2)
    by (intro H; apply Hb2_nv; eapply Mem.valid_block_alloc; eauto).
  assert (Hb3_nvm : ~ Mem.valid_block m b3)
    by (intro H; apply Hb3_nv; eapply Mem.valid_block_alloc; [exact Ha2 | eapply Mem.valid_block_alloc; eauto]).
  assert (Hn1 : Mem.nextblock m1 = Pos.succ (Mem.nextblock m)) by (eapply Mem.nextblock_alloc; eauto).
  assert (Hn2 : Mem.nextblock m2 = Pos.succ (Mem.nextblock m1)) by (eapply Mem.nextblock_alloc; eauto).
  assert (Hn3 : Mem.nextblock m3 = Pos.succ (Mem.nextblock m2)) by (eapply Mem.nextblock_alloc; eauto).
  assert (Hnf_5 : Mem.nextblock m5 = Mem.nextblock m4) by (eapply Mem.nextblock_free; eauto).
  assert (Hnf_6 : Mem.nextblock m6 = Mem.nextblock m5) by (eapply Mem.nextblock_free; eauto).
  assert (Hnf_7 : Mem.nextblock m7 = Mem.nextblock m6) by (eapply Mem.nextblock_free; eauto).
  assert (Hnb_m_m7 : Ple (Mem.nextblock m) (Mem.nextblock m7)).
  { rewrite Hnf_7, Hnf_6, Hnf_5. eapply Ple_trans; [| exact Hn34].
    rewrite Hn3, Hn2, Hn1.
    eapply Ple_trans; [apply Ple_succ | eapply Ple_trans; [apply Ple_succ | apply Ple_succ]]. }
  assert (Hvb_m_m3 : forall b, Mem.valid_block m b -> Mem.valid_block m3 b).
  { intros b Hb. eapply Mem.valid_block_alloc; [exact Ha3 |].
    eapply Mem.valid_block_alloc; [exact Ha2 |].
    eapply Mem.valid_block_alloc; [exact Ha1 | exact Hb]. }
  assert (Hne : forall b, Mem.valid_block m b ->
    b <> b1 /\ b <> b2 /\ b <> b3 /\ b <> bf1 /\ b <> bf2 /\ b <> bf3).
  { intros b Hb. repeat split; intro Heq; subst; contradiction. }
  assert (Hperm_equiv : forall b ofs k p, Mem.valid_block m b ->
    (Mem.perm m7 b ofs k p <-> Mem.perm m b ofs k p)).
  { intros b ofs k p Hb.
    destruct (Hne b Hb) as (Hn1' & Hn2' & Hn3' & Hnf1' & Hnf2' & Hnf3').
    transitivity (Mem.perm m4 b ofs k p).
    - split; intro H.
      + eapply Mem.perm_free_3 in H; [| exact Hf3].
        eapply Mem.perm_free_3 in H; [| exact Hf2].
        eapply Mem.perm_free_3 in H; [| exact Hf1]. exact H.
      + eapply Mem.perm_free_1; [exact Hf3 | left; exact Hnf3' |].
        eapply Mem.perm_free_1; [exact Hf2 | left; exact Hnf2' |].
        eapply Mem.perm_free_1; [exact Hf1 | left; exact Hnf1' | exact H].
    - transitivity (Mem.perm m3 b ofs k p).
      + apply Hp34; apply Hvb_m_m3; exact Hb.
      + split; intro H.
        * eapply Mem.perm_alloc_4 in H; [| exact Ha3 | exact Hn3'].
          eapply Mem.perm_alloc_4 in H; [| exact Ha2 | exact Hn2'].
          eapply Mem.perm_alloc_4 in H; [| exact Ha1 | exact Hn1']. exact H.
        * eapply Mem.perm_alloc_1; [exact Ha3 |].
          eapply Mem.perm_alloc_1; [exact Ha2 |].
          eapply Mem.perm_alloc_1; [exact Ha1 | exact H]. }
  split; [| split; [exact Hnb_m_m7 | exact Hperm_equiv]].
  constructor.
  - exact Hnb_m_m7.
  - intros b ofs k p _ Hb. symmetry. apply Hperm_equiv; exact Hb.
  - intros b ofs HP Hp.
    assert (Hb : Mem.valid_block m b) by (eapply Mem.perm_valid_block; exact Hp).
    destruct (Hne b Hb) as (Hn1' & Hn2' & Hn3' & Hnf1' & Hnf2' & Hnf3').
    pose proof (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Ha1) as Hu1.
    pose proof (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Ha2) as Hu2.
    pose proof (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ Ha3) as Hu3.
    pose proof (Mem.free_unchanged_on (fun b' _ => b' <> bf1) _ _ _ _ _ Hf1 (fun _ _ H => H eq_refl)) as Huf1.
    pose proof (Mem.free_unchanged_on (fun b' _ => b' <> bf2) _ _ _ _ _ Hf2 (fun _ _ H => H eq_refl)) as Huf2.
    pose proof (Mem.free_unchanged_on (fun b' _ => b' <> bf3) _ _ _ _ _ Hf3 (fun _ _ H => H eq_refl)) as Huf3.
    assert (Hp1 : Mem.perm m1 b ofs Cur Readable) by (eapply Mem.perm_alloc_1; [exact Ha1 | exact Hp]).
    assert (Hp2 : Mem.perm m2 b ofs Cur Readable) by (eapply Mem.perm_alloc_1; [exact Ha2 | exact Hp1]).
    assert (Hp3 : Mem.perm m3 b ofs Cur Readable) by (eapply Mem.perm_alloc_1; [exact Ha3 | exact Hp2]).
    assert (Hp4 : Mem.perm m4 b ofs Cur Readable)
      by (rewrite (Hp34 b ofs Cur Readable (Hvb_m_m3 b Hb)); exact Hp3).
    assert (Hp5 : Mem.perm m5 b ofs Cur Readable) by (eapply Mem.perm_free_1; [exact Hf1 | left; exact Hnf1' | exact Hp4]).
    assert (Hp6 : Mem.perm m6 b ofs Cur Readable) by (eapply Mem.perm_free_1; [exact Hf2 | left; exact Hnf2' | exact Hp5]).
    rewrite (Mem.unchanged_on_contents _ _ _ Huf3 _ _ Hnf3' Hp6).
    rewrite (Mem.unchanged_on_contents _ _ _ Huf2 _ _ Hnf2' Hp5).
    rewrite (Mem.unchanged_on_contents _ _ _ Huf1 _ _ Hnf1' Hp4).
    rewrite (Mem.unchanged_on_contents _ _ _ Hu34 _ _ (conj Hn1' (conj Hn2' (conj Hn3' HP))) Hp3).
    rewrite (Mem.unchanged_on_contents _ _ _ Hu3 _ _ Logic.I Hp2).
    rewrite (Mem.unchanged_on_contents _ _ _ Hu2 _ _ Logic.I Hp1).
    rewrite (Mem.unchanged_on_contents _ _ _ Hu1 _ _ Logic.I Hp).
    reflexivity.
Qed.

(* Concrete free_list for f_keccak_f1600's 3 stack arrays (_a, _c, _d) *)
Lemma free_3vars_keccak : forall m ba bc bd m1 m2 m3,
  Mem.free m bc 0 40 = Some m1 ->
  Mem.free m1 ba 0 200 = Some m2 ->
  Mem.free m2 bd 0 40 = Some m3 ->
  Mem.free_list m
    (blocks_of_env ge
      (PTree.set _d (bd, tarray tulong 5)
        (PTree.set _c (bc, tarray tulong 5)
          (PTree.set _a (ba, tarray tulong 25) empty_env)))) = Some m3.
Proof.
  intros m ba bc bd m1 m2 m3 Hf1 Hf2 Hf3.
  unfold blocks_of_env.
  change (PTree.elements
    (PTree.set _d (bd, tarray tulong 5)
      (PTree.set _c (bc, tarray tulong 5)
        (PTree.set _a (ba, tarray tulong 25) empty_env))))
    with [(_c, (bc, tarray tulong 5)); (_a, (ba, tarray tulong 25)); (_d, (bd, tarray tulong 5))].
  cbn [map block_of_binding Mem.free_list].
  change (sizeof ge (tarray tulong 25)) with 200.
  change (sizeof ge (tarray tulong 5)) with 40.
  rewrite Hf1, Hf2, Hf3. reflexivity.
Qed.

(* Helper for 8-Sset + Sreturn functions (f_rd_be64, f_rd_le64_h) *)
Lemma exec_fn_return_8sets : forall f vargs m le0 s1 s2 s3 s4 s5 s6 s7 s8 ret le1 le2 le3 le4 le5 le6 le7 le8 v v',
  fn_vars f = nil ->
  fn_body f = Ssequence s1 (Ssequence s2 (Ssequence s3 (Ssequence s4
                (Ssequence s5 (Ssequence s6 (Ssequence s7 (Ssequence s8 (Sreturn (Some ret))))))))) ->
  list_norepet (var_names (fn_params f)) ->
  list_disjoint (var_names (fn_params f)) (var_names (fn_temps f)) ->
  bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le0 ->
  exec_stmt ge f empty_env s1 le0 m le1 m ->
  exec_stmt ge f empty_env s2 le1 m le2 m ->
  exec_stmt ge f empty_env s3 le2 m le3 m ->
  exec_stmt ge f empty_env s4 le3 m le4 m ->
  exec_stmt ge f empty_env s5 le4 m le5 m ->
  exec_stmt ge f empty_env s6 le5 m le6 m ->
  exec_stmt ge f empty_env s7 le6 m le7 m ->
  exec_stmt ge f empty_env s8 le7 m le8 m ->
  eval_expr ge empty_env le8 m ret v ->
  sem_cast v (typeof ret) (fn_return f) m = Some v' ->
  exec_call_cc ge (Internal f) vargs m v' m.
Proof.
  intros f vargs m le0 s1 s2 s3 s4 s5 s6 s7 s8 ret le1 le2 le3 le4 le5 le6 le7 le8 v v'
         Hnv Hbd Hnp Hdisj Hbind H1 H2 H3 H4 H5 H6 H7 H8 Hret Hcast k Hk.
  eapply star_left.
  - apply step_internal_function.
    econstructor; [rewrite Hnv; constructor | exact Hnp | exact Hdisj |
                   rewrite Hnv; constructor | exact Hbind].
  - rewrite Hbd.
    eapply star_left; [apply step_seq | | reflexivity].
    eapply star_trans; [apply H1 | | reflexivity].
    eapply star_left; [apply step_skip_seq | | reflexivity].
    eapply star_left; [apply step_seq | | reflexivity].
    eapply star_trans; [apply H2 | | reflexivity].
    eapply star_left; [apply step_skip_seq | | reflexivity].
    eapply star_left; [apply step_seq | | reflexivity].
    eapply star_trans; [apply H3 | | reflexivity].
    eapply star_left; [apply step_skip_seq | | reflexivity].
    eapply star_left; [apply step_seq | | reflexivity].
    eapply star_trans; [apply H4 | | reflexivity].
    eapply star_left; [apply step_skip_seq | | reflexivity].
    eapply star_left; [apply step_seq | | reflexivity].
    eapply star_trans; [apply H5 | | reflexivity].
    eapply star_left; [apply step_skip_seq | | reflexivity].
    eapply star_left; [apply step_seq | | reflexivity].
    eapply star_trans; [apply H6 | | reflexivity].
    eapply star_left; [apply step_skip_seq | | reflexivity].
    eapply star_left; [apply step_seq | | reflexivity].
    eapply star_trans; [apply H7 | | reflexivity].
    eapply star_left; [apply step_skip_seq | | reflexivity].
    eapply star_left; [apply step_seq | | reflexivity].
    eapply star_trans; [apply H8 | | reflexivity].
    eapply star_left; [apply step_skip_seq | | reflexivity].
    apply star_one.
    assert (Hcc : call_cont k = k) by (destruct k; simpl in *; try contradiction; reflexivity).
    rewrite <- Hcc at 2.
    eapply step_return_1; [exact Hret | exact Hcast | reflexivity].
  - reflexivity.
Qed.
