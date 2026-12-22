(* ClightUtil.v: Shared list, memory-framing, and tactic utilities for
   parallel compilation of Sha512Clight.v, Sha3Clight.v, and HashClightProof.v. *)

From Coq Require Import List ZArith Bool Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory
                             Globalenvs Events Smallstep Ctypes Cop Clight Clightdefs.
Require Import ByteOps Sha512Spec Sha3Spec HashV2Spec hash_clight ClightMem.
Import ListNotations.

Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split end).

Ltac neq_ident :=
  let H := fresh in intro H; discriminate H.

Lemma firstn_S_nth : forall (A : Type) (l : list A) (i : nat) (d : A),
  (i < length l)%nat ->
  firstn (S i) l = firstn i l ++ [nth i l d].
Proof.
  intros A l. induction l as [|h t IH]; intros [|i] d Hi; simpl in *; try lia; [reflexivity |].
  f_equal. apply IH; lia.
Qed.

Lemma firstn_S_nth_i64 : forall (l : list int64) (i : nat),
  (i < length l)%nat ->
  firstn (S i) l = firstn i l ++ [nth_i64 l i].
Proof. intros l i Hi. apply firstn_S_nth; exact Hi. Qed.

Lemma valid_block_of_bytes_at : forall m b ofs bs,
  bytes_at m b ofs bs ->
  (0 < length bs)%nat ->
  Mem.valid_block m b.
Proof.
  intros m b ofs bs Hb Hlen.
  unfold bytes_at in Hb.
  apply Mem.loadbytes_range_perm in Hb.
  eapply Mem.perm_valid_block.
  apply (Hb ofs). lia.
Qed.

Lemma valid_block_of_words64_at : forall m b ofs ws,
  words64_at m b ofs ws ->
  (0 < length ws)%nat ->
  Mem.valid_block m b.
Proof.
  intros m b ofs ws [_ Hlb] Hlen.
  apply Mem.loadbytes_range_perm in Hlb.
  eapply Mem.perm_valid_block.
  apply (Hlb ofs). lia.
Qed.

Lemma valid_block_of_writable : forall m b ofs sz,
  writable_region m b ofs sz ->
  0 < sz ->
  Mem.valid_block m b.
Proof.
  intros m b ofs sz Hw Hsz.
  eapply Mem.perm_valid_block.
  apply (Hw ofs). lia.
Qed.

Lemma bytes_at_storebytes : forall m b ofs bs m',
  Mem.storebytes m b ofs (inj_bytes bs) = Some m' ->
  bytes_at m' b ofs bs.
Proof.
  intros m b ofs bs m' Hsb.
  unfold bytes_at.
  pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Hsb) as Hlb.
  rewrite inj_bytes_length in Hlb. exact Hlb.
Qed.

Lemma words64_at_storebytes : forall m b ofs ws m',
  (8 | ofs) ->
  Mem.storebytes m b ofs (encode_i64_list ws) = Some m' ->
  words64_at m' b ofs ws.
Proof.
  intros m b ofs ws m' Hal Hsb.
  split; [exact Hal |].
  pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Hsb) as Hlb.
  rewrite encode_i64_list_length, Nat2Z.inj_mul in Hlb. exact Hlb.
Qed.

Lemma words64_at_load' : forall m b ofs ws i,
  words64_at m b ofs ws ->
  (i < length ws)%nat ->
  Mem.load Mint64 m b (ofs + 8 * Z.of_nat i) = Some (Vlong (nth_i64 ws i)).
Proof. intros m b ofs ws i Hw Hi. apply words64_at_load; assumption. Qed.

Lemma mem_frame_alloc : forall m lo hi m' b',
  Mem.alloc m lo hi = (m', b') ->
  mem_frame (fun b _ => b <> b') m m'.
Proof.
  intros m lo hi m' b' Hall.
  assert (Hfresh : ~ Mem.valid_block m b') by (eapply Mem.fresh_block_alloc; eauto).
  split; [eapply Mem.alloc_unchanged_on; eauto |].
  split; [rewrite (Mem.nextblock_alloc _ _ _ _ _ Hall); apply Ple_succ |].
  intros b ofs k p Hv. split; intro Hp.
  - eapply Mem.perm_alloc_4; [exact Hall | exact Hp | intro Heq; subst; contradiction].
  - eapply Mem.perm_alloc_1; [exact Hall | exact Hp].
Qed.

Lemma range_disjoint_sub : forall b1 o1 n1 b2 o2 n2 o1' n1' o2' n2',
  range_disjoint b1 o1 n1 b2 o2 n2 ->
  o1 <= o1' -> o1' + n1' <= o1 + n1 ->
  o2 <= o2' -> o2' + n2' <= o2 + n2 ->
  range_disjoint b1 o1' n1' b2 o2' n2'.
Proof.
  intros b1 o1 n1 b2 o2 n2 o1' n1' o2' n2' [Hne | [H1 | H2]] Ha1 Ha2 Hb1 Hb2.
  - left; exact Hne.
  - right; left; lia.
  - right; right; lia.
Qed.

Lemma range_disjoint_sym : forall b1 o1 n1 b2 o2 n2,
  range_disjoint b1 o1 n1 b2 o2 n2 ->
  range_disjoint b2 o2 n2 b1 o1 n1.
Proof.
  intros b1 o1 n1 b2 o2 n2 [Hne | [H1 | H2]].
  - left; auto.
  - right; right; lia.
  - right; left; lia.
Qed.

Lemma range_disjoint_outside : forall b1 o1 n1 b2 o2 n2 p,
  range_disjoint b1 o1 n1 b2 o2 n2 ->
  o2 <= p < o2 + n2 ->
  outside_range b1 o1 n1 b2 p.
Proof.
  intros b1 o1 n1 b2 o2 n2 p [Hne | [H1 | H2]] Hp.
  - left; auto.
  - right; right; lia.
  - right; left; lia.
Qed.

Lemma mem_frame_outside_sub : forall b o1 n1 o2 n2 m m',
  o1 <= o2 -> o2 + n2 <= o1 + n1 ->
  mem_frame (outside_range b o2 n2) m m' ->
  mem_frame (outside_range b o1 n1) m m'.
Proof.
  intros b o1 n1 o2 n2 m m' H1 H2 Hf.
  eapply mem_frame_weaken; [| exact Hf].
  intros b' p [Hne | [Hlt | Hge]]; [left; exact Hne | right; left; lia | right; right; lia].
Qed.

Lemma int_zero_ext_8_idem : forall x,
  Int.zero_ext 8 (Int.zero_ext 8 x) = Int.zero_ext 8 x.
Proof.
  intros x. apply Int.same_bits_eq; intros k Hk.
  rewrite !Int.bits_zero_ext by (change Int.zwordsize with 32 in Hk; lia).
  destruct (zlt k 8); reflexivity.
Qed.

Lemma split_blocks_cons_skipn : forall (A : Type) bsz (l : list A) off,
  (bsz > 0)%nat ->
  (off + bsz <= length l)%nat ->
  split_blocks bsz (skipn off l) =
  slice l off bsz :: split_blocks bsz (skipn (off + bsz) l).
Proof.
  intros A bsz l off Hbsz Hle.
  assert (Hdec : skipn off l = slice l off bsz ++ skipn (off + bsz) l).
  { unfold slice. rewrite <- (firstn_skipn bsz (skipn off l)) at 1.
    rewrite skipn_skipn, Nat.add_comm. reflexivity. }
  rewrite Hdec at 1.
  apply split_blocks_cons; [exact Hbsz | apply slice_length; exact Hle].
Qed.
