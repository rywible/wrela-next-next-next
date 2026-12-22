(* ByteOps.v: Pure byte/64-bit word conversion, bitwise, and list-chunking helpers
   for the Coq formalization of FIPS 180-4 SHA-512, FIPS 202 SHA3-512, and HashV2. *)

From Coq Require Import List ZArith Bool Lia Ascii String.
From compcert Require Import Coqlib Integers.
Import ListNotations.

Open Scope Z_scope.

Definition byte_to_i64 (b : byte) : int64 :=
  Int64.repr (Byte.unsigned b).

Definition i64_to_byte (x : int64) : byte :=
  Byte.repr (Int64.unsigned x).

Definition nth_byte (bs : list byte) (i : nat) : byte :=
  nth i bs Byte.zero.

Definition nth_i64 (ws : list int64) (i : nat) : int64 :=
  nth i ws Int64.zero.

Fixpoint upd_nth {A : Type} (l : list A) (i : nat) (v : A) : list A :=
  match l, i with
  | nil, _ => nil
  | _ :: tl, O => v :: tl
  | hd :: tl, S i' => hd :: upd_nth tl i' v
  end.

Lemma upd_nth_length : forall A (l : list A) i v,
  length (upd_nth l i v) = length l.
Proof.
  intros A l; induction l as [|h t IH]; intros [|i] v; simpl; auto.
Qed.

Lemma nth_upd_nth_same : forall A (l : list A) i v d,
  (i < length l)%nat ->
  nth i (upd_nth l i v) d = v.
Proof.
  intros A l; induction l as [|h t IH]; intros [|i] v d H; simpl in *; try lia; auto.
  apply IH; lia.
Qed.

Lemma nth_upd_nth_other : forall A (l : list A) i j v d,
  i <> j ->
  nth j (upd_nth l i v) d = nth j l d.
Proof.
  intros A l; induction l as [|h t IH]; intros [|i] [|j] v d H; simpl in *; try congruence; try reflexivity.
  apply IH; lia.
Qed.

(* 64-bit rotations (pure specification, valid for 0 <= r < 64) *)
Definition ror64 (x : int64) (r : Z) : int64 :=
  if Z.eqb r 0 then x
  else Int64.or (Int64.shru x (Int64.repr r))
                (Int64.shl x (Int64.repr (64 - r))).

Definition rol64 (x : int64) (r : Z) : int64 :=
  if Z.eqb r 0 then x
  else Int64.or (Int64.shl x (Int64.repr r))
                (Int64.shru x (Int64.repr (64 - r))).

(* Big-endian 64-bit word <-> 8 bytes *)
Definition be64_of_8 (b0 b1 b2 b3 b4 b5 b6 b7 : byte) : int64 :=
  Int64.or
    (Int64.or
      (Int64.or
        (Int64.or
          (Int64.or
            (Int64.or
              (Int64.or
                (Int64.shl (byte_to_i64 b0) (Int64.repr 56))
                (Int64.shl (byte_to_i64 b1) (Int64.repr 48)))
              (Int64.shl (byte_to_i64 b2) (Int64.repr 40)))
            (Int64.shl (byte_to_i64 b3) (Int64.repr 32)))
          (Int64.shl (byte_to_i64 b4) (Int64.repr 24)))
        (Int64.shl (byte_to_i64 b5) (Int64.repr 16)))
      (Int64.shl (byte_to_i64 b6) (Int64.repr 8)))
    (byte_to_i64 b7).

Definition be64_of_bytes (bs : list byte) : int64 :=
  be64_of_8 (nth_byte bs 0) (nth_byte bs 1) (nth_byte bs 2) (nth_byte bs 3)
            (nth_byte bs 4) (nth_byte bs 5) (nth_byte bs 6) (nth_byte bs 7).

Definition be64_to_bytes (v : int64) : list byte :=
  [ i64_to_byte (Int64.shru v (Int64.repr 56));
    i64_to_byte (Int64.shru v (Int64.repr 48));
    i64_to_byte (Int64.shru v (Int64.repr 40));
    i64_to_byte (Int64.shru v (Int64.repr 32));
    i64_to_byte (Int64.shru v (Int64.repr 24));
    i64_to_byte (Int64.shru v (Int64.repr 16));
    i64_to_byte (Int64.shru v (Int64.repr 8));
    i64_to_byte (Int64.shru v (Int64.repr 0)) ].

Lemma be64_to_bytes_length : forall v, length (be64_to_bytes v) = 8%nat.
Proof. reflexivity. Qed.

Lemma nth_be64_to_bytes : forall v i,
  (i < 8)%nat ->
  nth_byte (be64_to_bytes v) i =
  i64_to_byte (Int64.shru v (Int64.repr (56 - 8 * Z.of_nat i))).
Proof.
  intros v i Hi.
  do 8 (destruct i as [|i]; [reflexivity |]).
  lia.
Qed.

(* Little-endian 64-bit word <-> 8 bytes *)
Definition le64_of_8 (b0 b1 b2 b3 b4 b5 b6 b7 : byte) : int64 :=
  Int64.or
    (Int64.or
      (Int64.or
        (Int64.or
          (Int64.or
            (Int64.or
              (Int64.or
                (byte_to_i64 b0)
                (Int64.shl (byte_to_i64 b1) (Int64.repr 8)))
              (Int64.shl (byte_to_i64 b2) (Int64.repr 16)))
            (Int64.shl (byte_to_i64 b3) (Int64.repr 24)))
          (Int64.shl (byte_to_i64 b4) (Int64.repr 32)))
        (Int64.shl (byte_to_i64 b5) (Int64.repr 40)))
      (Int64.shl (byte_to_i64 b6) (Int64.repr 48)))
    (Int64.shl (byte_to_i64 b7) (Int64.repr 56)).

Definition le64_of_bytes (bs : list byte) : int64 :=
  le64_of_8 (nth_byte bs 0) (nth_byte bs 1) (nth_byte bs 2) (nth_byte bs 3)
            (nth_byte bs 4) (nth_byte bs 5) (nth_byte bs 6) (nth_byte bs 7).

Definition le64_to_bytes (v : int64) : list byte :=
  [ i64_to_byte (Int64.shru v (Int64.repr 0));
    i64_to_byte (Int64.shru v (Int64.repr 8));
    i64_to_byte (Int64.shru v (Int64.repr 16));
    i64_to_byte (Int64.shru v (Int64.repr 24));
    i64_to_byte (Int64.shru v (Int64.repr 32));
    i64_to_byte (Int64.shru v (Int64.repr 40));
    i64_to_byte (Int64.shru v (Int64.repr 48));
    i64_to_byte (Int64.shru v (Int64.repr 56)) ].

Lemma le64_to_bytes_length : forall v, length (le64_to_bytes v) = 8%nat.
Proof. reflexivity. Qed.

Lemma nth_le64_to_bytes : forall v i,
  (i < 8)%nat ->
  nth_byte (le64_to_bytes v) i =
  i64_to_byte (Int64.shru v (Int64.repr (8 * Z.of_nat i))).
Proof.
  intros v i Hi.
  do 8 (destruct i as [|i]; [reflexivity |]).
  lia.
Qed.

(* Key bitwise equivalence: for 8 bytes in disjoint 8-bit lanes,
   bitwise OR equals bitwise XOR! Used to relate byte-by-byte SHA-3
   absorption to 64-bit little-endian lane XOR (rd_le64_h). *)
Lemma byte_to_i64_testbit_above : forall b k,
  8 <= k < 64 ->
  Int64.testbit (byte_to_i64 b) k = false.
Proof.
  intros b k [Hk1 Hk2].
  unfold byte_to_i64.
  rewrite Int64.testbit_repr; [| change Int64.zwordsize with 64; lia].
  pose proof (Byte.unsigned_range b) as [Hlo Hhi].
  change Byte.modulus with 256 in Hhi.
  destruct (Z.eq_dec (Byte.unsigned b) 0) as [Hz|Hnz].
  - rewrite Hz. apply Z.bits_0.
  - apply Z.bits_above_log2; [lia |].
    assert (Hlog : Z.log2 (Byte.unsigned b) < 8).
    { apply Z.log2_lt_pow2; [lia |]. change (2 ^ 8) with 256. lia. }
    lia.
Qed.

Lemma shl_byte_testbit_out : forall b s k,
  0 <= s < 64 ->
  0 <= k < 64 ->
  (k < s \/ k >= s + 8) ->
  Int64.testbit (Int64.shl (byte_to_i64 b) (Int64.repr s)) k = false.
Proof.
  intros b s k Hs Hk Hout.
  rewrite Int64.bits_shl; [| change Int64.zwordsize with 64; lia].
  rewrite Int64.unsigned_repr; [| change Int64.max_unsigned with 18446744073709551615; lia].
  destruct (zlt k s); [reflexivity |].
  apply byte_to_i64_testbit_above. lia.
Qed.

Lemma le64_of_8_eq_xor : forall b0 b1 b2 b3 b4 b5 b6 b7,
  le64_of_8 b0 b1 b2 b3 b4 b5 b6 b7 =
  Int64.xor
    (Int64.xor
      (Int64.xor
        (Int64.xor
          (Int64.xor
            (Int64.xor
              (Int64.xor
                (Int64.shl (byte_to_i64 b0) (Int64.repr 0))
                (Int64.shl (byte_to_i64 b1) (Int64.repr 8)))
              (Int64.shl (byte_to_i64 b2) (Int64.repr 16)))
            (Int64.shl (byte_to_i64 b3) (Int64.repr 24)))
          (Int64.shl (byte_to_i64 b4) (Int64.repr 32)))
        (Int64.shl (byte_to_i64 b5) (Int64.repr 40)))
      (Int64.shl (byte_to_i64 b6) (Int64.repr 48)))
    (Int64.shl (byte_to_i64 b7) (Int64.repr 56)).
Proof.
  intros b0 b1 b2 b3 b4 b5 b6 b7.
  unfold le64_of_8.
  apply Int64.same_bits_eq; intros i Hi.
  repeat (rewrite Int64.bits_or || rewrite Int64.bits_xor); try exact Hi.
  change Int64.zwordsize with 64 in Hi.
  assert (H0 : Int64.testbit (Int64.shl (byte_to_i64 b0) (Int64.repr 0)) i =
               Int64.testbit (byte_to_i64 b0) i).
  { rewrite Int64.shl_zero. reflexivity. }
  rewrite H0.
  assert (Hrange : (0 <= i < 8) \/ (8 <= i < 16) \/ (16 <= i < 24) \/ (24 <= i < 32) \/
                   (32 <= i < 40) \/ (40 <= i < 48) \/ (48 <= i < 56) \/ (56 <= i < 64)) by lia.
  destruct Hrange as [H|[H|[H|[H|[H|[H|[H|H]]]]]]];
    try (rewrite (byte_to_i64_testbit_above b0 i) by lia);
    try (rewrite (shl_byte_testbit_out b1 8 i) by lia);
    try (rewrite (shl_byte_testbit_out b2 16 i) by lia);
    try (rewrite (shl_byte_testbit_out b3 24 i) by lia);
    try (rewrite (shl_byte_testbit_out b4 32 i) by lia);
    try (rewrite (shl_byte_testbit_out b5 40 i) by lia);
    try (rewrite (shl_byte_testbit_out b6 48 i) by lia);
    try (rewrite (shl_byte_testbit_out b7 56 i) by lia);
    destruct (Int64.testbit _ i); reflexivity.
Qed.

Lemma nth_map_seq : forall (A : Type) (f : nat -> A) n i d,
  (i < n)%nat ->
  nth i (map f (seq 0 n)) d = f i.
Proof.
  intros A f n i d Hi.
  rewrite (nth_indep (map f (seq 0 n)) d (f 0%nat)) by (rewrite length_map, length_seq; lia).
  rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

Lemma nth_firstn_lt : forall A (l : list A) n i d,
  (i < n)%nat ->
  nth i (firstn n l) d = nth i l d.
Proof.
  intros A l. induction l as [|h t IH]; intros [|n] [|i] d Hi; simpl in *; try lia; try reflexivity.
  apply IH; lia.
Qed.

(* Slice helper *)
Definition slice {A : Type} (l : list A) (off len : nat) : list A :=
  firstn len (skipn off l).

Lemma slice_length : forall A (l : list A) off len,
  (off + len <= length l)%nat ->
  length (slice l off len) = len.
Proof.
  intros A l off len H.
  unfold slice.
  rewrite length_firstn, length_skipn. lia.
Qed.

Lemma nth_slice : forall A (l : list A) off len i d,
  (i < len)%nat ->
  nth i (slice l off len) d = nth (off + i) l d.
Proof.
  intros A l off len i d Hi.
  unfold slice.
  rewrite nth_firstn_lt by lia.
  rewrite nth_skipn. reflexivity.
Qed.

Lemma slice_split : forall A (l : list A) off n1 n2,
  slice l off (n1 + n2) = slice l off n1 ++ slice l (off + n1) n2.
Proof.
  intros A l off n1 n2.
  unfold slice.
  rewrite Nat.add_comm with (n := off).
  rewrite <- skipn_skipn.
  generalize (skipn off l). intros l'.
  revert l' n2. induction n1 as [|n1 IH]; intros l' n2.
  - simpl. reflexivity.
  - destruct l' as [|h t]; simpl.
    + rewrite firstn_nil. reflexivity.
    + f_equal. apply IH.
Qed.

(* Splitting a list into fixed-size blocks *)
Fixpoint split_blocks_aux {A : Type} (fuel : nat) (bsz : nat) (l : list A) : list (list A) :=
  match fuel with
  | O => nil
  | S fuel' =>
      if Nat.leb bsz (length l) then
        firstn bsz l :: split_blocks_aux fuel' bsz (skipn bsz l)
      else nil
  end.

Definition split_blocks {A : Type} (bsz : nat) (l : list A) : list (list A) :=
  split_blocks_aux (length l) bsz l.

Lemma split_blocks_aux_ext : forall (A : Type) bsz (l : list A) f1 f2,
  (bsz > 0)%nat ->
  (length l <= f1)%nat ->
  (length l <= f2)%nat ->
  split_blocks_aux f1 bsz l = split_blocks_aux f2 bsz l.
Proof.
  intros A bsz l f1. revert l.
  induction f1 as [|f1 IH]; intros l f2 Hbsz H1 H2.
  - destruct l; [| simpl in H1; lia].
    destruct f2; simpl; [reflexivity |].
    destruct (Nat.leb bsz 0) eqn:E; [apply Nat.leb_le in E; lia | reflexivity].
  - destruct f2 as [|f2].
    + destruct l; [| simpl in H2; lia].
      simpl. destruct (Nat.leb bsz 0) eqn:E; [apply Nat.leb_le in E; lia | reflexivity].
    + simpl. destruct (Nat.leb bsz (length l)) eqn:E; [| reflexivity].
      apply Nat.leb_le in E.
      f_equal. apply IH; [lia | rewrite length_skipn; lia | rewrite length_skipn; lia].
Qed.

Lemma split_blocks_nil : forall (A : Type) bsz,
  split_blocks bsz (@nil A) = nil.
Proof.
  reflexivity.
Qed.

Lemma split_blocks_short : forall (A : Type) bsz (l : list A),
  (bsz > 0)%nat ->
  (length l < bsz)%nat ->
  split_blocks bsz l = nil.
Proof.
  intros A bsz l Hbsz Hlt.
  unfold split_blocks. destruct l as [|h t]; simpl; [reflexivity |].
  destruct (Nat.leb bsz (S (length t))) eqn:E; [apply Nat.leb_le in E; simpl in Hlt; lia | reflexivity].
Qed.

Lemma split_blocks_cons : forall (A : Type) bsz (blk rest : list A),
  (bsz > 0)%nat ->
  length blk = bsz ->
  split_blocks bsz (blk ++ rest) = blk :: split_blocks bsz rest.
Proof.
  intros A bsz blk rest Hbsz Hlen.
  unfold split_blocks.
  destruct (length (blk ++ rest)) eqn:Hl.
  - rewrite length_app in Hl. lia.
  - simpl. rewrite length_app, Hlen.
    destruct (Nat.leb bsz (bsz + length rest)) eqn:E;
      [| apply Nat.leb_gt in E; lia].
    rewrite firstn_app, Hlen, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 by lia.
    rewrite skipn_app, Hlen, Nat.sub_diag, skipn_O, skipn_all2, app_nil_l by lia.
    f_equal.
    apply split_blocks_aux_ext; [lia | | lia].
    rewrite length_app, Hlen in Hl. lia.
Qed.

Lemma split_blocks_app_exact : forall (A : Type) bsz (l1 l2 : list A),
  (bsz > 0)%nat ->
  (length l1 mod bsz = 0)%nat ->
  split_blocks bsz (l1 ++ l2) = split_blocks bsz l1 ++ split_blocks bsz l2.
Proof.
  intros A bsz l1.
  remember (length l1) as n eqn:Hn.
  revert l1 Hn.
  induction n as [n IH] using lt_wf_ind.
  intros l1 Hn l2 Hbsz Hmod.
  destruct (Nat.eq_dec n 0) as [Hz|Hnz].
  - destruct l1; [| simpl in Hn; lia].
    rewrite app_nil_l, split_blocks_nil. reflexivity.
  - assert (Hge : (bsz <= length l1)%nat).
    { rewrite <- Hn.
      destruct (Nat.lt_ge_cases n bsz) as [Hlt|Hge]; [| exact Hge].
      rewrite Nat.mod_small in Hmod by lia. lia. }
    assert (Hfn : length (firstn bsz l1) = bsz) by (rewrite length_firstn; lia).
    rewrite <- (firstn_skipn bsz l1) at 1 2.
    rewrite <- app_assoc.
    rewrite (split_blocks_cons A bsz (firstn bsz l1) (skipn bsz l1 ++ l2) Hbsz Hfn).
    rewrite (split_blocks_cons A bsz (firstn bsz l1) (skipn bsz l1) Hbsz Hfn).
    simpl. f_equal.
    apply IH with (m := length (skipn bsz l1)); [rewrite length_skipn; lia | reflexivity | lia |].
    rewrite length_skipn.
    assert (Hq : (n = (length l1 - bsz) + 1 * bsz)%nat) by lia.
    rewrite Hq in Hmod.
    rewrite Nat.Div0.mod_add in Hmod. exact Hmod.
Qed.

Lemma split_blocks_In_length : forall (A : Type) bsz (l : list A) blk,
  (bsz > 0)%nat ->
  In blk (split_blocks bsz l) ->
  length blk = bsz.
Proof.
  intros A bsz l.
  remember (length l) as n eqn:Hn.
  revert l Hn.
  induction n as [n IH] using lt_wf_ind.
  intros l Hn blk Hbsz Hin.
  destruct (Nat.lt_ge_cases (length l) bsz) as [Hlt | Hge].
  - rewrite split_blocks_short in Hin by lia. contradiction.
  - assert (Hfn : length (firstn bsz l) = bsz) by (rewrite length_firstn; lia).
    rewrite <- (firstn_skipn bsz l) in Hin.
    rewrite (split_blocks_cons A bsz (firstn bsz l) (skipn bsz l) Hbsz Hfn) in Hin.
    destruct Hin as [Heq | Hin].
    + subst blk. rewrite length_firstn. lia.
    + eapply IH; [| reflexivity | lia | exact Hin].
      rewrite length_skipn. lia.
Qed.

Lemma split_blocks_decompose : forall (A : Type) bsz (l : list A),
  (bsz > 0)%nat ->
  exists rem,
    l = concat (split_blocks bsz l) ++ rem /\
    (length rem < bsz)%nat /\
    (length (concat (split_blocks bsz l)) mod bsz = 0)%nat.
Proof.
  intros A bsz l.
  remember (length l) as n eqn:Hn.
  revert l Hn.
  induction n as [n IH] using lt_wf_ind.
  intros l Hn Hbsz.
  destruct (Nat.lt_ge_cases (length l) bsz) as [Hlt | Hge].
  - exists l. rewrite split_blocks_short by lia.
    simpl. repeat split; [lia | apply Nat.Div0.mod_0_l].
  - destruct (IH (length (skipn bsz l)) ltac:(rewrite length_skipn; lia)
                 (skipn bsz l) eq_refl Hbsz) as [rem [Heq [Hrem Hmod]]].
    exists rem.
    assert (Hfn : length (firstn bsz l) = bsz) by (rewrite length_firstn; lia).
    rewrite <- (firstn_skipn bsz l).
    rewrite (split_blocks_cons A bsz (firstn bsz l) (skipn bsz l) Hbsz Hfn).
    simpl. rewrite <- app_assoc.
    repeat split.
    + f_equal. exact Heq.
    + exact Hrem.
    + rewrite length_app, length_firstn.
      replace (Nat.min bsz (length l) + length (concat (split_blocks bsz (skipn bsz l))))%nat
        with (length (concat (split_blocks bsz (skipn bsz l))) + 1 * bsz)%nat by lia.
      rewrite Nat.Div0.mod_add. exact Hmod.
Qed.

Lemma skipn_app_prefix : forall (A : Type) (l1 l2 : list A),
  skipn (length l1) (l1 ++ l2) = l2.
Proof.
  intros A l1 l2.
  rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O, app_nil_l. reflexivity.
Qed.

Lemma skipn_app_ge : forall (A : Type) n (l1 l2 : list A),
  (length l1 <= n)%nat ->
  skipn n (l1 ++ l2) = skipn (n - length l1) l2.
Proof.
  intros A n l1 l2 H.
  rewrite skipn_app.
  replace (skipn n l1) with (@nil A) by (symmetry; apply skipn_all2; exact H).
  reflexivity.
Qed.

Lemma concat_split_blocks_length_gen : forall (A : Type) bsz (l : list A),
  (bsz > 0)%nat ->
  length (concat (split_blocks bsz l)) = (bsz * length (split_blocks bsz l))%nat.
Proof.
  intros A bsz l Hbsz.
  assert (Hgen : forall (ls : list (list A)),
    (forall x, In x ls -> length x = bsz) ->
    length (concat ls) = (bsz * length ls)%nat).
  { induction ls as [|x xs IH]; intros Hin; simpl; [lia |].
    rewrite length_app, Hin by (left; reflexivity).
    rewrite IH by (intros y Hy; apply Hin; right; exact Hy). lia. }
  apply Hgen. intros x Hx. eapply split_blocks_In_length; eauto.
Qed.

Lemma skipn_concat_split_blocks : forall (A : Type) bsz (l rem : list A),
  (bsz > 0)%nat ->
  l = concat (split_blocks bsz l) ++ rem ->
  skipn (bsz * length (split_blocks bsz l)) l = rem.
Proof.
  intros A bsz l rem Hbsz Heq.
  rewrite <- concat_split_blocks_length_gen by lia.
  pattern l at 2. rewrite Heq.
  apply skipn_app_prefix.
Qed.

Fixpoint list_byte_eqb (l1 l2 : list byte) : bool :=
  match l1, l2 with
  | nil, nil => true
  | a :: t1, b :: t2 => Byte.eq a b && list_byte_eqb t1 t2
  | _, _ => false
  end.

Lemma list_byte_eqb_eq : forall l1 l2,
  list_byte_eqb l1 l2 = true -> l1 = l2.
Proof.
  induction l1 as [|a t1 IH]; intros [|b t2] H; simpl in *; try discriminate; auto.
  apply andb_true_iff in H as [H1 H2].
  f_equal; [apply Byte.same_if_eq; exact H1 | apply IH; exact H2].
Qed.

Fixpoint list_i64_eqb (l1 l2 : list int64) : bool :=
  match l1, l2 with
  | nil, nil => true
  | a :: t1, b :: t2 => Int64.eq a b && list_i64_eqb t1 t2
  | _, _ => false
  end.

Lemma list_i64_eqb_eq : forall l1 l2,
  list_i64_eqb l1 l2 = true -> l1 = l2.
Proof.
  induction l1 as [|a t1 IH]; intros [|b t2] H; simpl in *; try discriminate; auto.
  apply andb_true_iff in H as [H1 H2].
  f_equal; [apply Int64.same_if_eq; exact H1 | apply IH; exact H2].
Qed.

(* Hex parsing helper for readable NIST CAVP test vectors *)
Definition hex_nibble (c : Ascii.ascii) : Z :=
  match c with
  | "0"%char => 0  | "1"%char => 1  | "2"%char => 2  | "3"%char => 3
  | "4"%char => 4  | "5"%char => 5  | "6"%char => 6  | "7"%char => 7
  | "8"%char => 8  | "9"%char => 9
  | "a"%char | "A"%char => 10
  | "b"%char | "B"%char => 11
  | "c"%char | "C"%char => 12
  | "d"%char | "D"%char => 13
  | "e"%char | "E"%char => 14
  | "f"%char | "F"%char => 15
  | _ => 0
  end.

Fixpoint hex_to_bytes (s : String.string) : list byte :=
  match s with
  | String.String c1 (String.String c2 rest) =>
      Byte.repr (16 * hex_nibble c1 + hex_nibble c2) :: hex_to_bytes rest
  | _ => nil
  end.

Fixpoint ascii_to_bytes (s : String.string) : list byte :=
  match s with
  | String.EmptyString => nil
  | String.String c rest => Byte.repr (Z.of_N (Ascii.N_of_ascii c)) :: ascii_to_bytes rest
  end.
