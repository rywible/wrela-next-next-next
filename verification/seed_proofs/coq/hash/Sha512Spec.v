(* Sha512Spec.v: Pure mathematical FIPS 180-4 SHA-512 specification,
   streaming equivalence theorem, and official NIST CAVP vector proofs. *)

From Coq Require Import List ZArith String Bool Lia.
From compcert Require Import Coqlib Integers.
Require Import ByteOps.
Import ListNotations.

Open Scope Z_scope.

(* FIPS 180-4 Section 5.3.5: Initial Hash Value H^(0) *)
Definition SHA512_H0_spec : list int64 :=
  [ Int64.repr 0x6a09e667f3bcc908;
    Int64.repr 0xbb67ae8584caa73b;
    Int64.repr 0x3c6ef372fe94f82b;
    Int64.repr 0xa54ff53a5f1d36f1;
    Int64.repr 0x510e527fade682d1;
    Int64.repr 0x9b05688c2b3e6c1f;
    Int64.repr 0x1f83d9abfb41bd6b;
    Int64.repr 0x5be0cd19137e2179 ].

(* FIPS 180-4 Section 4.2.3: 80 SHA-512 Round Constants K_0 .. K_79 *)
Definition SHA512_K_spec : list int64 :=
  [ Int64.repr 0x428a2f98d728ae22; Int64.repr 0x7137449123ef65cd;
    Int64.repr 0xb5c0fbcfec4d3b2f; Int64.repr 0xe9b5dba58189dbbc;
    Int64.repr 0x3956c25bf348b538; Int64.repr 0x59f111f1b605d019;
    Int64.repr 0x923f82a4af194f9b; Int64.repr 0xab1c5ed5da6d8118;
    Int64.repr 0xd807aa98a3030242; Int64.repr 0x12835b0145706fbe;
    Int64.repr 0x243185be4ee4b28c; Int64.repr 0x550c7dc3d5ffb4e2;
    Int64.repr 0x72be5d74f27b896f; Int64.repr 0x80deb1fe3b1696b1;
    Int64.repr 0x9bdc06a725c71235; Int64.repr 0xc19bf174cf692694;
    Int64.repr 0xe49b69c19ef14ad2; Int64.repr 0xefbe4786384f25e3;
    Int64.repr 0x0fc19dc68b8cd5b5; Int64.repr 0x240ca1cc77ac9c65;
    Int64.repr 0x2de92c6f592b0275; Int64.repr 0x4a7484aa6ea6e483;
    Int64.repr 0x5cb0a9dcbd41fbd4; Int64.repr 0x76f988da831153b5;
    Int64.repr 0x983e5152ee66dfab; Int64.repr 0xa831c66d2db43210;
    Int64.repr 0xb00327c898fb213f; Int64.repr 0xbf597fc7beef0ee4;
    Int64.repr 0xc6e00bf33da88fc2; Int64.repr 0xd5a79147930aa725;
    Int64.repr 0x06ca6351e003826f; Int64.repr 0x142929670a0e6e70;
    Int64.repr 0x27b70a8546d22ffc; Int64.repr 0x2e1b21385c26c926;
    Int64.repr 0x4d2c6dfc5ac42aed; Int64.repr 0x53380d139d95b3df;
    Int64.repr 0x650a73548baf63de; Int64.repr 0x766a0abb3c77b2a8;
    Int64.repr 0x81c2c92e47edaee6; Int64.repr 0x92722c851482353b;
    Int64.repr 0xa2bfe8a14cf10364; Int64.repr 0xa81a664bbc423001;
    Int64.repr 0xc24b8b70d0f89791; Int64.repr 0xc76c51a30654be30;
    Int64.repr 0xd192e819d6ef5218; Int64.repr 0xd69906245565a910;
    Int64.repr 0xf40e35855771202a; Int64.repr 0x106aa07032bbd1b8;
    Int64.repr 0x19a4c116b8d2d0c8; Int64.repr 0x1e376c085141ab53;
    Int64.repr 0x2748774cdf8eeb99; Int64.repr 0x34b0bcb5e19b48a8;
    Int64.repr 0x391c0cb3c5c95a63; Int64.repr 0x4ed8aa4ae3418acb;
    Int64.repr 0x5b9cca4f7763e373; Int64.repr 0x682e6ff3d6b2b8a3;
    Int64.repr 0x748f82ee5defb2fc; Int64.repr 0x78a5636f43172f60;
    Int64.repr 0x84c87814a1f0ab72; Int64.repr 0x8cc702081a6439ec;
    Int64.repr 0x90befffa23631e28; Int64.repr 0xa4506cebde82bde9;
    Int64.repr 0xbef9a3f7b2c67915; Int64.repr 0xc67178f2e372532b;
    Int64.repr 0xca273eceea26619c; Int64.repr 0xd186b8c721c0c207;
    Int64.repr 0xeada7dd6cde0eb1e; Int64.repr 0xf57d4f7fee6ed178;
    Int64.repr 0x06f067aa72176fba; Int64.repr 0x0a637dc5a2c898a6;
    Int64.repr 0x113f9804bef90dae; Int64.repr 0x1b710b35131c471b;
    Int64.repr 0x28db77f523047d84; Int64.repr 0x32caab7b40c72493;
    Int64.repr 0x3c9ebe0a15c9bebc; Int64.repr 0x431d67c49c100d4c;
    Int64.repr 0x4cc5d4becb3e42b6; Int64.repr 0x597f299cfc657e2a;
    Int64.repr 0x5fcb6fab3ad6faec; Int64.repr 0x6c44198c4a475817 ].

(* FIPS 180-4 Section 4.1.3: Logical functions *)
Definition sha512_Ch (x y z : int64) : int64 :=
  Int64.xor (Int64.and x y) (Int64.and (Int64.not x) z).

Definition sha512_Maj (x y z : int64) : int64 :=
  Int64.xor (Int64.xor (Int64.and x y) (Int64.and x z)) (Int64.and y z).

Definition sha512_Sigma0 (x : int64) : int64 :=
  Int64.xor (Int64.xor (ror64 x 28) (ror64 x 34)) (ror64 x 39).

Definition sha512_Sigma1 (x : int64) : int64 :=
  Int64.xor (Int64.xor (ror64 x 14) (ror64 x 18)) (ror64 x 41).

Definition sha512_sigma0 (x : int64) : int64 :=
  Int64.xor (Int64.xor (ror64 x 1) (ror64 x 8)) (Int64.shru x (Int64.repr 7)).

Definition sha512_sigma1 (x : int64) : int64 :=
  Int64.xor (Int64.xor (ror64 x 19) (ror64 x 61)) (Int64.shru x (Int64.repr 6)).

(* FIPS 180-4 Section 6.4.2: Message schedule W_0 .. W_79 *)
Definition sha512_W_init (blk : list byte) : list int64 :=
  map (fun i => be64_of_bytes (slice blk (8 * i)%nat 8%nat)) (seq 0 16).

Fixpoint sha512_W_extend (w : list int64) (i : nat) (steps : nat) : list int64 :=
  match steps with
  | O => w
  | S steps' =>
      let wi :=
        Int64.add
          (Int64.add
            (Int64.add (nth_i64 w (i - 16)%nat) (sha512_sigma0 (nth_i64 w (i - 15)%nat)))
            (nth_i64 w (i - 7)%nat))
          (sha512_sigma1 (nth_i64 w (i - 2)%nat)) in
      sha512_W_extend (w ++ [wi]) (S i) steps'
  end.

Definition sha512_schedule (blk : list byte) : list int64 :=
  sha512_W_extend (sha512_W_init blk) 16%nat 64%nat.

Lemma sha512_W_extend_length : forall w i steps,
  length (sha512_W_extend w i steps) = (length w + steps)%nat.
Proof.
  intros w i steps. revert w i.
  induction steps as [|steps IH]; intros w i; simpl; [lia |].
  rewrite IH, length_app. simpl. lia.
Qed.

Lemma sha512_schedule_length : forall blk,
  length (sha512_schedule blk) = 80%nat.
Proof.
  intros blk. unfold sha512_schedule, sha512_W_init.
  rewrite sha512_W_extend_length, length_map, length_seq. reflexivity.
Qed.

Lemma sha512_W_extend_prefix : forall w i steps j,
  (j < length w)%nat ->
  nth_i64 (sha512_W_extend w i steps) j = nth_i64 w j.
Proof.
  intros w i steps. revert w i.
  induction steps as [|steps IH]; intros w i j Hj; simpl; [reflexivity |].
  rewrite IH; [| rewrite length_app; simpl; lia].
  unfold nth_i64. rewrite app_nth1 by lia. reflexivity.
Qed.

Lemma sha512_W_extend_step : forall w i steps,
  length w = i ->
  (i >= 16)%nat ->
  (steps > 0)%nat ->
  nth_i64 (sha512_W_extend w i steps) i =
  Int64.add
    (Int64.add
      (Int64.add (nth_i64 w (i - 16)%nat) (sha512_sigma0 (nth_i64 w (i - 15)%nat)))
      (nth_i64 w (i - 7)%nat))
    (sha512_sigma1 (nth_i64 w (i - 2)%nat)).
Proof.
  intros w i [|steps'] Hlen Hi Hst; [lia |].
  simpl.
  rewrite sha512_W_extend_prefix; [| rewrite length_app; simpl; lia].
  unfold nth_i64. rewrite app_nth2 by lia.
  rewrite Hlen, Nat.sub_diag. reflexivity.
Qed.

Lemma sha512_schedule_lt16 : forall blk i,
  (i < 16)%nat ->
  nth_i64 (sha512_schedule blk) i = be64_of_bytes (slice blk (8 * i)%nat 8%nat).
Proof.
  intros blk i Hi.
  unfold sha512_schedule.
  rewrite sha512_W_extend_prefix.
  - unfold sha512_W_init, nth_i64.
    set (f := fun j => be64_of_bytes (slice blk (8 * j)%nat 8%nat)).
    rewrite nth_indep with (d' := f 0%nat)
      by (rewrite length_map, length_seq; lia).
    rewrite map_nth, seq_nth by lia. reflexivity.
  - unfold sha512_W_init. rewrite length_map, length_seq. lia.
Qed.

Lemma sha512_schedule_ge16 : forall blk i,
  (16 <= i < 80)%nat ->
  nth_i64 (sha512_schedule blk) i =
  Int64.add
    (Int64.add
      (Int64.add (nth_i64 (sha512_schedule blk) (i - 16)%nat)
                 (sha512_sigma0 (nth_i64 (sha512_schedule blk) (i - 15)%nat)))
      (nth_i64 (sha512_schedule blk) (i - 7)%nat))
    (sha512_sigma1 (nth_i64 (sha512_schedule blk) (i - 2)%nat)).
Proof.
  intros blk i [Hlo Hhi].
  assert (Hgen : forall w k steps idx,
    length w = k -> (16 <= k)%nat -> (k <= idx < k + steps)%nat ->
    nth_i64 (sha512_W_extend w k steps) idx =
    Int64.add
      (Int64.add
        (Int64.add (nth_i64 (sha512_W_extend w k steps) (idx - 16)%nat)
                   (sha512_sigma0 (nth_i64 (sha512_W_extend w k steps) (idx - 15)%nat)))
        (nth_i64 (sha512_W_extend w k steps) (idx - 7)%nat))
      (sha512_sigma1 (nth_i64 (sha512_W_extend w k steps) (idx - 2)%nat))).
  { intros w k steps. revert w k.
    induction steps as [|steps IH]; intros w k idx Hlen Hk Hidx; [lia |].
    destruct (Nat.eq_dec idx k) as [Heq | Hneq].
    - subst idx.
      rewrite sha512_W_extend_step by lia.
      repeat rewrite sha512_W_extend_prefix by lia.
      reflexivity.
    - simpl. apply IH; [rewrite length_app; simpl; lia | lia | lia]. }
  unfold sha512_schedule.
  apply Hgen; [unfold sha512_W_init; rewrite length_map, length_seq; reflexivity | lia | lia].
Qed.

(* Working variables (a, b, c, d, e, f, g, h) *)
Record Sha512Vars := {
  sv_a : int64; sv_b : int64; sv_c : int64; sv_d : int64;
  sv_e : int64; sv_f : int64; sv_g : int64; sv_h : int64
}.

Definition sha512_round (v : Sha512Vars) (ki wi : int64) : Sha512Vars :=
  let S1 := sha512_Sigma1 (sv_e v) in
  let ch := sha512_Ch (sv_e v) (sv_f v) (sv_g v) in
  let t1 := Int64.add (Int64.add (Int64.add (Int64.add (sv_h v) S1) ch) ki) wi in
  let S0 := sha512_Sigma0 (sv_a v) in
  let maj := sha512_Maj (sv_a v) (sv_b v) (sv_c v) in
  let t2 := Int64.add S0 maj in
  {| sv_a := Int64.add t1 t2;
     sv_b := sv_a v;
     sv_c := sv_b v;
     sv_d := sv_c v;
     sv_e := Int64.add (sv_d v) t1;
     sv_f := sv_e v;
     sv_g := sv_f v;
     sv_h := sv_g v |}.

Fixpoint sha512_rounds (w : list int64) (i : nat) (steps : nat) (v : Sha512Vars) : Sha512Vars :=
  match steps with
  | O => v
  | S steps' =>
      let v' := sha512_round v (nth_i64 SHA512_K_spec i) (nth_i64 w i) in
      sha512_rounds w (S i) steps' v'
  end.

Definition sha512_compress_spec (h : list int64) (blk : list byte) : list int64 :=
  let w := sha512_schedule blk in
  let v0 := {| sv_a := nth_i64 h 0; sv_b := nth_i64 h 1;
               sv_c := nth_i64 h 2; sv_d := nth_i64 h 3;
               sv_e := nth_i64 h 4; sv_f := nth_i64 h 5;
               sv_g := nth_i64 h 6; sv_h := nth_i64 h 7 |} in
  let vf := sha512_rounds w 0%nat 80%nat v0 in
  [ Int64.add (nth_i64 h 0) (sv_a vf);
    Int64.add (nth_i64 h 1) (sv_b vf);
    Int64.add (nth_i64 h 2) (sv_c vf);
    Int64.add (nth_i64 h 3) (sv_d vf);
    Int64.add (nth_i64 h 4) (sv_e vf);
    Int64.add (nth_i64 h 5) (sv_f vf);
    Int64.add (nth_i64 h 6) (sv_g vf);
    Int64.add (nth_i64 h 7) (sv_h vf) ].

Lemma sha512_compress_spec_length : forall h blk,
  length (sha512_compress_spec h blk) = 8%nat.
Proof. reflexivity. Qed.

(* FIPS 180-4 Section 5.1.2: Padding
   For byte-aligned message msg of byte length L (< 2^64):
   pad(msg) = msg || 0x80 || 0x00^k || be128(8 * L)
   where k = (111 - (L mod 128)) mod 128 = (112 - ((L + 1) mod 128)) mod 128
   (specifically: if (L mod 128) < 112 then 111 - (L mod 128) else 239 - (L mod 128)). *)
Definition sha512_pad_zeros (len : nat) : nat :=
  let r := (len mod 128)%nat in
  if Nat.ltb r 112%nat then (111 - r)%nat else (239 - r)%nat.

Definition sha512_len_bytes (nb : int64) : list byte :=
  let hi := Int64.shru nb (Int64.repr 61) in
  let lo := Int64.shl nb (Int64.repr 3) in
  be64_to_bytes hi ++ be64_to_bytes lo.

(* Proof that sha512_len_bytes (Int64.repr L) encodes the exact 128-bit big-endian
   bit length (8 * L) for all 0 <= L < 2^64! *)
Lemma sha512_len_bits_exact : forall L,
  0 <= L < Int64.modulus ->
  Int64.unsigned (Int64.shru (Int64.repr L) (Int64.repr 61)) * Int64.modulus +
  Int64.unsigned (Int64.shl (Int64.repr L) (Int64.repr 3)) = 8 * L.
Proof.
  intros L HL.
  rewrite Int64.shru_div_two_p, Int64.shl_mul_two_p.
  rewrite (Int64.unsigned_repr 61) by (change Int64.max_unsigned with 18446744073709551615; lia).
  rewrite (Int64.unsigned_repr 3) by (change Int64.max_unsigned with 18446744073709551615; lia).
  rewrite (Int64.unsigned_repr L) by (change Int64.max_unsigned with 18446744073709551615; change Int64.modulus with 18446744073709551616 in HL; lia).
  change (two_p 61) with 2305843009213693952.
  change (two_p 3) with 8.
  rewrite Int64.unsigned_repr.
  - unfold Int64.mul.
    rewrite (Int64.unsigned_repr L) by (change Int64.max_unsigned with 18446744073709551615; change Int64.modulus with 18446744073709551616 in HL; lia).
    rewrite (Int64.unsigned_repr 8) by (change Int64.max_unsigned with 18446744073709551615; lia).
    rewrite Int64.unsigned_repr_eq.
    change Int64.modulus with 18446744073709551616 in *.
    assert (Hdiv : L = 2305843009213693952 * (L / 2305843009213693952) + (L mod 2305843009213693952)).
    { apply Z.div_mod; lia. }
    assert (Hmod : 0 <= L mod 2305843009213693952 < 2305843009213693952) by (apply Z.mod_pos_bound; lia).
    replace (L * 8) with ((L mod 2305843009213693952) * 8 + (L / 2305843009213693952) * 18446744073709551616) by lia.
    rewrite Z.mod_add by lia.
    rewrite Z.mod_small by lia. lia.
  - change Int64.max_unsigned with 18446744073709551615.
    change Int64.modulus with 18446744073709551616 in *.
    split; [apply Z.div_pos; lia |].
    assert (L / 2305843009213693952 < 8).
    { apply Z.div_lt_upper_bound; lia. }
    lia.
Qed.

Definition sha512_pad (msg : list byte) : list byte :=
  msg ++ [Byte.repr 0x80]
      ++ repeat Byte.zero (sha512_pad_zeros (length msg))
      ++ sha512_len_bytes (Int64.repr (Z.of_nat (length msg))).

Lemma sha512_pad_length_mod : forall msg,
  (length (sha512_pad msg) mod 128 = 0)%nat.
Proof.
  intros msg. unfold sha512_pad, sha512_pad_zeros, sha512_len_bytes.
  repeat rewrite length_app. rewrite repeat_length, !be64_to_bytes_length.
  simpl length.
  pose proof (Nat.mod_upper_bound (length msg) 128 ltac:(lia)) as Hmod.
  pose proof (Nat.div_mod (length msg) 128 ltac:(lia)) as Hdm.
  destruct (Nat.ltb (length msg mod 128) 112) eqn:E.
  - apply Nat.ltb_lt in E.
    replace (length msg + (1 + (111 - length msg mod 128 + (8 + 8))))%nat
      with ((length msg / 128 + 1) * 128)%nat by lia.
    apply Nat.Div0.mod_mul.
  - apply Nat.ltb_ge in E.
    replace (length msg + (1 + (239 - length msg mod 128 + (8 + 8))))%nat
      with ((length msg / 128 + 2) * 128)%nat by lia.
    apply Nat.Div0.mod_mul.
Qed.

Definition sha512_compress_blocks (h : list int64) (blks : list (list byte)) : list int64 :=
  fold_left sha512_compress_spec blks h.

Definition sha512_words_to_bytes (h : list int64) : list byte :=
  flat_map be64_to_bytes (firstn 8 h).

Definition sha512_spec (msg : list byte) : list byte :=
  let h_final := sha512_compress_blocks SHA512_H0_spec (split_blocks 128%nat (sha512_pad msg)) in
  sha512_words_to_bytes h_final.

Lemma sha512_spec_length : forall msg,
  length (sha512_spec msg) = 64%nat.
Proof.
  intros msg. unfold sha512_spec, sha512_words_to_bytes.
  assert (Hlen : forall blks h, length h = 8%nat -> length (sha512_compress_blocks h blks) = 8%nat).
  { induction blks as [|b bs IH]; intros h Hh; simpl; [exact Hh |].
    apply IH. apply sha512_compress_spec_length. }
  specialize (Hlen (split_blocks 128%nat (sha512_pad msg)) SHA512_H0_spec eq_refl).
  destruct (sha512_compress_blocks SHA512_H0_spec (split_blocks 128%nat (sha512_pad msg)))
    as [|h0 [|h1 [|h2 [|h3 [|h4 [|h5 [|h6 [|h7 [|]]]]]]]]];
    simpl in Hlen; try lia; reflexivity.
Qed.

(* ---- Streaming model & equivalence theorem ---- *)
Record Sha512State := {
  s512_h   : list int64;
  s512_buf : list byte;
  s512_nb  : int64
}.

Definition sha512_state_of_msg (msg : list byte) : Sha512State :=
  let full := split_blocks 128%nat msg in
  let rem  := skipn (128 * length full)%nat msg in
  {| s512_h   := sha512_compress_blocks SHA512_H0_spec full;
     s512_buf := rem;
     s512_nb  := Int64.repr (Z.of_nat (length msg)) |}.

Definition sha512_st_init : Sha512State :=
  {| s512_h := SHA512_H0_spec; s512_buf := nil; s512_nb := Int64.zero |}.

Definition sha512_st_update (st : Sha512State) (chunk : list byte) : Sha512State :=
  let combined := s512_buf st ++ chunk in
  let blks := split_blocks 128%nat combined in
  let rem := skipn (128 * length blks)%nat combined in
  {| s512_h   := sha512_compress_blocks (s512_h st) blks;
     s512_buf := rem;
     s512_nb  := Int64.add (s512_nb st) (Int64.repr (Z.of_nat (length chunk))) |}.

Definition sha512_st_final (st : Sha512State) : list byte :=
  let buf1 := s512_buf st ++ [Byte.repr 0x80] in
  let tail_blks :=
    if Nat.ltb 112%nat (length buf1) then
      let b1 := buf1 ++ repeat Byte.zero (128 - length buf1)%nat in
      let b2 := repeat Byte.zero 112%nat ++ sha512_len_bytes (s512_nb st) in
      [b1; b2]
    else
      let b1 := buf1 ++ repeat Byte.zero (112 - length buf1)%nat ++ sha512_len_bytes (s512_nb st) in
      [b1] in
  sha512_words_to_bytes (sha512_compress_blocks (s512_h st) tail_blks).

Lemma concat_split_blocks_length : forall A bsz (l : list A),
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

Lemma sha512_state_of_msg_buf_len : forall msg,
  (length (s512_buf (sha512_state_of_msg msg)) < 128)%nat.
Proof.
  intros msg. unfold sha512_state_of_msg. cbn [s512_buf].
  destruct (split_blocks_decompose byte 128%nat msg ltac:(lia)) as [rem [Heq [Hrem _]]].
  rewrite (skipn_concat_split_blocks byte 128%nat msg rem ltac:(lia) Heq).
  exact Hrem.
Qed.

Lemma sha512_state_of_msg_h_len : forall msg,
  length (s512_h (sha512_state_of_msg msg)) = 8%nat.
Proof.
  intros msg. unfold sha512_state_of_msg. simpl.
  assert (Hlen : forall blks h, length h = 8%nat -> length (sha512_compress_blocks h blks) = 8%nat).
  { induction blks as [|b bs IH]; intros h Hh; simpl; [exact Hh |].
    apply IH. apply sha512_compress_spec_length. }
  apply Hlen. reflexivity.
Qed.

Lemma sha512_st_init_eq : sha512_st_init = sha512_state_of_msg nil.
Proof. reflexivity. Qed.

Lemma sha512_st_update_eq : forall msg chunk,
  sha512_st_update (sha512_state_of_msg msg) chunk =
  sha512_state_of_msg (msg ++ chunk).
Proof.
  intros msg chunk.
  unfold sha512_st_update, sha512_state_of_msg. cbn [s512_h s512_buf s512_nb].
  destruct (split_blocks_decompose byte 128%nat msg ltac:(lia)) as [rem [Hmsg [Hrem Hmod]]].
  assert (Hrem_eq : skipn (128 * length (split_blocks 128%nat msg)) msg = rem)
    by (eapply skipn_concat_split_blocks; [lia | exact Hmsg]).
  rewrite Hrem_eq.
  assert (Hsplit : split_blocks 128%nat (msg ++ chunk) =
                   split_blocks 128%nat msg ++ split_blocks 128%nat (rem ++ chunk)).
  { rewrite Hmsg at 1. rewrite <- app_assoc.
    rewrite split_blocks_app_exact by lia.
    f_equal.
    assert (H1 : split_blocks 128%nat (concat (split_blocks 128%nat msg) ++ rem) =
                 split_blocks 128%nat (concat (split_blocks 128%nat msg)) ++ split_blocks 128%nat rem).
    { apply split_blocks_app_exact; lia. }
    rewrite (split_blocks_short byte 128%nat rem ltac:(lia) Hrem) in H1.
    rewrite app_nil_r in H1.
    rewrite <- Hmsg in H1. symmetry. exact H1. }
  f_equal.
  - rewrite Hsplit. unfold sha512_compress_blocks. rewrite fold_left_app. reflexivity.
  - rewrite Hsplit, length_app, Nat.mul_add_distr_l.
    rewrite <- (concat_split_blocks_length byte 128%nat msg ltac:(lia)).
    set (k := (128 * length (split_blocks 128%nat (rem ++ chunk)))%nat).
    assert (Hrhs : skipn (length (concat (split_blocks 128%nat msg)) + k) (msg ++ chunk) =
                   skipn k (rem ++ chunk)).
    { pattern msg at 2. rewrite Hmsg. rewrite <- app_assoc.
      rewrite skipn_app_ge by lia. f_equal. lia. }
    symmetry. exact Hrhs.
  - rewrite length_app, Nat2Z.inj_add.
    rewrite Int64.add_unsigned.
    rewrite !Int64.unsigned_repr_eq.
    apply Int64.eqm_samerepr.
    unfold Int64.eqm. apply Zbits.eqmod_add; apply Zbits.eqmod_sym, Zbits.eqmod_mod;
      change Int64.modulus with 18446744073709551616; lia.
Qed.

Lemma sha512_st_final_eq : forall msg,
  sha512_st_final (sha512_state_of_msg msg) = sha512_spec msg.
Proof.
  intros msg.
  unfold sha512_st_final, sha512_state_of_msg, sha512_spec. cbn [s512_h s512_buf s512_nb].
  destruct (split_blocks_decompose byte 128%nat msg ltac:(lia)) as [rem [Hmsg [Hrem Hmod]]].
  assert (Hrem_eq : skipn (128 * length (split_blocks 128%nat msg)) msg = rem)
    by (eapply skipn_concat_split_blocks; [lia | exact Hmsg]).
  rewrite Hrem_eq.
  assert (Hlen_mod : (length msg mod 128 = length rem)%nat).
  { rewrite Hmsg, length_app.
    rewrite <- (Nat.mod_small (length rem) 128) by lia.
    rewrite <- Nat.Div0.add_mod_idemp_l, Hmod, Nat.add_0_l.
    apply Nat.Div0.mod_mod. }
  assert (Hblks_cat : split_blocks 128%nat (concat (split_blocks 128%nat msg)) =
                      split_blocks 128%nat msg).
  { pose proof (split_blocks_app_exact byte 128%nat (concat (split_blocks 128%nat msg)) rem ltac:(lia) Hmod) as H1.
    rewrite (split_blocks_short byte 128%nat rem ltac:(lia) Hrem), app_nil_r, <- Hmsg in H1. symmetry. exact H1. }
  assert (Hpad_split : split_blocks 128%nat (sha512_pad msg) =
                       split_blocks 128%nat msg ++
                       split_blocks 128%nat (rem ++ [Byte.repr 0x80]
                         ++ repeat Byte.zero (sha512_pad_zeros (length msg))
                         ++ sha512_len_bytes (Int64.repr (Z.of_nat (length msg))))).
  { unfold sha512_pad.
    pattern msg at 1. rewrite Hmsg. rewrite <- app_assoc.
    rewrite split_blocks_app_exact by lia. rewrite Hblks_cat. reflexivity. }
  rewrite Hpad_split.
  unfold sha512_compress_blocks. rewrite fold_left_app.
  f_equal. f_equal.
  unfold sha512_pad_zeros. rewrite Hlen_mod.
  rewrite !length_app. cbn [length].
  destruct (Nat.ltb 112 (length rem + 1)) eqn:E1;
  destruct (Nat.ltb (length rem) 112) eqn:E2;
    try (apply Nat.ltb_lt in E1; apply Nat.ltb_lt in E2; lia);
    try (apply Nat.ltb_ge in E1; apply Nat.ltb_ge in E2; lia).
  - (* Two final blocks: length rem >= 112 *)
    apply Nat.ltb_lt in E1. apply Nat.ltb_ge in E2.
    replace (239 - length rem)%nat with ((128 - (length rem + 1)) + 112)%nat by lia.
    rewrite repeat_app.
    rewrite !app_assoc.
    set (b1 := ((rem ++ [Byte.repr 128]) ++ repeat Byte.zero (128 - (length rem + 1)))).
    set (b2 := (repeat Byte.zero 112 ++ sha512_len_bytes (Int64.repr (Z.of_nat (length msg))))).
    assert (Hb1 : length b1 = 128%nat).
    { unfold b1. rewrite !length_app, repeat_length. cbn [length]. lia. }
    assert (Hb2 : length b2 = 128%nat).
    { unfold b2, sha512_len_bytes. rewrite !length_app, repeat_length, !be64_to_bytes_length. lia. }
    replace ((b1 ++ repeat Byte.zero 112) ++ sha512_len_bytes (Int64.repr (Z.of_nat (length msg))))
      with (b1 ++ b2) by (unfold b2; rewrite app_assoc; reflexivity).
    rewrite split_blocks_cons by lia.
    rewrite <- (app_nil_r b2).
    rewrite split_blocks_cons by lia.
    rewrite split_blocks_nil. reflexivity.
  - (* Single final block: length rem < 112 *)
    apply Nat.ltb_ge in E1. apply Nat.ltb_lt in E2.
    replace (111 - length rem)%nat with (112 - (length rem + 1))%nat by lia.
    set (b1 := (rem ++ [Byte.repr 128]) ++
               repeat Byte.zero (112 - (length rem + 1)) ++
               sha512_len_bytes (Int64.repr (Z.of_nat (length msg)))).
    assert (Hb1 : length b1 = 128%nat).
    { unfold b1, sha512_len_bytes. rewrite !length_app, repeat_length, !be64_to_bytes_length. cbn [length]. lia. }
    replace (rem ++ [Byte.repr 128] ++ repeat Byte.zero (112 - (length rem + 1)) ++
             sha512_len_bytes (Int64.repr (Z.of_nat (length msg))))
      with (b1 ++ nil).
    + rewrite split_blocks_cons by lia. rewrite split_blocks_nil. reflexivity.
    + unfold b1. rewrite app_nil_r, <- app_assoc. reflexivity.
Qed.

Theorem sha512_stream_eq_spec : forall chunks,
  sha512_st_final (fold_left sha512_st_update chunks sha512_st_init) =
  sha512_spec (concat chunks).
Proof.
  intros chunks.
  assert (Hfold : forall cs acc,
    fold_left sha512_st_update cs (sha512_state_of_msg acc) =
    sha512_state_of_msg (acc ++ concat cs)).
  { induction cs as [|c cs IH]; intros acc; simpl.
    - rewrite app_nil_r. reflexivity.
    - rewrite sha512_st_update_eq, IH, app_assoc. reflexivity. }
  rewrite sha512_st_init_eq, Hfold, app_nil_l.
  apply sha512_st_final_eq.
Qed.

(* ---- Official NIST FIPS 180-4 CAVP Test Vectors (machine-checked inside Coq!) ---- *)
Lemma sha512_nist_empty :
  sha512_spec nil =
  hex_to_bytes
    ("cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce" ++
     "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e")%string.
Proof. apply list_byte_eqb_eq. vm_compute. reflexivity. Qed.

Lemma sha512_nist_abc :
  sha512_spec (ascii_to_bytes "abc"%string) =
  hex_to_bytes
    ("ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a" ++
     "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f")%string.
Proof. apply list_byte_eqb_eq. vm_compute. reflexivity. Qed.

Lemma sha512_nist_896bit :
  sha512_spec (ascii_to_bytes
    "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"%string) =
  hex_to_bytes
    ("8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018" ++
     "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909")%string.
Proof. apply list_byte_eqb_eq. vm_compute. reflexivity. Qed.
