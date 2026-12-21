(* Sha3Spec.v: Pure mathematical FIPS 202 SHA3-512 specification,
   equivalence between hash.c's in-place Keccak-f[1600] + LFSR and
   textbook FIPS 202 theta/rho/pi/chi/iota, streaming equivalence,
   and official NIST FIPS 202 test vector proofs. *)

From Coq Require Import List ZArith String Bool Lia.
From compcert Require Import Coqlib Integers.
Require Import ByteOps.
Import ListNotations.

Open Scope Z_scope.

(* ---- FIPS 202 Section 3.2: Keccak-f[1600] textbook specification ---- *)

(* FIPS 202 Table 2: rotation offsets r(x, y) indexed by x + 5 * y *)
Definition keccak_rho_offset (idx : nat) : Z :=
  match idx with
  | 0%nat  => 0  | 1%nat  => 1  | 2%nat  => 62 | 3%nat  => 28 | 4%nat  => 27
  | 5%nat  => 36 | 6%nat  => 44 | 7%nat  => 6  | 8%nat  => 55 | 9%nat  => 20
  | 10%nat => 3  | 11%nat => 10 | 12%nat => 43 | 13%nat => 25 | 14%nat => 39
  | 15%nat => 41 | 16%nat => 45 | 17%nat => 15 | 18%nat => 21 | 19%nat => 8
  | 20%nat => 18 | 21%nat => 2  | 22%nat => 61 | 23%nat => 56 | 24%nat => 14
  | _ => 0
  end.

(* FIPS 202 Section 3.2.5: Explicit 24 Keccak-f[1600] round constants *)
Definition KECCAK_RC : list int64 :=
  [ Int64.repr 0x0000000000000001; Int64.repr 0x0000000000008082;
    Int64.repr 0x800000000000808a; Int64.repr 0x8000000080008000;
    Int64.repr 0x000000000000808b; Int64.repr 0x0000000080000001;
    Int64.repr 0x8000000080008081; Int64.repr 0x8000000000008009;
    Int64.repr 0x000000000000008a; Int64.repr 0x0000000000000088;
    Int64.repr 0x0000000080008009; Int64.repr 0x000000008000000a;
    Int64.repr 0x000000008000808b; Int64.repr 0x800000000000008b;
    Int64.repr 0x8000000000008089; Int64.repr 0x8000000000008003;
    Int64.repr 0x8000000000008002; Int64.repr 0x8000000000000080;
    Int64.repr 0x000000000000800a; Int64.repr 0x800000008000000a;
    Int64.repr 0x8000000080008081; Int64.repr 0x8000000000008080;
    Int64.repr 0x0000000080000001; Int64.repr 0x8000000080008008 ].

(* Step 1: theta (FIPS 202 Algorithm 1) *)
Definition keccak_theta_C (a : list int64) (x : nat) : int64 :=
  Int64.xor
    (Int64.xor
      (Int64.xor
        (Int64.xor (nth_i64 a x) (nth_i64 a (x + 5)%nat))
        (nth_i64 a (x + 10)%nat))
      (nth_i64 a (x + 15)%nat))
    (nth_i64 a (x + 20)%nat).

Definition keccak_theta_D (a : list int64) (x : nat) : int64 :=
  let c_prev := keccak_theta_C a ((x + 4) mod 5)%nat in
  let c_next := keccak_theta_C a ((x + 1) mod 5)%nat in
  Int64.xor c_prev (rol64 c_next 1).

Definition keccak_theta (a : list int64) : list int64 :=
  map (fun idx => Int64.xor (nth_i64 a idx) (keccak_theta_D a (idx mod 5)%nat))
      (seq 0 25).

(* Step 2: rho (FIPS 202 Algorithm 2) *)
Definition keccak_rho (a : list int64) : list int64 :=
  map (fun idx => rol64 (nth_i64 a idx) (keccak_rho_offset idx)) (seq 0 25).

(* Step 3: pi (FIPS 202 Algorithm 3): A'[x, y] = A[(x + 3y) mod 5, x] *)
Definition keccak_pi (a : list int64) : list int64 :=
  map (fun idx =>
    let x := (idx mod 5)%nat in
    let y := (idx / 5)%nat in
    let src_x := ((x + 3 * y) mod 5)%nat in
    let src_y := x in
    nth_i64 a (src_x + 5 * src_y)%nat) (seq 0 25).

(* Step 4: chi (FIPS 202 Algorithm 4): A'[x, y] = A[x, y] ^ (~A[(x+1)%5, y] & A[(x+2)%5, y]) *)
Definition keccak_chi (a : list int64) : list int64 :=
  map (fun idx =>
    let x := (idx mod 5)%nat in
    let y := (idx / 5)%nat in
    let b0 := nth_i64 a (x + 5 * y)%nat in
    let b1 := nth_i64 a (((x + 1) mod 5) + 5 * y)%nat in
    let b2 := nth_i64 a (((x + 2) mod 5) + 5 * y)%nat in
    Int64.xor b0 (Int64.and (Int64.not b1) b2)) (seq 0 25).

(* Step 5: iota (FIPS 202 Algorithm 6) *)
Definition keccak_iota (a : list int64) (rnd : nat) : list int64 :=
  upd_nth a 0%nat (Int64.xor (nth_i64 a 0) (nth_i64 KECCAK_RC rnd)).

Definition keccak_round_spec (a : list int64) (rnd : nat) : list int64 :=
  keccak_iota (keccak_chi (keccak_pi (keccak_rho (keccak_theta a)))) rnd.

Fixpoint keccak_rounds_spec (rnd steps : nat) (a : list int64) : list int64 :=
  match steps with
  | O => a
  | S steps' => keccak_rounds_spec (S rnd) steps' (keccak_round_spec a rnd)
  end.

Definition keccak_f1600_spec (s : list int64) : list int64 :=
  keccak_rounds_spec 0%nat 24%nat s.

Lemma keccak_theta_length : forall a, length (keccak_theta a) = 25%nat.
Proof. intros. unfold keccak_theta. rewrite length_map, length_seq. reflexivity. Qed.

Lemma keccak_rho_length : forall a, length (keccak_rho a) = 25%nat.
Proof. intros. unfold keccak_rho. rewrite length_map, length_seq. reflexivity. Qed.

Lemma keccak_pi_length : forall a, length (keccak_pi a) = 25%nat.
Proof. intros. unfold keccak_pi. rewrite length_map, length_seq. reflexivity. Qed.

Lemma keccak_chi_length : forall a, length (keccak_chi a) = 25%nat.
Proof. intros. unfold keccak_chi. rewrite length_map, length_seq. reflexivity. Qed.

Lemma keccak_round_spec_length : forall a rnd, length (keccak_round_spec a rnd) = 25%nat.
Proof.
  intros. unfold keccak_round_spec, keccak_iota.
  rewrite upd_nth_length, keccak_chi_length. reflexivity.
Qed.

Lemma keccak_f1600_spec_length : forall s,
  length s = 25%nat ->
  length (keccak_f1600_spec s) = 25%nat.
Proof.
  intros s Hs.
  assert (Hgen : forall rnd steps a, length a = 25%nat -> length (keccak_rounds_spec rnd steps a) = 25%nat).
  { intros rnd steps. revert rnd.
    induction steps as [|steps IH]; intros rnd a Ha; simpl; [exact Ha |].
    apply IH, keccak_round_spec_length. }
  apply Hgen; exact Hs.
Qed.

(* ---- Equivalence with core/seed/hash.c's compact in-place rho+pi loop & LFSR ---- *)

(* Exact model of hash.c's in-place rho+pi loop *)
Fixpoint keccak_rhopi_loop (t steps x y : nat) (r : Z) (cur : int64) (a : list int64) : list int64 :=
  match steps with
  | O => a
  | S steps' =>
      let nx := y in
      let ny := ((2 * x + 3 * y) mod 5)%nat in
      let r' := Z.land (r + Z.of_nat t) 63 in
      let idx := (nx + 5 * ny)%nat in
      let tmp := nth_i64 a idx in
      let a' := upd_nth a idx (rol64 cur r') in
      keccak_rhopi_loop (S t) steps' nx ny r' tmp a'
  end.

Definition keccak_rhopi_impl (a : list int64) : list int64 :=
  keccak_rhopi_loop 1%nat 24%nat 1%nat 0%nat 0 (nth_i64 a 1) a.

(* Prove that the 24-iteration in-place cycle computes the EXACT FIPS 202 pi(rho(a))
   for ALL 25-word states a! *)
Lemma keccak_rhopi_impl_eq_spec : forall a,
  length a = 25%nat ->
  keccak_rhopi_impl a = keccak_pi (keccak_rho a).
Proof.
  intros a Hlen.
  destruct a as [|w0 [|w1 [|w2 [|w3 [|w4
                [|w5 [|w6 [|w7 [|w8 [|w9
                [|w10 [|w11 [|w12 [|w13 [|w14
                [|w15 [|w16 [|w17 [|w18 [|w19
                [|w20 [|w21 [|w22 [|w23 [|w24 [|]]]]]]]]]]]]]]]]]]]]]]]]]];
    simpl in Hlen; try lia.
  unfold keccak_rhopi_impl, keccak_pi, keccak_rho.
  cbv -[rol64 Int64.or Int64.shl Int64.shru Int64.repr].
  reflexivity.
Qed.

(* Prove that the rotation count r' = ((t*(t+1)/2) mod 64) in hash.c is ALWAYS in [1, 63]
   for all 1 <= t <= 24 -> ZERO shift-by-64 UB in ROL64(cur, r)! *)
Fixpoint keccak_rhopi_r_at (t : nat) : Z :=
  match t with
  | O => 0
  | S t' => Z.land (keccak_rhopi_r_at t' + Z.of_nat t) 63
  end.

Lemma keccak_rhopi_r_bounds : forall t,
  (1 <= t <= 24)%nat ->
  1 <= keccak_rhopi_r_at t <= 63.
Proof.
  intros t Ht.
  assert (Hcheck : forallb (fun k => Z.leb 1 (keccak_rhopi_r_at k) && Z.leb (keccak_rhopi_r_at k) 63) (seq 1 24) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in Hcheck.
  assert (Hin : In t (seq 1 24)) by (apply in_seq; lia).
  specialize (Hcheck t Hin).
  apply andb_true_iff in Hcheck as [H1 H2].
  apply Z.leb_le in H1; apply Z.leb_le in H2; lia.
Qed.

(* Exact model of hash.c's 8-bit LFSR generating round constants *)
Definition lfsr_step (lfsr : byte) : byte :=
  let v := Byte.unsigned lfsr in
  let shifted := Z.shiftl v 1 in
  let fb := if Z.eqb (Z.land v 128) 0 then 0 else 113 in
  Byte.repr (Z.lxor shifted fb).

Fixpoint keccak_rc_loop (j steps : nat) (rc : int64) (lfsr : byte) : int64 * byte :=
  match steps with
  | O => (rc, lfsr)
  | S steps' =>
      let rc' :=
        if Z.eqb (Z.land (Byte.unsigned lfsr) 1) 0 then rc
        else Int64.xor rc (Int64.shl Int64.one (Int64.repr (Z.shiftl 1 (Z.of_nat j) - 1))) in
      keccak_rc_loop (S j) steps' rc' (lfsr_step lfsr)
  end.

Fixpoint keccak_lfsr_rc_table (steps : nat) (lfsr : byte) : list int64 :=
  match steps with
  | O => nil
  | S steps' =>
      let '(rc, lfsr') := keccak_rc_loop 0%nat 7%nat Int64.zero lfsr in
      rc :: keccak_lfsr_rc_table steps' lfsr'
  end.

(* Machine-checked proof that hash.c's 8-bit LFSR (poly 0x71) generates the
   EXACT 24 FIPS 202 round constants KECCAK_RC! *)
Lemma keccak_lfsr_eq_RC :
  keccak_lfsr_rc_table 24%nat Byte.one = KECCAK_RC.
Proof.
  apply list_i64_eqb_eq. vm_compute. reflexivity.
Qed.

(* State of LFSR after `rnd` rounds *)
Fixpoint keccak_lfsr_after (rnd : nat) (lfsr : byte) : byte :=
  match rnd with
  | O => lfsr
  | S rnd' =>
      let '(_, lfsr') := keccak_rc_loop 0%nat 7%nat Int64.zero lfsr in
      keccak_lfsr_after rnd' lfsr'
  end.

Lemma keccak_rc_at_round : forall rnd,
  (rnd < 24)%nat ->
  fst (keccak_rc_loop 0%nat 7%nat Int64.zero (keccak_lfsr_after rnd Byte.one)) =
  nth_i64 KECCAK_RC rnd.
Proof.
  intros rnd Hrnd.
  do 24 (destruct rnd as [|rnd]; [apply Int64.same_if_eq; vm_compute; reflexivity |]).
  lia.
Qed.

Lemma keccak_lfsr_after_S : forall rnd,
  snd (keccak_rc_loop 0%nat 7%nat Int64.zero (keccak_lfsr_after rnd Byte.one)) =
  keccak_lfsr_after (S rnd) Byte.one.
Proof.
  intros rnd.
  assert (Hgen : forall k l,
    snd (keccak_rc_loop 0%nat 7%nat Int64.zero (keccak_lfsr_after k l)) =
    keccak_lfsr_after (S k) l).
  { induction k as [|k IH]; intros l; cbn [keccak_lfsr_after].
    - destruct (keccak_rc_loop 0 7 Int64.zero l) as [rc l']. reflexivity.
    - destruct (keccak_rc_loop 0 7 Int64.zero l) as [rc l']. apply IH. }
  apply Hgen.
Qed.

(* ---- FIPS 202 SHA3-512 Sponge (rate r = 576 bits = 72 bytes, output = 64 bytes) ---- *)

Definition sha3_zeros : list int64 := repeat Int64.zero 25%nat.

Definition sha3_xor_lane (s : list int64) (lane : nat) (v : int64) : list int64 :=
  upd_nth s lane (Int64.xor (nth_i64 s lane) v).

(* XOR a single byte at position pos (0 <= pos < 72) into the 25-lane state *)
Definition sha3_xor_byte (s : list int64) (pos : nat) (b : byte) : list int64 :=
  let lane := (pos / 8)%nat in
  let sh := Z.of_nat ((pos mod 8) * 8) in
  sha3_xor_lane s lane (Int64.shl (byte_to_i64 b) (Int64.repr sh)).

(* XOR a list of bytes starting at position pos *)
Fixpoint sha3_xor_bytes_from (s : list int64) (pos : nat) (bs : list byte) : list int64 :=
  match bs with
  | nil => s
  | b :: rest => sha3_xor_bytes_from (sha3_xor_byte s pos b) (S pos) rest
  end.

(* XOR a full 72-byte block using 9 little-endian 64-bit lanes (FIPS 202 rate block) *)
Definition sha3_xor_block72 (s : list int64) (blk : list byte) : list int64 :=
  map (fun k =>
    if Nat.ltb k 9%nat then
      Int64.xor (nth_i64 s k) (le64_of_bytes (slice blk (8 * k)%nat 8%nat))
    else nth_i64 s k) (seq 0 25).

Definition sha3_absorb_block (s : list int64) (blk : list byte) : list int64 :=
  keccak_f1600_spec (sha3_xor_block72 s blk).

Definition sha3_absorb_blocks (s : list int64) (blks : list (list byte)) : list int64 :=
  fold_left sha3_absorb_block blks s.

(* FIPS 202 SHA3-512 padding: domain suffix 01 + pad10*1 =
   - if len mod 72 = 71: append single byte [0x86] (= 0x06 | 0x80)
   - if len mod 72 < 71: append [0x06] ++ repeat 0 (70 - r) ++ [0x80] *)
Definition sha3_512_pad_tail (rem : list byte) : list byte :=
  let r := length rem in
  if Nat.eqb r 71%nat then
    rem ++ [Byte.repr 0x86]
  else
    rem ++ [Byte.repr 0x06] ++ repeat Byte.zero (70 - r)%nat ++ [Byte.repr 0x80].

Definition sha3_512_pad (msg : list byte) : list byte :=
  let r := (length msg mod 72)%nat in
  if Nat.eqb r 71%nat then
    msg ++ [Byte.repr 0x86]
  else
    msg ++ [Byte.repr 0x06] ++ repeat Byte.zero (70 - r)%nat ++ [Byte.repr 0x80].

Definition sha3_squeeze_64 (s : list int64) : list byte :=
  flat_map le64_to_bytes (firstn 8 s).

Definition sha3_512_spec (msg : list byte) : list byte :=
  let s_final := sha3_absorb_blocks sha3_zeros (split_blocks 72%nat (sha3_512_pad msg)) in
  sha3_squeeze_64 s_final.

Lemma sha3_xor_lane_length : forall s lane v,
  length (sha3_xor_lane s lane v) = length s.
Proof. intros. unfold sha3_xor_lane. apply upd_nth_length. Qed.

Lemma sha3_xor_byte_length : forall s pos b,
  length (sha3_xor_byte s pos b) = length s.
Proof. intros. unfold sha3_xor_byte. apply sha3_xor_lane_length. Qed.

Lemma sha3_xor_bytes_from_length : forall bs s pos,
  length (sha3_xor_bytes_from s pos bs) = length s.
Proof.
  induction bs as [|b rest IH]; intros s pos; simpl; [reflexivity |].
  rewrite IH, sha3_xor_byte_length. reflexivity.
Qed.

Lemma sha3_xor_block72_length : forall s blk,
  length (sha3_xor_block72 s blk) = 25%nat.
Proof. intros. unfold sha3_xor_block72. rewrite length_map, length_seq. reflexivity. Qed.

Lemma sha3_absorb_block_length : forall s blk,
  length (sha3_absorb_block s blk) = 25%nat.
Proof.
  intros. unfold sha3_absorb_block.
  apply keccak_f1600_spec_length, sha3_xor_block72_length.
Qed.

Lemma sha3_absorb_blocks_length : forall blks s,
  length s = 25%nat ->
  length (sha3_absorb_blocks s blks) = 25%nat.
Proof.
  induction blks as [|b bs IH]; intros s Hs; simpl; [exact Hs |].
  apply IH, sha3_absorb_block_length.
Qed.

Lemma sha3_512_spec_length : forall msg,
  length (sha3_512_spec msg) = 64%nat.
Proof.
  intros msg. unfold sha3_512_spec, sha3_squeeze_64.
  pose proof (sha3_absorb_blocks_length (split_blocks 72%nat (sha3_512_pad msg)) sha3_zeros eq_refl) as Hlen.
  destruct (sha3_absorb_blocks sha3_zeros (split_blocks 72%nat (sha3_512_pad msg)))
    as [|s0 [|s1 [|s2 [|s3 [|s4 [|s5 [|s6 [|s7 [|]]]]]]]]];
    simpl in Hlen; try lia; reflexivity.
Qed.

(* Key algebraic lemmas for incremental byte-by-byte XOR absorption *)
Lemma sha3_xor_bytes_from_app : forall bs1 bs2 s pos,
  sha3_xor_bytes_from s pos (bs1 ++ bs2) =
  sha3_xor_bytes_from (sha3_xor_bytes_from s pos bs1) (pos + length bs1)%nat bs2.
Proof.
  induction bs1 as [|b rest IH]; intros bs2 s pos; simpl.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH. f_equal. lia.
Qed.

Lemma sha3_xor_byte_zero : forall s pos,
  (pos < 200)%nat ->
  length s = 25%nat ->
  sha3_xor_byte s pos Byte.zero = s.
Proof.
  intros s pos Hpos Hlen.
  unfold sha3_xor_byte, sha3_xor_lane, byte_to_i64.
  rewrite Byte.unsigned_zero.
  change (Int64.repr 0) with Int64.zero.
  replace (Int64.shl Int64.zero (Int64.repr (Z.of_nat (pos mod 8 * 8)))) with Int64.zero
    by (unfold Int64.shl; rewrite Int64.unsigned_zero, Z.shiftl_0_l; reflexivity).
  rewrite Int64.xor_zero.
  apply nth_ext with (d := Int64.zero) (d' := Int64.zero).
  - apply upd_nth_length.
  - intros n Hn. rewrite upd_nth_length in Hn.
    destruct (Nat.eq_dec (pos / 8) n) as [Heq | Hneq].
    + subst n. rewrite nth_upd_nth_same by lia. reflexivity.
    + rewrite nth_upd_nth_other by lia. reflexivity.
Qed.

Lemma sha3_xor_bytes_from_zeros : forall k s pos,
  (pos + k <= 200)%nat ->
  length s = 25%nat ->
  sha3_xor_bytes_from s pos (repeat Byte.zero k) = s.
Proof.
  induction k as [|k IH]; intros s pos Hpk Hs; simpl; [reflexivity |].
  rewrite sha3_xor_byte_zero by lia.
  apply IH; lia.
Qed.

Lemma sha3_xor_lane_comm : forall s l1 l2 v1 v2,
  length s = 25%nat ->
  (l1 < 25)%nat -> (l2 < 25)%nat ->
  sha3_xor_lane (sha3_xor_lane s l1 v1) l2 v2 =
  sha3_xor_lane (sha3_xor_lane s l2 v2) l1 v1.
Proof.
  intros s l1 l2 v1 v2 Hs Hl1 Hl2.
  unfold sha3_xor_lane.
  apply nth_ext with (d := Int64.zero) (d' := Int64.zero).
  - rewrite !upd_nth_length. reflexivity.
  - intros n Hn. rewrite !upd_nth_length in Hn.
    unfold nth_i64.
    destruct (Nat.eq_dec l1 l2) as [Heq | Hneq].
    + subst l2.
      destruct (Nat.eq_dec l1 n) as [Hn1 | Hn1].
      * subst n. rewrite !nth_upd_nth_same by (rewrite ?upd_nth_length; lia).
        rewrite !Int64.xor_assoc. f_equal. apply Int64.xor_commut.
      * rewrite !nth_upd_nth_other by lia. reflexivity.
    + destruct (Nat.eq_dec l2 n) as [Hn2 | Hn2];
        destruct (Nat.eq_dec l1 n) as [Hn1 | Hn1];
        try subst n; try contradiction;
        repeat ((rewrite nth_upd_nth_same by (rewrite ?upd_nth_length; lia)) ||
                (rewrite nth_upd_nth_other by lia));
        reflexivity.
Qed.

Lemma sha3_xor_lane_merge : forall s l v1 v2,
  length s = 25%nat ->
  (l < 25)%nat ->
  sha3_xor_lane (sha3_xor_lane s l v1) l v2 =
  sha3_xor_lane s l (Int64.xor v1 v2).
Proof.
  intros s l v1 v2 Hs Hl.
  unfold sha3_xor_lane.
  apply nth_ext with (d := Int64.zero) (d' := Int64.zero).
  - rewrite !upd_nth_length. reflexivity.
  - intros n Hn. rewrite !upd_nth_length in Hn.
    unfold nth_i64.
    destruct (Nat.eq_dec l n) as [Heq | Hneq].
    + subst n. rewrite !nth_upd_nth_same by (rewrite ?upd_nth_length; lia).
      rewrite Int64.xor_assoc. reflexivity.
    + rewrite !nth_upd_nth_other by lia. reflexivity.
Qed.

(* XORing 8 consecutive bytes into lane k equals XORing le64_of_8 into lane k! *)
Lemma sha3_xor_8bytes_eq_lane : forall s k b0 b1 b2 b3 b4 b5 b6 b7,
  length s = 25%nat ->
  (k < 25)%nat ->
  sha3_xor_bytes_from s (8 * k)%nat [b0; b1; b2; b3; b4; b5; b6; b7] =
  sha3_xor_lane s k (le64_of_8 b0 b1 b2 b3 b4 b5 b6 b7).
Proof.
  intros s k b0 b1 b2 b3 b4 b5 b6 b7 Hs Hk.
  cbn [sha3_xor_bytes_from]. unfold sha3_xor_byte.
  assert (Hd0 : ((8 * k) / 8 = k)%nat /\ ((8 * k) mod 8 = 0)%nat) by (split; [rewrite Nat.mul_comm; apply Nat.div_mul; lia | rewrite Nat.mul_comm; apply Nat.Div0.mod_mul]).
  assert (Hd1 : ((S (8 * k)) / 8 = k)%nat /\ ((S (8 * k)) mod 8 = 1)%nat).
  { replace (S (8 * k)) with (1 + k * 8)%nat by lia.
    rewrite Nat.div_add, Nat.Div0.mod_add by lia. split; reflexivity. }
  assert (Hd2 : ((S (S (8 * k))) / 8 = k)%nat /\ ((S (S (8 * k))) mod 8 = 2)%nat).
  { replace (S (S (8 * k))) with (2 + k * 8)%nat by lia.
    rewrite Nat.div_add, Nat.Div0.mod_add by lia. split; reflexivity. }
  assert (Hd3 : ((S (S (S (8 * k)))) / 8 = k)%nat /\ ((S (S (S (8 * k)))) mod 8 = 3)%nat).
  { replace (S (S (S (8 * k)))) with (3 + k * 8)%nat by lia.
    rewrite Nat.div_add, Nat.Div0.mod_add by lia. split; reflexivity. }
  assert (Hd4 : ((S (S (S (S (8 * k))))) / 8 = k)%nat /\ ((S (S (S (S (8 * k))))) mod 8 = 4)%nat).
  { replace (S (S (S (S (8 * k))))) with (4 + k * 8)%nat by lia.
    rewrite Nat.div_add, Nat.Div0.mod_add by lia. split; reflexivity. }
  assert (Hd5 : ((S (S (S (S (S (8 * k)))))) / 8 = k)%nat /\ ((S (S (S (S (S (8 * k)))))) mod 8 = 5)%nat).
  { replace (S (S (S (S (S (8 * k)))))) with (5 + k * 8)%nat by lia.
    rewrite Nat.div_add, Nat.Div0.mod_add by lia. split; reflexivity. }
  assert (Hd6 : ((S (S (S (S (S (S (8 * k))))))) / 8 = k)%nat /\ ((S (S (S (S (S (S (8 * k))))))) mod 8 = 6)%nat).
  { replace (S (S (S (S (S (S (8 * k))))))) with (6 + k * 8)%nat by lia.
    rewrite Nat.div_add, Nat.Div0.mod_add by lia. split; reflexivity. }
  assert (Hd7 : ((S (S (S (S (S (S (S (8 * k)))))))) / 8 = k)%nat /\ ((S (S (S (S (S (S (S (8 * k)))))))) mod 8 = 7)%nat).
  { replace (S (S (S (S (S (S (S (8 * k)))))))) with (7 + k * 8)%nat by lia.
    rewrite Nat.div_add, Nat.Div0.mod_add by lia. split; reflexivity. }
  destruct Hd0 as [-> ->], Hd1 as [-> ->], Hd2 as [-> ->], Hd3 as [-> ->],
           Hd4 as [-> ->], Hd5 as [-> ->], Hd6 as [-> ->], Hd7 as [-> ->].
  simpl Z.of_nat.
  rewrite !sha3_xor_lane_merge by (rewrite ?sha3_xor_lane_length; lia).
  rewrite le64_of_8_eq_xor. rewrite !Int64.xor_assoc. reflexivity.
Qed.

(* XORing a full 72-byte block byte-by-byte equals sha3_xor_block72! *)
Lemma sha3_xor_bytes_72_eq_block72 : forall s blk,
  length s = 25%nat ->
  length blk = 72%nat ->
  sha3_xor_bytes_from s 0%nat blk = sha3_xor_block72 s blk.
Proof.
  intros s blk Hs Hblk.
  assert (Hstep : forall k st,
    length st = 25%nat ->
    (k <= 9)%nat ->
    sha3_xor_bytes_from st (8 * k)%nat (skipn (8 * k)%nat blk) =
    map (fun i =>
      if (Nat.leb k i && Nat.ltb i 9%nat)%bool then
        Int64.xor (nth_i64 st i) (le64_of_bytes (slice blk (8 * i)%nat 8%nat))
      else nth_i64 st i) (seq 0 25)).
  { intros k.
    remember (9 - k)%nat as rem eqn:Hrem.
    revert k Hrem.
    induction rem as [|rem IH]; intros k Hrem st Hst Hk.
    - assert (k = 9%nat) by lia. subst k.
      rewrite skipn_all2 by lia. cbn [sha3_xor_bytes_from].
      apply nth_ext with (d := Int64.zero) (d' := Int64.zero);
        [rewrite length_map, length_seq; lia |].
      intros i Hi.
      rewrite nth_map_seq by lia.
      replace (Nat.leb 9 i && Nat.ltb i 9)%bool with false
        by (destruct (Nat.leb 9 i) eqn:E1; destruct (Nat.ltb i 9) eqn:E2;
            try reflexivity; apply Nat.leb_le in E1; apply Nat.ltb_lt in E2; lia).
      reflexivity.
    - assert (Hklt : (k < 9)%nat) by lia.
      assert (Hsk : skipn (8 * k)%nat blk =
        [ nth_byte blk (8 * k); nth_byte blk (8 * k + 1);
          nth_byte blk (8 * k + 2); nth_byte blk (8 * k + 3);
          nth_byte blk (8 * k + 4); nth_byte blk (8 * k + 5);
          nth_byte blk (8 * k + 6); nth_byte blk (8 * k + 7) ]
        ++ skipn (8 * S k)%nat blk).
      { assert (Hsl : skipn (8 * k)%nat blk =
                      firstn 8%nat (skipn (8 * k)%nat blk) ++ skipn (8 * S k)%nat blk).
        { rewrite <- firstn_skipn with (n := 8%nat) (l := skipn (8 * k)%nat blk) at 1.
          rewrite skipn_skipn. f_equal. f_equal. lia. }
        rewrite Hsl. f_equal.
        apply nth_ext with (d := Byte.zero) (d' := Byte.zero).
        - rewrite length_firstn, length_skipn. cbn [length]. lia.
        - intros j Hj. rewrite length_firstn, length_skipn in Hj.
          rewrite nth_firstn_lt by lia. rewrite nth_skipn.
          unfold nth_byte.
          do 8 (destruct j as [|j]; [cbn [nth]; f_equal; lia |]).
          lia. }
      rewrite Hsk, sha3_xor_bytes_from_app.
      simpl length.
      replace (8 * k + 8)%nat with (8 * S k)%nat by lia.
      rewrite sha3_xor_8bytes_eq_lane by lia.
      rewrite IH by (rewrite ?sha3_xor_lane_length; lia).
      apply nth_ext with (d := Int64.zero) (d' := Int64.zero);
        [rewrite !length_map, length_seq; reflexivity |].
      intros i Hi. rewrite length_map, length_seq in Hi.
      rewrite !nth_map_seq by lia.
      unfold sha3_xor_lane, nth_i64.
      destruct (Nat.eq_dec k i) as [Heq | Hneq].
      + subst i.
        rewrite nth_upd_nth_same by lia.
        replace (Nat.leb (S k) k && Nat.ltb k 9)%bool with false
          by (destruct (Nat.leb (S k) k) eqn:E; [apply Nat.leb_le in E; lia | reflexivity]).
        replace (Nat.leb k k && Nat.ltb k 9)%bool with true
          by (rewrite Nat.leb_refl, (proj2 (Nat.ltb_lt k 9)); [reflexivity | lia]).
        f_equal. unfold le64_of_bytes, nth_byte.
        repeat rewrite nth_slice by lia.
        f_equal; f_equal; lia.
      + rewrite nth_upd_nth_other by lia.
        destruct (Nat.lt_ge_cases i k) as [Hlt | Hge].
        * replace (Nat.leb (S k) i) with false by (symmetry; apply Nat.leb_gt; lia).
          replace (Nat.leb k i) with false by (symmetry; apply Nat.leb_gt; lia).
          reflexivity.
        * replace (Nat.leb (S k) i) with true by (symmetry; apply Nat.leb_le; lia).
          replace (Nat.leb k i) with true by (symmetry; apply Nat.leb_le; lia).
          reflexivity. }
  specialize (Hstep 0%nat s Hs ltac:(lia)).
  replace (8 * 0)%nat with 0%nat in Hstep by lia.
  rewrite skipn_O in Hstep. exact Hstep.
Qed.

(* Also: 9-lane iterative loop (matching sha3_512_update's k=0..8 loop) equals sha3_xor_block72! *)
Fixpoint sha3_xor_9lanes_loop (s : list int64) (blk : list byte) (k steps : nat) : list int64 :=
  match steps with
  | O => s
  | S steps' =>
      let w := le64_of_bytes (slice blk (8 * k)%nat 8%nat) in
      sha3_xor_9lanes_loop (sha3_xor_lane s k w) blk (S k) steps'
  end.

Lemma sha3_xor_9lanes_eq_block72 : forall s blk,
  length s = 25%nat ->
  sha3_xor_9lanes_loop s blk 0%nat 9%nat = sha3_xor_block72 s blk.
Proof.
  intros s blk Hs.
  assert (Hgen : forall steps k st,
    length st = 25%nat ->
    (k + steps = 9)%nat ->
    sha3_xor_9lanes_loop st blk k steps =
    map (fun i =>
      if (Nat.leb k i && Nat.ltb i 9%nat)%bool then
        Int64.xor (nth_i64 st i) (le64_of_bytes (slice blk (8 * i)%nat 8%nat))
      else nth_i64 st i) (seq 0 25)).
  { induction steps as [|steps IH]; intros k st Hst Hks; cbn [sha3_xor_9lanes_loop].
    - apply nth_ext with (d := Int64.zero) (d' := Int64.zero);
        [rewrite length_map, length_seq; lia |].
      intros i Hi.
      rewrite nth_map_seq by lia.
      replace (Nat.leb k i && Nat.ltb i 9)%bool with false
        by (destruct (Nat.leb k i) eqn:E1; destruct (Nat.ltb i 9) eqn:E2;
            try reflexivity; apply Nat.leb_le in E1; apply Nat.ltb_lt in E2; lia).
      reflexivity.
    - rewrite IH by (rewrite ?sha3_xor_lane_length; lia).
      apply nth_ext with (d := Int64.zero) (d' := Int64.zero);
        [rewrite !length_map, length_seq; reflexivity |].
      intros i Hi. rewrite length_map, length_seq in Hi.
      rewrite !nth_map_seq by lia.
      unfold sha3_xor_lane, nth_i64.
      destruct (Nat.eq_dec k i) as [Heq | Hneq].
      + subst i.
        rewrite nth_upd_nth_same by lia.
        replace (Nat.leb (S k) k && Nat.ltb k 9)%bool with false
          by (destruct (Nat.leb (S k) k) eqn:E; [apply Nat.leb_le in E; lia | reflexivity]).
        replace (Nat.leb k k && Nat.ltb k 9)%bool with true
          by (rewrite Nat.leb_refl, (proj2 (Nat.ltb_lt k 9)); [reflexivity | lia]).
        reflexivity.
      + rewrite nth_upd_nth_other by lia.
        destruct (Nat.lt_ge_cases i k) as [Hlt | Hge].
        * replace (Nat.leb (S k) i) with false by (symmetry; apply Nat.leb_gt; lia).
          replace (Nat.leb k i) with false by (symmetry; apply Nat.leb_gt; lia).
          reflexivity.
        * replace (Nat.leb (S k) i) with true by (symmetry; apply Nat.leb_le; lia).
          replace (Nat.leb k i) with true by (symmetry; apply Nat.leb_le; lia).
          reflexivity. }
  apply Hgen; lia.
Qed.

(* ---- Streaming SHA3-512 model & exact equivalence to FIPS 202 ---- *)
Record Sha3State := {
  s3_s   : list int64;
  s3_pos : nat
}.

(* Representation invariant of Sha3Ctx after absorbing `msg`:
   s = sha3_xor_bytes_from (sha3_absorb_blocks sha3_zeros (split_blocks 72 msg)) 0 rem
   pos = length rem (< 72) *)
Definition sha3_state_of_msg (msg : list byte) : Sha3State :=
  let full := split_blocks 72%nat msg in
  let rem  := skipn (72 * length full)%nat msg in
  {| s3_s   := sha3_xor_bytes_from (sha3_absorb_blocks sha3_zeros full) 0%nat rem;
     s3_pos := length rem |}.

Definition sha3_st_init : Sha3State :=
  {| s3_s := sha3_zeros; s3_pos := 0%nat |}.

Definition sha3_st_step_byte (st : Sha3State) (b : byte) : Sha3State :=
  let s1 := sha3_xor_byte (s3_s st) (s3_pos st) b in
  let pos1 := S (s3_pos st) in
  if Nat.eqb pos1 72%nat then
    {| s3_s := keccak_f1600_spec s1; s3_pos := 0%nat |}
  else
    {| s3_s := s1; s3_pos := pos1 |}.

Definition sha3_st_update (st : Sha3State) (chunk : list byte) : Sha3State :=
  fold_left sha3_st_step_byte chunk st.

Definition sha3_st_final (st : Sha3State) : list byte :=
  let s1 := sha3_xor_byte (s3_s st) (s3_pos st) (Byte.repr 0x06) in
  let s2 := sha3_xor_lane s1 8%nat (Int64.shl (Int64.repr 0x80) (Int64.repr 56)) in
  sha3_squeeze_64 (keccak_f1600_spec s2).

Lemma sha3_state_of_msg_len : forall msg,
  length (s3_s (sha3_state_of_msg msg)) = 25%nat /\
  (s3_pos (sha3_state_of_msg msg) < 72)%nat.
Proof.
  intros msg. unfold sha3_state_of_msg. cbn [s3_s s3_pos].
  split.
  - rewrite sha3_xor_bytes_from_length.
    apply sha3_absorb_blocks_length. reflexivity.
  - destruct (split_blocks_decompose byte 72%nat msg ltac:(lia)) as [rem [Heq [Hrem _]]].
    rewrite (skipn_concat_split_blocks byte 72%nat msg rem ltac:(lia) Heq).
    exact Hrem.
Qed.

Lemma sha3_st_init_eq : sha3_st_init = sha3_state_of_msg nil.
Proof. reflexivity. Qed.

Lemma sha3_st_step_byte_eq : forall msg b,
  sha3_st_step_byte (sha3_state_of_msg msg) b =
  sha3_state_of_msg (msg ++ [b]).
Proof.
  intros msg b.
  unfold sha3_st_step_byte, sha3_state_of_msg. cbn [s3_s s3_pos].
  destruct (split_blocks_decompose byte 72%nat msg ltac:(lia)) as [rem [Hmsg [Hrem Hmod]]].
  assert (Hrem_eq : skipn (72 * length (split_blocks 72%nat msg)) msg = rem)
    by (eapply skipn_concat_split_blocks; [lia | exact Hmsg]).
  rewrite Hrem_eq.
  assert (Hcat : split_blocks 72%nat (concat (split_blocks 72%nat msg)) = split_blocks 72%nat msg).
  { pose proof (split_blocks_app_exact byte 72%nat (concat (split_blocks 72%nat msg)) rem ltac:(lia) Hmod) as H1.
    rewrite (split_blocks_short byte 72%nat rem ltac:(lia) Hrem), app_nil_r, <- Hmsg in H1. symmetry. exact H1. }
  assert (Hsplit : split_blocks 72%nat (msg ++ [b]) =
                   split_blocks 72%nat msg ++ split_blocks 72%nat (rem ++ [b])).
  { rewrite Hmsg at 1. rewrite <- app_assoc.
    rewrite split_blocks_app_exact by lia. rewrite Hcat. reflexivity. }
  rewrite Hsplit.
  assert (Hxor_app :
    sha3_xor_byte (sha3_xor_bytes_from (sha3_absorb_blocks sha3_zeros (split_blocks 72%nat msg)) 0%nat rem)
                  (length rem) b =
    sha3_xor_bytes_from (sha3_absorb_blocks sha3_zeros (split_blocks 72%nat msg)) 0%nat (rem ++ [b])).
  { rewrite sha3_xor_bytes_from_app. simpl. reflexivity. }
  rewrite Hxor_app.
  destruct (Nat.eqb (S (length rem)) 72) eqn:E.
  - apply Nat.eqb_eq in E.
    assert (Hlen72 : length (rem ++ [b]) = 72%nat) by (rewrite length_app; simpl; lia).
    assert (Hsp : split_blocks 72%nat (rem ++ [b]) = [rem ++ [b]]).
    { rewrite <- (app_nil_r (rem ++ [b])) at 1.
      rewrite split_blocks_cons by lia. rewrite split_blocks_nil. reflexivity. }
    rewrite Hsp.
    unfold sha3_absorb_blocks. rewrite fold_left_app. cbn [fold_left].
    unfold sha3_absorb_block.
    rewrite length_app, Nat.mul_add_distr_l. cbn [length].
    rewrite <- concat_split_blocks_length_gen by lia.
    assert (Hskip : skipn (length (concat (split_blocks 72%nat msg)) + 72 * 1) (msg ++ [b]) = nil).
    { pattern msg at 2. rewrite Hmsg. rewrite <- app_assoc.
      rewrite skipn_app_ge by lia.
      replace (length (concat (split_blocks 72%nat msg)) + 72 * 1 -
               length (concat (split_blocks 72%nat msg)))%nat with 72%nat by lia.
      rewrite skipn_all2 by lia. reflexivity. }
    rewrite Hskip. cbn [sha3_xor_bytes_from length].
    f_equal. f_equal.
    apply sha3_xor_bytes_72_eq_block72; [| exact Hlen72].
    apply sha3_absorb_blocks_length. reflexivity.
  - apply Nat.eqb_neq in E.
    assert (Hlt72 : (length (rem ++ [b]) < 72)%nat) by (rewrite length_app; simpl; lia).
    rewrite (split_blocks_short byte 72%nat (rem ++ [b]) ltac:(lia) Hlt72).
    rewrite app_nil_r.
    assert (Hskip : skipn (72 * length (split_blocks 72%nat msg)) (msg ++ [b]) = rem ++ [b]).
    { rewrite <- concat_split_blocks_length_gen by lia.
      pattern msg at 2. rewrite Hmsg. rewrite <- app_assoc.
      apply skipn_app_prefix. }
    rewrite Hskip.
    f_equal. rewrite length_app. simpl. lia.
Qed.

Lemma sha3_st_update_eq : forall msg chunk,
  sha3_st_update (sha3_state_of_msg msg) chunk =
  sha3_state_of_msg (msg ++ chunk).
Proof.
  intros msg chunk. revert msg.
  induction chunk as [|b rest IH]; intros msg; simpl.
  - rewrite app_nil_r. reflexivity.
  - unfold sha3_st_update. simpl.
    rewrite sha3_st_step_byte_eq.
    fold (sha3_st_update (sha3_state_of_msg (msg ++ [b])) rest).
    rewrite IH, <- app_assoc. reflexivity.
Qed.

(* Fast-path full-block update equality (matching middle while loop of sha3_512_update) *)
Lemma sha3_st_update_block72 : forall msg blk,
  s3_pos (sha3_state_of_msg msg) = 0%nat ->
  length blk = 72%nat ->
  sha3_state_of_msg (msg ++ blk) =
  {| s3_s := keccak_f1600_spec (sha3_xor_block72 (s3_s (sha3_state_of_msg msg)) blk);
     s3_pos := 0%nat |}.
Proof.
  intros msg blk Hpos Hblk.
  unfold sha3_state_of_msg in *. cbn [s3_s s3_pos] in *.
  destruct (split_blocks_decompose byte 72%nat msg ltac:(lia)) as [rem [Hmsg [Hrem Hmod]]].
  assert (Hrem_eq : skipn (72 * length (split_blocks 72%nat msg)) msg = rem)
    by (eapply skipn_concat_split_blocks; [lia | exact Hmsg]).
  rewrite Hrem_eq in *.
  destruct rem; [| simpl in Hpos; lia].
  rewrite app_nil_r in Hmsg. cbn [sha3_xor_bytes_from].
  assert (Hcat : split_blocks 72%nat (concat (split_blocks 72%nat msg)) = split_blocks 72%nat msg).
  { rewrite <- Hmsg. reflexivity. }
  assert (Hsplit : split_blocks 72%nat (msg ++ blk) = split_blocks 72%nat msg ++ [blk]).
  { rewrite Hmsg at 1. rewrite split_blocks_app_exact by lia.
    rewrite Hcat. f_equal.
    rewrite <- (app_nil_r blk) at 1. rewrite split_blocks_cons by lia.
    rewrite split_blocks_nil. reflexivity. }
  rewrite Hsplit, length_app, Nat.mul_add_distr_l. cbn [length].
  unfold sha3_absorb_blocks. rewrite fold_left_app. cbn [fold_left].
  unfold sha3_absorb_block.
  assert (Hskip : skipn (72 * length (split_blocks 72%nat msg) + 72 * 1) (msg ++ blk) = nil).
  { rewrite <- concat_split_blocks_length_gen by lia.
    pattern msg at 2. rewrite Hmsg.
    rewrite skipn_app_ge by lia.
    replace (length (concat (split_blocks 72%nat msg)) + 72 * 1 -
             length (concat (split_blocks 72%nat msg)))%nat with 72%nat by lia.
    rewrite skipn_all2 by lia. reflexivity. }
  rewrite Hskip. reflexivity.
Qed.

Lemma sha3_st_final_eq : forall msg,
  sha3_st_final (sha3_state_of_msg msg) = sha3_512_spec msg.
Proof.
  intros msg.
  unfold sha3_st_final, sha3_state_of_msg, sha3_512_spec. cbn [s3_s s3_pos].
  destruct (split_blocks_decompose byte 72%nat msg ltac:(lia)) as [rem [Hmsg [Hrem Hmod]]].
  assert (Hrem_eq : skipn (72 * length (split_blocks 72%nat msg)) msg = rem)
    by (eapply skipn_concat_split_blocks; [lia | exact Hmsg]).
  rewrite Hrem_eq.
  assert (Hlen_mod : (length msg mod 72 = length rem)%nat).
  { rewrite Hmsg, length_app.
    rewrite <- (Nat.mod_small (length rem) 72) by lia.
    rewrite <- Nat.Div0.add_mod_idemp_l, Hmod, Nat.add_0_l.
    apply Nat.Div0.mod_mod. }
  assert (Hcat : split_blocks 72%nat (concat (split_blocks 72%nat msg)) = split_blocks 72%nat msg).
  { pose proof (split_blocks_app_exact byte 72%nat (concat (split_blocks 72%nat msg)) rem ltac:(lia) Hmod) as H1.
    rewrite (split_blocks_short byte 72%nat rem ltac:(lia) Hrem), app_nil_r, <- Hmsg in H1. symmetry. exact H1. }
  set (s0 := sha3_absorb_blocks sha3_zeros (split_blocks 72%nat msg)).
  assert (Hs0 : length s0 = 25%nat) by (apply sha3_absorb_blocks_length; reflexivity).
  unfold sha3_512_pad. rewrite Hlen_mod.
  f_equal.
  destruct (Nat.eqb (length rem) 71) eqn:E.
  - (* Boundary case: length rem = 71 -> 0x06 ^ 0x80 = 0x86 at byte 71 (lane 8, shift 56)! *)
    apply Nat.eqb_eq in E.
    assert (Hsp : split_blocks 72%nat (msg ++ [Byte.repr 134]) =
                  split_blocks 72%nat msg ++ [rem ++ [Byte.repr 134]]).
    { rewrite Hmsg at 1. rewrite <- app_assoc.
      rewrite split_blocks_app_exact by lia. rewrite Hcat. f_equal.
      assert (Hlen72 : length (rem ++ [Byte.repr 134]) = 72%nat) by (rewrite length_app; simpl; lia).
      rewrite <- (app_nil_r (rem ++ [Byte.repr 134])) at 1.
      rewrite split_blocks_cons by lia. rewrite split_blocks_nil. reflexivity. }
    rewrite Hsp.
    unfold sha3_absorb_blocks. rewrite fold_left_app. cbn [fold_left].
    unfold sha3_absorb_block. f_equal.
    assert (Hlen_fl : length (fold_left sha3_absorb_block (split_blocks 72%nat msg) sha3_zeros) = 25%nat)
      by (apply sha3_absorb_blocks_length; reflexivity).
    assert (Hlen72 : length (rem ++ [Byte.repr 134]) = 72%nat) by (rewrite length_app; cbn [length]; lia).
    rewrite <- sha3_xor_bytes_72_eq_block72 by (first [exact Hlen72 | exact Hlen_fl]).
    rewrite sha3_xor_bytes_from_app. cbn [sha3_xor_bytes_from Nat.add].
    rewrite E.
    unfold sha3_xor_byte. cbn [Nat.div Nat.modulo Nat.mul Z.of_nat].
    rewrite sha3_xor_lane_merge by (rewrite ?sha3_xor_bytes_from_length; lia).
    f_equal.
  - (* General case: length rem < 71 -> 0x06 at pos, 0s, 0x80 at byte 71! *)
    apply Nat.eqb_neq in E.
    set (tail := rem ++ [Byte.repr 0x06] ++ repeat Byte.zero (70 - length rem)%nat ++ [Byte.repr 0x80]).
    assert (Htail : length tail = 72%nat).
    { unfold tail. rewrite !length_app, repeat_length. cbn [length]. lia. }
    assert (Hsp : split_blocks 72%nat (msg ++ [Byte.repr 6] ++ repeat Byte.zero (70 - length rem) ++ [Byte.repr 128]) =
                  split_blocks 72%nat msg ++ [tail]).
    { rewrite Hmsg at 1. rewrite <- app_assoc.
      rewrite split_blocks_app_exact by lia. rewrite Hcat. f_equal.
      change (rem ++ [Byte.repr 6] ++ repeat Byte.zero (70 - length rem) ++ [Byte.repr 128]) with tail.
      rewrite <- (app_nil_r tail) at 1.
      rewrite split_blocks_cons by lia. rewrite split_blocks_nil. reflexivity. }
    rewrite Hsp.
    unfold sha3_absorb_blocks. rewrite fold_left_app. cbn [fold_left].
    unfold sha3_absorb_block at 1. f_equal.
    change (fold_left sha3_absorb_block (split_blocks 72%nat msg) sha3_zeros) with s0.
    rewrite <- sha3_xor_bytes_72_eq_block72 by (first [exact Htail | exact Hs0]).
    unfold tail.
    rewrite sha3_xor_bytes_from_app.
    rewrite sha3_xor_bytes_from_app.
    rewrite sha3_xor_bytes_from_app.
    cbn [sha3_xor_bytes_from length]. rewrite repeat_length.
    rewrite sha3_xor_bytes_from_zeros by (repeat (rewrite sha3_xor_byte_length || rewrite sha3_xor_bytes_from_length); lia).
    replace (0 + length rem + 1 + (70 - length rem))%nat with 71%nat by lia.
    replace (0 + length rem)%nat with (length rem) by lia.
    unfold sha3_xor_byte at 2. cbn [Nat.div Nat.modulo Nat.mul Z.of_nat].
    reflexivity.
Qed.

Theorem sha3_512_stream_eq_spec : forall chunks,
  sha3_st_final (fold_left sha3_st_update chunks sha3_st_init) =
  sha3_512_spec (concat chunks).
Proof.
  intros chunks.
  assert (Hfold : forall cs acc,
    fold_left sha3_st_update cs (sha3_state_of_msg acc) =
    sha3_state_of_msg (acc ++ concat cs)).
  { induction cs as [|c cs IH]; intros acc; simpl.
    - rewrite app_nil_r. reflexivity.
    - rewrite sha3_st_update_eq, IH, app_assoc. reflexivity. }
  rewrite sha3_st_init_eq, Hfold, app_nil_l.
  apply sha3_st_final_eq.
Qed.

(* ---- Official NIST FIPS 202 SHA3-512 Test Vectors (machine-checked inside Coq!) ---- *)
Lemma sha3_512_nist_empty :
  sha3_512_spec nil =
  hex_to_bytes
    ("a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6" ++
     "15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26")%string.
Proof. apply list_byte_eqb_eq. vm_compute. reflexivity. Qed.

Lemma sha3_512_nist_abc :
  sha3_512_spec (ascii_to_bytes "abc"%string) =
  hex_to_bytes
    ("b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e" ++
     "10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0")%string.
Proof. apply list_byte_eqb_eq. vm_compute. reflexivity. Qed.

Lemma sha3_512_nist_896bit :
  sha3_512_spec (ascii_to_bytes
    "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"%string) =
  hex_to_bytes
    ("afebb2ef542e6579c50cad06d2e578f9f8dd6881d7dc824d26360feebf18a4fa" ++
     "73e3261122948efcfd492e74e82e2189ed0fb440d187f382270cb455f21dd185")%string.
Proof. apply list_byte_eqb_eq. vm_compute. reflexivity. Qed.
