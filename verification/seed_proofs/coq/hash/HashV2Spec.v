(* HashV2Spec.v: Pure mathematical specification of Wrela's tagged dual-hash
   hv2_spec(tag, msg) = FIPS180_4_SHA512(tag || msg) || FIPS202_SHA3_512(tag || msg)
   and streaming equivalence. *)

From Coq Require Import List ZArith Lia.
From compcert Require Import Coqlib Integers.
Require Import ByteOps Sha512Spec Sha3Spec.
Import ListNotations.

Definition hv2_spec (tag msg : list byte) : list byte :=
  sha512_spec (tag ++ msg) ++ sha3_512_spec (tag ++ msg).

Lemma hv2_spec_length : forall tag msg,
  length (hv2_spec tag msg) = 128%nat.
Proof.
  intros tag msg. unfold hv2_spec.
  rewrite length_app, sha512_spec_length, sha3_512_spec_length.
  reflexivity.
Qed.

Record Hv2State := {
  hv2_s512 : Sha512State;
  hv2_s3   : Sha3State
}.

Definition hv2_state_of_msg (acc : list byte) : Hv2State :=
  {| hv2_s512 := sha512_state_of_msg acc;
     hv2_s3   := sha3_state_of_msg acc |}.

Definition hv2_st_init (tag : list byte) : Hv2State :=
  {| hv2_s512 := sha512_st_update sha512_st_init tag;
     hv2_s3   := sha3_st_update sha3_st_init tag |}.

Definition hv2_st_update (st : Hv2State) (chunk : list byte) : Hv2State :=
  {| hv2_s512 := sha512_st_update (hv2_s512 st) chunk;
     hv2_s3   := sha3_st_update (hv2_s3 st) chunk |}.

Definition hv2_st_final (st : Hv2State) : list byte :=
  sha512_st_final (hv2_s512 st) ++ sha3_st_final (hv2_s3 st).

Lemma hv2_st_init_eq : forall tag,
  hv2_st_init tag = hv2_state_of_msg tag.
Proof.
  intros tag. unfold hv2_st_init, hv2_state_of_msg.
  rewrite sha512_st_init_eq, sha512_st_update_eq, app_nil_l.
  rewrite sha3_st_init_eq, sha3_st_update_eq, app_nil_l.
  reflexivity.
Qed.

Lemma hv2_st_update_eq : forall acc chunk,
  hv2_st_update (hv2_state_of_msg acc) chunk =
  hv2_state_of_msg (acc ++ chunk).
Proof.
  intros acc chunk. unfold hv2_st_update, hv2_state_of_msg. simpl.
  rewrite sha512_st_update_eq, sha3_st_update_eq.
  reflexivity.
Qed.

Lemma hv2_st_final_eq : forall tag msg,
  hv2_st_final (hv2_state_of_msg (tag ++ msg)) = hv2_spec tag msg.
Proof.
  intros tag msg. unfold hv2_st_final, hv2_state_of_msg, hv2_spec. simpl.
  rewrite sha512_st_final_eq, sha3_st_final_eq.
  reflexivity.
Qed.

Theorem hv2_stream_eq_spec : forall tag chunks,
  hv2_st_final (fold_left hv2_st_update chunks (hv2_st_init tag)) =
  hv2_spec tag (concat chunks).
Proof.
  intros tag chunks.
  assert (Hfold : forall cs acc,
    fold_left hv2_st_update cs (hv2_state_of_msg acc) =
    hv2_state_of_msg (acc ++ concat cs)).
  { induction cs as [|c cs IH]; intros acc; simpl.
    - rewrite app_nil_r. reflexivity.
    - rewrite hv2_st_update_eq, IH, app_assoc. reflexivity. }
  rewrite hv2_st_init_eq, Hfold.
  apply hv2_st_final_eq.
Qed.
