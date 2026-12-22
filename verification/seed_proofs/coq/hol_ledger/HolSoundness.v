(* ========================================================================== *)
(* Wrela Stage 4 PR-51 Shard 7: Kernel State, KernelInvariant, 14 ProofOps,   *)
(* Reflective Checker Registration & Admission, TxMark Rollback, and          *)
(* Hash-Collision Guards (core/seed/hol.c, ABI §§3.5, 4.6, 5.7 (d))           *)
(*                                                                            *)
(* Zero local axioms: uses only standard Coq (`ClassicalEpsilon`,             *)
(* `FunctionalExtensionality`) and `ProofIrrelevance`.                        *)
(* ========================================================================== *)

From Coq Require Import Bool List Arith ZArith Lia PeanoNat
                        ClassicalEpsilon FunctionalExtensionality.
From Coq Require Import ProofIrrelevance.
From WrelaHolLedger Require Import HolModel.

Import ListNotations.
Open Scope Z_scope.


(* -------------------------------------------------------------------------- *)
(* 1. Locked Error Codes, Capacity/DoS Caps, and Pinned Constants (core.h)    *)
(* -------------------------------------------------------------------------- *)

Definition OK                 : Z := 0.
Definition ERR_DECODE         : Z := -1.
Definition ERR_LIMIT          : Z := -2.
Definition ERR_UNKNOWN        : Z := -3.
Definition ERR_DUPLICATE      : Z := -4.
Definition ERR_TYPE           : Z := -5.
Definition ERR_RULE           : Z := -6.
Definition ERR_AXIOM          : Z := -7.
Definition ERR_HASH_COLLISION : Z := -8.
Definition ERR_PIN            : Z := -9.
Definition ERR_SHAPE          : Z := -10.
Definition ERR_VACUOUS        : Z := -11.
Definition ERR_REJECT         : Z := -12.
Definition ERR_LEDGER         : Z := -13.

Definition MAX_AST_DEPTH   : Z := 1024.
Definition MAX_TY_ARITY    : Z := 64.
Definition MAX_SUBST_LEN   : Z := 4096.
Definition MAX_CANON_BYTES : Z := 4194304.
Definition MAX_HOLB_BYTES  : Z := 16777216.
Definition MAX_RECORDS     : Z := 4194304.
Definition MAX_PROOF_OPS   : Z := 262144.
Definition MAX_CHK_INSTRS  : Z := 65536.
Definition MAX_CHK_REFS    : Z := 256.
Definition MAX_CHK_FUEL    : Z := 4294967296. (* 0x100000000 *)
Definition MAX_CHK_ENV     : Z := 4194304.
Definition VM_ACCEPT       : Z   := 1.

(* Exact 128-byte v2:sha512+sha3_512 defgraph pin (core/seed/hol.c:5-14). *)
Definition PIN_REFLECT_DEFGRAPH_BYTES : list Z := [
  191; 169;  80;   9;  33; 249; 241;  87; 103; 142;   2; 176; 206; 209;  98; 239;
   69; 130; 107; 186; 157;   4;  33;  90;  70;  82;  33; 239; 238; 227; 230;  95;
  136; 132; 215; 221; 116; 215;  64;  95; 205; 240; 223; 119; 140;  90;  11; 250;
   42; 122;  42;  10; 211;  67;  11; 138; 199; 196;   3; 128; 225;  30;  34; 100;
  212; 136;  74;  30; 137; 227;  87; 244;  35;  92; 167;  54;  65; 151; 161; 202;
   24; 225; 128; 244; 252; 166;  61;  39; 207; 153; 150; 227; 155; 223; 243;  81;
  138; 122;  90; 170;  69; 186; 133; 200;  61;  23; 188; 201;  86; 252; 241;  81;
   86; 231; 254;  83; 238;  33; 162;  95;   0;  55; 227;  72; 138; 118; 209; 163
].

Lemma PIN_REFLECT_DEFGRAPH_length : length PIN_REFLECT_DEFGRAPH_BYTES = 128%nat.
Proof. reflexivity. Qed.

(* Exact 25 reflection root external IDs (core/seed/hol.c:19-23). *)
Definition ROOT_EXTS_LIST : list Z := [
  806354944; (* 0x30100000: C_PROV_HOLW *)
  806420480; (* 0x30110000: C_VM_RUN *)
  806420481; (* 0x30110001: C_MK_ENV *)
  806420482; (* 0x30110002: C_VM_ACCEPT *)
  806420483; (* 0x30110003: C_BYTES_LEN *)
  806420484; (* 0x30110004: C_NAT_ZERO *)
  806420497; (* 0x30110011: C_PROG_SINGLE *)
  806420498; (* 0x30110012: C_PROG_CONCAT *)
  806420499; (* 0x30110013: C_W32 *)
  806420512; (* 0x30110020: C_NIB_0 *)
  806420513; (* 0x30110021: C_NIB_1 *)
  806420514; (* 0x30110022: C_NIB_2 *)
  806420515; (* 0x30110023: C_NIB_3 *)
  806420516; (* 0x30110024: C_NIB_4 *)
  806420517; (* 0x30110025: C_NIB_5 *)
  806420518; (* 0x30110026: C_NIB_6 *)
  806420519; (* 0x30110027: C_NIB_7 *)
  806420520; (* 0x30110028: C_NIB_8 *)
  806420521; (* 0x30110029: C_NIB_9 *)
  806420522; (* 0x3011002A: C_NIB_A *)
  806420523; (* 0x3011002B: C_NIB_B *)
  806420524; (* 0x3011002C: C_NIB_C *)
  806420525; (* 0x3011002D: C_NIB_D *)
  806420526; (* 0x3011002E: C_NIB_E *)
  806420527  (* 0x3011002F: C_NIB_F *)
].

Lemma ROOT_EXTS_length : length ROOT_EXTS_LIST = 25%nat.
Proof. reflexivity. Qed.

(* -------------------------------------------------------------------------- *)
(* 2. Digests, List Equality Helpers, and Axiom-Bit Checks                    *)
(* -------------------------------------------------------------------------- *)

Definition Digest128 : Type := list Z.

Fixpoint Zlist_eqb (l1 l2 : list Z) : bool :=
  match l1, l2 with
  | nil, nil => true
  | x :: xs, y :: ys => Z.eqb x y && Zlist_eqb xs ys
  | _, _ => false
  end.

Lemma Zlist_eqb_eq : forall l1 l2, Zlist_eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [| x xs IH]; intros [| y ys]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - rewrite andb_true_iff in H; destruct H as [H1 H2].
    apply Z.eqb_eq in H1; apply IH in H2; subst; reflexivity.
  - inversion H; subst; rewrite andb_true_iff; split; [apply Z.eqb_eq | apply IH]; reflexivity.
Qed.

Lemma Zlist_eq_dec : forall l1 l2 : list Z, {l1 = l2} + {l1 <> l2}.
Proof.
  intros l1 l2. destruct (Zlist_eqb l1 l2) eqn:E.
  - left; apply Zlist_eqb_eq; exact E.
  - right; intro H; apply Zlist_eqb_eq in H; rewrite H in E; discriminate.
Qed.

Definition ZERO_DIGEST128 : Digest128 := repeat 0 128%nat.

Definition axioms_allowed (ax : Z) : bool :=
  Z.eqb (Z.land ax (Z.lnot ALLOWED_AXIOMS)) 0.

Lemma axioms_allowed_0 : axioms_allowed 0 = true.
Proof. reflexivity. Qed.

Lemma axioms_allowed_eta : axioms_allowed AX_ETA = true.
Proof. reflexivity. Qed.

Lemma axioms_allowed_choice : axioms_allowed AX_CHOICE = true.
Proof. reflexivity. Qed.

Lemma axioms_allowed_infinity : axioms_allowed AX_INFINITY = true.
Proof. reflexivity. Qed.

Lemma axioms_allowed_all : axioms_allowed ALLOWED_AXIOMS = true.
Proof. reflexivity. Qed.

Lemma axioms_allowed_lor : forall a b,
  axioms_allowed a = true -> axioms_allowed b = true ->
  axioms_allowed (Z.lor a b) = true.
Proof.
  unfold axioms_allowed. intros a b Ha Hb.
  apply Z.eqb_eq in Ha; apply Z.eqb_eq in Hb; apply Z.eqb_eq.
  rewrite Z.land_lor_distr_l, Ha, Hb. reflexivity.
Qed.

Hint Resolve axioms_allowed_0 axioms_allowed_eta axioms_allowed_choice axioms_allowed_infinity axioms_allowed_all axioms_allowed_lor : core.

(* -------------------------------------------------------------------------- *)
(* 3. Kernel State, Transactional Mark, and Pure Hash/VM Oracles              *)
(* -------------------------------------------------------------------------- *)

Record CtorEntry : Type := mkCtorEntry {
  ce_ext   : Z;
  ce_arity : nat;
  ce_kind  : Z
}.

Record ConstEntry : Type := mkConstEntry {
  ke_ext   : Z;
  ke_arity : nat;
  ke_kind  : Z;
  ke_ty    : HTy;
  ke_rhs   : option HTm;
  ke_owner : option Z
}.

Record ThmEntry : Type := mkThmEntry {
  te_digest : Digest128;
  te_concl  : HTm;
  te_axioms : Z
}.

Record CheckerEntry : Type := mkCheckerEntry {
  cke_hash      : Digest128;
  cke_code      : list Z;
  cke_n_instrs  : nat;
  cke_sound_thm : nat
}.

Record StepThm : Type := mkStepThm {
  st_hyps   : list HTm;
  st_concl  : HTm;
  st_axioms : Z
}.

Record KernelState : Type := mkKernelState {
  ks_ctors     : list CtorEntry;
  ks_consts    : list ConstEntry;
  ks_thms      : list ThmEntry;
  ks_checkers  : list CheckerEntry;
  ks_steps     : list StepThm;
  ks_tip       : Digest128;
  ks_n_entries : nat
}.

Record TxMark : Type := mkTxMark {
  tm_n_ctors    : nat;
  tm_n_consts   : nat;
  tm_n_thms     : nat;
  tm_n_checkers : nat
}.

(* Hash oracle parameterized over KernelState (zero collision-resistance axioms!). *)
Record HashOracle : Type := mkHashOracle {
  ho_thm      : list Z -> Digest128;
  ho_prog     : nat -> list Z -> Digest128;
  ho_defgraph : KernelState -> Digest128;
  ho_blob     : Z -> list Z -> Digest128;
  ho_ledger   : Digest128 -> list Z -> Digest128
}.

(* ChkISA VM oracle modeling CompCert-verified vm_run (zero local axioms). *)
Record VmOracle : Type := mkVmOracle {
  vo_run : list Z -> nat -> list Z -> Z -> Z
}.

(* Lookup helpers matching hol_find_ctor / hol_find_const / hol_find_thm / find_chk. *)
Fixpoint lookup_ctor_entries (l : list CtorEntry) (e : Z) : option nat :=
  match l with
  | nil => None
  | c :: tl => if Z.eqb (ce_ext c) e then Some (ce_arity c) else lookup_ctor_entries tl e
  end.

Fixpoint lookup_const_entries (l : list ConstEntry) (e : Z) : option (nat * HTy) :=
  match l with
  | nil => None
  | c :: tl => if Z.eqb (ke_ext c) e then Some (ke_arity c, ke_ty c) else lookup_const_entries tl e
  end.

Fixpoint find_thm_idx_aux (l : list ThmEntry) (d : Digest128) (i : nat) : option nat :=
  match l with
  | nil => None
  | t :: tl => if Zlist_eqb (te_digest t) d then Some i else find_thm_idx_aux tl d (S i)
  end.

Definition hol_find_thm (st : KernelState) (d : Digest128) : option nat :=
  find_thm_idx_aux (ks_thms st) d 0%nat.

Fixpoint find_chk_idx_aux (l : list CheckerEntry) (d : Digest128) (i : nat) : option nat :=
  match l with
  | nil => None
  | c :: tl => if Zlist_eqb (cke_hash c) d then Some i else find_chk_idx_aux tl d (S i)
  end.

Definition hol_find_chk (st : KernelState) (d : Digest128) : option nat :=
  find_chk_idx_aux (ks_checkers st) d 0%nat.

Definition ks_sig (st : KernelState) : HolSig := {|
  sig_ctors  := lookup_ctor_entries (ks_ctors st);
  sig_consts := lookup_const_entries (ks_consts st)
|}.

Lemma find_thm_idx_aux_spec : forall l d base idx,
  find_thm_idx_aux l d base = Some idx ->
  (base <= idx)%nat /\ (idx - base < length l)%nat /\
  exists e, nth_error l (idx - base) = Some e /\ te_digest e = d.
Proof.
  induction l as [| h tl IH]; intros d base idx H; simpl in H; [discriminate |].
  destruct (Zlist_eqb (te_digest h) d) eqn:E.
  - inversion H; subst. apply Zlist_eqb_eq in E.
    repeat split; [lia | simpl; lia |].
    replace (idx - idx)%nat with 0%nat by lia. exists h; simpl; auto.
  - apply IH in H. destruct H as [Hle [Hlt [e [Hnth Hd]]]].
    repeat split; [lia | simpl; lia |].
    destruct (idx - base)%nat as [| k] eqn:Hk; [lia |].
    replace k with (idx - S base)%nat by lia. exists e; simpl; auto.
Qed.

Lemma hol_find_thm_spec : forall st d idx,
  hol_find_thm st d = Some idx ->
  (idx < length (ks_thms st))%nat /\
  exists e, nth_error (ks_thms st) idx = Some e /\ te_digest e = d.
Proof.
  intros st d idx H. apply find_thm_idx_aux_spec in H.
  destruct H as [_ [Hlt Hnth]]. rewrite Nat.sub_0_r in *. auto.
Qed.

Lemma find_chk_idx_aux_spec : forall l d base idx,
  find_chk_idx_aux l d base = Some idx ->
  (base <= idx)%nat /\ (idx - base < length l)%nat /\
  exists e, nth_error l (idx - base) = Some e /\ cke_hash e = d.
Proof.
  induction l as [| h tl IH]; intros d base idx H; simpl in H; [discriminate |].
  destruct (Zlist_eqb (cke_hash h) d) eqn:E.
  - inversion H; subst. apply Zlist_eqb_eq in E.
    repeat split; [lia | simpl; lia |].
    replace (idx - idx)%nat with 0%nat by lia. exists h; simpl; auto.
  - apply IH in H. destruct H as [Hle [Hlt [e [Hnth Hd]]]].
    repeat split; [lia | simpl; lia |].
    destruct (idx - base)%nat as [| k] eqn:Hk; [lia |].
    replace k with (idx - S base)%nat by lia. exists e; simpl; auto.
Qed.

Lemma hol_find_chk_spec : forall st d idx,
  hol_find_chk st d = Some idx ->
  (idx < length (ks_checkers st))%nat /\
  exists e, nth_error (ks_checkers st) idx = Some e /\ cke_hash e = d.
Proof.
  intros st d idx H. apply find_chk_idx_aux_spec in H.
  destruct H as [_ [Hlt Hnth]]. rewrite Nat.sub_0_r in *. auto.
Qed.

Lemma lookup_ctor_app_fresh : forall l c x,
  lookup_ctor_entries l (ce_ext x) = None ->
  lookup_ctor_entries (l ++ [x]) c =
    if Z.eqb c (ce_ext x) then Some (ce_arity x) else lookup_ctor_entries l c.
Proof.
  induction l as [| h tl IH]; intros c x Hfresh; simpl in *.
  - rewrite Z.eqb_sym. reflexivity.
  - destruct (Z.eqb (ce_ext h) (ce_ext x)) eqn:E1; [discriminate |].
    destruct (Z.eqb (ce_ext h) c) eqn:E2.
    + apply Z.eqb_eq in E2; subst c. rewrite E1. reflexivity.
    + apply IH; exact Hfresh.
Qed.

Lemma lookup_const_app_fresh : forall l c x,
  lookup_const_entries l (ke_ext x) = None ->
  lookup_const_entries (l ++ [x]) c =
    if Z.eqb c (ke_ext x) then Some (ke_arity x, ke_ty x) else lookup_const_entries l c.
Proof.
  induction l as [| h tl IH]; intros c x Hfresh; simpl in *.
  - rewrite Z.eqb_sym. reflexivity.
  - destruct (Z.eqb (ke_ext h) (ke_ext x)) eqn:E1; [discriminate |].
    destruct (Z.eqb (ke_ext h) c) eqn:E2.
    + apply Z.eqb_eq in E2; subst c. rewrite E1. reflexivity.
    + apply IH; exact Hfresh.
Qed.

(* -------------------------------------------------------------------------- *)
(* 4. core_c_new, hol_mark, hol_rollback (core/seed/hol.c:55-68, 535-545)     *)
(* -------------------------------------------------------------------------- *)

Definition core_c_new : KernelState := {|
  ks_ctors := [
    mkCtorEntry EXT_TY_BOOL 0%nat 0;
    mkCtorEntry EXT_TY_FUN  2%nat 0;
    mkCtorEntry EXT_TY_IND  0%nat 0
  ];
  ks_consts := [
    mkConstEntry EXT_CONST_EQ     1%nat 0 (ty_fun (HTyVar 0%nat) (ty_fun (HTyVar 0%nat) ty_bool)) None None;
    mkConstEntry EXT_CONST_CHOICE 1%nat 0 (ty_fun (ty_fun (HTyVar 0%nat) ty_bool) (HTyVar 0%nat)) None None
  ];
  ks_thms      := nil;
  ks_checkers  := nil;
  ks_steps     := nil;
  ks_tip       := ZERO_DIGEST128;
  ks_n_entries := 0%nat
|}.

Lemma ks_sig_core_c_new : ks_sig core_c_new = init_sig.
Proof.
  unfold ks_sig, core_c_new, init_sig.
  f_equal; apply functional_extensionality; intro c;
    destruct c as [| p | p]; try reflexivity;
    destruct p as [p | p |]; try reflexivity;
    destruct p; reflexivity.
Qed.

Definition hol_mark (st : KernelState) : TxMark := {|
  tm_n_ctors    := length (ks_ctors st);
  tm_n_consts   := length (ks_consts st);
  tm_n_thms     := length (ks_thms st);
  tm_n_checkers := length (ks_checkers st)
|}.

Definition hol_rollback (st : KernelState) (m : TxMark) : KernelState := {|
  ks_ctors     := firstn (tm_n_ctors m) (ks_ctors st);
  ks_consts    := firstn (tm_n_consts m) (ks_consts st);
  ks_thms      := firstn (tm_n_thms m) (ks_thms st);
  ks_checkers  := firstn (tm_n_checkers m) (ks_checkers st);
  ks_steps     := nil;
  ks_tip       := ks_tip st;
  ks_n_entries := ks_n_entries st
|}.

Definition state_prefix (st st' : KernelState) : Prop :=
  (exists dt, ks_ctors st' = ks_ctors st ++ dt) /\
  (exists dk, ks_consts st' = ks_consts st ++ dk) /\
  (exists dh, ks_thms st' = ks_thms st ++ dh) /\
  (exists dc, ks_checkers st' = ks_checkers st ++ dc) /\
  ks_tip st' = ks_tip st /\
  ks_n_entries st' = ks_n_entries st.

Lemma state_prefix_refl : forall st, state_prefix st st.
Proof.
  intro st. repeat split; try (exists nil; rewrite app_nil_r; reflexivity); reflexivity.
Qed.

Lemma state_prefix_trans : forall s1 s2 s3,
  state_prefix s1 s2 -> state_prefix s2 s3 -> state_prefix s1 s3.
Proof.
  intros s1 s2 s3
    [[dt1 Hct1] [[dk1 Hcn1] [[dh1 Hth1] [[dc1 Hck1] [Htip1 Hne1]]]]]
    [[dt2 Hct2] [[dk2 Hcn2] [[dh2 Hth2] [[dc2 Hck2] [Htip2 Hne2]]]]].
  repeat split.
  - exists (dt1 ++ dt2). rewrite Hct2, Hct1, app_assoc; reflexivity.
  - exists (dk1 ++ dk2). rewrite Hcn2, Hcn1, app_assoc; reflexivity.
  - exists (dh1 ++ dh2). rewrite Hth2, Hth1, app_assoc; reflexivity.
  - exists (dc1 ++ dc2). rewrite Hck2, Hck1, app_assoc; reflexivity.
  - congruence.
  - congruence.
Qed.

Lemma firstn_app_exact : forall {A} (l1 l2 : list A),
  firstn (length l1) (l1 ++ l2) = l1.
Proof.
  intros A l1 l2. rewrite firstn_app, firstn_all, Nat.sub_diag. simpl.
  rewrite app_nil_r. reflexivity.
Qed.

Theorem hol_rollback_exact : forall st st',
  state_prefix st st' ->
  let rb := hol_rollback st' (hol_mark st) in
  ks_ctors rb = ks_ctors st /\
  ks_consts rb = ks_consts st /\
  ks_thms rb = ks_thms st /\
  ks_checkers rb = ks_checkers st /\
  ks_tip rb = ks_tip st /\
  ks_n_entries rb = ks_n_entries st.
Proof.
  intros st st' [[dt Hct] [[dk Hcn] [[dh Hth] [[dc Hck] [Htip Hne]]]]].
  unfold hol_rollback, hol_mark; simpl.
  rewrite Hct, Hcn, Hth, Hck, !firstn_app_exact.
  repeat split; auto.
Qed.

(* -------------------------------------------------------------------------- *)
(* 5. Reflection Template S_expected(code) & VM Environment Layout            *)
(*    (core/seed/hol.c:493-526, ABI §§3.2, 3.5)                               *)
(* -------------------------------------------------------------------------- *)

Definition is_fun_ty (ty : HTy) : option (HTy * HTy) :=
  match ty with
  | HTyApp c [d; r] => if Z.eqb c EXT_TY_FUN then Some (d, r) else None
  | _ => None
  end.

Lemma is_fun_ty_spec : forall ty d r,
  is_fun_ty ty = Some (d, r) -> ty = ty_fun d r.
Proof.
  intros ty d r H. unfold is_fun_ty in H.
  destruct ty; try discriminate.
  destruct args as [| a [| b [| c rest]]]; try discriminate.
  destruct (Z.eqb ctor_ext EXT_TY_FUN) eqn:E; [| discriminate].
  apply Z.eqb_eq in E. inversion H; subst. reflexivity.
Qed.

Definition le32_read (code : list Z) (i : nat) : Z :=
  let b0 := nth (4 * i)     code 0 in
  let b1 := nth (4 * i + 1) code 0 in
  let b2 := nth (4 * i + 2) code 0 in
  let b3 := nth (4 * i + 3) code 0 in
  Z.lor b0 (Z.lor (Z.shiftl b1 8) (Z.lor (Z.shiftl b2 16) (Z.shiftl b3 24))).

Fixpoint mk_w32_nibbles (w : Z) (k : nat) (acc : HTm) : HTm :=
  match k with
  | O => acc
  | S k' =>
      let j := (8 - S k')%nat in
      let nib := Z.land (Z.shiftr w (4 * Z.of_nat j)) 15 in
      let nib_ext := 806420512 + nib in
      mk_w32_nibbles w k' (HTmApp acc (HTmConst nib_ext nil))
  end.

Definition mk_instr_tm (w : Z) : HTm :=
  let w32_tm := mk_w32_nibbles w 8%nat (HTmConst 806420499 nil) in
  HTmApp (HTmConst 806420497 nil) w32_tm.

Fixpoint pairwise_step (xs : list HTm) : list HTm :=
  match xs with
  | a :: b :: rest =>
      HTmApp (HTmApp (HTmConst 806420498 nil) a) b :: pairwise_step rest
  | _ => xs
  end.

Fixpoint pairwise_reduce (fuel : nat) (xs : list HTm) : HTm :=
  match xs with
  | nil => HTmConst 806420497 nil
  | [x] => x
  | _ =>
      match fuel with
      | O => hd (HTmConst 806420497 nil) xs
      | S f' => pairwise_reduce f' (pairwise_step xs)
      end
  end.

Definition build_prog_tm (code : list Z) (ni : nat) : HTm :=
  let leaves := map (fun i => mk_instr_tm (le32_read code i)) (seq 0%nat ni) in
  pairwise_reduce ni leaves.

Fixpoint check_nib_chain (n : nat) (t_nib : HTy) (r : HTy) : option HTy :=
  match n with
  | O => Some r
  | S n' =>
      match is_fun_ty r with
      | Some (d, r') => if HTy_eqb d t_nib then check_nib_chain n' t_nib r' else None
      | None => None
      end
  end.

Fixpoint check_nib_consts (sig : HolSig) (t_nib : HTy) (i n : nat) : bool :=
  match n with
  | O => true
  | S n' =>
      match sig_consts sig (806420512 + Z.of_nat i) with
      | Some (0%nat, ty) => HTy_eqb ty t_nib && check_nib_consts sig t_nib (S i) n'
      | _ => false
      end
  end.

(* Exact mirror of core/seed/hol.c:493-513 build_template(). *)
Definition build_template (sig : HolSig) (code : list Z) (ni : nat) : option HTm :=
  if Nat.eqb ni 0%nat then None
  else
  match sig_consts sig 806354944, (* C_PROV_HOLW *)
        sig_consts sig 806420480, (* C_VM_RUN *)
        sig_consts sig 806420481, (* C_MK_ENV *)
        sig_consts sig 806420482, (* C_VM_ACCEPT *)
        sig_consts sig 806420483, (* C_BYTES_LEN *)
        sig_consts sig 806420484, (* C_NAT_ZERO *)
        sig_consts sig 806420497, (* C_PROG_SINGLE *)
        sig_consts sig 806420498, (* C_PROG_CONCAT *)
        sig_consts sig 806420499, (* C_W32 *)
        sig_consts sig 806420512  (* C_NIB_0 *)
  with
  | Some (0%nat, ty0), Some (0%nat, ty1), Some (0%nat, ty2), Some (0%nat, ty3),
    Some (0%nat, ty4), Some (0%nat, ty5), Some (0%nat, ty6), Some (0%nat, ty7),
    Some (0%nat, ty8), Some (0%nat, t_nib) =>
      match is_fun_ty ty0 with
      | Some (t_b, r0) =>
        if negb (HTy_eqb r0 ty_bool) then None else
        match is_fun_ty ty1 with
        | Some (t_p, r1a) =>
          match is_fun_ty r1a with
          | Some (d1b, r1b) =>
            if negb (HTy_eqb d1b t_b) then None else
            match is_fun_ty r1b with
            | Some (t_w, t_res) =>
              if negb (HTy_eqb ty2 (ty_fun t_b (ty_fun t_b (ty_fun t_b t_b)))) then None else
              if negb (HTy_eqb ty3 t_res) then None else
              match is_fun_ty ty4 with
              | Some (d4, t_nat) =>
                if negb (HTy_eqb d4 t_b) then None else
                if negb (HTy_eqb ty5 t_nat) then None else
                match is_fun_ty ty6 with
                | Some (t_w32, r6) =>
                  if negb (HTy_eqb r6 t_p) then None else
                  if negb (HTy_eqb ty7 (ty_fun t_p (ty_fun t_p t_p))) then None else
                  match check_nib_chain 8%nat t_nib ty8 with
                  | Some r8 =>
                    if negb (HTy_eqb r8 t_w32) then None else
                    if negb (check_nib_consts sig t_nib 0%nat 16%nat) then None else
                    let prog_tm := build_prog_tm code ni in
                    let fh := HTmFVar 0 t_b in
                    let fp := HTmFVar 1 t_b in
                    let fc := HTmFVar 2 t_b in
                    let ff := HTmFVar 3 t_w in
                    let a1 := tm_eq t_nat (HTmApp (HTmConst 806420483 nil) fh) (HTmConst 806420484 nil) in
                    let env := HTmApp (HTmApp (HTmApp (HTmConst 806420481 nil) fh) fp) fc in
                    let run := HTmApp (HTmApp (HTmApp (HTmConst 806420480 nil) prog_tm) env) ff in
                    let a2 := tm_eq t_res run (HTmConst 806420482 nil) in
                    let a3 := HTmApp (HTmConst 806354944 nil) fp in
                    let bd := tm_imp a1 (tm_imp a2 a3) in
                    Some (tm_forall 0 t_b (tm_forall 1 t_b (tm_forall 2 t_b (tm_forall 3 t_w bd))))
                  | None => None
                  end
                | None => None
                end
              | None => None
              end
            | None => None
            end
          | None => None
          end
        | None => None
        end
      | None => None
      end
  | _, _, _, _, _, _, _, _, _, _ => None
  end.

(* VM environment layout (core/seed/hol.c:519-525):
   claim_hash (128B) || le32(pkg_len) || le32(cert_len) || pkg_bytes || cert_bytes *)
Definition mk_vm_env (claim_hash : Digest128) (pkg_bytes cert : list Z) : list Z :=
  claim_hash ++
  le32_bytes (Z.of_nat (length pkg_bytes)) ++
  le32_bytes (Z.of_nat (length cert)) ++
  pkg_bytes ++
  cert.

(* Model-independent checker soundness property:
   any accepted well-formed ClaimPkg satisfies semantic Prov_HOLW! *)
Definition CheckerSemSound (HO : HashOracle) (VO : VmOracle) (code : list Z) (ni : nat) : Prop :=
  forall (p : ClaimPkg) (cert : list Z) (fuel : Z),
    pkg_in_range p ->
    0 <= fuel <= MAX_CHK_FUEL ->
    VO.(vo_run) code ni
      (mk_vm_env (HO.(ho_thm) (canon_term (pkg_claim p))) (encode_pkg p) cert) fuel = VM_ACCEPT ->
    C_PROV_HOLW_sem (encode_pkg p).

(* Obligation (a)+(b)+(c) pinned reflection bridge:
   Whenever `ho_defgraph st = PIN_REFLECT_DEFGRAPH_BYTES`, the 25 pinned roots
   interpret `S_expected(code)` faithfully w.r.t. `vo_run` and `C_PROV_HOLW_sem`. *)
Definition PinnedReflectSpec (HO : HashOracle) (VO : VmOracle) : Prop :=
  forall (st : KernelState) (M : HolModel (ks_sig st)) (code : list Z) (ni : nat) (s_exp : HTm),
    HO.(ho_defgraph) st = PIN_REFLECT_DEFGRAPH_BYTES ->
    build_template (ks_sig st) code ni = Some s_exp ->
    holds_in M s_exp ->
    CheckerSemSound HO VO code ni.

(* Semantic checker soundness in any model M extending the package signature. *)
Definition CheckerSound (HO : HashOracle) (VO : VmOracle)
    (sig : HolSig) (M : HolModel sig) (code : list Z) (ni : nat) : Prop :=
  forall (p : ClaimPkg) (cert : list Z) (fuel : Z),
    pkg_in_range p ->
    sig_extends sig (pkg_sig p) ->
    Forall (holds_in M) (pkg_ctx p) ->
    0 <= fuel <= MAX_CHK_FUEL ->
    VO.(vo_run) code ni
      (mk_vm_env (HO.(ho_thm) (canon_term (pkg_claim p))) (encode_pkg p) cert) fuel = VM_ACCEPT ->
    holds_in M (pkg_claim p).

(* Obligation (c) + PinnedReflectSpec => CheckerSound in any model M! *)
Theorem pinned_reflect_checker_sound :
  forall (HO : HashOracle) (VO : VmOracle),
    PinnedReflectSpec HO VO ->
    forall (st : KernelState) (M : HolModel (ks_sig st)) (code : list Z) (ni : nat) (s_exp : HTm),
      HO.(ho_defgraph) st = PIN_REFLECT_DEFGRAPH_BYTES ->
      build_template (ks_sig st) code ni = Some s_exp ->
      holds_in M s_exp ->
      CheckerSound HO VO (ks_sig st) M code ni.
Proof.
  intros HO VO Hpin st M code ni s_exp Hdg Htpl Hhold.
  intros p cert fuel Hrng Hext Hctx Hfuel Hrun.
  pose proof (Hpin st M code ni s_exp Hdg Htpl Hhold p cert fuel Hrng Hfuel Hrun) as Hprov.
  exact (C_PROV_HOLW_sem_sound (ks_sig st) M p Hrng Hext Hctx Hprov).
Qed.

(* -------------------------------------------------------------------------- *)
(* 6. KernelInvariant (Lock 1 §5.7 (d))                                       *)
(* -------------------------------------------------------------------------- *)

Definition ThmEntryValid {sig : HolSig} (M : HolModel sig) (e : ThmEntry) : Prop :=
  tm_has_ty sig nil (te_concl e) ty_bool /\
  tm_bvar_depth (te_concl e) = 0%nat /\
  axioms_allowed (te_axioms e) = true /\
  holds_in M (te_concl e).

Definition StepThmValid {sig : HolSig} (M : HolModel sig) (s : StepThm) : Prop :=
  Forall (fun h => tm_has_ty sig nil h ty_bool /\ tm_bvar_depth h = 0%nat) (st_hyps s) /\
  tm_has_ty sig nil (st_concl s) ty_bool /\
  tm_bvar_depth (st_concl s) = 0%nat /\
  axioms_allowed (st_axioms s) = true /\
  entails M (st_hyps s) (st_concl s).

Definition CheckerEntryValid (HO : HashOracle) (VO : VmOracle)
    (st : KernelState) (ce : CheckerEntry) : Prop :=
  (0 < cke_n_instrs ce)%nat /\
  Z.of_nat (cke_n_instrs ce) <= MAX_CHK_INSTRS /\
  length (cke_code ce) = (4 * cke_n_instrs ce)%nat /\
  (cke_sound_thm ce < length (ks_thms st))%nat /\
  CheckerSemSound HO VO (cke_code ce) (cke_n_instrs ce).

Definition KernelInvariant (HO : HashOracle) (VO : VmOracle)
    (st : KernelState) (M : HolModel (ks_sig st)) : Prop :=
  sig_wf (ks_sig st) /\
  sig_extends (ks_sig st) init_sig /\
  Forall (ThmEntryValid M) (ks_thms st) /\
  Forall (StepThmValid M) (ks_steps st) /\
  Forall (CheckerEntryValid HO VO st) (ks_checkers st).

Ltac split_step := unfold StepThmValid; split; [| split; [| split; [| split]]].
Ltac split_thm := unfold ThmEntryValid; split; [| split; [| split]].
Ltac split_chk := unfold CheckerEntryValid; split; [| split; [| split; [| split]]].
Ltac split_inv := unfold KernelInvariant; split; [| split; [| split; [| split]]].
Ltac split_pref := unfold state_prefix; split; [| split; [| split; [| split; [| split]]]].

Lemma KernelInvariant_all_thms_hold :
  forall HO VO st M e,
    KernelInvariant HO VO st M ->
    In e (ks_thms st) ->
    holds_in M (te_concl e).
Proof.
  intros HO VO st M e (_ & _ & Hthms & _ & _) Hin.
  rewrite Forall_forall in Hthms.
  exact (proj2 (proj2 (proj2 (Hthms e Hin)))).
Qed.

Lemma KernelInvariant_no_false :
  forall HO VO st M,
    KernelInvariant HO VO st M ->
    ~ In tm_false (map te_concl (ks_thms st)).
Proof.
  intros HO VO st M Hinv Hin.
  apply in_map_iff in Hin. destruct Hin as [e [Heq Hin]].
  pose proof (KernelInvariant_all_thms_hold HO VO st M e Hinv Hin) as Hhold.
  rewrite Heq in Hhold.
  exact (false_never_holds M Hhold).
Qed.

(* Clean entails transport across model_extends M' M. *)
Lemma entails_model_extends :
  forall {sig sig'} (M' : HolModel sig') (M : HolModel sig) hyps concl,
    model_extends M' M ->
    entails M hyps concl ->
    entails M' hyps concl.
Proof.
  intros sig sig' M' M hyps concl Hm [Hhyps [Hcl He]].
  repeat split.
  - eapply Forall_impl; [| exact Hhyps]. intros h Hh; eapply tm_has_ty_mono; [exact (proj1 Hm) | exact Hh].
  - eapply tm_has_ty_mono; [exact (proj1 Hm) | exact Hcl].
  - intros tv fv' Hall'.
    pose (fv := (fun id ty0 =>
      match excluded_middle_informative (ty_wf sig ty0) with
      | left Hw =>
          cast_ne (eq_sym (eval_ty_sig_agree sig (m_ctor M) (m_ctor M') tv ty0 Hw
            (fun c ts Hc => eq_sym (proj1 (proj2 Hm) c ts Hc)))) (fv' id ty0)
      | right _ => ne_wit (eval_ty (m_ctor M) tv ty0)
      end) : FvEnv M tv).
    assert (Hfv : forall id ty0, ty_wf sig ty0 ->
      forall Et : eval_ty (m_ctor M) tv ty0 = eval_ty (m_ctor M') tv ty0,
        cast_ne Et (fv id ty0) = fv' id ty0).
    { intros id ty0 Hw Et. unfold fv.
      destruct (excluded_middle_informative (ty_wf sig ty0)) as [Hw' |]; [| contradiction].
      rewrite cast_ne_trans with (H3 := eq_refl). rewrite cast_ne_refl. reflexivity. }
    assert (Hall : Forall (fun h => eval_tm M tv fv nil h = Some (existT _ ty_bool true)) hyps).
    { apply Forall_forall. intros h Hin.
      rewrite Forall_forall in Hhyps, Hall'.
      pose proof (Hhyps h Hin) as Hhty.
      pose proof (Hall' h Hin) as Hh'.
      destruct (eval_tm_model_extends M' M tv fv fv' nil nil h ty_bool Hm Hhty Hfv (Forall2_nil _))
        as [v [v' [Et [Hv [Hv' Hcv]]]]].
      rewrite Hh' in Hv'. apply Some_existT_inj in Hv'. subst v'.
      rewrite cast_ne_refl in Hcv. subst v. exact Hv. }
    destruct (eval_tm_model_extends M' M tv fv fv' nil nil concl ty_bool Hm Hcl Hfv (Forall2_nil _))
      as [v [v' [Et [Hv [Hv' Hcv]]]]].
    rewrite (He tv fv Hall) in Hv. apply Some_existT_inj in Hv. subst v.
    rewrite cast_ne_refl in Hcv. subst v'. exact Hv'.
Qed.

Lemma ThmEntryValid_model_extends :
  forall {sig sig'} (M' : HolModel sig') (M : HolModel sig) e,
    model_extends M' M ->
    ThmEntryValid M e ->
    ThmEntryValid M' e.
Proof.
  intros sig sig' M' M e Hext (Hty & Hbv & Hax & Hhold).
  assert (Hsig : sig_extends sig' sig) by (destruct Hext; auto).
  unfold ThmEntryValid. split; [eapply tm_has_ty_mono; eauto |].
  split; [exact Hbv |]. split; [exact Hax |].
  eapply holds_in_model_extends; [exact Hext | exact Hhold].
Qed.

Lemma StepThmValid_model_extends :
  forall {sig sig'} (M' : HolModel sig') (M : HolModel sig) s,
    model_extends M' M ->
    StepThmValid M s ->
    StepThmValid M' s.
Proof.
  intros sig sig' M' M s Hext (Hhyps & Hty & Hbv & Hax & Hent).
  assert (Hsig : sig_extends sig' sig) by (destruct Hext; auto).
  unfold StepThmValid.
  split; [eapply Forall_impl; [| exact Hhyps]; intros h [Hh1 Hh2]; split; [eapply tm_has_ty_mono; eauto | exact Hh2] |].
  split; [eapply tm_has_ty_mono; eauto |].
  split; [exact Hbv |].
  split; [exact Hax |].
  eapply entails_model_extends; [exact Hext | exact Hent].
Qed.

(* -------------------------------------------------------------------------- *)
(* 7. core_c_new Satisfies KernelInvariant                                    *)
(* -------------------------------------------------------------------------- *)

Definition M_new : HolModel (ks_sig core_c_new) :=
  eq_rect_r HolModel M_init ks_sig_core_c_new.

Theorem core_c_new_invariant :
  forall HO VO, KernelInvariant HO VO core_c_new M_new.
Proof.
  intros HO VO.
  split_inv.
  - rewrite ks_sig_core_c_new. exact init_sig_wf.
  - rewrite ks_sig_core_c_new. exact (sig_extends_refl init_sig).
  - constructor.
  - constructor.
  - constructor.
Qed.

(* -------------------------------------------------------------------------- *)
(* 8. hol_insert_thm & Collision Guard #1 (core/seed/hol.c:231-241, ABI §4.6) *)
(* -------------------------------------------------------------------------- *)

Definition hol_insert_thm (HO : HashOracle) (st : KernelState) (concl : HTm) (axioms : Z)
    : Z * KernelState * Digest128 * nat :=
  let d := HO.(ho_thm) (canon_term concl) in
  match hol_find_thm st d with
  | Some hit =>
      match nth_error (ks_thms st) hit with
      | Some e =>
          if HTm_eqb (te_concl e) concl then (OK, st, d, hit)
          else (ERR_HASH_COLLISION, st, ZERO_DIGEST128, 0%nat)
      | None => (ERR_HASH_COLLISION, st, ZERO_DIGEST128, 0%nat)
      end
  | None =>
      let idx := length (ks_thms st) in
      let st' := {|
        ks_ctors     := ks_ctors st;
        ks_consts    := ks_consts st;
        ks_thms      := ks_thms st ++ [mkThmEntry d concl axioms];
        ks_checkers  := ks_checkers st;
        ks_steps     := ks_steps st;
        ks_tip       := ks_tip st;
        ks_n_entries := ks_n_entries st
      |} in
      (OK, st', d, idx)
  end.

(* §4.6 Collision Guard #1: Distinct terms sharing a theorem digest ALWAYS return ERR_HASH_COLLISION! *)
Theorem hol_insert_thm_collision_guard :
  forall HO st concl axioms hit e,
    hol_find_thm st (HO.(ho_thm) (canon_term concl)) = Some hit ->
    nth_error (ks_thms st) hit = Some e ->
    te_concl e <> concl ->
    hol_insert_thm HO st concl axioms = (ERR_HASH_COLLISION, st, ZERO_DIGEST128, 0%nat).
Proof.
  intros HO st concl axioms hit e Hfind Hnth Hneq.
  unfold hol_insert_thm. rewrite Hfind, Hnth.
  destruct (HTm_eqb (te_concl e) concl) eqn:E.
  - apply HTm_eqb_eq in E. contradiction.
  - reflexivity.
Qed.

Lemma hol_insert_thm_prefix :
  forall HO st concl axioms rc st' d idx,
    hol_insert_thm HO st concl axioms = (rc, st', d, idx) ->
    ks_sig st' = ks_sig st /\ state_prefix st st'.
Proof.
  intros HO st concl axioms rc st' d idx H.
  unfold hol_insert_thm in H.
  destruct (hol_find_thm st (ho_thm HO (canon_term concl))) as [hit |] eqn:Hf.
  - destruct (nth_error (ks_thms st) hit) as [e |] eqn:Hn.
    + destruct (HTm_eqb (te_concl e) concl); inversion H; subst;
      (split; [reflexivity | apply state_prefix_refl]).
    + inversion H; subst; split; [reflexivity | apply state_prefix_refl].
  - inversion H; subst. split; [reflexivity |].
    repeat split; simpl;
      try (exists nil; rewrite app_nil_r; reflexivity);
      try reflexivity.
    eexists; reflexivity.
Qed.

Theorem hol_insert_thm_preserves_invariant :
  forall HO VO st M concl axioms rc st' d idx,
    KernelInvariant HO VO st M ->
    tm_has_ty (ks_sig st) nil concl ty_bool ->
    tm_bvar_depth concl = 0%nat ->
    axioms_allowed axioms = true ->
    holds_in M concl ->
    hol_insert_thm HO st concl axioms = (rc, st', d, idx) ->
    exists (E : ks_sig st' = ks_sig st),
      KernelInvariant HO VO st' (eq_rect_r HolModel M E) /\
      state_prefix st st'.
Proof.
  intros HO VO st M concl axioms rc st' d idx Hinv Hty Hbv Hax Hhold Hres.
  pose proof (hol_insert_thm_prefix HO st concl axioms rc st' d idx Hres) as [Hsig Hpref].
  exists Hsig.
  unfold hol_insert_thm in Hres.
  destruct (hol_find_thm st (ho_thm HO (canon_term concl))) as [hit |] eqn:Hf.
  - destruct (nth_error (ks_thms st) hit) as [e |] eqn:Hn.
    + destruct (HTm_eqb (te_concl e) concl); inversion Hres; subst;
      rewrite (proof_irrelevance _ Hsig eq_refl); simpl; auto.
    + inversion Hres; subst; rewrite (proof_irrelevance _ Hsig eq_refl); simpl; auto.
  - inversion Hres; subst.
    rewrite (proof_irrelevance _ Hsig eq_refl); simpl.
    destruct Hinv as (Hwf & Hext & Hthms & Hsteps & Hchks).
    split; [| exact Hpref].
    split_inv; simpl; auto.
    + apply Forall_app. split; [exact Hthms |].
      constructor; [split_thm; auto | constructor].
    + eapply Forall_impl; [| exact Hchks].
      intros ce (H1 & H2 & H3 & H4 & H5).
      split_chk; simpl; auto. rewrite length_app; simpl; lia.
Qed.

(* -------------------------------------------------------------------------- *)
(* 9. Decidable Well-Formedness & Type-Checking Helpers for hol_exec_op       *)
(* -------------------------------------------------------------------------- *)

Fixpoint ty_wf_b (sig : HolSig) (t : HTy) : bool :=
  match t with
  | HTyVar _ => true
  | HTyApp c args =>
      match sig_ctors sig c with
      | Some ar => Nat.eqb (length args) ar && forallb (ty_wf_b sig) args
      | None => false
      end
  end.

Lemma ty_wf_b_sound : forall sig t, ty_wf_b sig t = true -> ty_wf sig t.
Proof.
  intros sig t. induction t as [v | c args IH] using HTy_ind_strong; simpl; intro H.
  - exact I.
  - destruct (sig_ctors sig c) as [ar |] eqn:Ec; [| discriminate].
    rewrite andb_true_iff in H; destruct H as [Hlen Hall].
    apply Nat.eqb_eq in Hlen. subst ar.
    split; [reflexivity |].
    apply list_all_Forall. apply Forall_forall.
    intros a Hin. rewrite forallb_forall in Hall.
    rewrite Forall_forall in IH. exact (IH a Hin (Hall a Hin)).
Qed.

Fixpoint tm_type_check (sig : HolSig) (bctx : list HTy) (t : HTm) : option HTy :=
  match t with
  | HTmBVar i ty =>
      match nth_error bctx i with
      | Some ty' => if HTy_eqb ty' ty && ty_wf_b sig ty then Some ty else None
      | None => None
      end
  | HTmFVar _ ty =>
      if ty_wf_b sig ty then Some ty else None
  | HTmConst c args =>
      match sig_consts sig c with
      | Some (ar, scheme) =>
          if Nat.eqb (length args) ar && forallb (ty_wf_b sig) args
          then Some (ty_subst (nth_ty args) scheme)
          else None
      | None => None
      end
  | HTmApp f a =>
      match tm_type_check sig bctx f, tm_type_check sig bctx a with
      | Some (HTyApp c [d; r]), Some ta =>
          if Z.eqb c EXT_TY_FUN && HTy_eqb ta d then Some r else None
      | _, _ => None
      end
  | HTmAbs dom bd =>
      if ty_wf_b sig dom then
        match tm_type_check sig (dom :: bctx) bd with
        | Some r => Some (ty_fun dom r)
        | None => None
        end
      else None
  end.

Lemma tm_type_check_sound : forall sig bctx t ty,
  tm_type_check sig bctx t = Some ty ->
  tm_has_ty sig bctx t ty.
Proof.
  intros sig bctx t. revert bctx. induction t; intros bctx ty0 H; simpl in H.
  - destruct (nth_error bctx idx) as [bt |] eqn:Enth; [| discriminate].
    destruct (HTy_eqb bt ty && ty_wf_b sig ty) eqn:E; [| discriminate].
    rewrite andb_true_iff in E. destruct E as [Heq Hwf].
    apply HTy_eqb_eq in Heq. inversion H; subst.
    constructor; [exact Enth | apply ty_wf_b_sound; exact Hwf].
  - destruct (ty_wf_b sig ty) eqn:Ewf; [| discriminate].
    inversion H; subst. constructor. apply ty_wf_b_sound; exact Ewf.
  - destruct (sig_consts sig const_ext) as [[ar scheme] |] eqn:Ec; [| discriminate].
    destruct (Nat.eqb (length ty_args) ar && forallb (ty_wf_b sig) ty_args) eqn:E; [| discriminate].
    rewrite andb_true_iff in E. destruct E as [Hlen Hall].
    apply Nat.eqb_eq in Hlen. inversion H; subst.
    econstructor; [exact Ec | reflexivity |].
    apply Forall_forall. intros a Hin. rewrite forallb_forall in Hall.
    apply ty_wf_b_sound; exact (Hall a Hin).
  - destruct (tm_type_check sig bctx t1) as [tf |] eqn:Ef; [| discriminate].
    destruct tf; try discriminate.
    destruct args as [| d [| r [| u rest]]]; try discriminate.
    destruct (tm_type_check sig bctx t2) as [ta |] eqn:Ea; [| discriminate].
    destruct (Z.eqb ctor_ext EXT_TY_FUN && HTy_eqb ta d) eqn:E; [| discriminate].
    rewrite andb_true_iff in E. destruct E as [Hc Htd].
    apply Z.eqb_eq in Hc; apply HTy_eqb_eq in Htd. inversion H; subst.
    econstructor; [apply IHt1; exact Ef | apply IHt2; exact Ea].
  - destruct (ty_wf_b sig dom) eqn:Ewf; [| discriminate].
    destruct (tm_type_check sig (dom :: bctx) t) as [r |] eqn:Eb; [| discriminate].
    inversion H; subst.
    constructor; [apply ty_wf_b_sound; exact Ewf | apply IHt; exact Eb].
Qed.

Fixpoint ty_vars_lt_b (k : nat) (t : HTy) : bool :=
  match t with
  | HTyVar v => Nat.ltb v k
  | HTyApp _ args => forallb (ty_vars_lt_b k) args
  end.

Fixpoint tm_vars_lt_b (k : nat) (t : HTm) : bool :=
  match t with
  | HTmBVar _ ty => ty_vars_lt_b k ty
  | HTmFVar _ ty => ty_vars_lt_b k ty
  | HTmConst _ args => forallb (ty_vars_lt_b k) args
  | HTmApp f a => tm_vars_lt_b k f && tm_vars_lt_b k a
  | HTmAbs dom bd => ty_vars_lt_b k dom && tm_vars_lt_b k bd
  end.

Lemma ty_vars_lt_b_sound : forall k t, ty_vars_lt_b k t = true -> ty_vars_lt k t.
Proof.
  intros k t. induction t as [v | c args IH] using HTy_ind_strong; simpl.
  - intro H; apply Nat.ltb_lt; exact H.
  - intro H. apply list_all_Forall. apply Forall_forall.
    intros a Hin. rewrite forallb_forall in H.
    rewrite Forall_forall in IH. exact (IH a Hin (H a Hin)).
Qed.

Lemma tm_vars_lt_b_sound : forall k t, tm_vars_lt_b k t = true -> tm_vars_lt k t.
Proof.
  intros k t. induction t; simpl; intro H.
  - apply ty_vars_lt_b_sound; exact H.
  - apply ty_vars_lt_b_sound; exact H.
  - apply Forall_forall. intros a Hin. rewrite forallb_forall in H.
    apply ty_vars_lt_b_sound; exact (H a Hin).
  - rewrite andb_true_iff in H; destruct H; auto.
  - rewrite andb_true_iff in H; destruct H; split; [apply ty_vars_lt_b_sound |]; auto.
Qed.

(* -------------------------------------------------------------------------- *)
(* 10. All 14 .holb ProofOps (core/seed/hol.c:243-315)                        *)
(* -------------------------------------------------------------------------- *)

Inductive HolOp : Type :=
| OpRefl          (t : HTm)
| OpTrans         (a b : nat)
| OpMkComb        (a b : nat)
| OpAbs           (fid : Z) (fty : HTy) (c : nat)
| OpBeta          (abs_tm arg_tm : HTm)
| OpAssume        (p : HTm)
| OpEqMp          (a b : nat)
| OpDeductAntisym (a b : nat)
| OpInstType      (pairs : list (nat * HTy)) (s : nat)
| OpInstTerm      (triples : list (Z * HTy * HTm)) (s : nat)
| OpDefConst      (ext : Z) (ar : nat) (rhs : HTm)
| OpDefType       (ty_ext : Z) (ar : nat) (abs_ext rep_ext : Z) (sw : nat)
| OpAxiom         (k : Z)
| OpRefThm        (d : Digest128)
| OpInvalid       (code : Z).

Definition split_eq_tm (t : HTm) : option (HTy * HTm * HTm) :=
  match t with
  | HTmApp (HTmApp (HTmConst c [ty]) l) r =>
      if Z.eqb c EXT_CONST_EQ then Some (ty, l, r) else None
  | _ => None
  end.

Lemma split_eq_tm_spec : forall t ty l r,
  split_eq_tm t = Some (ty, l, r) -> t = tm_eq ty l r.
Proof.
  intros t ty l r H. unfold split_eq_tm in H.
  destruct t; try discriminate.
  destruct t1; try discriminate.
  destruct t1_1; try discriminate.
  destruct ty_args as [| a [| b rest]]; try discriminate.
  destruct (Z.eqb const_ext EXT_CONST_EQ) eqn:E; [| discriminate].
  apply Z.eqb_eq in E. inversion H; subst. reflexivity.
Qed.

Fixpoint has_dup_nat (l : list nat) : bool :=
  match l with
  | nil => false
  | x :: xs => existsb (Nat.eqb x) xs || has_dup_nat xs
  end.

Fixpoint has_dup_fvar (l : list (Z * HTy)) : bool :=
  match l with
  | nil => false
  | (id, ty) :: xs =>
      existsb (fun p => Z.eqb id (fst p) && HTy_eqb ty (snd p)) xs || has_dup_fvar xs
  end.

Fixpoint tyvar_sub_lookup (pairs : list (nat * HTy)) (v : nat) : HTy :=
  match pairs with
  | nil => HTyVar v
  | (k, ty) :: tl => if Nat.eqb k v then ty else tyvar_sub_lookup tl v
  end.

Fixpoint fvar_sub_lookup (triples : list (Z * HTy * HTm)) (id : Z) (ty : HTy) : HTm :=
  match triples with
  | nil => HTmFVar id ty
  | (fid, fty, repl) :: tl =>
      if Z.eqb fid id && HTy_eqb fty ty then repl else fvar_sub_lookup tl id ty
  end.

Fixpoint pairs_wf_b (sig : HolSig) (pairs : list (nat * HTy)) : bool :=
  match pairs with
  | nil => true
  | (_, ty) :: tl => ty_wf_b sig ty && pairs_wf_b sig tl
  end.

Fixpoint triples_ok_b (sig : HolSig) (triples : list (Z * HTy * HTm)) : bool :=
  match triples with
  | nil => true
  | (_, fty, repl) :: tl =>
      ty_wf_b sig fty &&
      Nat.eqb (tm_bvar_depth repl) 0%nat &&
      match tm_type_check sig nil repl with
      | Some rty => HTy_eqb rty fty
      | None => false
      end &&
      triples_ok_b sig tl
  end.

Lemma tyvar_sub_lookup_wf : forall sig pairs v,
  pairs_wf_b sig pairs = true ->
  ty_wf sig (tyvar_sub_lookup pairs v).
Proof.
  intros sig pairs v. induction pairs as [| [k ty] tl IH]; simpl; intro H.
  - exact I.
  - rewrite andb_true_iff in H. destruct H as [Hty Htl].
    destruct (Nat.eqb k v); [apply ty_wf_b_sound; exact Hty | apply IH; exact Htl].
Qed.

Lemma fvar_sub_lookup_typed : forall sig triples id ty,
  triples_ok_b sig triples = true ->
  ty_wf sig ty ->
  tm_has_ty sig nil (fvar_sub_lookup triples id ty) ty.
Proof.
  intros sig triples id ty. induction triples as [| [[fid fty] repl] tl IH]; simpl; intros Hok Hwf.
  - constructor; exact Hwf.
  - rewrite !andb_true_iff in Hok. destruct Hok as [[[Hfty Hbv] Hchk] Htl].
    destruct (Z.eqb fid id && HTy_eqb fty ty) eqn:E.
    + rewrite andb_true_iff in E. destruct E as [_ Heq].
      apply HTy_eqb_eq in Heq. subst fty.
      destruct (tm_type_check sig nil repl) as [rty |] eqn:Echk; [| discriminate].
      apply HTy_eqb_eq in Hchk. subst rty.
      apply tm_type_check_sound; exact Echk.
    + apply IH; auto.
Qed.

Definition push_step (st : KernelState) (s : StepThm) : KernelState := {|
  ks_ctors     := ks_ctors st;
  ks_consts    := ks_consts st;
  ks_thms      := ks_thms st;
  ks_checkers  := ks_checkers st;
  ks_steps     := ks_steps st ++ [s];
  ks_tip       := ks_tip st;
  ks_n_entries := ks_n_entries st
|}.

Definition hol_exec_op (HO : HashOracle) (st : KernelState) (op : HolOp) : Z * KernelState :=
  let sig := ks_sig st in
  match op with
  | OpRefl t =>
      if negb (Nat.eqb (tm_bvar_depth t) 0%nat) then (ERR_RULE, st)
      else match tm_type_check sig nil t with
           | Some ty => (OK, push_step st (mkStepThm nil (tm_eq ty t t) 0))
           | None => (ERR_TYPE, st)
           end
  | OpAssume p =>
      if negb (Nat.eqb (tm_bvar_depth p) 0%nat) then (ERR_RULE, st)
      else match tm_type_check sig nil p with
           | Some ty =>
               if HTy_eqb ty ty_bool then (OK, push_step st (mkStepThm [p] p 0))
               else (ERR_TYPE, st)
           | None => (ERR_TYPE, st)
           end
  | OpTrans a b =>
      match nth_error (ks_steps st) a, nth_error (ks_steps st) b with
      | Some sa, Some sb =>
          match split_eq_tm (st_concl sa), split_eq_tm (st_concl sb) with
          | Some (ty1, l1, r1), Some (ty2, l2, r2) =>
              if HTy_eqb ty1 ty2 && HTm_eqb r1 l2 then
                (OK, push_step st (mkStepThm (st_hyps sa ++ st_hyps sb)
                                             (tm_eq ty1 l1 r2)
                                             (Z.lor (st_axioms sa) (st_axioms sb))))
              else (ERR_RULE, st)
          | _, _ => (ERR_RULE, st)
          end
      | _, _ => (ERR_DECODE, st)
      end
  | OpMkComb a b =>
      match nth_error (ks_steps st) a, nth_error (ks_steps st) b with
      | Some sa, Some sb =>
          match split_eq_tm (st_concl sa), split_eq_tm (st_concl sb) with
          | Some (ty_fg, f, g), Some (ty_xy, x, y) =>
              match is_fun_ty ty_fg with
              | Some (d, r) =>
                  if HTy_eqb d ty_xy then
                    (OK, push_step st (mkStepThm (st_hyps sa ++ st_hyps sb)
                                                 (tm_eq r (HTmApp f x) (HTmApp g y))
                                                 (Z.lor (st_axioms sa) (st_axioms sb))))
                  else (ERR_TYPE, st)
              | None => (ERR_TYPE, st)
              end
          | _, _ => (ERR_RULE, st)
          end
      | _, _ => (ERR_DECODE, st)
      end
  | OpAbs fid fty c =>
      if negb (ty_wf_b sig fty) then (ERR_DECODE, st)
      else match nth_error (ks_steps st) c with
           | Some sc =>
               match split_eq_tm (st_concl sc) with
               | Some (r, l, rr) =>
                   if forallb (fun h => negb (tm_free_in fid fty h)) (st_hyps sc) then
                     let ll := HTmAbs fty (tm_abstract l fid fty 0%nat) in
                     let rl := HTmAbs fty (tm_abstract rr fid fty 0%nat) in
                     (OK, push_step st (mkStepThm (st_hyps sc) (tm_eq (ty_fun fty r) ll rl) (st_axioms sc)))
                   else (ERR_RULE, st)
               | None => (ERR_RULE, st)
               end
           | None => (ERR_DECODE, st)
           end
  | OpBeta abs_tm arg_tm =>
      match abs_tm with
      | HTmAbs dom body =>
          if negb (Nat.eqb (tm_bvar_depth abs_tm) 0%nat && Nat.eqb (tm_bvar_depth arg_tm) 0%nat)
          then (ERR_RULE, st)
          else match tm_type_check sig nil abs_tm, tm_type_check sig nil arg_tm with
               | Some (HTyApp c [d; r]), Some ta =>
                   if Z.eqb c EXT_TY_FUN && HTy_eqb d dom && HTy_eqb ta dom then
                     let lhs := HTmApp (HTmAbs dom body) arg_tm in
                     let rhs := tm_inst_bvar body 0%nat arg_tm in
                     (OK, push_step st (mkStepThm nil (tm_eq r lhs rhs) 0))
                   else (ERR_TYPE, st)
               | _, _ => (ERR_TYPE, st)
               end
      | _ => (ERR_RULE, st)
      end
  | OpEqMp a b =>
      match nth_error (ks_steps st) a, nth_error (ks_steps st) b with
      | Some sa, Some sb =>
          match split_eq_tm (st_concl sa) with
          | Some (ty, l, r) =>
              if HTy_eqb ty ty_bool && HTm_eqb (st_concl sb) l then
                (OK, push_step st (mkStepThm (st_hyps sa ++ st_hyps sb)
                                             r
                                             (Z.lor (st_axioms sa) (st_axioms sb))))
              else (ERR_RULE, st)
          | None => (ERR_RULE, st)
          end
      | _, _ => (ERR_DECODE, st)
      end
  | OpDeductAntisym a b =>
      match nth_error (ks_steps st) a, nth_error (ks_steps st) b with
      | Some sa, Some sb =>
          let p := st_concl sa in
          let q := st_concl sb in
          let hyps := filter_neq_tm q (st_hyps sa) ++ filter_neq_tm p (st_hyps sb) in
          (OK, push_step st (mkStepThm hyps (tm_eq ty_bool p q) (Z.lor (st_axioms sa) (st_axioms sb))))
      | _, _ => (ERR_DECODE, st)
      end
  | OpInstType pairs s =>
      if Z.ltb MAX_SUBST_LEN (Z.of_nat (length pairs)) then (ERR_LIMIT, st)
      else if has_dup_nat (map fst pairs) then (ERR_DUPLICATE, st)
      else if negb (pairs_wf_b sig pairs) then (ERR_DECODE, st)
      else match nth_error (ks_steps st) s with
           | Some ss =>
               let sub := tyvar_sub_lookup pairs in
               (OK, push_step st (mkStepThm (map (tm_subst_ty sub) (st_hyps ss))
                                            (tm_subst_ty sub (st_concl ss))
                                            (st_axioms ss)))
           | None => (ERR_DECODE, st)
           end
  | OpInstTerm triples s =>
      if Z.ltb MAX_SUBST_LEN (Z.of_nat (length triples)) then (ERR_LIMIT, st)
      else if has_dup_fvar (map fst triples) then (ERR_DUPLICATE, st)
      else if negb (triples_ok_b sig triples) then (ERR_TYPE, st)
      else match nth_error (ks_steps st) s with
           | Some ss =>
               let sub := fvar_sub_lookup triples in
               (OK, push_step st (mkStepThm (map (tm_subst_fvar sub) (st_hyps ss))
                                            (tm_subst_fvar sub (st_concl ss))
                                            (st_axioms ss)))
           | None => (ERR_DECODE, st)
           end
  | OpDefConst ext ar rhs =>
      if Z.ltb MAX_TY_ARITY (Z.of_nat ar) then (ERR_LIMIT, st)
      else match sig_consts sig ext with
           | Some _ => (ERR_DUPLICATE, st)
           | None =>
               if negb (Nat.eqb (tm_bvar_depth rhs) 0%nat) || tm_has_fvar rhs
               then (ERR_RULE, st)
               else match tm_type_check sig nil rhs with
                    | Some rty =>
                        if tm_vars_lt_b ar rhs && ty_vars_lt_b ar rty then
                          let st1 := {|
                            ks_ctors     := ks_ctors st;
                            ks_consts    := ks_consts st ++ [mkConstEntry ext ar 1 rty (Some rhs) None];
                            ks_thms      := ks_thms st;
                            ks_checkers  := ks_checkers st;
                            ks_steps     := ks_steps st;
                            ks_tip       := ks_tip st;
                            ks_n_entries := ks_n_entries st
                          |} in
                          let eq_tm := tm_eq rty (HTmConst ext (tvs_list ar)) rhs in
                          match hol_insert_thm HO st1 eq_tm 0 with
                          | (rc, st2, _, _) =>
                              if Z.eqb rc OK then (OK, push_step st2 (mkStepThm nil eq_tm 0))
                              else (rc, st2)
                          end
                        else (ERR_RULE, st)
                    | None => (ERR_TYPE, st)
                    end
           end
  | OpDefType ty_ext ar abs_ext rep_ext sw =>
      if Z.ltb MAX_TY_ARITY (Z.of_nat ar) then (ERR_LIMIT, st)
      else if Z.eqb abs_ext rep_ext then (ERR_DUPLICATE, st)
      else match sig_ctors sig ty_ext, sig_consts sig abs_ext, sig_consts sig rep_ext with
           | None, None, None =>
               match nth_error (ks_steps st) sw with
               | Some s_w =>
                   match st_hyps s_w, st_concl s_w with
                   | nil, HTmApp P w =>
                       if negb (Nat.eqb (tm_bvar_depth P) 0%nat) || tm_has_fvar P
                       then (ERR_RULE, st)
                       else match tm_type_check sig nil P with
                            | Some pty =>
                                match is_fun_ty pty with
                                | Some (R, rt) =>
                                    if HTy_eqb rt ty_bool then
                                      if tm_vars_lt_b ar P && ty_vars_lt_b ar R then
                                        let Tn := HTyApp ty_ext (tvs_list ar) in
                                        let st1 := {|
                                          ks_ctors     := ks_ctors st ++ [mkCtorEntry ty_ext ar 1];
                                          ks_consts    := ks_consts st ++
                                            [mkConstEntry abs_ext ar 2 (ty_fun R Tn) None (Some ty_ext);
                                             mkConstEntry rep_ext ar 3 (ty_fun Tn R) None (Some ty_ext)];
                                          ks_thms      := ks_thms st;
                                          ks_checkers  := ks_checkers st;
                                          ks_steps     := ks_steps st;
                                          ks_tip       := ks_tip st;
                                          ks_n_entries := ks_n_entries st
                                        |} in
                                        let ath := deftype_abs_rep_thm ty_ext ar abs_ext rep_ext in
                                        let rth := deftype_rep_abs_thm ty_ext ar abs_ext rep_ext P R in
                                        let ax := st_axioms s_w in
                                        match hol_insert_thm HO st1 ath ax with
                                        | (rc1, st2, _, _) =>
                                            if Z.eqb rc1 OK then
                                              match hol_insert_thm HO st2 rth ax with
                                              | (rc2, st3, _, _) =>
                                                  if Z.eqb rc2 OK then (OK, push_step st3 (mkStepThm nil ath ax))
                                                  else (rc2, st3)
                                              end
                                            else (rc1, st2)
                                        end
                                      else (ERR_RULE, st)
                                    else (ERR_TYPE, st)
                                | None => (ERR_TYPE, st)
                                end
                            | None => (ERR_TYPE, st)
                            end
                   | _, _ => (ERR_RULE, st)
                   end
               | None => (ERR_DECODE, st)
               end
           | _, _, _ => (ERR_DUPLICATE, st)
           end
  | OpAxiom k =>
      if Z.eqb k 0 then (OK, push_step st (mkStepThm nil ax_eta AX_ETA))
      else if Z.eqb k 1 then (OK, push_step st (mkStepThm nil ax_choice AX_CHOICE))
      else if Z.eqb k 2 then (OK, push_step st (mkStepThm nil ax_infinity AX_INFINITY))
      else (ERR_AXIOM, st)
  | OpRefThm d =>
      match hol_find_thm st d with
      | Some hit =>
          match nth_error (ks_thms st) hit with
          | Some e => (OK, push_step st (mkStepThm nil (te_concl e) (te_axioms e)))
          | None => (ERR_UNKNOWN, st)
          end
      | None => (ERR_UNKNOWN, st)
      end
  | OpInvalid _ => (ERR_DECODE, st)
  end.

(* Helper typing/bvar lemmas for the 14 rules *)
Lemma tm_has_ty_ax_eta : forall sig, sig_wf sig -> tm_has_ty sig nil ax_eta ty_bool.
Proof.
  intros sig Hsig. pose proof Hsig as (Hb & Hf & Hi & Heq & Hch & _).
  unfold ax_eta.
  apply tm_has_ty_eq; auto.
  - constructor; [exact I |].
    econstructor; [constructor; simpl; repeat split; auto | constructor; [reflexivity | exact I]].
  - constructor; simpl; repeat split; auto.
Qed.

Lemma tm_has_ty_ax_choice : forall sig, sig_wf sig -> tm_has_ty sig nil ax_choice ty_bool.
Proof.
  intros sig Hsig. pose proof Hsig as (Hb & Hf & Hi & Heq & Hch & _).
  unfold ax_choice.
  apply tm_has_ty_imp; auto.
  - econstructor; [constructor; simpl; repeat split; auto | constructor; exact I].
  - econstructor; [constructor; simpl; repeat split; auto |].
    econstructor.
    + replace (ty_fun (ty_fun (HTyVar 0%nat) ty_bool) (HTyVar 0%nat))
        with (ty_subst (nth_ty [HTyVar 0%nat]) (ty_fun (ty_fun (HTyVar 0%nat) ty_bool) (HTyVar 0%nat)))
        by reflexivity.
      econstructor; [exact Hch | reflexivity | constructor; [exact I | constructor]].
    + constructor; simpl; repeat split; auto.
Qed.

Lemma tm_has_ty_ax_infinity : forall sig, sig_wf sig -> tm_has_ty sig nil ax_infinity ty_bool.
Proof.
  intros sig Hsig. unfold ax_infinity.
  assert (Hwf_ind : ty_wf sig ty_ind).
  { destruct Hsig as (_ & _ & Hi & _). simpl; auto. }
  assert (Hwf_bool : ty_wf sig ty_bool).
  { destruct Hsig as (Hb & _). simpl; auto. }
  assert (Hwf_ii : ty_wf sig (ty_fun ty_ind ty_ind)).
  { destruct Hsig as (_ & Hf & _). simpl; auto. }
  apply tm_has_ty_exists; auto.
  apply tm_has_ty_and; auto.
  - apply tm_has_ty_forall; auto.
    apply tm_has_ty_forall; auto.
    apply tm_has_ty_imp; auto.
    + apply tm_has_ty_eq; auto; econstructor; constructor; auto.
    + apply tm_has_ty_eq; auto; constructor; auto.
  - apply tm_has_ty_imp; auto.
    + apply tm_has_ty_forall; auto.
      apply tm_has_ty_exists; auto.
      apply tm_has_ty_eq; auto; [econstructor; constructor; auto | constructor; auto].
    + apply tm_has_ty_false; auto.
Qed.

Lemma ty_vars_lt_mono : forall k1 k2 t,
  (k1 <= k2)%nat -> ty_vars_lt k1 t -> ty_vars_lt k2 t.
Proof.
  intros k1 k2 t Hle. induction t as [v | c args IH] using HTy_ind_strong; simpl; intro H.
  - lia.
  - apply list_all_Forall. apply list_all_Forall in H.
    rewrite Forall_forall in *. intros a Hin. exact (IH a Hin (H a Hin)).
Qed.

Lemma tvs_list_vars_lt : forall ar, Forall (ty_vars_lt ar) (tvs_list ar).
Proof.
  induction ar as [| k IH]; simpl; [constructor |].
  apply Forall_app; split; [| constructor; [simpl; lia | constructor]].
  eapply Forall_impl; [| exact IH]. intros t Ht; eapply ty_vars_lt_mono; [| exact Ht]; lia.
Qed.

Lemma ty_subst_tvs_id : forall ar t,
  ty_vars_lt ar t -> ty_subst (nth_ty (tvs_list ar)) t = t.
Proof.
  intros ar t Hlt. transitivity (ty_subst HTyVar t); [| apply ty_subst_id].
  eapply ty_subst_ext_lt; [exact Hlt |].
  intros v Hv. unfold nth_ty. apply tvs_list_nth; exact Hv.
Qed.

Lemma tm_has_ty_deftype_thms : forall sig ty_ext ar abs_ext rep_ext P R,
  sig_wf sig ->
  abs_ext <> rep_ext ->
  sig_ctors sig ty_ext = None ->
  sig_consts sig abs_ext = None ->
  sig_consts sig rep_ext = None ->
  tm_has_ty sig nil P (ty_fun R ty_bool) ->
  ty_vars_lt ar R ->
  let sig' := sig_add_type sig ty_ext ar abs_ext rep_ext R in
  sig_wf sig' /\
  sig_extends sig' sig /\
  tm_has_ty sig' nil (deftype_abs_rep_thm ty_ext ar abs_ext rep_ext) ty_bool /\
  tm_has_ty sig' nil (deftype_rep_abs_thm ty_ext ar abs_ext rep_ext P R) ty_bool.
Proof.
  intros sig ty_ext ar abs_ext rep_ext P R Hsig Hne Hft Hfa Hfr HP HRlt sig'.
  assert (HwfP : ty_wf sig (ty_fun R ty_bool)) by (eapply tm_has_ty_wf; eauto).
  assert (HwfR : ty_wf sig R).
  { simpl in HwfP. destruct HwfP as [_ [HR _]]; exact HR. }
  assert (Hext : sig_extends sig' sig).
  { split; intros c.
    - intros a Hc. unfold sig', sig_add_type; simpl.
      destruct (Z.eqb c ty_ext) eqn:E; [apply Z.eqb_eq in E; subst; congruence | exact Hc].
    - intros a t Hc. unfold sig', sig_add_type; simpl.
      destruct (Z.eqb c abs_ext) eqn:Ea; [apply Z.eqb_eq in Ea; subst; congruence |].
      destruct (Z.eqb c rep_ext) eqn:Er; [apply Z.eqb_eq in Er; subst; congruence | exact Hc]. }
  assert (HwfTn : ty_wf sig' (HTyApp ty_ext (tvs_list ar))).
  { simpl. split; [rewrite tvs_list_length; unfold sig', sig_add_type; simpl; rewrite Z.eqb_refl; reflexivity |].
    apply list_all_Forall, tvs_list_wf. }
  assert (HwfR' : ty_wf sig' R) by (eapply ty_wf_mono; eauto).
  assert (Hwf' : sig_wf sig').
  { destruct Hsig as (Hb & Hf & Hi & Heq & Hch & Hcs).
    unfold sig_wf; split; [| split; [| split; [| split; [| split]]]].
    - apply (proj1 Hext); exact Hb.
    - apply (proj1 Hext); exact Hf.
    - apply (proj1 Hext); exact Hi.
    - apply (proj2 Hext); exact Heq.
    - apply (proj2 Hext); exact Hch.
    - intros c a sc Hc. unfold sig', sig_add_type in Hc; simpl in Hc.
      destruct (Z.eqb c abs_ext) eqn:Ea.
      + inversion Hc; subst. split; [change (sig_ctors sig' EXT_TY_FUN = Some 2%nat /\ ty_wf sig' R /\ ty_wf sig' (HTyApp ty_ext (tvs_list a)) /\ True); split; [apply (proj1 Hext); exact Hf | split; [exact HwfR' | split; [exact HwfTn | exact I]]] | cbn [ty_vars_lt list_all ty_fun]; split; [exact HRlt | split; [apply list_all_Forall, tvs_list_vars_lt | exact I]]].
      + destruct (Z.eqb c rep_ext) eqn:Er.
        * inversion Hc; subst. split; [change (sig_ctors sig' EXT_TY_FUN = Some 2%nat /\ ty_wf sig' (HTyApp ty_ext (tvs_list a)) /\ ty_wf sig' R /\ True); split; [apply (proj1 Hext); exact Hf | split; [exact HwfTn | split; [exact HwfR' | exact I]]] | cbn [ty_vars_lt list_all ty_fun]; split; [apply list_all_Forall, tvs_list_vars_lt | split; [exact HRlt | exact I]]].
        * destruct (Hcs c a sc Hc) as [H1 H2]. split; [eapply ty_wf_mono; [exact Hext | exact H1] | exact H2]. }
  assert (HTn_lt : ty_vars_lt ar (HTyApp ty_ext (tvs_list ar))).
  { simpl. apply list_all_Forall, tvs_list_vars_lt. }
  assert (Hac_ty : forall bctx, tm_has_ty sig' bctx (HTmConst abs_ext (tvs_list ar))
                     (ty_fun R (HTyApp ty_ext (tvs_list ar)))).
  { intro bctx.
    replace (ty_fun R (HTyApp ty_ext (tvs_list ar)))
      with (ty_subst (nth_ty (tvs_list ar)) (ty_fun R (HTyApp ty_ext (tvs_list ar)))).
    - econstructor.
      + unfold sig', sig_add_type; simpl. rewrite Z.eqb_refl; reflexivity.
      + apply tvs_list_length.
      + apply tvs_list_wf.
    - apply ty_subst_tvs_id. simpl; auto. }
  assert (Hrc_ty : forall bctx, tm_has_ty sig' bctx (HTmConst rep_ext (tvs_list ar))
                     (ty_fun (HTyApp ty_ext (tvs_list ar)) R)).
  { intro bctx.
    replace (ty_fun (HTyApp ty_ext (tvs_list ar)) R)
      with (ty_subst (nth_ty (tvs_list ar)) (ty_fun (HTyApp ty_ext (tvs_list ar)) R)).
    - econstructor.
      + unfold sig', sig_add_type; simpl.
        destruct (Z.eqb rep_ext abs_ext) eqn:E; [apply Z.eqb_eq in E; congruence |].
        rewrite Z.eqb_refl; reflexivity.
      + apply tvs_list_length.
      + apply tvs_list_wf.
    - apply ty_subst_tvs_id. simpl; auto. }
  split; [exact Hwf' | split; [exact Hext | split]].
  - unfold deftype_abs_rep_thm.
    apply tm_has_ty_eq; auto.
    + constructor; [exact HwfTn |].
      econstructor; [apply Hac_ty |].
      econstructor; [apply Hrc_ty |].
      constructor; [reflexivity | exact HwfTn].
    + constructor; [exact HwfTn |].
      constructor; [reflexivity | exact HwfTn].
  - unfold deftype_rep_abs_thm.
    apply tm_has_ty_eq; auto.
    + constructor; [exact HwfR' |].
      econstructor.
      * eapply tm_has_ty_weaken with (bctx1 := nil) (bctx2 := [R]).
        eapply tm_has_ty_mono; [exact Hext | exact HP].
      * constructor; [reflexivity | exact HwfR'].
    + constructor; [exact HwfR' |].
      apply tm_has_ty_eq; auto.
      * econstructor; [apply Hrc_ty |].
        econstructor; [apply Hac_ty |].
        constructor; [reflexivity | exact HwfR'].
      * constructor; [reflexivity | exact HwfR'].
Qed.

Lemma push_step_preserves_invariant :
  forall HO VO st M s,
    KernelInvariant HO VO st M ->
    StepThmValid M s ->
    KernelInvariant HO VO (push_step st s) M /\
    state_prefix st (push_step st s).
Proof.
  intros HO VO st M s (Hwf & Hext & Hthms & Hsteps & Hchks) Hs.
  split.
  - split_inv; simpl; auto.
    apply Forall_app; split; [exact Hsteps | constructor; [exact Hs | constructor]].
  - split_pref; simpl;
      try (exists nil; rewrite app_nil_r; reflexivity);
      reflexivity.
Qed.

Lemma tm_has_ty_nil_bvar0 : forall sig t ty,
  tm_has_ty sig nil t ty -> tm_bvar_depth t = 0%nat.
Proof.
  intros sig t ty H.
  pose proof (tm_has_ty_bvar_depth sig nil t ty H) as Hle.
  simpl in Hle. lia.
Qed.

Lemma Forall_filter_neq_tm : forall (P : HTm -> Prop) x l,
  Forall P l -> Forall P (filter_neq_tm x l).
Proof.
  intros P x l H. induction H as [| h tl Hh Htl IH]; simpl; [constructor |].
  destruct (HTm_eqb h x); [exact IH | constructor; auto].
Qed.

Lemma Forall_nth_error : forall {A} (P : A -> Prop) l n x,
  Forall P l -> nth_error l n = Some x -> P x.
Proof.
  intros A P l n x Hall Hnth.
  rewrite Forall_forall in Hall. apply Hall.
  eapply nth_error_In; exact Hnth.
Qed.

Lemma eq_rect_r_model_extends :
  forall s1 s2 (M1 : HolModel s1) (E : s2 = s1) s0 (M0 : HolModel s0),
    model_extends M1 M0 -> model_extends (eq_rect_r HolModel M1 E) M0.
Proof. intros s1 s2 M1 E s0 M0 H; destruct E; exact H. Qed.

Lemma eq_rect_r_holds_in :
  forall s1 s2 (M1 : HolModel s1) (E : s2 = s1) t,
    holds_in M1 t -> holds_in (eq_rect_r HolModel M1 E) t.
Proof. intros s1 s2 M1 E t H; destruct E; exact H. Qed.

(* MAIN THEOREM FOR ALL 14 .holb PROOF OPS (Lock 1 §5.7 (d)) *)
Theorem hol_exec_op_preserves_invariant :
  forall HO VO st M op rc st',
    KernelInvariant HO VO st M ->
    hol_exec_op HO st op = (rc, st') ->
    exists (M' : HolModel (ks_sig st')),
      model_extends M' M /\
      KernelInvariant HO VO st' M' /\
      state_prefix st st'.
Proof.
  intros HO VO st M op rc st' Hinv Hexec.
  destruct Hinv as (Hwf & Hext_init & Hthms & Hsteps & Hchks).
  assert (Hinv_full : KernelInvariant HO VO st M) by (split_inv; auto).
  destruct op; unfold hol_exec_op in Hexec; simpl in Hexec.
  - (* OpRefl *)
    destruct (negb (Nat.eqb (tm_bvar_depth t) 0%nat)) eqn:Ebv.
    + inversion Hexec; subst. exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]].
    + destruct (tm_type_check (ks_sig st) nil t) as [ty |] eqn:Ety.
      * inversion Hexec; subst.
        apply tm_type_check_sound in Ety.
        exists M; split; [apply model_extends_refl |].
        apply push_step_preserves_invariant; [exact Hinv_full |].
        assert (Heq_ty : tm_has_ty (ks_sig st) nil (tm_eq ty t t) ty_bool)
          by (apply tm_has_ty_eq; auto).
        split_step; cbn [st_hyps st_concl st_axioms]; auto.
        -- eapply tm_has_ty_nil_bvar0; eauto.
        -- apply entails_refl; exact Ety.
      * inversion Hexec; subst. exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]].
  - (* OpTrans *)
    destruct (nth_error (ks_steps st) a) as [sa |] eqn:Ea;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (nth_error (ks_steps st) b) as [sb |] eqn:Eb;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (split_eq_tm (st_concl sa)) as [[[ty1 l1] r1] |] eqn:E1;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (split_eq_tm (st_concl sb)) as [[[ty2 l2] r2] |] eqn:E2;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (HTy_eqb ty1 ty2 && HTm_eqb r1 l2) eqn:Eeq;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    inversion Hexec; subst.
    rewrite andb_true_iff in Eeq; destruct Eeq as [Htyeq Hrleq].
    apply HTy_eqb_eq in Htyeq; apply HTm_eqb_eq in Hrleq; subst ty2 l2.
    apply split_eq_tm_spec in E1; apply split_eq_tm_spec in E2.
    pose proof (Forall_nth_error _ _ _ _ Hsteps Ea) as (Hha & Hca & _ & Haxa & Henta).
    pose proof (Forall_nth_error _ _ _ _ Hsteps Eb) as (Hhb & Hcb & _ & Haxb & Hentb).
    rewrite E1 in Hca, Henta; rewrite E2 in Hcb, Hentb.
    apply inv_tm_has_ty_eq in Hca; auto; destruct Hca as [Hl1 _].
    apply inv_tm_has_ty_eq in Hcb; auto; destruct Hcb as [_ Hr2].
    exists M; split; [apply model_extends_refl |].
    apply push_step_preserves_invariant; [exact Hinv_full |].
    assert (Heq_ty : tm_has_ty (ks_sig st) nil (tm_eq ty1 l1 r2) ty_bool)
      by (apply tm_has_ty_eq; auto).
    split_step; cbn [st_hyps st_concl st_axioms]; auto.
    + apply Forall_app; auto.
    + eapply tm_has_ty_nil_bvar0; eauto.
    + eapply entails_trans; eauto.
  - (* OpMkComb *)
    destruct (nth_error (ks_steps st) a) as [sa |] eqn:Ea;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (nth_error (ks_steps st) b) as [sb |] eqn:Eb;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (split_eq_tm (st_concl sa)) as [[[ty_fg f] g] |] eqn:E1;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (split_eq_tm (st_concl sb)) as [[[ty_xy x] y] |] eqn:E2;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (is_fun_ty ty_fg) as [[d r] |] eqn:Efun;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (HTy_eqb d ty_xy) eqn:Ed;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    inversion Hexec; subst.
    apply is_fun_ty_spec in Efun; apply HTy_eqb_eq in Ed; subst ty_fg ty_xy.
    apply split_eq_tm_spec in E1; apply split_eq_tm_spec in E2.
    pose proof (Forall_nth_error _ _ _ _ Hsteps Ea) as (Hha & Hca & _ & Haxa & Henta).
    pose proof (Forall_nth_error _ _ _ _ Hsteps Eb) as (Hhb & Hcb & _ & Haxb & Hentb).
    rewrite E1 in Hca, Henta; rewrite E2 in Hcb, Hentb.
    apply inv_tm_has_ty_eq in Hca; auto; destruct Hca as [Hf Hg].
    apply inv_tm_has_ty_eq in Hcb; auto; destruct Hcb as [Hx Hy].
    exists M; split; [apply model_extends_refl |].
    apply push_step_preserves_invariant; [exact Hinv_full |].
    assert (Heq_ty : tm_has_ty (ks_sig st) nil (tm_eq r (HTmApp f x) (HTmApp g y)) ty_bool).
    { apply tm_has_ty_eq; auto; econstructor; eauto. }
    split_step; cbn [st_hyps st_concl st_axioms]; auto.
    + apply Forall_app; auto.
    + eapply tm_has_ty_nil_bvar0; eauto.
    + eapply entails_mk_comb; eauto.
  - (* OpAbs *)
    destruct (negb (ty_wf_b (ks_sig st) fty)) eqn:Ewf;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    apply negb_false_iff in Ewf; apply ty_wf_b_sound in Ewf.
    destruct (nth_error (ks_steps st) c) as [sc |] eqn:Ec;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (split_eq_tm (st_concl sc)) as [[[r l] rr] |] eqn:Eeq;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (forallb (fun h => negb (tm_free_in fid fty h)) (st_hyps sc)) eqn:Enf;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    inversion Hexec; subst.
    apply split_eq_tm_spec in Eeq.
    pose proof (Forall_nth_error _ _ _ _ Hsteps Ec) as (Hhc & Hcc & _ & Haxc & Hentc).
    rewrite Eeq in Hcc, Hentc.
    apply inv_tm_has_ty_eq in Hcc; auto; destruct Hcc as [Hl Hr].
    assert (Hnofree : Forall (fun h => tm_free_in fid fty h = false) (st_hyps sc)).
    { apply Forall_forall. intros h Hin. rewrite forallb_forall in Enf.
      apply negb_true_iff. exact (Enf h Hin). }
    exists M; split; [apply model_extends_refl |].
    apply push_step_preserves_invariant; [exact Hinv_full |].
    assert (Heq_ty : tm_has_ty (ks_sig st) nil
              (tm_eq (ty_fun fty r) (HTmAbs fty (tm_abstract l fid fty 0%nat))
                                    (HTmAbs fty (tm_abstract rr fid fty 0%nat))) ty_bool).
    { apply tm_has_ty_eq; auto; constructor; auto;
      apply (tm_has_ty_abstract_closed (ks_sig st) nil _ _ fid fty); auto. }
    split_step; cbn [st_hyps st_concl st_axioms]; auto.
    + eapply tm_has_ty_nil_bvar0; eauto.
    + apply entails_abs; auto.
  - (* OpBeta *)
    destruct abs_tm;
      try (inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]).
    destruct (negb (Nat.eqb (tm_bvar_depth (HTmAbs dom abs_tm)) 0%nat &&
                    Nat.eqb (tm_bvar_depth arg_tm) 0%nat)) eqn:Ebv;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    destruct (tm_type_check (ks_sig st) nil (HTmAbs dom abs_tm)) as [tabs |] eqn:Eabs;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct tabs;
      try (inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]).
    destruct args as [| d [| r [| u rest]]];
      try (inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]).
    destruct (tm_type_check (ks_sig st) nil arg_tm) as [ta |] eqn:Earg;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (Z.eqb ctor_ext EXT_TY_FUN && HTy_eqb d dom && HTy_eqb ta dom) eqn:Echk;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    inversion Hexec; subst.
    rewrite !andb_true_iff in Echk. destruct Echk as [[Hc Hd] Hta].
    apply Z.eqb_eq in Hc; apply HTy_eqb_eq in Hd; apply HTy_eqb_eq in Hta; subst ctor_ext d ta.
    apply tm_type_check_sound in Eabs; apply tm_type_check_sound in Earg.
    exists M; split; [apply model_extends_refl |].
    apply push_step_preserves_invariant; [exact Hinv_full |].
    assert (Hbody : tm_has_ty (ks_sig st) [dom] abs_tm r).
    { inversion Eabs; subst; auto. }
    assert (Heq_ty : tm_has_ty (ks_sig st) nil
              (tm_eq r (HTmApp (HTmAbs dom abs_tm) arg_tm) (tm_inst_bvar abs_tm 0%nat arg_tm)) ty_bool).
    { apply tm_has_ty_eq; auto.
      - econstructor; eauto.
      - apply (tm_has_ty_inst_bvar (ks_sig st) nil abs_tm r arg_tm dom); auto. }
    split_step; cbn [st_hyps st_concl st_axioms]; auto.
    + eapply tm_has_ty_nil_bvar0; eauto.
    + apply entails_beta; auto.
  - (* OpAssume *)
    destruct (negb (Nat.eqb (tm_bvar_depth p) 0%nat)) eqn:Ebv;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    destruct (tm_type_check (ks_sig st) nil p) as [ty |] eqn:Ep;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (HTy_eqb ty ty_bool) eqn:Eb;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    inversion Hexec; subst.
    apply HTy_eqb_eq in Eb; subst ty.
    apply tm_type_check_sound in Ep.
    exists M; split; [apply model_extends_refl |].
    apply push_step_preserves_invariant; [exact Hinv_full |].
    pose proof (tm_has_ty_nil_bvar0 _ _ _ Ep) as Hbv0.
    split_step; cbn [st_hyps st_concl st_axioms]; auto.
    apply entails_assume; exact Ep.
  - (* OpEqMp *)
    destruct (nth_error (ks_steps st) a) as [sa |] eqn:Ea;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (nth_error (ks_steps st) b) as [sb |] eqn:Eb;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (split_eq_tm (st_concl sa)) as [[[ty l] r] |] eqn:Eeq;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (HTy_eqb ty ty_bool && HTm_eqb (st_concl sb) l) eqn:Echk;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    inversion Hexec; subst.
    rewrite andb_true_iff in Echk; destruct Echk as [Htyb Hl].
    apply HTy_eqb_eq in Htyb; apply HTm_eqb_eq in Hl; subst ty.
    apply split_eq_tm_spec in Eeq.
    pose proof (Forall_nth_error _ _ _ _ Hsteps Ea) as (Hha & Hca & _ & Haxa & Henta).
    pose proof (Forall_nth_error _ _ _ _ Hsteps Eb) as (Hhb & Hcb & _ & Haxb & Hentb).
    rewrite Eeq in Hca, Henta; rewrite Hl in Hcb, Hentb.
    apply inv_tm_has_ty_eq in Hca; auto; destruct Hca as [_ Hr].
    exists M; split; [apply model_extends_refl |].
    apply push_step_preserves_invariant; [exact Hinv_full |].
    split_step; cbn [st_hyps st_concl st_axioms]; auto.
    + apply Forall_app; auto.
    + eapply tm_has_ty_nil_bvar0; eauto.
    + eapply entails_eq_mp; eauto.
  - (* OpDeductAntisym *)
    destruct (nth_error (ks_steps st) a) as [sa |] eqn:Ea;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (nth_error (ks_steps st) b) as [sb |] eqn:Eb;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    inversion Hexec; subst.
    pose proof (Forall_nth_error _ _ _ _ Hsteps Ea) as (Hha & Hca & _ & Haxa & Henta).
    pose proof (Forall_nth_error _ _ _ _ Hsteps Eb) as (Hhb & Hcb & _ & Haxb & Hentb).
    exists M; split; [apply model_extends_refl |].
    apply push_step_preserves_invariant; [exact Hinv_full |].
    assert (Heq_ty : tm_has_ty (ks_sig st) nil (tm_eq ty_bool (st_concl sa) (st_concl sb)) ty_bool)
      by (apply tm_has_ty_eq; auto).
    split_step; cbn [st_hyps st_concl st_axioms]; auto.
    + apply Forall_app; split; apply Forall_filter_neq_tm; auto.
    + eapply tm_has_ty_nil_bvar0; eauto.
    + apply entails_deduct_antisym; auto.
  - (* OpInstType *)
    destruct (Z.ltb MAX_SUBST_LEN (Z.of_nat (length pairs))) eqn:Elim;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    destruct (has_dup_nat (map fst pairs)) eqn:Edup;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    destruct (negb (pairs_wf_b (ks_sig st) pairs)) eqn:Epwf;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    apply negb_false_iff in Epwf.
    destruct (nth_error (ks_steps st) s) as [ss |] eqn:Es;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    inversion Hexec; subst.
    pose proof (Forall_nth_error _ _ _ _ Hsteps Es) as (Hhs & Hcs & _ & Haxs & Hents).
    assert (Hsub_wf : forall v, ty_wf (ks_sig st) (tyvar_sub_lookup pairs v))
      by (intro v; apply tyvar_sub_lookup_wf; exact Epwf).
    exists M; split; [apply model_extends_refl |].
    apply push_step_preserves_invariant; [exact Hinv_full |].
    assert (Hcl_ty : tm_has_ty (ks_sig st) nil (tm_subst_ty (tyvar_sub_lookup pairs) (st_concl ss)) ty_bool).
    { change ty_bool with (ty_subst (tyvar_sub_lookup pairs) ty_bool).
      change (@nil HTy) with (map (ty_subst (tyvar_sub_lookup pairs)) nil).
      apply tm_has_ty_subst_ty; auto. }
    split_step; cbn [st_hyps st_concl st_axioms]; auto.
    + apply Forall_map. eapply Forall_impl; [| exact Hhs].
      intros h [Hh _].
      assert (Hh' : tm_has_ty (ks_sig st) nil (tm_subst_ty (tyvar_sub_lookup pairs) h) ty_bool).
      { change ty_bool with (ty_subst (tyvar_sub_lookup pairs) ty_bool).
        change (@nil HTy) with (map (ty_subst (tyvar_sub_lookup pairs)) nil).
        apply tm_has_ty_subst_ty; auto. }
      split; [exact Hh' | eapply tm_has_ty_nil_bvar0; eauto].
    + eapply tm_has_ty_nil_bvar0; eauto.
    + apply entails_inst_type; auto.
  - (* OpInstTerm *)
    destruct (Z.ltb MAX_SUBST_LEN (Z.of_nat (length triples))) eqn:Elim;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    destruct (has_dup_fvar (map fst triples)) eqn:Edup;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    destruct (negb (triples_ok_b (ks_sig st) triples)) eqn:Etok;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    apply negb_false_iff in Etok.
    destruct (nth_error (ks_steps st) s) as [ss |] eqn:Es;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    inversion Hexec; subst.
    pose proof (Forall_nth_error _ _ _ _ Hsteps Es) as (Hhs & Hcs & _ & Haxs & Hents).
    assert (Hsub_ty : forall id ty, ty_wf (ks_sig st) ty ->
              tm_has_ty (ks_sig st) nil (fvar_sub_lookup triples id ty) ty)
      by (intros id ty Hw; apply fvar_sub_lookup_typed; auto).
    exists M; split; [apply model_extends_refl |].
    apply push_step_preserves_invariant; [exact Hinv_full |].
    assert (Hcl_ty : tm_has_ty (ks_sig st) nil (tm_subst_fvar (fvar_sub_lookup triples) (st_concl ss)) ty_bool)
      by (apply tm_has_ty_subst_fvar; auto).
    split_step; cbn [st_hyps st_concl st_axioms]; auto.
    + apply Forall_map. eapply Forall_impl; [| exact Hhs].
      intros h [Hh _].
      assert (Hh' : tm_has_ty (ks_sig st) nil (tm_subst_fvar (fvar_sub_lookup triples) h) ty_bool)
        by (apply tm_has_ty_subst_fvar; auto).
      split; [exact Hh' | eapply tm_has_ty_nil_bvar0; eauto].
    + eapply tm_has_ty_nil_bvar0; eauto.
    + apply entails_inst_term; auto.
  - (* OpDefConst *)
    destruct (Z.ltb MAX_TY_ARITY (Z.of_nat ar)) eqn:Ear;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    destruct (lookup_const_entries (ks_consts st) ext) eqn:Efresh;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    destruct (negb (Nat.eqb (tm_bvar_depth rhs) 0%nat) || tm_has_fvar rhs) eqn:Efv;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    apply orb_false_iff in Efv; destruct Efv as [Ebv Hnofv].
    destruct (tm_type_check (ks_sig st) nil rhs) as [rty |] eqn:Erhs;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (tm_vars_lt_b ar rhs && ty_vars_lt_b ar rty) eqn:Elt;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    rewrite andb_true_iff in Elt; destruct Elt as [Htm_lt Hty_lt].
    apply tm_vars_lt_b_sound in Htm_lt; apply ty_vars_lt_b_sound in Hty_lt.
    apply tm_type_check_sound in Erhs.
    (* Conservative model extension via HolModel.extend_model_const! *)
    destruct (extend_model_const M ext ar rhs rty Efresh Erhs Hnofv Htm_lt Hty_lt)
      as [M1 [HM1_ext HM1_eq]].
    set (st1 := {|
      ks_ctors     := ks_ctors st;
      ks_consts    := ks_consts st ++ [mkConstEntry ext ar 1 rty (Some rhs) None];
      ks_thms      := ks_thms st;
      ks_checkers  := ks_checkers st;
      ks_steps     := ks_steps st;
      ks_tip       := ks_tip st;
      ks_n_entries := ks_n_entries st
    |}) in *.
    assert (Hsig1 : ks_sig st1 = sig_add_const (ks_sig st) ext ar rty).
    { unfold ks_sig, st1, sig_add_const; simpl. f_equal.
      apply functional_extensionality; intro c.
      apply (lookup_const_app_fresh (ks_consts st) c (mkConstEntry ext ar 1 rty (Some rhs) None) Efresh). }
    set (M1' := eq_rect_r HolModel M1 Hsig1).
    assert (HM1'_ext : model_extends M1' M).
    { apply eq_rect_r_model_extends; exact HM1_ext. }
    assert (HM1'_eq : holds_in M1' (tm_eq rty (HTmConst ext (tvs_list ar)) rhs)).
    { apply eq_rect_r_holds_in; exact HM1_eq. }
    assert (Hpref1 : state_prefix st st1).
    { repeat split; simpl; try (exists nil; rewrite app_nil_r; reflexivity); try reflexivity.
      eexists; reflexivity. }
    assert (Hinv1 : KernelInvariant HO VO st1 M1').
    { split_inv.
      - exact (m_sig_wf M1').
      - eapply sig_extends_trans; [exact (proj1 HM1'_ext) | exact Hext_init].
      - eapply Forall_impl; [| exact Hthms]. intros e He; eapply ThmEntryValid_model_extends; eauto.
      - eapply Forall_impl; [| exact Hsteps]. intros s Hs; eapply StepThmValid_model_extends; eauto.
      - exact Hchks. }
    assert (Heq_ty : tm_has_ty (ks_sig st1) nil (tm_eq rty (HTmConst ext (tvs_list ar)) rhs) ty_bool).
    { apply tm_has_ty_eq; [exact (m_sig_wf M1') | |].
      - replace rty with (ty_subst (nth_ty (tvs_list ar)) rty) by (apply ty_subst_tvs_id; exact Hty_lt).
        econstructor.
        + rewrite Hsig1. unfold sig_add_const; simpl; rewrite Z.eqb_refl; reflexivity.
        + apply tvs_list_length.
        + apply tvs_list_wf.
      - eapply tm_has_ty_mono; [exact (proj1 HM1'_ext) | exact Erhs]. }
    assert (Heq_bv : tm_bvar_depth (tm_eq rty (HTmConst ext (tvs_list ar)) rhs) = 0%nat)
      by (eapply tm_has_ty_nil_bvar0; eauto).
    destruct (hol_insert_thm HO st1 (tm_eq rty (HTmConst ext (tvs_list ar)) rhs) 0)
      as [[[rc1 st2] d1] idx1] eqn:Hins.
    pose proof (hol_insert_thm_preserves_invariant HO VO st1 M1' _ 0 rc1 st2 d1 idx1
                  Hinv1 Heq_ty Heq_bv axioms_allowed_0 HM1'_eq Hins) as [Esig2 [Hinv2 Hpref2]].
    set (M2 := eq_rect_r HolModel M1' Esig2).
    assert (HM2_ext : model_extends M2 M).
    { eapply model_extends_trans; [| exact HM1'_ext].
      apply eq_rect_r_model_extends; apply model_extends_refl. }
    destruct (Z.eqb rc1 OK) eqn:Erc1.
    + inversion Hexec; subst.
      exists M2; split; [exact HM2_ext |].
      pose proof (push_step_preserves_invariant HO VO st2 M2
                    (mkStepThm nil (tm_eq rty (HTmConst ext (tvs_list ar)) rhs) 0) Hinv2) as Hps.
      destruct Hps as [Hinv3 Hpref3].
      * split_step; cbn [st_hyps st_concl st_axioms]; auto.
        -- rewrite Esig2; exact Heq_ty.
        -- apply (proj2 (entails_nil_holds M2 _)).
           apply eq_rect_r_holds_in; exact HM1'_eq.
      * split; [exact Hinv3 | eapply state_prefix_trans; [exact Hpref1 | eapply state_prefix_trans; eauto]].
    + inversion Hexec; subst.
      exists M2; split; [exact HM2_ext | split; [exact Hinv2 | eapply state_prefix_trans; eauto]].
  - (* OpDefType *)
    destruct (Z.ltb MAX_TY_ARITY (Z.of_nat ar)) eqn:Ear;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    destruct (Z.eqb abs_ext rep_ext) eqn:Ene;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    assert (Hne : abs_ext <> rep_ext) by (intro H; apply Z.eqb_eq in H; congruence).
    destruct (lookup_ctor_entries (ks_ctors st) ty_ext) eqn:Eft;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    destruct (lookup_const_entries (ks_consts st) abs_ext) eqn:Efa;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    destruct (lookup_const_entries (ks_consts st) rep_ext) eqn:Efr;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    destruct (nth_error (ks_steps st) sw) as [s_w |] eqn:Esw;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (st_hyps s_w) eqn:Ehyps;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (st_concl s_w) as [| | | P w |] eqn:Econcl;
      try (inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]).
    destruct (negb (Nat.eqb (tm_bvar_depth P) 0%nat) || tm_has_fvar P) eqn:Epfv;
      [inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]] |].
    apply orb_false_iff in Epfv; destruct Epfv as [_ HPnofv].
    destruct (tm_type_check (ks_sig st) nil P) as [pty |] eqn:EPty;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (is_fun_ty pty) as [[R rt] |] eqn:Epfun;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (HTy_eqb rt ty_bool) eqn:Ert;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (tm_vars_lt_b ar P && ty_vars_lt_b ar R) eqn:Elt;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    apply is_fun_ty_spec in Epfun; apply HTy_eqb_eq in Ert; subst pty rt.
    rewrite andb_true_iff in Elt; destruct Elt as [HPlt HRlt].
    apply tm_vars_lt_b_sound in HPlt; apply ty_vars_lt_b_sound in HRlt.
    apply tm_type_check_sound in EPty.
    pose proof (Forall_nth_error _ _ _ _ Hsteps Esw) as (_ & _ & _ & Haxw & Hentw).
    rewrite Ehyps, Econcl in Hentw.
    apply (proj1 (entails_nil_holds M _)) in Hentw.
    (* Conservative witnessed type extension via HolModel.extend_model_type! *)
    destruct (extend_model_type M ty_ext ar abs_ext rep_ext P w R
                Hne Eft Efa Efr Hentw EPty HPnofv HPlt HRlt)
      as [M1 [HM1_ext [HM1_ath HM1_rth]]].
    pose proof (tm_has_ty_deftype_thms (ks_sig st) ty_ext ar abs_ext rep_ext P R
                  Hwf Hne Eft Efa Efr EPty HRlt) as (Hwf1 & _ & Hath_ty & Hrth_ty).
    set (Tn := HTyApp ty_ext (tvs_list ar)) in *.
    set (st1 := {|
      ks_ctors     := ks_ctors st ++ [mkCtorEntry ty_ext ar 1];
      ks_consts    := ks_consts st ++
        [mkConstEntry abs_ext ar 2 (ty_fun R Tn) None (Some ty_ext);
         mkConstEntry rep_ext ar 3 (ty_fun Tn R) None (Some ty_ext)];
      ks_thms      := ks_thms st;
      ks_checkers  := ks_checkers st;
      ks_steps     := ks_steps st;
      ks_tip       := ks_tip st;
      ks_n_entries := ks_n_entries st
    |}) in *.
    assert (Hsig1 : ks_sig st1 = sig_add_type (ks_sig st) ty_ext ar abs_ext rep_ext R).
    { unfold ks_sig, st1, sig_add_type; simpl. f_equal; apply functional_extensionality; intro c.
      - apply (lookup_ctor_app_fresh (ks_ctors st) c (mkCtorEntry ty_ext ar 1) Eft).
      - replace (ks_consts st ++
                 [mkConstEntry abs_ext ar 2 (ty_fun R Tn) None (Some ty_ext);
                  mkConstEntry rep_ext ar 3 (ty_fun Tn R) None (Some ty_ext)])
          with ((ks_consts st ++ [mkConstEntry abs_ext ar 2 (ty_fun R Tn) None (Some ty_ext)]) ++
                [mkConstEntry rep_ext ar 3 (ty_fun Tn R) None (Some ty_ext)])
          by (rewrite <- app_assoc; reflexivity).
        set (ca := mkConstEntry abs_ext ar 2 (ty_fun R Tn) None (Some ty_ext)).
        set (cr := mkConstEntry rep_ext ar 3 (ty_fun Tn R) None (Some ty_ext)).
        assert (Efr1 : lookup_const_entries (ks_consts st ++ [ca]) rep_ext = None).
        { rewrite (lookup_const_app_fresh (ks_consts st) rep_ext ca Efa). simpl.
          destruct (Z.eqb rep_ext abs_ext) eqn:E; [apply Z.eqb_eq in E; congruence | exact Efr]. }
        rewrite (lookup_const_app_fresh (ks_consts st ++ [ca]) c cr Efr1). simpl.
        rewrite (lookup_const_app_fresh (ks_consts st) c ca Efa). simpl.
        destruct (Z.eqb c abs_ext) eqn:Ea.
        + apply Z.eqb_eq in Ea; subst c.
          destruct (Z.eqb abs_ext rep_ext) eqn:E; [apply Z.eqb_eq in E; congruence | reflexivity].
        + reflexivity. }
    set (M1' := eq_rect_r HolModel M1 Hsig1).
    assert (HM1'_ext : model_extends M1' M).
    { apply eq_rect_r_model_extends; exact HM1_ext. }
    assert (HM1'_ath : holds_in M1' (deftype_abs_rep_thm ty_ext ar abs_ext rep_ext)).
    { apply eq_rect_r_holds_in; exact HM1_ath. }
    assert (HM1'_rth : holds_in M1' (deftype_rep_abs_thm ty_ext ar abs_ext rep_ext P R)).
    { apply eq_rect_r_holds_in; exact HM1_rth. }
    assert (Hath_ty' : tm_has_ty (ks_sig st1) nil (deftype_abs_rep_thm ty_ext ar abs_ext rep_ext) ty_bool)
      by (rewrite Hsig1; exact Hath_ty).
    assert (Hrth_ty' : tm_has_ty (ks_sig st1) nil (deftype_rep_abs_thm ty_ext ar abs_ext rep_ext P R) ty_bool)
      by (rewrite Hsig1; exact Hrth_ty).
    assert (Hpref1 : state_prefix st st1).
    { repeat split; simpl; try (exists nil; rewrite app_nil_r; reflexivity); try reflexivity;
        eexists; reflexivity. }
    assert (Hinv1 : KernelInvariant HO VO st1 M1').
    { split_inv.
      - exact (m_sig_wf M1').
      - eapply sig_extends_trans; [exact (proj1 HM1'_ext) | exact Hext_init].
      - eapply Forall_impl; [| exact Hthms]. intros e He; eapply ThmEntryValid_model_extends; eauto.
      - eapply Forall_impl; [| exact Hsteps]. intros s Hs; eapply StepThmValid_model_extends; eauto.
      - exact Hchks. }
    set (ath := deftype_abs_rep_thm ty_ext ar abs_ext rep_ext) in *.
    set (rth := deftype_rep_abs_thm ty_ext ar abs_ext rep_ext P R) in *.
    destruct (hol_insert_thm HO st1 ath (st_axioms s_w)) as [[[rc1 st2] d1] idx1] eqn:Hins1.
    pose proof (hol_insert_thm_preserves_invariant HO VO st1 M1' ath (st_axioms s_w)
                  rc1 st2 d1 idx1 Hinv1 Hath_ty' (tm_has_ty_nil_bvar0 _ _ _ Hath_ty')
                  Haxw HM1'_ath Hins1) as [Esig2 [Hinv2 Hpref2]].
    set (M2 := eq_rect_r HolModel M1' Esig2).
    assert (HM2_ext : model_extends M2 M).
    { eapply model_extends_trans; [| exact HM1'_ext].
      apply eq_rect_r_model_extends; apply model_extends_refl. }
    destruct (Z.eqb rc1 OK) eqn:Erc1.
    + assert (Hrth_ty2 : tm_has_ty (ks_sig st2) nil rth ty_bool) by (rewrite Esig2; exact Hrth_ty').
      assert (HM2_rth : holds_in M2 rth).
      { apply eq_rect_r_holds_in; exact HM1'_rth. }
      assert (HM2_ath : holds_in M2 ath).
      { apply eq_rect_r_holds_in; exact HM1'_ath. }
      destruct (hol_insert_thm HO st2 rth (st_axioms s_w)) as [[[rc2 st3] d2] idx2] eqn:Hins2.
      pose proof (hol_insert_thm_preserves_invariant HO VO st2 M2 rth (st_axioms s_w)
                    rc2 st3 d2 idx2 Hinv2 Hrth_ty2 (tm_has_ty_nil_bvar0 _ _ _ Hrth_ty2)
                    Haxw HM2_rth Hins2) as [Esig3 [Hinv3 Hpref3]].
      set (M3 := eq_rect_r HolModel M2 Esig3).
      assert (HM3_ext : model_extends M3 M).
      { eapply model_extends_trans; [| exact HM2_ext].
        apply eq_rect_r_model_extends; apply model_extends_refl. }
      destruct (Z.eqb rc2 OK) eqn:Erc2.
      * inversion Hexec; subst.
        exists M3; split; [exact HM3_ext |].
        pose proof (push_step_preserves_invariant HO VO st3 M3
                      (mkStepThm nil ath (st_axioms s_w)) Hinv3) as Hps.
        destruct Hps as [Hinv4 Hpref4].
        -- split_step; cbn [st_hyps st_concl st_axioms]; auto.
           ++ rewrite Esig3, Esig2; exact Hath_ty'.
           ++ apply (proj2 (entails_nil_holds M3 _)).
              apply eq_rect_r_holds_in; exact HM2_ath.
        -- split; [exact Hinv4 |].
           eapply state_prefix_trans; [exact Hpref1 |].
           eapply state_prefix_trans; [exact Hpref2 |].
           eapply state_prefix_trans; eauto.
      * inversion Hexec; subst.
        exists M3; split; [exact HM3_ext | split; [exact Hinv3 | eapply state_prefix_trans; [exact Hpref1 | eapply state_prefix_trans; eauto]]].
    + inversion Hexec; subst.
      exists M2; split; [exact HM2_ext | split; [exact Hinv2 | eapply state_prefix_trans; eauto]].
  - (* OpAxiom k *)
    destruct (Z.eqb k 0) eqn:Ek0.
    + inversion Hexec; subst. exists M; split; [apply model_extends_refl |].
      apply push_step_preserves_invariant; [exact Hinv_full |].
      split_step; cbn [st_hyps st_concl st_axioms]; auto.
      * apply tm_has_ty_ax_eta; exact Hwf.
      * apply (proj2 (entails_nil_holds M ax_eta)), ax_eta_valid.
    + destruct (Z.eqb k 1) eqn:Ek1.
      * inversion Hexec; subst. exists M; split; [apply model_extends_refl |].
        apply push_step_preserves_invariant; [exact Hinv_full |].
        split_step; cbn [st_hyps st_concl st_axioms]; auto.
        -- apply tm_has_ty_ax_choice; exact Hwf.
        -- apply (proj2 (entails_nil_holds M ax_choice)), ax_choice_valid.
      * destruct (Z.eqb k 2) eqn:Ek2.
        -- inversion Hexec; subst. exists M; split; [apply model_extends_refl |].
           apply push_step_preserves_invariant; [exact Hinv_full |].
           split_step; cbn [st_hyps st_concl st_axioms]; auto.
           ++ apply tm_has_ty_ax_infinity; exact Hwf.
           ++ apply (proj2 (entails_nil_holds M ax_infinity)), ax_infinity_valid.
        -- inversion Hexec; subst. exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]].
  - (* OpRefThm d *)
    destruct (hol_find_thm st d) as [hit |] eqn:Ehit;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    destruct (nth_error (ks_thms st) hit) as [e |] eqn:Enth;
      [| inversion Hexec; subst; exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]]].
    inversion Hexec; subst.
    pose proof (Forall_nth_error _ _ _ _ Hthms Enth) as (Hty & Hbv & Hax & Hhold).
    exists M; split; [apply model_extends_refl |].
    apply push_step_preserves_invariant; [exact Hinv_full |].
    split_step; cbn [st_hyps st_concl st_axioms]; auto.
    apply (proj2 (entails_nil_holds M _)); exact Hhold.
  - (* OpInvalid *)
    inversion Hexec; subst. exists M; split; [apply model_extends_refl | split; [exact Hinv_full | apply state_prefix_refl]].
Qed.

(* Explicit check: OpAxiom k with k >= 3 or k < 0 always rejects with ERR_AXIOM *)
Theorem hol_exec_op_rejects_bad_axiom :
  forall HO st k,
    k <> 0 -> k <> 1 -> k <> 2 ->
    hol_exec_op HO st (OpAxiom k) = (ERR_AXIOM, st).
Proof.
  intros HO st k H0 H1 H2. unfold hol_exec_op; simpl.
  destruct (Z.eqb k 0) eqn:E0; [apply Z.eqb_eq in E0; congruence |].
  destruct (Z.eqb k 1) eqn:E1; [apply Z.eqb_eq in E1; congruence |].
  destruct (Z.eqb k 2) eqn:E2; [apply Z.eqb_eq in E2; congruence |].
  reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)
(* 11. Reflective Checker Registration & Admission                            *)
(*     (core/seed/hol.c:515-545, ABI §§3.5, 4.6)                              *)
(* -------------------------------------------------------------------------- *)

(* Resolve all used theorem digests against ks_thms st *)
Fixpoint resolve_used_thms (st : KernelState) (used : list Digest128) : option (list HTm) :=
  match used with
  | nil => Some nil
  | d :: tl =>
      match hol_find_thm st d with
      | Some hit =>
          match nth_error (ks_thms st) hit, resolve_used_thms st tl with
          | Some e, Some rest => Some (te_concl e :: rest)
          | _, _ => None
          end
      | None => None
      end
  end.

Lemma resolve_used_thms_holds :
  forall HO VO st M used ctx,
    KernelInvariant HO VO st M ->
    resolve_used_thms st used = Some ctx ->
    Forall (holds_in M) ctx.
Proof.
  intros HO VO st M used. induction used as [| d tl IH]; intros ctx Hinv Hres; simpl in Hres.
  - inversion Hres; subst; constructor.
  - destruct (hol_find_thm st d) as [hit |] eqn:Hf; [| discriminate].
    destruct (nth_error (ks_thms st) hit) as [e |] eqn:Hn; [| discriminate].
    destruct (resolve_used_thms st tl) as [rest |] eqn:Hr; [| discriminate].
    inversion Hres; subst. constructor.
    + destruct Hinv as (_ & _ & Hthms & _ & _).
      pose proof (Forall_nth_error _ _ _ _ Hthms Hn) as (_ & _ & _ & Hhold).
      exact Hhold.
    + apply IH; auto.
Qed.

(* Minimal sorted signature package invariant matching hol_collect_sig / encode_pkg_mem. *)
Definition pkg_matches_state (st : KernelState) (ctx : list HTm) (claim : HTm) (p : ClaimPkg) : Prop :=
  pkg_in_range p /\
  sig_extends (ks_sig st) (pkg_sig p) /\
  pkg_ctx p = ctx /\
  pkg_claim p = claim.

(* Reflect-run check matching core/seed/hol.c:515-526 *)
Definition reflect_run (HO : HashOracle) (VO : VmOracle) (st : KernelState)
    (ci : nat) (used : list Digest128) (claim : HTm) (pkg : ClaimPkg)
    (cert : list Z) (fuel : Z) : Z :=
  if Z.ltb fuel 0 || Z.ltb MAX_CHK_FUEL fuel || Z.ltb MAX_CHK_REFS (Z.of_nat (length used)) then ERR_LIMIT
  else if negb (Nat.eqb (tm_bvar_depth claim) 0%nat) then ERR_RULE
  else match tm_type_check (ks_sig st) nil claim with
       | Some ty =>
           if negb (HTy_eqb ty ty_bool) then ERR_TYPE
           else match resolve_used_thms st used, nth_error (ks_checkers st) ci with
                | Some ctx, Some ce =>
                    let env := mk_vm_env (HO.(ho_thm) (canon_term claim)) (encode_pkg pkg) cert in
                    if Z.eqb (VO.(vo_run) (cke_code ce) (cke_n_instrs ce) env fuel) VM_ACCEPT
                    then OK else ERR_REJECT
                | None, _ => ERR_UNKNOWN
                | _, None => ERR_UNKNOWN
                end
       | None => ERR_TYPE
       end.

(* Checker registration matching core/seed/hol.c:531-548 *)
Definition hol_reg_chk_body (HO : HashOracle) (VO : VmOracle) (st : KernelState)
    (code : list Z) (ni : nat) (sthm : Digest128)
    (wf : Z) (wu : list Digest128) (wcl : HTm) (wpkg : ClaimPkg) (wc : list Z)
    : Z * KernelState * Digest128 :=
  if Nat.eqb ni 0%nat then (ERR_DECODE, st, ZERO_DIGEST128)
  else if Z.ltb MAX_CHK_INSTRS (Z.of_nat ni) || negb (Nat.eqb (length code) (4 * ni))
  then (ERR_LIMIT, st, ZERO_DIGEST128)
  else
    let ch := HO.(ho_prog) ni code in
    match hol_find_chk st ch with
    | Some hit =>
        match nth_error (ks_checkers st) hit with
        | Some ce =>
            if negb (Nat.eqb (cke_n_instrs ce) ni && Zlist_eqb (cke_code ce) code)
            then (ERR_HASH_COLLISION, st, ZERO_DIGEST128)
            else
              match hol_find_thm st sthm with
              | None => (ERR_UNKNOWN, st, ZERO_DIGEST128)
              | Some si =>
                  if negb (Zlist_eqb (HO.(ho_defgraph) st) PIN_REFLECT_DEFGRAPH_BYTES)
                  then (ERR_PIN, st, ZERO_DIGEST128)
                  else match build_template (ks_sig st) code ni, nth_error (ks_thms st) si with
                       | Some s_exp, Some te =>
                           if negb (HTm_eqb (te_concl te) s_exp)
                           then (ERR_SHAPE, st, ZERO_DIGEST128)
                           else
                             let rc := reflect_run HO VO st hit wu wcl wpkg wc wf in
                             if Z.eqb rc ERR_REJECT then (ERR_VACUOUS, st, ZERO_DIGEST128)
                             else if Z.eqb rc OK then (OK, st, ch)
                             else (rc, st, ZERO_DIGEST128)
                       | None, _ => (ERR_PIN, st, ZERO_DIGEST128)
                       | _, None => (ERR_UNKNOWN, st, ZERO_DIGEST128)
                       end
              end
        | None => (ERR_HASH_COLLISION, st, ZERO_DIGEST128)
        end
    | None =>
        match hol_find_thm st sthm with
        | None => (ERR_UNKNOWN, st, ZERO_DIGEST128)
        | Some si =>
            if negb (Zlist_eqb (HO.(ho_defgraph) st) PIN_REFLECT_DEFGRAPH_BYTES)
            then (ERR_PIN, st, ZERO_DIGEST128)
            else match build_template (ks_sig st) code ni, nth_error (ks_thms st) si with
                 | Some s_exp, Some te =>
                     if negb (HTm_eqb (te_concl te) s_exp)
                     then (ERR_SHAPE, st, ZERO_DIGEST128)
                     else
                       let ci := length (ks_checkers st) in
                       let st1 := {|
                         ks_ctors     := ks_ctors st;
                         ks_consts    := ks_consts st;
                         ks_thms      := ks_thms st;
                         ks_checkers  := ks_checkers st ++ [mkCheckerEntry ch code ni si];
                         ks_steps     := ks_steps st;
                         ks_tip       := ks_tip st;
                         ks_n_entries := ks_n_entries st
                       |} in
                       let rc := reflect_run HO VO st1 ci wu wcl wpkg wc wf in
                       if Z.eqb rc ERR_REJECT then (ERR_VACUOUS, st1, ZERO_DIGEST128)
                       else if Z.eqb rc OK then (OK, st1, ch)
                       else (rc, st1, ZERO_DIGEST128)
                 | None, _ => (ERR_PIN, st, ZERO_DIGEST128)
                 | _, None => (ERR_UNKNOWN, st, ZERO_DIGEST128)
                 end
        end
    end.

(* §4.6 Collision Guard #2: Distinct checker bytecode sharing a prog hash ALWAYS returns ERR_HASH_COLLISION! *)
Theorem hol_reg_chk_body_collision_guard :
  forall HO VO st code ni sthm wf wu wcl wpkg wc hit ce,
    (0 < ni)%nat ->
    Z.of_nat ni <= MAX_CHK_INSTRS ->
    length code = (4 * ni)%nat ->
    hol_find_chk st (HO.(ho_prog) ni code) = Some hit ->
    nth_error (ks_checkers st) hit = Some ce ->
    (cke_n_instrs ce <> ni \/ cke_code ce <> code) ->
    hol_reg_chk_body HO VO st code ni sthm wf wu wcl wpkg wc =
      (ERR_HASH_COLLISION, st, ZERO_DIGEST128).
Proof.
  intros HO VO st code ni sthm wf wu wcl wpkg wc hit ce Hpos Hle Hlen Hfind Hnth Hneq.
  unfold hol_reg_chk_body.
  destruct (Nat.eqb ni 0%nat) eqn:E0; [apply Nat.eqb_eq in E0; lia |].
  destruct (Z.ltb MAX_CHK_INSTRS (Z.of_nat ni)) eqn:El; [apply Z.ltb_lt in El; lia |].
  rewrite Hlen, Nat.eqb_refl; simpl.
  rewrite Hfind, Hnth.
  destruct (Nat.eqb (cke_n_instrs ce) ni && Zlist_eqb (cke_code ce) code) eqn:Eeq.
  - rewrite andb_true_iff in Eeq; destruct Eeq as [Hn Hc].
    apply Nat.eqb_eq in Hn; apply Zlist_eqb_eq in Hc.
    destruct Hneq; contradiction.
  - reflexivity.
Qed.

(* Registration rejects unpinned defgraph with ERR_PIN *)
Theorem hol_reg_chk_body_checks_pin :
  forall HO VO st code ni sthm wf wu wcl wpkg wc si,
    (0 < ni)%nat ->
    Z.of_nat ni <= MAX_CHK_INSTRS ->
    length code = (4 * ni)%nat ->
    hol_find_chk st (HO.(ho_prog) ni code) = None ->
    hol_find_thm st sthm = Some si ->
    HO.(ho_defgraph) st <> PIN_REFLECT_DEFGRAPH_BYTES ->
    hol_reg_chk_body HO VO st code ni sthm wf wu wcl wpkg wc =
      (ERR_PIN, st, ZERO_DIGEST128).
Proof.
  intros HO VO st code ni sthm wf wu wcl wpkg wc si Hpos Hle Hlen Hfc Hft Hpin.
  unfold hol_reg_chk_body.
  destruct (Nat.eqb ni 0%nat) eqn:E0; [apply Nat.eqb_eq in E0; lia |].
  destruct (Z.ltb MAX_CHK_INSTRS (Z.of_nat ni)) eqn:El; [apply Z.ltb_lt in El; lia |].
  rewrite Hlen, Nat.eqb_refl; simpl.
  rewrite Hfc, Hft.
  destruct (Zlist_eqb (ho_defgraph HO st) PIN_REFLECT_DEFGRAPH_BYTES) eqn:Ep.
  - apply Zlist_eqb_eq in Ep; contradiction.
  - reflexivity.
Qed.

(* Registration rejects mismatched S_expected(code) TermId with ERR_SHAPE *)
Theorem hol_reg_chk_body_checks_shape :
  forall HO VO st code ni sthm wf wu wcl wpkg wc si te s_exp,
    (0 < ni)%nat ->
    Z.of_nat ni <= MAX_CHK_INSTRS ->
    length code = (4 * ni)%nat ->
    hol_find_chk st (HO.(ho_prog) ni code) = None ->
    hol_find_thm st sthm = Some si ->
    HO.(ho_defgraph) st = PIN_REFLECT_DEFGRAPH_BYTES ->
    build_template (ks_sig st) code ni = Some s_exp ->
    nth_error (ks_thms st) si = Some te ->
    te_concl te <> s_exp ->
    hol_reg_chk_body HO VO st code ni sthm wf wu wcl wpkg wc =
      (ERR_SHAPE, st, ZERO_DIGEST128).
Proof.
  intros HO VO st code ni sthm wf wu wcl wpkg wc si te s_exp
         Hpos Hle Hlen Hfc Hft Hpin Htpl Hnth Hneq.
  unfold hol_reg_chk_body.
  destruct (Nat.eqb ni 0%nat) eqn:E0; [apply Nat.eqb_eq in E0; lia |].
  destruct (Z.ltb MAX_CHK_INSTRS (Z.of_nat ni)) eqn:El; [apply Z.ltb_lt in El; lia |].
  rewrite Hlen, Nat.eqb_refl; simpl.
  rewrite Hfc, Hft, Hpin.
  destruct (Zlist_eqb PIN_REFLECT_DEFGRAPH_BYTES PIN_REFLECT_DEFGRAPH_BYTES) eqn:Ep;
    [| exfalso; pose proof (proj2 (Zlist_eqb_eq PIN_REFLECT_DEFGRAPH_BYTES PIN_REFLECT_DEFGRAPH_BYTES) eq_refl); congruence].
  simpl. rewrite Htpl, Hnth.
  destruct (HTm_eqb (te_concl te) s_exp) eqn:Es.
  - apply HTm_eqb_eq in Es; contradiction.
  - reflexivity.
Qed.

(* Registration rejects vacuous witness (ERR_REJECT -> ERR_VACUOUS) *)
Theorem hol_reg_chk_body_checks_non_vacuous :
  forall HO VO st code ni sthm wf wu wcl wpkg wc si te s_exp,
    (0 < ni)%nat ->
    Z.of_nat ni <= MAX_CHK_INSTRS ->
    length code = (4 * ni)%nat ->
    hol_find_chk st (HO.(ho_prog) ni code) = None ->
    hol_find_thm st sthm = Some si ->
    HO.(ho_defgraph) st = PIN_REFLECT_DEFGRAPH_BYTES ->
    build_template (ks_sig st) code ni = Some s_exp ->
    nth_error (ks_thms st) si = Some te ->
    te_concl te = s_exp ->
    let st1 := {|
      ks_ctors     := ks_ctors st;
      ks_consts    := ks_consts st;
      ks_thms      := ks_thms st;
      ks_checkers  := ks_checkers st ++ [mkCheckerEntry (HO.(ho_prog) ni code) code ni si];
      ks_steps     := ks_steps st;
      ks_tip       := ks_tip st;
      ks_n_entries := ks_n_entries st
    |} in
    reflect_run HO VO st1 (length (ks_checkers st)) wu wcl wpkg wc wf = ERR_REJECT ->
    hol_reg_chk_body HO VO st code ni sthm wf wu wcl wpkg wc =
      (ERR_VACUOUS, st1, ZERO_DIGEST128).
Proof.
  intros HO VO st code ni sthm wf wu wcl wpkg wc si te s_exp
         Hpos Hle Hlen Hfc Hft Hpin Htpl Hnth Heq st1 Hrej.
  unfold hol_reg_chk_body.
  destruct (Nat.eqb ni 0%nat) eqn:E0; [apply Nat.eqb_eq in E0; lia |].
  destruct (Z.ltb MAX_CHK_INSTRS (Z.of_nat ni)) eqn:El; [apply Z.ltb_lt in El; lia |].
  rewrite Hlen, Nat.eqb_refl; simpl.
  rewrite Hfc, Hft, Hpin.
  destruct (Zlist_eqb PIN_REFLECT_DEFGRAPH_BYTES PIN_REFLECT_DEFGRAPH_BYTES) eqn:Ep;
    [| exfalso; pose proof (proj2 (Zlist_eqb_eq PIN_REFLECT_DEFGRAPH_BYTES PIN_REFLECT_DEFGRAPH_BYTES) eq_refl); congruence].
  simpl. rewrite Htpl, Hnth, Heq.
  destruct (HTm_eqb s_exp s_exp) eqn:Es;
    [| exfalso; pose proof (proj2 (HTm_eqb_eq s_exp s_exp) eq_refl); congruence].
  simpl. fold st1. rewrite Hrej. reflexivity.
Qed.

(* Registration preserves KernelInvariant and state_prefix under PinnedReflectSpec *)
Theorem hol_reg_chk_body_preserves_invariant :
  forall HO VO st M code ni sthm wf wu wcl wpkg wc rc st' ch,
    PinnedReflectSpec HO VO ->
    KernelInvariant HO VO st M ->
    hol_reg_chk_body HO VO st code ni sthm wf wu wcl wpkg wc = (rc, st', ch) ->
    exists (E : ks_sig st' = ks_sig st),
      KernelInvariant HO VO st' (eq_rect_r HolModel M E) /\
      state_prefix st st'.
Proof.
  intros HO VO st M code ni sthm wf wu wcl wpkg wc rc st' ch Hpin Hinv Hreg.
  assert (Hsame : forall s, s = st ->
    exists (E : ks_sig s = ks_sig st),
      KernelInvariant HO VO s (eq_rect_r HolModel M E) /\ state_prefix st s).
  { intros s ->. exists eq_refl; simpl; split; [exact Hinv | apply state_prefix_refl]. }
  unfold hol_reg_chk_body in Hreg.
  destruct (Nat.eqb ni 0%nat) eqn:E0; [inversion Hreg; subst; auto |].
  destruct (Z.ltb MAX_CHK_INSTRS (Z.of_nat ni) || negb (Nat.eqb (length code) (4 * ni))) eqn:Elim;
    [inversion Hreg; subst; auto |].
  apply orb_false_iff in Elim; destruct Elim as [Hle Hlen].
  apply negb_false_iff in Hlen; apply Nat.eqb_eq in Hlen.
  apply Z.ltb_ge in Hle.
  assert (Hpos : (0 < ni)%nat) by (apply Nat.eqb_neq in E0; lia).
  destruct (hol_find_chk st (ho_prog HO ni code)) as [hit |] eqn:Hfc.
  - (* Existing checker: state is unchanged on every branch *)
    destruct (nth_error (ks_checkers st) hit) as [ce |] eqn:Hce;
      [| inversion Hreg; subst; auto].
    destruct (negb (Nat.eqb (cke_n_instrs ce) ni && Zlist_eqb (cke_code ce) code));
      [inversion Hreg; subst; auto |].
    destruct (hol_find_thm st sthm) as [si |] eqn:Hft;
      [| inversion Hreg; subst; auto].
    destruct (negb (Zlist_eqb (ho_defgraph HO st) PIN_REFLECT_DEFGRAPH_BYTES));
      [inversion Hreg; subst; auto |].
    destruct (build_template (ks_sig st) code ni) as [s_exp |] eqn:Htpl;
      [| inversion Hreg; subst; auto].
    destruct (nth_error (ks_thms st) si) as [te |] eqn:Hte;
      [| inversion Hreg; subst; auto].
    destruct (negb (HTm_eqb (te_concl te) s_exp));
      [inversion Hreg; subst; auto |].
    destruct (Z.eqb (reflect_run HO VO st hit wu wcl wpkg wc wf) ERR_REJECT);
      [inversion Hreg; subst; auto |].
    destruct (Z.eqb (reflect_run HO VO st hit wu wcl wpkg wc wf) OK);
      inversion Hreg; subst; auto.
  - (* Fresh checker: check pin + shape + sound theorem -> CheckerSemSound *)
    destruct (hol_find_thm st sthm) as [si |] eqn:Hft;
      [| inversion Hreg; subst; auto].
    destruct (negb (Zlist_eqb (ho_defgraph HO st) PIN_REFLECT_DEFGRAPH_BYTES)) eqn:Epin;
      [inversion Hreg; subst; auto |].
    apply negb_false_iff in Epin; apply Zlist_eqb_eq in Epin.
    destruct (build_template (ks_sig st) code ni) as [s_exp |] eqn:Htpl;
      [| inversion Hreg; subst; auto].
    destruct (nth_error (ks_thms st) si) as [te |] eqn:Hte;
      [| inversion Hreg; subst; auto].
    destruct (negb (HTm_eqb (te_concl te) s_exp)) eqn:Eshape;
      [inversion Hreg; subst; auto |].
    apply negb_false_iff in Eshape; apply HTm_eqb_eq in Eshape.
    destruct Hinv as (Hwf & Hext & Hthms & Hsteps & Hchks).
    pose proof (Forall_nth_error _ _ _ _ Hthms Hte) as (_ & _ & _ & Hhold_te).
    rewrite Eshape in Hhold_te.
    pose proof (Hpin st M code ni s_exp Epin Htpl Hhold_te) as Hsem.
    pose proof (hol_find_thm_spec st sthm si Hft) as [Hsi_lt _].
    set (st1 := {|
      ks_ctors     := ks_ctors st;
      ks_consts    := ks_consts st;
      ks_thms      := ks_thms st;
      ks_checkers  := ks_checkers st ++ [mkCheckerEntry (ho_prog HO ni code) code ni si];
      ks_steps     := ks_steps st;
      ks_tip       := ks_tip st;
      ks_n_entries := ks_n_entries st
    |}) in *.
    assert (Hst1_ok :
      exists (E : ks_sig st1 = ks_sig st),
        KernelInvariant HO VO st1 (eq_rect_r HolModel M E) /\
        state_prefix st st1).
    { exists eq_refl; simpl. split.
      - split_inv; simpl; auto.
        apply Forall_app; split; [exact Hchks |].
        constructor; [split_chk; auto | constructor].
      - repeat split; simpl;
          try (exists nil; rewrite app_nil_r; reflexivity);
          try reflexivity.
        eexists; reflexivity. }
    destruct (Z.eqb (reflect_run HO VO st1 (length (ks_checkers st)) wu wcl wpkg wc wf) ERR_REJECT);
      [inversion Hreg; subst; exact Hst1_ok |].
    destruct (Z.eqb (reflect_run HO VO st1 (length (ks_checkers st)) wu wcl wpkg wc wf) OK);
      inversion Hreg; subst; exact Hst1_ok.
Qed.

(* Reflective admission matching core/seed/hol.c:527-530 *)
Definition hol_admit_chk_body (HO : HashOracle) (VO : VmOracle) (st : KernelState)
    (ch : Digest128) (fuel : Z) (used : list Digest128) (claim : HTm)
    (pkg : ClaimPkg) (cert : list Z)
    : Z * KernelState * Digest128 :=
  match hol_find_chk st ch with
  | None => (ERR_UNKNOWN, st, ZERO_DIGEST128)
  | Some ci =>
      let rc := reflect_run HO VO st ci used claim pkg cert fuel in
      if Z.eqb rc OK then
        match hol_insert_thm HO st claim ALLOWED_AXIOMS with
        | (rc2, st', d, _) => (rc2, st', d)
        end
      else (rc, st, ZERO_DIGEST128)
  end.

(* Reflective admission preserves KernelInvariant! *)
Theorem hol_admit_chk_body_preserves_invariant :
  forall HO VO st M ch fuel used claim pkg cert rc st' d_out,
    KernelInvariant HO VO st M ->
    (forall ctx, resolve_used_thms st used = Some ctx -> pkg_matches_state st ctx claim pkg) ->
    hol_admit_chk_body HO VO st ch fuel used claim pkg cert = (rc, st', d_out) ->
    exists (E : ks_sig st' = ks_sig st),
      KernelInvariant HO VO st' (eq_rect_r HolModel M E) /\
      state_prefix st st'.
Proof.
  intros HO VO st M ch fuel used claim pkg cert rc st' d_out Hinv Hpkg Hadm.
  unfold hol_admit_chk_body in Hadm.
  destruct (hol_find_chk st ch) as [ci |] eqn:Hfc;
    [| inversion Hadm; subst; exists eq_refl; simpl; split; [exact Hinv | apply state_prefix_refl]].
  destruct (Z.eqb (reflect_run HO VO st ci used claim pkg cert fuel) OK) eqn:Erun;
    [| inversion Hadm; subst; exists eq_refl; simpl; split; [exact Hinv | apply state_prefix_refl]].
  apply Z.eqb_eq in Erun.
  unfold reflect_run in Erun.
  destruct (Z.ltb fuel 0 || Z.ltb MAX_CHK_FUEL fuel || Z.ltb MAX_CHK_REFS (Z.of_nat (length used))) eqn:Elim;
    [discriminate |].
  rewrite !orb_false_iff in Elim. destruct Elim as [[Hf0 Hfmax] _].
  apply Z.ltb_ge in Hf0; apply Z.ltb_ge in Hfmax.
  destruct (negb (Nat.eqb (tm_bvar_depth claim) 0%nat)) eqn:Ebv; [discriminate |].
  apply negb_false_iff in Ebv; apply Nat.eqb_eq in Ebv.
  destruct (tm_type_check (ks_sig st) nil claim) as [ty |] eqn:Ety; [| discriminate].
  destruct (negb (HTy_eqb ty ty_bool)) eqn:Etb; [discriminate |].
  apply negb_false_iff in Etb; apply HTy_eqb_eq in Etb; subst ty.
  apply tm_type_check_sound in Ety.
  destruct (resolve_used_thms st used) as [ctx |] eqn:Eused; [| discriminate].
  destruct (nth_error (ks_checkers st) ci) as [ce |] eqn:Ece; [| discriminate].
  destruct (Z.eqb (vo_run VO (cke_code ce) (cke_n_instrs ce)
                     (mk_vm_env (ho_thm HO (canon_term claim)) (encode_pkg pkg) cert) fuel)
                  VM_ACCEPT) eqn:Evm; [| discriminate].
  apply Z.eqb_eq in Evm.
  pose proof (Hpkg ctx eq_refl) as (Hrng & Hext_pkg & Hctx_eq & Hcl_eq).
  pose proof (resolve_used_thms_holds HO VO st M used ctx Hinv Eused) as Hctx_holds.
  destruct Hinv as (Hwf & Hext & Hthms & Hsteps & Hchks).
  assert (Hinv_full : KernelInvariant HO VO st M) by (split_inv; auto).
  pose proof (Forall_nth_error _ _ _ _ Hchks Ece) as (_ & _ & _ & _ & Hsem).
  rewrite <- Hcl_eq in Evm.
  pose proof (Hsem pkg cert fuel Hrng (conj Hf0 Hfmax) Evm) as Hprov.
  rewrite <- Hctx_eq in Hctx_holds.
  pose proof (C_PROV_HOLW_sem_sound (ks_sig st) M pkg Hrng Hext_pkg Hctx_holds Hprov) as Hcl_holds.
  rewrite Hcl_eq in Hcl_holds.
  destruct (hol_insert_thm HO st claim ALLOWED_AXIOMS) as [[[rc2 st2] d2] idx2] eqn:Hins.
  inversion Hadm; subst rc st' d_out.
  exact (hol_insert_thm_preserves_invariant HO VO st M claim ALLOWED_AXIOMS
           rc2 st2 d2 idx2 Hinv_full Ety Ebv axioms_allowed_all Hcl_holds Hins).
Qed.

(* Rollback preserves KernelInvariant when rolling back to a marked state st! *)
Theorem hol_rollback_preserves_invariant :
  forall HO VO st st' M,
    KernelInvariant HO VO st M ->
    state_prefix st st' ->
    exists (E : ks_sig (hol_rollback st' (hol_mark st)) = ks_sig st),
      KernelInvariant HO VO (hol_rollback st' (hol_mark st)) (eq_rect_r HolModel M E).
Proof.
  intros HO VO st st' M Hinv Hpref.
  pose proof (hol_rollback_exact st st' Hpref) as (Hct & Hcn & Hth & Hck & _ & _).
  assert (Esig : ks_sig (hol_rollback st' (hol_mark st)) = ks_sig st).
  { unfold ks_sig; rewrite Hct, Hcn; reflexivity. }
  exists Esig.
  destruct Hinv as (Hwf & Hext & Hthms & _ & Hchks).
  assert (HM_ext : model_extends (eq_rect_r HolModel M Esig) M)
    by (apply eq_rect_r_model_extends, model_extends_refl).
  split_inv.
  - rewrite Esig; exact Hwf.
  - rewrite Esig; exact Hext.
  - rewrite Hth. eapply Forall_impl; [| exact Hthms].
    intros e He; eapply ThmEntryValid_model_extends; eauto.
  - constructor.
  - rewrite Hck. eapply Forall_impl; [| exact Hchks].
    intros ce (H1 & H2 & H3 & H4 & H5).
    split_chk; auto. rewrite Hth; exact H4.
Qed.
