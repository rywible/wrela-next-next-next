(* ========================================================================== *)
(* Wrela Stage 4 PR-51 Shard 3: CompCert Clight Memory & Stepping Support     *)
(*                                                                            *)
(* Provides globalenv lookups, C99 memset specification (Prop hypothesis,     *)
(* zero axioms), range-disjoint memory predicates (supporting both separate   *)
(* blocks and fields inside CoreState), continuation-polymorphic Clight.step2 *)
(* execution combinators, and bit-level algebraic bridges for core/seed/vm.c. *)
(* ========================================================================== *)

From Coq Require Import Bool List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory
                             Globalenvs Events Smallstep Ctypes Cop Clight Clightdefs.
Require Import VmSpec vm_clight.

Open Scope Z_scope.

(* -------------------------------------------------------------------------- *)
(* 1. Global environment, function lookups, and VmOut struct layout           *)
(* -------------------------------------------------------------------------- *)

Definition ge : Clight.genv := Clight.globalenv vm_clight.prog.

Lemma find_funct_by_id : forall id fd,
  match Genv.find_symbol ge id with
  | Some b => Genv.find_funct_ptr ge b
  | None => None
  end = Some fd ->
  exists b, Genv.find_symbol ge id = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd.
Proof.
  intros id fd H.
  destruct (Genv.find_symbol ge id) as [b|] eqn:Hs; [| discriminate].
  exists b. split; [reflexivity |].
  unfold Genv.find_funct.
  destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [exact H | congruence].
Qed.

Definition memset_sig : AST.signature :=
  mksignature (AST.Xptr :: AST.Xint :: AST.Xlong :: nil) AST.Xptr cc_default.

Definition ef_memset : external_function :=
  EF_external "memset" memset_sig.

Definition fd_memset : fundef :=
  External ef_memset ((tptr tvoid) :: tint :: tulong :: nil) (tptr tvoid) cc_default.

Lemma find_funct_le_rd16 :
  exists b, Genv.find_symbol ge _le_rd16 = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_le_rd16).
Proof. apply find_funct_by_id. vm_compute. reflexivity. Qed.

Lemma find_funct_le_rd32 :
  exists b, Genv.find_symbol ge _le_rd32 = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_le_rd32).
Proof. apply find_funct_by_id. vm_compute. reflexivity. Qed.

Lemma find_funct_le_rd64 :
  exists b, Genv.find_symbol ge _le_rd64 = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_le_rd64).
Proof. apply find_funct_by_id. vm_compute. reflexivity. Qed.

Lemma find_funct_le_wr16 :
  exists b, Genv.find_symbol ge _le_wr16 = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_le_wr16).
Proof. apply find_funct_by_id. vm_compute. reflexivity. Qed.

Lemma find_funct_le_wr32 :
  exists b, Genv.find_symbol ge _le_wr32 = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_le_wr32).
Proof. apply find_funct_by_id. vm_compute. reflexivity. Qed.

Lemma find_funct_le_wr64 :
  exists b, Genv.find_symbol ge _le_wr64 = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_le_wr64).
Proof. apply find_funct_by_id. vm_compute. reflexivity. Qed.

Lemma find_funct_vm_ret :
  exists b, Genv.find_symbol ge _vm_ret = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_vm_ret).
Proof. apply find_funct_by_id. vm_compute. reflexivity. Qed.

Lemma find_funct_vm_run :
  exists b, Genv.find_symbol ge _vm_run = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f_vm_run).
Proof. apply find_funct_by_id. vm_compute. reflexivity. Qed.

Lemma find_funct_memset :
  exists b, Genv.find_symbol ge _memset = Some b /\
            Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd_memset.
Proof. apply find_funct_by_id. vm_compute. reflexivity. Qed.

Lemma sizeof_regs_array :
  sizeof ge (tarray tulong 16) = 128.
Proof. vm_compute. reflexivity. Qed.

Local Definition check_field_off (res : Errors.res (Z * bitfield)) (expected : Z) : bool :=
  match res with
  | Errors.OK (d, Full) => Z.eqb d expected
  | _ => false
  end.

Local Lemma check_field_off_ok : forall res expected,
  check_field_off res expected = true ->
  res = Errors.OK (expected, Full).
Proof.
  intros [ [d []] | e ] expected H; try discriminate.
  simpl in H. apply Z.eqb_eq in H. subst. reflexivity.
Qed.

Lemma cenv_VmOut_fields :
  exists co,
    ge.(genv_cenv)!__323 = Some co /\
    field_offset ge _status (co_members co) = Errors.OK (0, Full) /\
    field_offset ge _trap (co_members co) = Errors.OK (4, Full) /\
    field_offset ge _pc (co_members co) = Errors.OK (8, Full) /\
    field_offset ge _pad (co_members co) = Errors.OK (12, Full) /\
    field_offset ge _fuel_used (co_members co) = Errors.OK (16, Full).
Proof.
  assert (H : match ge.(genv_cenv)!__323 with
              | Some co =>
                  check_field_off (field_offset ge _status (co_members co)) 0 &&
                  check_field_off (field_offset ge _trap (co_members co)) 4 &&
                  check_field_off (field_offset ge _pc (co_members co)) 8 &&
                  check_field_off (field_offset ge _pad (co_members co)) 12 &&
                  check_field_off (field_offset ge _fuel_used (co_members co)) 16
              | None => false
              end = true) by (vm_compute; reflexivity).
  destruct (ge.(genv_cenv)!__323) as [co|] eqn:Hco; [| discriminate].
  rewrite !andb_true_iff in H. destruct H as [[[[H0 H1] H2] H3] H4].
  exists co. repeat split; try reflexivity; apply check_field_off_ok; assumption.
Qed.

(* -------------------------------------------------------------------------- *)
(* 2. C99 memset specification (Prop hypothesis, zero axioms)                 *)
(* -------------------------------------------------------------------------- *)

Definition memset_spec (g : Clight.genv) : Prop :=
  forall bdst odst c sz m m',
    0 <= sz <= Int64.max_unsigned ->
    Mem.storebytes m bdst (Ptrofs.unsigned odst)
      (List.repeat (Byte (Byte.repr (Int.unsigned c))) (Z.to_nat sz)) = Some m' ->
    external_call ef_memset g
      (Vptr bdst odst :: Vint c :: Vlong (Int64.repr sz) :: nil)
      m E0 (Vptr bdst odst) m'.

(* -------------------------------------------------------------------------- *)
(* 3. Disjoint ranges and memory region predicates                            *)
(* -------------------------------------------------------------------------- *)

Definition range_disjoint (b1 : block) (lo1 hi1 : Z) (b2 : block) (lo2 hi2 : Z) : Prop :=
  b1 <> b2 \/ hi1 <= lo2 \/ hi2 <= lo1.

Lemma range_disjoint_sym : forall b1 lo1 hi1 b2 lo2 hi2,
  range_disjoint b1 lo1 hi1 b2 lo2 hi2 ->
  range_disjoint b2 lo2 hi2 b1 lo1 hi1.
Proof.
  intros b1 lo1 hi1 b2 lo2 hi2 [H | [H | H]]; unfold range_disjoint; auto.
Qed.

Definition not_in_range (b0 : block) (lo0 hi0 : Z) (b : block) (ofs : Z) : Prop :=
  b <> b0 \/ ofs < lo0 \/ hi0 <= ofs.

(* Read-only byte buffer of length [len] representing [f : Z -> byte] *)
Definition byte_array_ro (m : mem) (b : block) (ofs len : Z) (f : Z -> byte) : Prop :=
  0 <= ofs /\ ofs + len <= Ptrofs.max_unsigned /\
  Mem.valid_block m b /\
  forall i, 0 <= i < len ->
    Mem.load Mint8unsigned m b (ofs + i) = Some (Vint (Int.repr (Byte.unsigned (f i)))).

(* Read-write byte buffer of length [len] representing [f : Z -> byte] *)
Definition byte_array_rw (m : mem) (b : block) (ofs len : Z) (f : Z -> byte) : Prop :=
  0 <= ofs /\ ofs + len <= Ptrofs.max_unsigned /\
  Mem.valid_block m b /\
  Mem.range_perm m b ofs (ofs + len) Cur Writable /\
  forall i, 0 <= i < len ->
    Mem.load Mint8unsigned m b (ofs + i) = Some (Vint (Int.repr (Byte.unsigned (f i)))).

(* Stack-allocated uint64_t regs[16] *)
Definition regs_at (m : mem) (b_regs : block) (r : Z -> int64) : Prop :=
  Mem.valid_block m b_regs /\
  Mem.range_perm m b_regs 0 128 Cur Freeable /\
  forall i, 0 <= i < 16 ->
    Mem.load Mint64 m b_regs (8 * i) = Some (Vlong (r i)).

(* Writable uint32_t cell holding [v] *)
Definition u32_cell_rw (m : mem) (b : block) (ofs v : Z) : Prop :=
  0 <= v <= Int.max_unsigned /\
  (4 | ofs) /\ 0 <= ofs /\ ofs + 4 <= Ptrofs.max_unsigned /\
  Mem.valid_block m b /\
  Mem.range_perm m b ofs (ofs + 4) Cur Writable /\
  Mem.load Mint32 m b ofs = Some (Vint (Int.repr v)).

(* Writable VmOut struct (size 24, align 8) *)
Definition vm_out_writable (m : mem) (b : block) (ofs : Z) : Prop :=
  (8 | ofs) /\ 0 <= ofs /\ ofs + 24 <= Ptrofs.max_unsigned /\
  Mem.valid_block m b /\
  Mem.range_perm m b ofs (ofs + 24) Cur Writable.

(* Populated VmOut struct matching vm_ret(out, st, trap, pc, used) *)
Definition vm_out_at (m : mem) (b : block) (ofs st trap pc used : Z) : Prop :=
  vm_out_writable m b ofs /\
  Mem.load Mint32 m b ofs        = Some (Vint (Int.repr st)) /\
  Mem.load Mint32 m b (ofs + 4)  = Some (Vint (Int.repr trap)) /\
  Mem.load Mint32 m b (ofs + 8)  = Some (Vint (Int.repr pc)) /\
  Mem.load Mint32 m b (ofs + 12) = Some (Vint Int.zero) /\
  Mem.load Mint64 m b (ofs + 16) = Some (Vlong (Int64.repr used)).

(* -------------------------------------------------------------------------- *)
(* 4. Memory preservation (Mem.unchanged_on) lemmas for our predicates        *)
(* -------------------------------------------------------------------------- *)

Lemma byte_array_ro_unchanged : forall P m m' b ofs len f,
  Mem.unchanged_on P m m' ->
  (forall i, 0 <= i < len -> P b (ofs + i)) ->
  byte_array_ro m b ofs len f ->
  byte_array_ro m' b ofs len f.
Proof.
  intros P m m' b ofs len f Hunc HP (Ho & Hmax & Hv & Hld).
  refine (conj Ho (conj Hmax (conj _ _))).
  - eapply Mem.valid_block_unchanged_on; eauto.
  - intros i Hi.
    eapply Mem.load_unchanged_on; [exact Hunc | | exact (Hld i Hi)].
    intros j Hj. change (size_chunk Mint8unsigned) with 1 in Hj.
    replace j with (ofs + i) by lia. apply HP. exact Hi.
Qed.

Lemma byte_array_rw_unchanged : forall P m m' b ofs len f,
  Mem.unchanged_on P m m' ->
  (forall i, 0 <= i < len -> P b (ofs + i)) ->
  byte_array_rw m b ofs len f ->
  byte_array_rw m' b ofs len f.
Proof.
  intros P m m' b ofs len f Hunc HP (Ho & Hmax & Hv & Hperm & Hld).
  refine (conj Ho (conj Hmax (conj _ (conj _ _)))).
  - eapply Mem.valid_block_unchanged_on; eauto.
  - intros p Hp. eapply Mem.perm_unchanged_on; [exact Hunc | | apply Hperm; exact Hp].
    replace p with (ofs + (p - ofs)) by lia. apply HP. lia.
  - intros i Hi.
    eapply Mem.load_unchanged_on; [exact Hunc | | exact (Hld i Hi)].
    intros j Hj. change (size_chunk Mint8unsigned) with 1 in Hj.
    replace j with (ofs + i) by lia. apply HP. exact Hi.
Qed.

Lemma regs_at_unchanged : forall P m m' b r,
  Mem.unchanged_on P m m' ->
  (forall p, 0 <= p < 128 -> P b p) ->
  regs_at m b r ->
  regs_at m' b r.
Proof.
  intros P m m' b r Hunc HP (Hv & Hperm & Hld).
  refine (conj _ (conj _ _)).
  - eapply Mem.valid_block_unchanged_on; eauto.
  - intros p Hp. eapply Mem.perm_unchanged_on; [exact Hunc | apply HP; exact Hp | apply Hperm; exact Hp].
  - intros i Hi.
    eapply Mem.load_unchanged_on; [exact Hunc | | exact (Hld i Hi)].
    intros j Hj. change (size_chunk Mint64) with 8 in Hj.
    apply HP. lia.
Qed.

Lemma u32_cell_rw_unchanged : forall P m m' b ofs v,
  Mem.unchanged_on P m m' ->
  (forall p, ofs <= p < ofs + 4 -> P b p) ->
  u32_cell_rw m b ofs v ->
  u32_cell_rw m' b ofs v.
Proof.
  intros P m m' b ofs v Hunc HP (Hv_r & Hal & Ho & Hmax & Hv & Hperm & Hld).
  refine (conj Hv_r (conj Hal (conj Ho (conj Hmax (conj _ (conj _ _)))))).
  - eapply Mem.valid_block_unchanged_on; eauto.
  - intros p Hp. eapply Mem.perm_unchanged_on; [exact Hunc | apply HP; exact Hp | apply Hperm; exact Hp].
  - eapply Mem.load_unchanged_on; [exact Hunc | | exact Hld].
    intros j Hj. change (size_chunk Mint32) with 4 in Hj. apply HP. exact Hj.
Qed.

Lemma vm_out_writable_unchanged : forall P m m' b ofs,
  Mem.unchanged_on P m m' ->
  (forall p, ofs <= p < ofs + 24 -> P b p) ->
  vm_out_writable m b ofs ->
  vm_out_writable m' b ofs.
Proof.
  intros P m m' b ofs Hunc HP (Hal & Ho & Hmax & Hv & Hperm).
  refine (conj Hal (conj Ho (conj Hmax (conj _ _)))).
  - eapply Mem.valid_block_unchanged_on; eauto.
  - intros p Hp. eapply Mem.perm_unchanged_on; [exact Hunc | apply HP; exact Hp | apply Hperm; exact Hp].
Qed.

Lemma zero_ext_8_byte : forall b : byte,
  Int.zero_ext 8 (Int.repr (Byte.unsigned b)) = Int.repr (Byte.unsigned b).
Proof.
  intros b. pose proof (Byte.unsigned_range b) as Hb.
  change Byte.modulus with 256 in Hb.
  apply Int.same_bits_eq. intros k Hk.
  rewrite Int.bits_zero_ext by lia.
  destruct (zlt k 8); [reflexivity |].
  rewrite Int.testbit_repr by exact Hk.
  symmetry. destruct (Z.eq_dec (Byte.unsigned b) 0) as [Hz|Hnz].
  - rewrite Hz. apply Z.bits_0.
  - apply Z.bits_above_log2; [lia |].
    pose proof (Z.log2_lt_pow2 (Byte.unsigned b) 8 ltac:(lia)).
    change (2 ^ 8) with 256 in H. lia.
Qed.

(* Single-byte store on byte_array_rw *)
Lemma byte_array_rw_store1 : forall m b ofs len f i bval,
  byte_array_rw m b ofs len f ->
  0 <= i < len ->
  exists m',
    Mem.store Mint8unsigned m b (ofs + i) (Vint (Int.repr (Byte.unsigned bval))) = Some m' /\
    byte_array_rw m' b ofs len (mem_upd1 f i bval) /\
    Mem.unchanged_on (not_in_range b (ofs + i) (ofs + i + 1)) m m'.
Proof.
  intros m b ofs len f i bval (Ho & Hmax & Hv & Hperm & Hld) Hi.
  assert (Hva : Mem.valid_access m Mint8unsigned b (ofs + i) Writable).
  { split.
    - intros p Hp. change (size_chunk Mint8unsigned) with 1 in Hp.
      apply Hperm. lia.
    - change (align_chunk Mint8unsigned) with 1. apply Z.divide_1_l. }
  destruct (Mem.valid_access_store m Mint8unsigned b (ofs + i)
              (Vint (Int.repr (Byte.unsigned bval))) Hva) as [m' Hst].
  exists m'.
  assert (Hunc : Mem.unchanged_on (not_in_range b (ofs + i) (ofs + i + 1)) m m').
  { eapply Mem.store_unchanged_on; [exact Hst |].
    intros p Hp [Hne | [Hlt | Hge]]; change (size_chunk Mint8unsigned) with 1 in Hp;
    [contradiction | lia | lia]. }
  refine (conj Hst (conj _ Hunc)).
  refine (conj Ho (conj Hmax (conj _ (conj _ _)))).
  - eapply Mem.store_valid_block_1; eauto.
  - intros p Hp. eapply Mem.perm_store_1; [exact Hst | apply Hperm; exact Hp].
  - intros j Hj. unfold mem_upd1.
    destruct (Z.eqb_spec j i).
    + subst j.
      rewrite (Mem.load_store_same _ _ _ _ _ _ Hst).
      simpl. f_equal. f_equal. apply zero_ext_8_byte.
    + rewrite (Mem.load_store_other _ _ _ _ _ _ Hst).
      * apply Hld. exact Hj.
      * right. change (size_chunk Mint8unsigned) with 1. lia.
Qed.

(* Single register store on regs_at *)
Lemma regs_at_store : forall m b_regs r i v,
  regs_at m b_regs r ->
  0 <= i < 16 ->
  exists m',
    Mem.store Mint64 m b_regs (8 * i) (Vlong v) = Some m' /\
    regs_at m' b_regs (reg_upd r i v) /\
    Mem.unchanged_on (fun b _ => b <> b_regs) m m'.
Proof.
  intros m b_regs r i v (Hv & Hperm & Hld) Hi.
  assert (Hva : Mem.valid_access m Mint64 b_regs (8 * i) Writable).
  { split.
    - intros p Hp. change (size_chunk Mint64) with 8 in Hp.
      apply Mem.perm_implies with Freeable; [apply Hperm; lia | constructor].
    - change (align_chunk Mint64) with 8. exists i. lia. }
  destruct (Mem.valid_access_store m Mint64 b_regs (8 * i) (Vlong v) Hva) as [m' Hst].
  exists m'.
  assert (Hunc : Mem.unchanged_on (fun b _ => b <> b_regs) m m').
  { eapply Mem.store_unchanged_on; [exact Hst |]. intros p _ Hne. contradiction. }
  refine (conj Hst (conj _ Hunc)).
  refine (conj _ (conj _ _)).
  - eapply Mem.store_valid_block_1; eauto.
  - intros p Hp. eapply Mem.perm_store_1; [exact Hst | apply Hperm; exact Hp].
  - intros j Hj. unfold reg_upd.
    destruct (Z.eqb_spec j i).
    + subst j. rewrite (Mem.load_store_same _ _ _ _ _ _ Hst). reflexivity.
    + rewrite (Mem.load_store_other _ _ _ _ _ _ Hst).
      * apply Hld. exact Hj.
      * right. change (size_chunk Mint64) with 8. lia.
Qed.

(* Single u32 store on u32_cell_rw *)
Lemma u32_cell_rw_store : forall m b ofs v v',
  u32_cell_rw m b ofs v ->
  0 <= v' <= Int.max_unsigned ->
  exists m',
    Mem.store Mint32 m b ofs (Vint (Int.repr v')) = Some m' /\
    u32_cell_rw m' b ofs v' /\
    Mem.unchanged_on (not_in_range b ofs (ofs + 4)) m m'.
Proof.
  intros m b ofs v v' (Hv_r & Hal & Ho & Hmax & Hv & Hperm & Hld) Hv'.
  assert (Hva : Mem.valid_access m Mint32 b ofs Writable).
  { split.
    - intros p Hp. change (size_chunk Mint32) with 4 in Hp. apply Hperm. exact Hp.
    - change (align_chunk Mint32) with 4. exact Hal. }
  destruct (Mem.valid_access_store m Mint32 b ofs (Vint (Int.repr v')) Hva) as [m' Hst].
  exists m'.
  assert (Hunc : Mem.unchanged_on (not_in_range b ofs (ofs + 4)) m m').
  { eapply Mem.store_unchanged_on; [exact Hst |].
    intros p Hp [Hne | [Hlt | Hge]]; change (size_chunk Mint32) with 4 in Hp;
    [contradiction | lia | lia]. }
  refine (conj Hst (conj _ Hunc)).
  refine (conj Hv' (conj Hal (conj Ho (conj Hmax (conj _ (conj _ _)))))).
  - eapply Mem.store_valid_block_1; eauto.
  - intros p Hp. eapply Mem.perm_store_1; [exact Hst | apply Hperm; exact Hp].
  - rewrite (Mem.load_store_same _ _ _ _ _ _ Hst). reflexivity.
Qed.

Local Lemma app_eq_split {A : Type} : forall (l1 l2 r1 r2 : list A),
  l1 ++ l2 = r1 ++ r2 -> length l1 = length r1 -> l1 = r1 /\ l2 = r2.
Proof.
  induction l1 as [|x l1 IH]; intros l2 [|y r1] r2 Heq Hlen; simpl in *; try discriminate.
  - split; [reflexivity | exact Heq].
  - injection Heq as -> Htl. injection Hlen as Hlen'.
    destruct (IH l2 r1 r2 Htl Hlen') as [-> ->]. split; reflexivity.
Qed.

(* Zero-initialization of stack-allocated regs[16] via memset(regs, 0, 128) *)
Lemma regs_memset_zero : forall m b_regs,
  Mem.valid_block m b_regs ->
  Mem.range_perm m b_regs 0 128 Cur Freeable ->
  exists m',
    Mem.storebytes m b_regs 0 (List.repeat (Byte Byte.zero) 128%nat) = Some m' /\
    regs_at m' b_regs (fun _ => Int64.zero) /\
    Mem.unchanged_on (fun b _ => b <> b_regs) m m'.
Proof.
  intros m b_regs Hv Hperm.
  assert (Hrp : Mem.range_perm m b_regs 0
                  (0 + Z.of_nat (length (List.repeat (Byte Byte.zero) 128%nat)))
                  Cur Writable).
  { rewrite repeat_length. intros p Hp.
    apply Mem.perm_implies with Freeable; [apply Hperm; lia | constructor]. }
  destruct (Mem.range_perm_storebytes m b_regs 0 (List.repeat (Byte Byte.zero) 128%nat) Hrp)
    as [m' Hsb].
  exists m'.
  assert (Hunc : Mem.unchanged_on (fun b _ => b <> b_regs) m m').
  { eapply Mem.storebytes_unchanged_on; [exact Hsb |]. intros p _ Hne. contradiction. }
  refine (conj Hsb (conj _ Hunc)).
  refine (conj _ (conj _ _)).
  - eapply Mem.storebytes_valid_block_1; eauto.
  - intros p Hp. eapply Mem.perm_storebytes_1; [exact Hsb | apply Hperm; exact Hp].
  - intros i Hi.
    assert (Hlb_all : Mem.loadbytes m' b_regs 0 128 = Some (List.repeat (Byte Byte.zero) 128%nat)).
    { pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Hsb) as Hs.
      rewrite repeat_length in Hs. exact Hs. }
    assert (Hlb_i : Mem.loadbytes m' b_regs (8 * i) 8 = Some (List.repeat (Byte Byte.zero) 8%nat)).
    { assert (Hsplit1 : Mem.loadbytes m' b_regs 0 (8 * i + (128 - 8 * i)) =
                        Some (List.repeat (Byte Byte.zero) (Z.to_nat (8 * i)) ++
                              List.repeat (Byte Byte.zero) (Z.to_nat (128 - 8 * i)))).
      { replace (8 * i + (128 - 8 * i)) with 128 by lia.
        rewrite <- repeat_app.
        replace (Z.to_nat (8 * i) + Z.to_nat (128 - 8 * i))%nat with 128%nat by lia.
        exact Hlb_all. }
      destruct (Mem.loadbytes_split _ _ _ _ _ _ Hsplit1 ltac:(lia) ltac:(lia))
        as [bs1 [bs2 [Hlb1 [Hlb2 Happ]]]].
      assert (Hlen1 : length bs1 = length (List.repeat (Byte Byte.zero) (Z.to_nat (8 * i)))).
      { apply Mem.loadbytes_length in Hlb1. rewrite repeat_length. exact Hlb1. }
      destruct (app_eq_split _ _ _ _ (eq_sym Happ) Hlen1) as [_ Hbs2].
      rewrite Hbs2 in Hlb2.
      replace (0 + 8 * i) with (8 * i) in Hlb2 by lia.
      replace (128 - 8 * i) with (8 + (120 - 8 * i)) in Hlb2 by lia.
      assert (Hrep2 : List.repeat (Byte Byte.zero) (Z.to_nat (8 + (120 - 8 * i))) =
                      List.repeat (Byte Byte.zero) 8%nat ++
                      List.repeat (Byte Byte.zero) (Z.to_nat (120 - 8 * i))).
      { rewrite <- repeat_app. f_equal. lia. }
      rewrite Hrep2 in Hlb2.
      destruct (Mem.loadbytes_split _ _ _ _ _ _ Hlb2 ltac:(lia) ltac:(lia))
        as [bs3 [bs4 [Hlb3 [_ Happ2]]]].
      assert (Hlen3 : length bs3 = length (List.repeat (Byte Byte.zero) 8%nat)).
      { apply Mem.loadbytes_length in Hlb3. rewrite repeat_length. exact Hlb3. }
      destruct (app_eq_split _ _ _ _ (eq_sym Happ2) Hlen3) as [Hbs3 _].
      rewrite Hbs3 in Hlb3. exact Hlb3. }
    assert (Hld : Mem.load Mint64 m' b_regs (8 * i) = Some (decode_val Mint64 (List.repeat (Byte Byte.zero) 8%nat))).
    { apply Mem.loadbytes_load; [exact Hlb_i |].
      change (align_chunk Mint64) with 8. exists i. lia. }
    rewrite Hld. reflexivity.
Qed.

(* Freeing stack-allocated regs[16] *)
Lemma regs_free : forall m b_regs r,
  regs_at m b_regs r ->
  exists m',
    Mem.free m b_regs 0 128 = Some m' /\
    Mem.unchanged_on (fun b _ => b <> b_regs) m m'.
Proof.
  intros m b_regs r (Hv & Hperm & Hld).
  destruct (Mem.range_perm_free m b_regs 0 128 Hperm) as [m' Hfr].
  exists m'. split; [exact Hfr |].
  eapply Mem.free_unchanged_on; [exact Hfr |].
  intros p _ Hne. contradiction.
Qed.

(* -------------------------------------------------------------------------- *)
(* 5. Continuation-polymorphic Clight.step2 execution combinators             *)
(* -------------------------------------------------------------------------- *)

Definition exec_stmt (g : Clight.genv) (f : Clight.function) (e : env)
                     (s : statement) (le : temp_env) (m : mem)
                     (le' : temp_env) (m' : mem) : Prop :=
  forall k, star step2 g (State f s k e le m) E0 (State f Sskip k e le' m').

Definition exec_stmt_ret (g : Clight.genv) (f : Clight.function) (e : env)
                         (s : statement) (le : temp_env) (m : mem)
                         (v : val) (m' : mem) : Prop :=
  forall k, star step2 g (State f s k e le m) E0 (Returnstate v (call_cont k) m').

Definition exec_call (g : Clight.genv) (fd : fundef) (vargs : list val) (m : mem)
                     (vres : val) (m' : mem) : Prop :=
  forall k, is_call_cont k -> star step2 g (Callstate fd vargs k m) E0 (Returnstate vres k m').

Lemma exec_skip : forall g f e le m,
  exec_stmt g f e Sskip le m le m.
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

Lemma exec_seq_ret1 : forall g f e s1 s2 le m v m',
  exec_stmt_ret g f e s1 le m v m' ->
  exec_stmt_ret g f e (Ssequence s1 s2) le m v m'.
Proof.
  intros g f e s1 s2 le m v m' H1 k.
  eapply star_left; [apply step_seq | | reflexivity].
  change (call_cont k) with (call_cont (Kseq s2 k)).
  apply H1.
Qed.

Lemma exec_seq_ret2 : forall g f e s1 s2 le m le1 m1 v m2,
  exec_stmt g f e s1 le m le1 m1 ->
  exec_stmt_ret g f e s2 le1 m1 v m2 ->
  exec_stmt_ret g f e (Ssequence s1 s2) le m v m2.
Proof.
  intros g f e s1 s2 le m le1 m1 v m2 H1 H2 k.
  eapply star_left; [apply step_seq | | reflexivity].
  eapply star_trans; [apply H1 | | reflexivity].
  eapply star_left; [apply step_skip_seq | apply H2 | reflexivity].
Qed.

Lemma exec_set : forall g f e id a le m v,
  eval_expr g e le m a v ->
  exec_stmt g f e (Sset id a) le m (PTree.set id v le) m.
Proof.
  intros g f e id a le m v He k.
  apply star_one. apply step_set. exact He.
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

Lemma exec_ifthenelse_ret_true : forall g f e a s1 s2 le m v1 v m',
  eval_expr g e le m a v1 ->
  bool_val v1 (typeof a) m = Some true ->
  exec_stmt_ret g f e s1 le m v m' ->
  exec_stmt_ret g f e (Sifthenelse a s1 s2) le m v m'.
Proof.
  intros g f e a s1 s2 le m v1 v m' He Hb H1 k.
  eapply star_left; [eapply step_ifthenelse; eauto | apply H1 | reflexivity].
Qed.

Lemma exec_ifthenelse_ret_false : forall g f e a s1 s2 le m v1 v m',
  eval_expr g e le m a v1 ->
  bool_val v1 (typeof a) m = Some false ->
  exec_stmt_ret g f e s2 le m v m' ->
  exec_stmt_ret g f e (Sifthenelse a s1 s2) le m v m'.
Proof.
  intros g f e a s1 s2 le m v1 v m' He Hb H2 k.
  eapply star_left; [eapply step_ifthenelse; eauto | apply H2 | reflexivity].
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
  intros g f e optid a al le m tyargs tyres cconv vf vargs fd vres m' Hcf He Hal Hfd Hty Hcall k.
  eapply star_left; [eapply step_call; eauto | | reflexivity].
  eapply star_trans; [apply Hcall; exact I | | reflexivity].
  apply star_one. apply step_returnstate.
Qed.

Lemma exec_return_some : forall g f e a le m v v' m',
  eval_expr g e le m a v ->
  sem_cast v (typeof a) f.(fn_return) m = Some v' ->
  Mem.free_list m (blocks_of_env g e) = Some m' ->
  exec_stmt_ret g f e (Sreturn (Some a)) le m v' m'.
Proof.
  intros g f e a le m v v' m' He Hc Hfr k.
  apply star_one. eapply step_return_1; eauto.
Qed.

Lemma exec_loop_ret : forall g f e s1 s2 le m v m',
  exec_stmt_ret g f e s1 le m v m' ->
  exec_stmt_ret g f e (Sloop s1 s2) le m v m'.
Proof.
  intros g f e s1 s2 le m v m' H1 k.
  eapply star_left; [apply step_loop | | reflexivity].
  change (call_cont k) with (call_cont (Kloop1 s1 s2 k)).
  apply H1.
Qed.

Lemma exec_loop_step : forall g f e s1 s2 le m le1 m1 le2 m2 v m3,
  exec_stmt g f e s1 le m le1 m1 ->
  exec_stmt g f e s2 le1 m1 le2 m2 ->
  exec_stmt_ret g f e (Sloop s1 s2) le2 m2 v m3 ->
  exec_stmt_ret g f e (Sloop s1 s2) le m v m3.
Proof.
  intros g f e s1 s2 le m le1 m1 le2 m2 v m3 H1 H2 H3 k.
  eapply star_left; [apply step_loop | | reflexivity].
  eapply star_trans; [apply H1 | | reflexivity].
  eapply star_left; [eapply step_skip_or_continue_loop1; left; reflexivity | | reflexivity].
  eapply star_trans; [apply H2 | | reflexivity].
  eapply star_left; [apply step_skip_loop2 | apply H3 | reflexivity].
Qed.

(* -------------------------------------------------------------------------- *)
(* 6. Pointer & bitvector algebraic bridges for CompCert 64-bit Clight        *)
(* -------------------------------------------------------------------------- *)

Lemma ptrofs_add_repr : forall o d,
  0 <= o -> 0 <= d -> o + d <= Ptrofs.max_unsigned ->
  Ptrofs.add (Ptrofs.repr o) (Ptrofs.repr d) = Ptrofs.repr (o + d).
Proof.
  intros o d Ho Hd Hmax.
  unfold Ptrofs.add.
  rewrite !Ptrofs.unsigned_repr by lia.
  reflexivity.
Qed.

Lemma ptrofs_of_intu_repr : forall x,
  0 <= x <= Int.max_unsigned ->
  Ptrofs.of_intu (Int.repr x) = Ptrofs.repr x.
Proof.
  intros x Hx. unfold Ptrofs.of_intu, Ptrofs.of_int.
  rewrite Int.unsigned_repr by lia. reflexivity.
Qed.

Lemma ptrofs_of_ints_repr : forall x,
  0 <= x <= Int.max_signed ->
  Ptrofs.of_ints (Int.repr x) = Ptrofs.repr x.
Proof.
  intros x Hx. unfold Ptrofs.of_ints, Ptrofs.of_int.
  rewrite Int.signed_repr by (pose proof Int.min_signed_neg; lia).
  reflexivity.
Qed.

Lemma zero_ext_16_small : forall x,
  0 <= x < 65536 ->
  Int.zero_ext 16 (Int.repr x) = Int.repr x.
Proof.
  intros x Hx.
  apply Int.same_bits_eq. intros k Hk.
  rewrite Int.bits_zero_ext by lia.
  destruct (zlt k 16); [reflexivity |].
  rewrite Int.testbit_repr by exact Hk.
  symmetry. destruct (Z.eq_dec x 0) as [Hz|Hnz].
  - rewrite Hz. apply Z.bits_0.
  - apply Z.bits_above_log2; [lia |].
    pose proof (Z.log2_lt_pow2 x 16 ltac:(lia)).
    change (2 ^ 16) with 65536 in H. lia.
Qed.

Lemma zero_ext_8_and255 : forall v,
  Int.zero_ext 8 v = Int.repr (Byte.unsigned (Byte.repr (Int.unsigned v))).
Proof.
  intros v.
  rewrite Byte.unsigned_repr_eq. change Byte.modulus with 256.
  apply Int.same_bits_eq. intros k Hk.
  rewrite Int.bits_zero_ext by lia.
  rewrite Int.testbit_repr by exact Hk.
  destruct (zlt k 8).
  - change 256 with (2 ^ 8). rewrite Z.mod_pow2_bits_low by lia.
    reflexivity.
  - change 256 with (2 ^ 8). rewrite Z.mod_pow2_bits_high by lia.
    reflexivity.
Qed.

(* Bitwise OR of non-overlapping shifted chunks equals addition *)
Lemma Z_lor_shift_add : forall x y s,
  0 <= s ->
  0 <= x < 2 ^ s ->
  0 <= y ->
  Z.lor x (Z.shiftl y s) = x + 2 ^ s * y.
Proof.
  intros x y s Hs Hx Hy.
  apply Z.bits_inj'. intros k Hk.
  rewrite Z.lor_spec, Z.shiftl_spec by exact Hk.
  rewrite (Z.mul_comm (2 ^ s) y).
  destruct (zlt k s).
  - rewrite (Z.testbit_neg_r y (k - s)) by lia.
    rewrite orb_false_r.
    assert (Hmod : (x + y * 2 ^ s) mod 2 ^ s = x).
    { rewrite Z.mod_add by (pose proof (Z.pow_pos_nonneg 2 s ltac:(lia) Hs); lia).
      apply Z.mod_small. exact Hx. }
    rewrite <- Hmod at 1.
    apply Z.mod_pow2_bits_low. lia.
  - assert (Hxb : Z.testbit x k = false).
    { destruct (Z.eq_dec x 0) as [Hz|Hnz].
      - rewrite Hz. apply Z.bits_0.
      - apply Z.bits_above_log2; [lia |].
        pose proof (Z.log2_lt_pow2 x s ltac:(lia)). lia. }
    rewrite Hxb, orb_false_l.
    assert (Hdiv : (x + y * 2 ^ s) / 2 ^ s = y).
    { pose proof (Z.pow_pos_nonneg 2 s ltac:(lia) Hs).
      rewrite Z.div_add by lia.
      rewrite Z.div_small by exact Hx. lia. }
    rewrite <- Hdiv at 1.
    rewrite Z.div_pow2_bits by lia.
    f_equal. lia.
Qed.

Lemma le16_or_shl_eq : forall b0 b1 : byte,
  Int.or (Int.repr (Byte.unsigned b0))
         (Int.shl (Int.repr (Byte.unsigned b1)) (Int.repr 8)) =
  Int.repr (le16_dec b0 b1).
Proof.
  intros b0 b1. unfold le16_dec.
  pose proof (Byte.unsigned_range b0). pose proof (Byte.unsigned_range b1).
  change Byte.modulus with 256 in *.
  unfold Int.or, Int.shl.
  rewrite (Int.unsigned_repr (Byte.unsigned b0)),
          (Int.unsigned_repr (Byte.unsigned b1)),
          (Int.unsigned_repr 8) by (change Int.max_unsigned with 4294967295; lia).
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
  rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
  replace (Byte.unsigned b1 * 256) with (Z.shiftl (Byte.unsigned b1) 8)
    by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
  rewrite Z_lor_shift_add by (change (2 ^ 8) with 256; lia).
  change (2 ^ 8) with 256. reflexivity.
Qed.

Lemma le32_or_shl_eq : forall b0 b1 b2 b3 : byte,
  Int.or
    (Int.or
      (Int.or (Int.repr (Byte.unsigned b0))
              (Int.shl (Int.repr (Byte.unsigned b1)) (Int.repr 8)))
      (Int.shl (Int.repr (Byte.unsigned b2)) (Int.repr 16)))
    (Int.shl (Int.repr (Byte.unsigned b3)) (Int.repr 24)) =
  Int.repr (le32_dec b0 b1 b2 b3).
Proof.
  intros b0 b1 b2 b3.
  pose proof (Byte.unsigned_range b0). pose proof (Byte.unsigned_range b1).
  pose proof (Byte.unsigned_range b2). pose proof (Byte.unsigned_range b3).
  change Byte.modulus with 256 in *.
  rewrite le16_or_shl_eq.
  unfold Int.or, Int.shl, le32_dec, le16_dec.
  rewrite (Int.unsigned_repr (Byte.unsigned b0 + 256 * Byte.unsigned b1)),
          (Int.unsigned_repr (Byte.unsigned b2)),
          (Int.unsigned_repr 16),
          (Int.unsigned_repr (Byte.unsigned b3)),
          (Int.unsigned_repr 24) by (change Int.max_unsigned with 4294967295; lia).
  rewrite (Z.shiftl_mul_pow2 (Byte.unsigned b2) 16) by lia.
  change (2 ^ 16) with 65536.
  rewrite (Int.unsigned_repr (Byte.unsigned b2 * 65536))
    by (change Int.max_unsigned with 4294967295; lia).
  replace (Byte.unsigned b2 * 65536) with (Z.shiftl (Byte.unsigned b2) 16)
    by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
  rewrite Z_lor_shift_add by (change (2 ^ 16) with 65536; lia).
  change (2 ^ 16) with 65536.
  rewrite (Int.unsigned_repr (Byte.unsigned b0 + 256 * Byte.unsigned b1 + 65536 * Byte.unsigned b2))
    by (change Int.max_unsigned with 4294967295; lia).
  rewrite (Z.shiftl_mul_pow2 (Byte.unsigned b3) 24) by lia.
  change (2 ^ 24) with 16777216.
  rewrite (Int.unsigned_repr (Byte.unsigned b3 * 16777216))
    by (change Int.max_unsigned with 4294967295; lia).
  replace (Byte.unsigned b3 * 16777216) with (Z.shiftl (Byte.unsigned b3) 24)
    by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
  rewrite Z_lor_shift_add by (change (2 ^ 24) with 16777216; lia).
  change (2 ^ 24) with 16777216. reflexivity.
Qed.

Lemma le64_or_shl_eq : forall lo hi : Z,
  0 <= lo < Int.modulus ->
  0 <= hi < Int.modulus ->
  Int64.or (Int64.repr lo)
           (Int64.shl (Int64.repr hi) (Int64.repr 32)) =
  Int64.repr (lo + 4294967296 * hi).
Proof.
  intros lo hi Hlo Hhi.
  change Int.modulus with 4294967296 in *.
  unfold Int64.or, Int64.shl.
  rewrite (Int64.unsigned_repr lo),
          (Int64.unsigned_repr hi),
          (Int64.unsigned_repr 32) by (change Int64.max_unsigned with 18446744073709551615; lia).
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 32) with 4294967296.
  rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia).
  replace (hi * 4294967296) with (Z.shiftl hi 32)
    by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
  rewrite Z_lor_shift_add by (change (2 ^ 32) with 4294967296; lia).
  change (2 ^ 32) with 4294967296. reflexivity.
Qed.

Lemma int_shru_byte_eq : forall (v : int) (k : Z),
  0 <= k < 4 ->
  Int.zero_ext 8 (Int.shru v (Int.repr (8 * k))) =
  Int.repr (Byte.unsigned (le_byte_of_Z (Int.unsigned v) k)).
Proof.
  intros v k Hk.
  rewrite zero_ext_8_and255.
  unfold le_byte_of_Z, Int.shru.
  rewrite (Int.unsigned_repr (8 * k)) by (change Int.max_unsigned with 4294967295; lia).
  rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Int.unsigned_range v).
  assert (Hpow : 0 < 2 ^ (8 * k)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hdiv : 0 <= Int.unsigned v / 2 ^ (8 * k) <= Int.max_unsigned).
  { split; [apply Z.div_pos; lia |].
    eapply Z.le_trans; [apply Z.div_le_upper_bound; [lia |] |].
    - instantiate (1 := Int.max_unsigned).
      assert (Hge1 : 1 <= 2 ^ (8 * k)) by lia.
      change Int.modulus with 4294967296 in H.
      change Int.max_unsigned with 4294967295. nia.
    - lia. }
  rewrite Int.unsigned_repr by exact Hdiv.
  reflexivity.
Qed.

Lemma int_and_255_zero_ext_8 : forall v : int,
  Int.zero_ext 8 (Int.and v (Int.repr 255)) = Int.zero_ext 8 v.
Proof.
  intros v. apply Int.same_bits_eq. intros k Hk.
  rewrite !Int.bits_zero_ext by lia.
  destruct (zlt k 8); [| reflexivity].
  rewrite Int.bits_and by exact Hk.
  rewrite Int.testbit_repr by exact Hk.
  change 255 with (Z.ones 8). rewrite Z.ones_spec_low by lia.
  apply andb_true_r.
Qed.

Lemma int_shr_u16_8 : forall v : int,
  0 <= Int.unsigned v < 65536 ->
  Int.zero_ext 8 (Int.shr v (Int.repr 8)) =
  Int.repr (Byte.unsigned (le_byte_of_Z (Int.unsigned v) 1)).
Proof.
  intros v Hv.
  assert (Heq : Int.shr v (Int.repr 8) = Int.shru v (Int.repr 8)).
  { unfold Int.shr, Int.shru.
    rewrite Int.signed_eq_unsigned; [reflexivity |].
    change Int.max_signed with 2147483647. lia. }
  rewrite Heq. apply (int_shru_byte_eq v 1 ltac:(lia)).
Qed.

Lemma le_byte_of_Z_low32 : forall v k,
  0 <= k < 4 ->
  le_byte_of_Z (Int.unsigned (Int.repr v)) k = le_byte_of_Z v k.
Proof.
  intros v k Hk. unfold le_byte_of_Z.
  apply Byte.eqm_samerepr.
  rewrite Int.unsigned_repr_eq. change Int.modulus with 4294967296.
  assert (Hpow : 4294967296 = 2 ^ (8 * k) * 2 ^ (8 * (4 - k))).
  { rewrite <- Z.pow_add_r by lia.
    replace (8 * k + 8 * (4 - k)) with 32 by lia. reflexivity. }
  assert (Hd1 : 0 < 2 ^ (8 * k)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hd2 : 0 < 2 ^ (8 * (4 - k))) by (apply Z.pow_pos_nonneg; lia).
  assert (Hdiv : (v mod 4294967296) / 2 ^ (8 * k) =
                 (v / 2 ^ (8 * k)) mod 2 ^ (8 * (4 - k))).
  { rewrite Hpow at 1. rewrite Z.rem_mul_r by lia.
    rewrite Z.add_comm, Z.mul_comm, Z.div_add_l by lia.
    rewrite (Z.div_small (v mod 2 ^ (8 * k))) by (apply Z.mod_pos_bound; lia). lia. }
  rewrite Hdiv.
  assert (H256 : 2 ^ (8 * (4 - k)) = 256 * 2 ^ (8 * (3 - k))).
  { replace 256 with (2 ^ 8) by reflexivity.
    rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  unfold Byte.eqm, Zbits.eqmod. change Byte.modulus with 256.
  exists (- ((v / 2 ^ (8 * k)) / 2 ^ (8 * (4 - k)) * 2 ^ (8 * (3 - k)))).
  pose proof (Z.div_mod (v / 2 ^ (8 * k)) (2 ^ (8 * (4 - k))) ltac:(lia)).
  rewrite H256 in H at 1. lia.
Qed.

Lemma int64_and_mask32_low : forall v : int64,
  Int.repr (Int64.unsigned (Int64.and v (Int64.repr (Int.unsigned (Int.repr (-1)))))) =
  Int.repr (Int64.unsigned v).
Proof.
  intros v.
  change (Int.unsigned (Int.repr (-1))) with 4294967295.
  apply Int.same_bits_eq. intros k Hk.
  rewrite !Int.testbit_repr by exact Hk.
  change (Z.testbit (Int64.unsigned (Int64.and v (Int64.repr 4294967295))) k)
    with (Int64.testbit (Int64.and v (Int64.repr 4294967295)) k).
  rewrite Int64.bits_and by (change Int64.zwordsize with 64; change Int.zwordsize with 32 in Hk; lia).
  rewrite Int64.testbit_repr by (change Int64.zwordsize with 64; change Int.zwordsize with 32 in Hk; lia).
  change 4294967295 with (Z.ones 32).
  rewrite Z.ones_spec_low by (change Int.zwordsize with 32 in Hk; lia).
  rewrite andb_true_r. reflexivity.
Qed.

Lemma int64_shru_32_byte : forall (v : int64) (k : Z),
  0 <= k < 4 ->
  le_byte_of_Z (Int.unsigned (Int.repr (Int64.unsigned (Int64.shru v (Int64.repr 32))))) k =
  le_byte_of_Z (Int64.unsigned v) (4 + k).
Proof.
  intros v k Hk.
  rewrite le_byte_of_Z_low32 by exact Hk.
  unfold le_byte_of_Z, Int64.shru.
  rewrite (Int64.unsigned_repr 32) by (change Int64.max_unsigned with 18446744073709551615; lia).
  rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Int64.unsigned_range v).
  assert (Hhi : 0 <= Int64.unsigned v / 2 ^ 32 <= Int64.max_unsigned).
  { change Int64.modulus with 18446744073709551616 in H.
    change Int64.max_unsigned with 18446744073709551615.
    change (2 ^ 32) with 4294967296.
    split; [apply Z.div_pos | apply Z.div_le_upper_bound]; lia. }
  rewrite Int64.unsigned_repr by exact Hhi.
  f_equal.
  rewrite Z.div_div by (try lia; apply Z.pow_pos_nonneg; lia).
  f_equal. rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

(* Bitwise decoding helpers for CONST (op 0) *)
Lemma const_dst_reg : forall dst,
  0 <= dst < 256 ->
  Int.and (Int.repr dst) (Int.repr 15) = Int.repr (dst mod 16).
Proof.
  intros dst Hdst.
  apply Int.same_bits_eq. intros k Hk.
  rewrite Int.bits_and by exact Hk.
  rewrite !Int.testbit_repr by exact Hk.
  change 15 with (Z.ones 4).
  destruct (zlt k 4).
  - rewrite Z.ones_spec_low by lia. rewrite andb_true_r.
    change 16 with (2 ^ 4). rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite Z.ones_spec_high by lia. rewrite andb_false_r.
    change 16 with (2 ^ 4). rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma const_dst_lane : forall dst,
  0 <= dst < 256 ->
  Int.mul (Int.and (Int.shr (Int.repr dst) (Int.repr 4)) (Int.repr 3)) (Int.repr 16) =
  Int.repr (((dst / 16) mod 4) * 16).
Proof.
  intros dst Hdst.
  assert (Hshr : Int.shr (Int.repr dst) (Int.repr 4) = Int.repr (dst / 16)).
  { unfold Int.shr.
    rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    rewrite (Int.unsigned_repr 4) by (change Int.max_unsigned with 4294967295; lia).
    rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
  rewrite Hshr.
  assert (Hand : Int.and (Int.repr (dst / 16)) (Int.repr 3) = Int.repr ((dst / 16) mod 4)).
  { apply Int.same_bits_eq. intros k Hk.
    rewrite Int.bits_and by exact Hk.
    rewrite !Int.testbit_repr by exact Hk.
    change 3 with (Z.ones 2).
    destruct (zlt k 2).
    - rewrite Z.ones_spec_low by lia. rewrite andb_true_r.
      change 4 with (2 ^ 2). rewrite Z.mod_pow2_bits_low by lia. reflexivity.
    - rewrite Z.ones_spec_high by lia. rewrite andb_false_r.
      change 4 with (2 ^ 2). rewrite Z.mod_pow2_bits_high by lia. reflexivity. }
  rewrite Hand.
  unfold Int.mul.
  rewrite !Int.unsigned_repr by
    (change Int.max_unsigned with 4294967295;
     pose proof (Z.mod_pos_bound (dst / 16) 4 ltac:(lia)); lia).
  reflexivity.
Qed.

Lemma const_dst_bit7 : forall dst,
  0 <= dst < 256 ->
  Int.eq (Int.and (Int.repr dst) (Int.repr 128)) Int.zero = negb (Z.geb dst 128).
Proof.
  intros dst Hdst.
  assert (Hbit : Int.and (Int.repr dst) (Int.repr 128) =
                 if Z.geb dst 128 then Int.repr 128 else Int.zero).
  { apply Int.same_bits_eq. intros k Hk.
    rewrite Int.bits_and by exact Hk.
    rewrite !Int.testbit_repr by exact Hk.
    destruct (Z.eq_dec k 7) as [-> | Hne].
    - assert (H128 : Z.testbit 128 7 = true) by reflexivity.
      rewrite H128, andb_true_r.
      destruct (Z.geb_spec dst 128).
      + rewrite Int.testbit_repr by exact Hk. rewrite H128.
        rewrite Z.testbit_true by lia.
        change (2 ^ 7) with 128.
        assert (Hq : dst / 128 = 1) by (symmetry; apply Z.div_unique with (dst - 128); lia).
        rewrite Hq. reflexivity.
      + rewrite Int.bits_zero.
        assert (Hq : dst / 128 = 0) by (apply Z.div_small; lia).
        rewrite Z.testbit_false by lia. change (2 ^ 7) with 128. rewrite Hq. reflexivity.
    - assert (H128 : Z.testbit 128 k = false).
      { replace 128 with (2 ^ 7) by reflexivity.
        rewrite Z.pow2_bits_false by lia. reflexivity. }
      rewrite H128, andb_false_r.
      destruct (Z.geb dst 128).
      + rewrite Int.testbit_repr by exact Hk. exact (eq_sym H128).
      + rewrite Int.bits_zero. reflexivity. }
  rewrite Hbit. destruct (Z.geb dst 128); reflexivity.
Qed.

Lemma const_dst_bit6 : forall dst,
  0 <= dst < 256 ->
  Int.eq (Int.and (Int.repr dst) (Int.repr 64)) Int.zero = negb (Z.eqb ((dst / 64) mod 2) 1).
Proof.
  intros dst Hdst.
  assert (Hbit : Int.and (Int.repr dst) (Int.repr 64) =
                 if Z.eqb ((dst / 64) mod 2) 1 then Int.repr 64 else Int.zero).
  { apply Int.same_bits_eq. intros k Hk.
    rewrite Int.bits_and by exact Hk.
    rewrite !Int.testbit_repr by exact Hk.
    destruct (Z.eq_dec k 6) as [-> | Hne].
    - assert (H64 : Z.testbit 64 6 = true) by reflexivity.
      rewrite H64, andb_true_r.
      pose proof (Z.mod_pos_bound (dst / 64) 2 ltac:(lia)) as Hm.
      destruct (Z.eqb_spec ((dst / 64) mod 2) 1).
      + rewrite Int.testbit_repr by exact Hk. rewrite H64.
        rewrite Z.testbit_true by lia. change (2 ^ 6) with 64. exact e.
      + rewrite Int.bits_zero.
        rewrite Z.testbit_false by lia. change (2 ^ 6) with 64. lia.
    - assert (H64 : Z.testbit 64 k = false).
      { replace 64 with (2 ^ 6) by reflexivity.
        rewrite Z.pow2_bits_false by lia. reflexivity. }
      rewrite H64, andb_false_r.
      destruct (Z.eqb ((dst / 64) mod 2) 1).
      + rewrite Int.testbit_repr by exact Hk. exact (eq_sym H64).
      + rewrite Int.bits_zero. reflexivity. }
  rewrite Hbit. destruct (Z.eqb ((dst / 64) mod 2) 1); reflexivity.
Qed.

Lemma shift_mask63_lt64 : forall y : int64,
  Int64.ltu (Int64.and y (Int64.repr 63)) Int64.iwordsize = true.
Proof.
  intros y.
  assert (Hle : Int64.unsigned (Int64.and y (Int64.repr 63)) < 64).
  { assert (Heq : Int64.and y (Int64.repr 63) = Int64.repr (Int64.unsigned y mod 64)).
    { apply Int64.same_bits_eq. intros k Hk.
      rewrite Int64.bits_and by exact Hk.
      rewrite !Int64.testbit_repr by exact Hk.
      change 63 with (Z.ones 6).
      destruct (zlt k 6).
      - rewrite Z.ones_spec_low by lia. rewrite andb_true_r.
        change 64 with (2 ^ 6). rewrite Z.mod_pow2_bits_low by lia. reflexivity.
      - rewrite Z.ones_spec_high by lia. rewrite andb_false_r.
        change 64 with (2 ^ 6). rewrite Z.mod_pow2_bits_high by lia. reflexivity. }
    rewrite Heq.
    pose proof (Z.mod_pos_bound (Int64.unsigned y) 64 ltac:(lia)).
    rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia).
    lia. }
  unfold Int64.ltu.
  rewrite zlt_true; [reflexivity |].
  change (Int64.unsigned Int64.iwordsize) with 64. exact Hle.
Qed.

(* Fast, targeted CompCert Cop expression evaluator: never unfolds Int/Int64/Z *)
Ltac c_eval :=
  cbv beta iota zeta delta
    [fn_return typeof typeconv remove_attributes change_attributes
     tptr tuchar tushort tuint tint tulong tvoid tbool
     Archi.ptr64 intsize_eq signedness_eq
     sem_cast classify_cast cast_int_int cast_int_long
     sem_unary_operation sem_notint classify_notint
     sem_binary_operation sem_add sem_sub sem_mul sem_div sem_mod
     sem_and sem_or sem_xor sem_shl sem_shr sem_shift sem_binarith
     sem_cmp cmp_ptr Val.of_bool Val.cmp Val.cmpu Val.cmpl Val.cmplu
     Val.cmp_bool Val.cmpu_bool Val.cmpl_bool Val.cmplu_bool
     Int.cmp Int.cmpu Int64.cmp Int64.cmpu
     Vtrue Vfalse Vone Vzero
     classify_add classify_sub classify_binarith classify_shift classify_cmp
     bool_val classify_bool
     binarith_type].

