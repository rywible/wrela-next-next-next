(* ========================================================================== *)
(* Wrela Stage 4 PR-51 Shard 3: Pure Mathematical Specification of ChkISA VM  *)
(*                                                                            *)
(* Formalizes Lock 1 (.audit/m2_locked_abi_spec.md §2.1-§2.4, §5.2) bit-      *)
(* exactly against CompCert's 64-bit unsigned integer and byte arithmetic,    *)
(* with ZERO axioms (Closed under the global context).                        *)
(* ========================================================================== *)

From Coq Require Import Bool List ZArith Lia.
From compcert Require Import Coqlib Integers.

Open Scope Z_scope.

(* -------------------------------------------------------------------------- *)
(* 1. Locked ChkISA constants (core/seed/core.h & Lock 1 §2.1-§2.3)           *)
(* -------------------------------------------------------------------------- *)

Definition MAX_CHK_INSTRS : Z := 65536.
Definition VM_MEM_BYTES   : Z := 8388608.
Definition MAX_CHK_ENV    : Z := 4194304.
Definition MAX_CHK_FUEL   : Z := 4294967296. (* 0x100000000 = 2^32 *)
Definition NUM_REGS       : Z := 16.
Definition NUM_OPCODES    : Z := 23.

(* -------------------------------------------------------------------------- *)
(* 2. Status and trap codes (Lock 1 §2.3)                                     *)
(* -------------------------------------------------------------------------- *)

Inductive VmStatus : Type :=
  | VM_REJECT
  | VM_ACCEPT
  | VM_FALLBACK
  | VM_TRAP
  | VM_OOF.

Definition vm_status_to_Z (s : VmStatus) : Z :=
  match s with
  | VM_REJECT   => 0
  | VM_ACCEPT   => 1
  | VM_FALLBACK => 2
  | VM_TRAP     => 3
  | VM_OOF      => 4
  end.

Definition vm_status_of_halt_dst (dst : Z) : option VmStatus :=
  if Z.eqb dst 0 then Some VM_REJECT
  else if Z.eqb dst 1 then Some VM_ACCEPT
  else if Z.eqb dst 2 then Some VM_FALLBACK
  else None.

Inductive VmTrap : Type :=
  | TRAP_NONE
  | TRAP_PC
  | TRAP_BAD_OP
  | TRAP_BAD_FIELD
  | TRAP_MEM_OOB
  | TRAP_RO_WRITE
  | TRAP_DIV_ZERO.

Definition vm_trap_to_Z (t : VmTrap) : Z :=
  match t with
  | TRAP_NONE      => 0
  | TRAP_PC        => 1
  | TRAP_BAD_OP    => 2
  | TRAP_BAD_FIELD => 3
  | TRAP_MEM_OOB   => 4
  | TRAP_RO_WRITE  => 5
  | TRAP_DIV_ZERO  => 6
  end.

(* -------------------------------------------------------------------------- *)
(* 3. Pure little-endian encoding / decoding and memory / register updates    *)
(* -------------------------------------------------------------------------- *)

Definition le16_dec (b0 b1 : byte) : Z :=
  Byte.unsigned b0 + 256 * Byte.unsigned b1.

Definition le32_dec (b0 b1 b2 b3 : byte) : Z :=
  Byte.unsigned b0
  + 256 * Byte.unsigned b1
  + 65536 * Byte.unsigned b2
  + 16777216 * Byte.unsigned b3.

Definition le64_dec (b0 b1 b2 b3 b4 b5 b6 b7 : byte) : Z :=
  le32_dec b0 b1 b2 b3 + 4294967296 * le32_dec b4 b5 b6 b7.

Definition le16_read (mem : Z -> byte) (a : Z) : Z :=
  le16_dec (mem a) (mem (a + 1)).

Definition le32_read (mem : Z -> byte) (a : Z) : Z :=
  le32_dec (mem a) (mem (a + 1)) (mem (a + 2)) (mem (a + 3)).

Definition le64_read (mem : Z -> byte) (a : Z) : Z :=
  le64_dec (mem a) (mem (a + 1)) (mem (a + 2)) (mem (a + 3))
           (mem (a + 4)) (mem (a + 5)) (mem (a + 6)) (mem (a + 7)).

Definition le_byte_of_Z (v : Z) (i : Z) : byte :=
  Byte.repr (v / (2 ^ (8 * i))).

Definition mem_upd1 (mem : Z -> byte) (a : Z) (b : byte) : Z -> byte :=
  fun i => if Z.eqb i a then b else mem i.

Definition mem_upd2 (mem : Z -> byte) (a : Z) (v : Z) : Z -> byte :=
  fun i =>
    if Z.eqb i a then le_byte_of_Z v 0
    else if Z.eqb i (a + 1) then le_byte_of_Z v 1
    else mem i.

Definition mem_upd4 (mem : Z -> byte) (a : Z) (v : Z) : Z -> byte :=
  fun i =>
    if Z.eqb i a then le_byte_of_Z v 0
    else if Z.eqb i (a + 1) then le_byte_of_Z v 1
    else if Z.eqb i (a + 2) then le_byte_of_Z v 2
    else if Z.eqb i (a + 3) then le_byte_of_Z v 3
    else mem i.

Definition mem_upd8 (mem : Z -> byte) (a : Z) (v : Z) : Z -> byte :=
  fun i =>
    if Z.eqb i a then le_byte_of_Z v 0
    else if Z.eqb i (a + 1) then le_byte_of_Z v 1
    else if Z.eqb i (a + 2) then le_byte_of_Z v 2
    else if Z.eqb i (a + 3) then le_byte_of_Z v 3
    else if Z.eqb i (a + 4) then le_byte_of_Z v 4
    else if Z.eqb i (a + 5) then le_byte_of_Z v 5
    else if Z.eqb i (a + 6) then le_byte_of_Z v 6
    else if Z.eqb i (a + 7) then le_byte_of_Z v 7
    else mem i.

Definition reg_upd (regs : Z -> int64) (r : Z) (v : int64) : Z -> int64 :=
  fun i => if Z.eqb i r then v else regs i.

(* Range and bit-level algebraic lemmas for LE decoding/encoding *)

Lemma le16_dec_range : forall b0 b1,
  0 <= le16_dec b0 b1 < 65536.
Proof.
  intros b0 b1. unfold le16_dec.
  pose proof (Byte.unsigned_range b0).
  pose proof (Byte.unsigned_range b1).
  change Byte.modulus with 256 in *. lia.
Qed.

Lemma le32_dec_range : forall b0 b1 b2 b3,
  0 <= le32_dec b0 b1 b2 b3 < Int.modulus.
Proof.
  intros b0 b1 b2 b3. unfold le32_dec.
  pose proof (Byte.unsigned_range b0).
  pose proof (Byte.unsigned_range b1).
  pose proof (Byte.unsigned_range b2).
  pose proof (Byte.unsigned_range b3).
  change Byte.modulus with 256 in *.
  change Int.modulus with 4294967296. lia.
Qed.

Lemma le64_dec_range : forall b0 b1 b2 b3 b4 b5 b6 b7,
  0 <= le64_dec b0 b1 b2 b3 b4 b5 b6 b7 < Int64.modulus.
Proof.
  intros b0 b1 b2 b3 b4 b5 b6 b7. unfold le64_dec.
  pose proof (le32_dec_range b0 b1 b2 b3).
  pose proof (le32_dec_range b4 b5 b6 b7).
  change Int.modulus with 4294967296 in *.
  change Int64.modulus with 18446744073709551616. lia.
Qed.

Lemma le16_dec_enc : forall v,
  0 <= v < 65536 ->
  le16_dec (le_byte_of_Z v 0) (le_byte_of_Z v 1) = v.
Proof.
  intros v Hv. unfold le16_dec, le_byte_of_Z.
  change (2 ^ (8 * 0)) with 1. change (2 ^ (8 * 1)) with 256.
  rewrite Z.div_1_r.
  rewrite !Byte.unsigned_repr_eq. change Byte.modulus with 256.
  assert (H0 : 0 <= v / 256 < 256) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  rewrite (Z.mod_small (v / 256) 256 H0).
  pose proof (Z.div_mod v 256 ltac:(lia)). lia.
Qed.

Lemma le32_dec_enc : forall v,
  0 <= v < Int.modulus ->
  le32_dec (le_byte_of_Z v 0) (le_byte_of_Z v 1)
           (le_byte_of_Z v 2) (le_byte_of_Z v 3) = v.
Proof.
  intros v Hv. unfold le32_dec, le_byte_of_Z.
  change (2 ^ (8 * 0)) with 1. change (2 ^ (8 * 1)) with 256.
  change (2 ^ (8 * 2)) with 65536. change (2 ^ (8 * 3)) with 16777216.
  change Int.modulus with 4294967296 in Hv.
  rewrite Z.div_1_r. rewrite !Byte.unsigned_repr_eq. change Byte.modulus with 256.
  assert (Hq3 : 0 <= v / 16777216 < 256) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  rewrite (Z.mod_small (v / 16777216) 256 Hq3).
  pose proof (Z.div_mod v 256 ltac:(lia)) as H1.
  pose proof (Z.div_mod (v / 256) 256 ltac:(lia)) as H2.
  pose proof (Z.div_mod (v / 65536) 256 ltac:(lia)) as H3.
  rewrite Z.div_div in H2 by lia.
  rewrite Z.div_div in H3 by lia.
  change (256 * 256) with 65536 in H2.
  change (65536 * 256) with 16777216 in H3.
  lia.
Qed.

Lemma le64_dec_enc : forall v,
  0 <= v < Int64.modulus ->
  le64_dec (le_byte_of_Z v 0) (le_byte_of_Z v 1)
           (le_byte_of_Z v 2) (le_byte_of_Z v 3)
           (le_byte_of_Z v 4) (le_byte_of_Z v 5)
           (le_byte_of_Z v 6) (le_byte_of_Z v 7) = v.
Proof.
  intros v Hv. unfold le64_dec.
  change Int64.modulus with 18446744073709551616 in Hv.
  set (lo := v mod 4294967296).
  set (hi := v / 4294967296).
  assert (Hlo : 0 <= lo < Int.modulus).
  { subst lo. change Int.modulus with 4294967296. apply Z.mod_pos_bound. lia. }
  assert (Hhi : 0 <= hi < Int.modulus).
  { subst hi. change Int.modulus with 4294967296.
    split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia. }
  assert (Hlo_b : forall i, 0 <= i < 4 -> le_byte_of_Z v i = le_byte_of_Z lo i).
  { intros i Hi. unfold le_byte_of_Z. apply Byte.eqm_samerepr.
    assert (Hd : 2 ^ (8 * i) > 0) by (apply Z.lt_gt, Z.pow_pos_nonneg; lia).
    assert (Hpow : 4294967296 = (2 ^ (8 * i)) * (2 ^ (8 * (4 - i)))).
    { rewrite <- Z.pow_add_r by lia.
      replace (8 * i + 8 * (4 - i)) with 32 by lia. reflexivity. }
    subst lo.
    assert (Hd2 : 0 < 2 ^ (8 * (4 - i))) by (apply Z.pow_pos_nonneg; lia).
    assert (Hdiv : (v mod 4294967296) / 2 ^ (8 * i) = (v / 2 ^ (8 * i)) mod (2 ^ (8 * (4 - i)))).
    { rewrite Hpow at 1. rewrite Z.rem_mul_r by lia.
      rewrite Z.add_comm, Z.mul_comm, Z.div_add_l by lia.
      rewrite (Z.div_small (v mod 2 ^ (8 * i))) by (apply Z.mod_pos_bound; lia). lia. }
    rewrite Hdiv.
    assert (H256 : 2 ^ (8 * (4 - i)) = 256 * 2 ^ (8 * (3 - i))).
    { replace 256 with (2 ^ 8) by reflexivity.
      rewrite <- Z.pow_add_r by lia.
      f_equal. lia. }
    unfold Byte.eqm, Zbits.eqmod.
    change Byte.modulus with 256.
    exists (((v / 2 ^ (8 * i)) / (2 ^ (8 * (4 - i)))) * 2 ^ (8 * (3 - i))).
    pose proof (Z.div_mod (v / 2 ^ (8 * i)) (2 ^ (8 * (4 - i))) ltac:(lia)).
    rewrite H256 in H at 1. lia. }
  assert (Hhi_b : forall i, 0 <= i < 4 -> le_byte_of_Z v (4 + i) = le_byte_of_Z hi i).
  { intros i Hi. unfold le_byte_of_Z, hi.
    assert (Hd : 0 < 2 ^ (8 * i)) by (apply Z.pow_pos_nonneg; lia).
    f_equal. rewrite Z.div_div by lia.
    f_equal. replace 4294967296 with (2 ^ 32) by reflexivity.
    rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  rewrite (Hlo_b 0 ltac:(lia)), (Hlo_b 1 ltac:(lia)),
          (Hlo_b 2 ltac:(lia)), (Hlo_b 3 ltac:(lia)).
  replace 4 with (4 + 0) by lia. replace 5 with (4 + 1) by lia.
  replace 6 with (4 + 2) by lia. replace 7 with (4 + 3) by lia.
  rewrite (Hhi_b 0 ltac:(lia)), (Hhi_b 1 ltac:(lia)),
          (Hhi_b 2 ltac:(lia)), (Hhi_b 3 ltac:(lia)).
  rewrite (le32_dec_enc lo Hlo), (le32_dec_enc hi Hhi).
  subst lo hi. pose proof (Z.div_mod v 4294967296 ltac:(lia)). lia.
Qed.

(* Byte-list accessors for prog/env *)

Definition nth_byte (bs : list byte) (i : Z) : byte :=
  if Z_lt_dec i 0 then Byte.zero
  else nth (Z.to_nat i) bs Byte.zero.

Definition env_to_mem (env : list byte) : Z -> byte :=
  fun i => if Z_lt_dec i (Z.of_nat (length env)) then nth_byte env i else Byte.zero.

(* -------------------------------------------------------------------------- *)
(* 4. Pure VM state, detailed step, and Lock 1 §5.2 status-level spec         *)
(* -------------------------------------------------------------------------- *)

Record VmState : Type := {
  vs_regs   : Z -> int64;
  vs_mem    : Z -> byte;
  vs_pc     : Z;
  vs_ro_end : Z;
  vs_mem_hi : Z
}.

Record VmResult : Type := {
  vr_status    : VmStatus;
  vr_trap      : VmTrap;
  vr_pc        : Z;
  vr_fuel_used : Z;
  vr_mem       : Z -> byte;
  vr_mem_hi    : Z
}.

Inductive VmStepOutcome : Type :=
  | StepHalt (res : VmResult)
  | StepCont (st' : VmState) (used' : Z).

Definition mk_halt (st : VmState) (status : VmStatus) (trap : VmTrap) (used : Z) : VmStepOutcome :=
  StepHalt {|
    vr_status    := status;
    vr_trap      := trap;
    vr_pc        := st.(vs_pc);
    vr_fuel_used := used;
    vr_mem       := st.(vs_mem);
    vr_mem_hi    := st.(vs_mem_hi)
  |}.

Definition mem_op_width (op : Z) : Z :=
  if orb (Z.eqb op 14) (Z.eqb op 17) then 1
  else if orb (Z.eqb op 15) (Z.eqb op 18) then 4
  else 8.

(* Exact single-step transition matching Lock 1 §2.2-§2.3 and core/seed/vm.c.
   Called when fuel_left > 0. Notice TRAP_PC is checked BEFORE incrementing used. *)
Definition vm_step_detailed (code : Z -> byte) (n_instrs : Z)
                            (st : VmState) (used : Z) : VmStepOutcome :=
  let pc := st.(vs_pc) in
  if Z.geb pc n_instrs then
    mk_halt st VM_TRAP TRAP_PC used
  else
    let used1 := used + 1 in
    let op  := Byte.unsigned (code (4 * pc)) in
    let dst := Byte.unsigned (code (4 * pc + 1)) in
    let a   := Byte.unsigned (code (4 * pc + 2)) in
    let b   := Byte.unsigned (code (4 * pc + 3)) in
    let imm16 := a + 256 * b in
    if Z.geb op NUM_OPCODES then
      mk_halt st VM_TRAP TRAP_BAD_OP used1
    else if Z.eqb op 0 then
      (* 0: CONST (MOVZ / MOVK) *)
      let reg := dst mod 16 in
      let sh  := ((dst / 16) mod 4) * 16 in
      let v   := Int64.shl' (Int64.repr imm16) (Int.repr sh) in
      if Z.geb dst 128 then
        mk_halt st VM_TRAP TRAP_BAD_FIELD used1
      else
        let new_val :=
          if Z.eqb ((dst / 64) mod 2) 1 then
            Int64.or (Int64.and (st.(vs_regs) reg)
                                (Int64.not (Int64.shl' (Int64.repr 65535) (Int.repr sh)))) v
          else v in
        StepCont {|
          vs_regs   := reg_upd st.(vs_regs) reg new_val;
          vs_mem    := st.(vs_mem);
          vs_pc     := pc + 1;
          vs_ro_end := st.(vs_ro_end);
          vs_mem_hi := st.(vs_mem_hi)
        |} used1
    else if Z.eqb op 1 then
      (* 1: MOV *)
      if orb (orb (Z.geb dst 16) (Z.geb a 16)) (negb (Z.eqb b 0)) then
        mk_halt st VM_TRAP TRAP_BAD_FIELD used1
      else
        StepCont {|
          vs_regs   := reg_upd st.(vs_regs) dst (st.(vs_regs) a);
          vs_mem    := st.(vs_mem);
          vs_pc     := pc + 1;
          vs_ro_end := st.(vs_ro_end);
          vs_mem_hi := st.(vs_mem_hi)
        |} used1
    else if Z.leb op 13 then
      (* 2..13: ALU *)
      if orb (orb (Z.geb dst 16) (Z.geb a 16)) (Z.geb b 16) then
        mk_halt st VM_TRAP TRAP_BAD_FIELD used1
      else
        let x := st.(vs_regs) a in
        let y := st.(vs_regs) b in
        if Z.eqb op 5 then
          if Int64.eq y Int64.zero then mk_halt st VM_TRAP TRAP_DIV_ZERO used1
          else StepCont {|
            vs_regs := reg_upd st.(vs_regs) dst (Int64.divu x y);
            vs_mem := st.(vs_mem); vs_pc := pc + 1;
            vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} used1
        else if Z.eqb op 6 then
          if Int64.eq y Int64.zero then mk_halt st VM_TRAP TRAP_DIV_ZERO used1
          else StepCont {|
            vs_regs := reg_upd st.(vs_regs) dst (Int64.modu x y);
            vs_mem := st.(vs_mem); vs_pc := pc + 1;
            vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} used1
        else
          let res :=
            if Z.eqb op 2 then Int64.add x y
            else if Z.eqb op 3 then Int64.sub x y
            else if Z.eqb op 4 then Int64.mul x y
            else if Z.eqb op 7 then Int64.and x y
            else if Z.eqb op 8 then Int64.or x y
            else if Z.eqb op 9 then Int64.xor x y
            else if Z.eqb op 10 then Int64.shl x (Int64.and y (Int64.repr 63))
            else if Z.eqb op 11 then Int64.shru x (Int64.and y (Int64.repr 63))
            else if Z.eqb op 12 then (if Int64.eq x y then Int64.one else Int64.zero)
            else (* op = 13 *) (if Int64.ltu x y then Int64.one else Int64.zero)
          in
          StepCont {|
            vs_regs := reg_upd st.(vs_regs) dst res;
            vs_mem := st.(vs_mem); vs_pc := pc + 1;
            vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} used1
    else if Z.leb op 19 then
      (* 14..19: LOAD8/32/64 and STORE8/32/64 *)
      let w := mem_op_width op in
      if orb (Z.geb dst 16) (Z.geb a 16) then
        mk_halt st VM_TRAP TRAP_BAD_FIELD used1
      else
        let base := Int64.unsigned (st.(vs_regs) a) in
        if Z.gtb base (VM_MEM_BYTES - w - b) then
          mk_halt st VM_TRAP TRAP_MEM_OOB used1
        else
          let ea := base + b in
          if andb (Z.geb op 17) (Z.ltb ea st.(vs_ro_end)) then
            mk_halt st VM_TRAP TRAP_RO_WRITE used1
          else if Z.eqb op 14 then
            let v := Int64.repr (Byte.unsigned (st.(vs_mem) ea)) in
            StepCont {|
              vs_regs := reg_upd st.(vs_regs) dst v;
              vs_mem := st.(vs_mem); vs_pc := pc + 1;
              vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} used1
          else if Z.eqb op 15 then
            let v := Int64.repr (le32_read st.(vs_mem) ea) in
            StepCont {|
              vs_regs := reg_upd st.(vs_regs) dst v;
              vs_mem := st.(vs_mem); vs_pc := pc + 1;
              vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} used1
          else if Z.eqb op 16 then
            let v := Int64.repr (le64_read st.(vs_mem) ea) in
            StepCont {|
              vs_regs := reg_upd st.(vs_regs) dst v;
              vs_mem := st.(vs_mem); vs_pc := pc + 1;
              vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} used1
          else
            let val := st.(vs_regs) dst in
            let mem' :=
              if Z.eqb op 17 then mem_upd1 st.(vs_mem) ea (Byte.repr (Int64.unsigned val))
              else if Z.eqb op 18 then mem_upd4 st.(vs_mem) ea (Int64.unsigned val)
              else (* op = 19 *) mem_upd8 st.(vs_mem) ea (Int64.unsigned val)
            in
            let hi' := Z.max st.(vs_mem_hi) (ea + w) in
            StepCont {|
              vs_regs := st.(vs_regs);
              vs_mem := mem'; vs_pc := pc + 1;
              vs_ro_end := st.(vs_ro_end); vs_mem_hi := hi' |} used1
    else if Z.eqb op 20 then
      (* 20: JZ *)
      if Z.geb dst 16 then
        mk_halt st VM_TRAP TRAP_BAD_FIELD used1
      else
        let next_pc := if Int64.eq (st.(vs_regs) dst) Int64.zero then imm16 else pc + 1 in
        StepCont {|
          vs_regs := st.(vs_regs);
          vs_mem := st.(vs_mem); vs_pc := next_pc;
          vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} used1
    else if Z.eqb op 21 then
      (* 21: JMP *)
      if negb (Z.eqb dst 0) then
        mk_halt st VM_TRAP TRAP_BAD_FIELD used1
      else
        StepCont {|
          vs_regs := st.(vs_regs);
          vs_mem := st.(vs_mem); vs_pc := imm16;
          vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} used1
    else
      (* 22: HALT *)
      if orb (orb (Z.gtb dst 2) (negb (Z.eqb a 0))) (negb (Z.eqb b 0)) then
        mk_halt st VM_TRAP TRAP_BAD_FIELD used1
      else
        let st_code :=
          if Z.eqb dst 0 then VM_REJECT
          else if Z.eqb dst 1 then VM_ACCEPT
          else VM_FALLBACK
        in
        mk_halt st st_code TRAP_NONE used1.

Fixpoint vm_exec_n_detailed (code : Z -> byte) (n_instrs : Z)
                            (fuel : nat) (st : VmState) (used : Z) : VmResult :=
  match fuel with
  | O =>
      {| vr_status    := VM_OOF;
         vr_trap      := TRAP_NONE;
         vr_pc        := st.(vs_pc);
         vr_fuel_used := used;
         vr_mem       := st.(vs_mem);
         vr_mem_hi    := st.(vs_mem_hi) |}
  | S fuel' =>
      match vm_step_detailed code n_instrs st used with
      | StepHalt res => res
      | StepCont st' used' => vm_exec_n_detailed code n_instrs fuel' st' used'
      end
  end.

Definition init_vm_state (mem0 : Z -> byte) (ro_end mem_hi0 : Z) : VmState :=
  {| vs_regs   := fun _ => Int64.zero;
     vs_mem    := mem0;
     vs_pc     := 0;
     vs_ro_end := ro_end;
     vs_mem_hi := mem_hi0 |}.

Definition vm_run_detailed (code : Z -> byte) (n_instrs : Z)
                           (mem0 : Z -> byte) (ro_end fuel mem_hi0 : Z) : VmResult :=
  if Z.gtb ro_end MAX_CHK_ENV then
    {| vr_status    := VM_TRAP;
       vr_trap      := TRAP_MEM_OOB;
       vr_pc        := 0;
       vr_fuel_used := 0;
       vr_mem       := mem0;
       vr_mem_hi    := mem_hi0 |}
  else
    vm_exec_n_detailed code n_instrs (Z.to_nat fuel)
                       (init_vm_state mem0 ro_end mem_hi0) 0.

(* -------------------------------------------------------------------------- *)
(* 5. Exact Lock 1 §5.2 status-level specification                            *)
(*                                                                            *)
(*   vm_exec_n(P, 0, s)     = VM_OOF                                          *)
(*   vm_exec_n(P, Suc n, s) = case vm_step_spec(P, s) of                      *)
(*                              Inl r => r | Inr s' => vm_exec_n(P, n, s')    *)
(*   vm_run_spec(P, env, f) = if len(env) > MAX_CHK_ENV then VM_TRAP          *)
(*                            else vm_exec_n(P, nat_of_bv64(f),               *)
(*                                           init_state(env))                 *)
(* -------------------------------------------------------------------------- *)

Definition vm_step_spec (code : Z -> byte) (n_instrs : Z)
                        (st : VmState) : VmStatus + VmState :=
  match vm_step_detailed code n_instrs st 0 with
  | StepHalt res => inl res.(vr_status)
  | StepCont st' _ => inr st'
  end.

Fixpoint vm_exec_n (code : Z -> byte) (n_instrs : Z)
                   (fuel : nat) (st : VmState) : VmStatus :=
  match fuel with
  | O => VM_OOF
  | S fuel' =>
      match vm_step_spec code n_instrs st with
      | inl r => r
      | inr st' => vm_exec_n code n_instrs fuel' st'
      end
  end.

Definition init_state (env : list byte) : VmState :=
  init_vm_state (env_to_mem env) (Z.of_nat (length env)) (Z.of_nat (length env)).

Definition vm_run_spec (prog : list byte) (env : list byte) (fuel : int64) : VmStatus :=
  if Z.gtb (Z.of_nat (length env)) MAX_CHK_ENV then VM_TRAP
  else vm_exec_n (nth_byte prog) (Z.of_nat (length prog) / 4)
                 (Z.to_nat (Int64.unsigned fuel)) (init_state env).

(* -------------------------------------------------------------------------- *)
(* 6. Compositional, frame, determinism, and fuel-bound theorems              *)
(* -------------------------------------------------------------------------- *)

(* Used-counter irrelevance for status & next state *)

(* Helper tactic: project VmState / VmResult fields without reducing CompCert Int64 *)
Ltac simpl_vm :=
  cbn [vm_exec_n_detailed init_vm_state
       vr_status vr_trap vr_pc vr_fuel_used vr_mem vr_mem_hi
       vs_regs vs_mem vs_pc vs_ro_end vs_mem_hi].

Lemma vm_step_detailed_used_indep : forall code n_instrs st u1 u2,
  match vm_step_detailed code n_instrs st u1, vm_step_detailed code n_instrs st u2 with
  | StepHalt r1, StepHalt r2 =>
      r1.(vr_status) = r2.(vr_status) /\
      r1.(vr_trap) = r2.(vr_trap) /\
      r1.(vr_pc) = r2.(vr_pc) /\
      r1.(vr_mem) = r2.(vr_mem) /\
      r1.(vr_mem_hi) = r2.(vr_mem_hi)
  | StepCont st1 u1', StepCont st2 u2' =>
      st1 = st2 /\ u1' = u1 + 1 /\ u2' = u2 + 1
  | _, _ => False
  end.
Proof.
  intros code n_instrs st u1 u2.
  unfold vm_step_detailed, mk_halt.
  destruct (Z.geb (vs_pc st) n_instrs); simpl_vm; [repeat split |].
  destruct (Z.geb _ NUM_OPCODES); simpl_vm; [repeat split |].
  destruct (Z.eqb _ 0); simpl_vm; [destruct (Z.geb _ 128); simpl_vm; repeat split |].
  destruct (Z.eqb _ 1); simpl_vm; [destruct (orb _ _); simpl_vm; repeat split |].
  destruct (Z.leb _ 13); simpl_vm.
  - destruct (orb _ _); simpl_vm; [repeat split |].
    destruct (Z.eqb _ 5); simpl_vm; [destruct (Int64.eq _ _); simpl_vm; repeat split |].
    destruct (Z.eqb _ 6); simpl_vm; [destruct (Int64.eq _ _); simpl_vm; repeat split |].
    repeat split.
  - destruct (Z.leb _ 19); simpl_vm.
    + destruct (orb _ _); simpl_vm; [repeat split |].
      destruct (Z.gtb _ _); simpl_vm; [repeat split |].
      destruct (andb _ _); simpl_vm; [repeat split |].
      destruct (Z.eqb _ 14); simpl_vm; [repeat split |].
      destruct (Z.eqb _ 15); simpl_vm; [repeat split |].
      destruct (Z.eqb _ 16); simpl_vm; [repeat split |].
      repeat split.
    + destruct (Z.eqb _ 20); simpl_vm; [destruct (Z.geb _ 16); simpl_vm; repeat split |].
      destruct (Z.eqb _ 21); simpl_vm; [destruct (negb _); simpl_vm; repeat split |].
      destruct (orb _ _); simpl_vm; repeat split.
Qed.

Lemma vm_exec_n_detailed_status_eq : forall code n_instrs fuel st used,
  vr_status (vm_exec_n_detailed code n_instrs fuel st used) =
  vm_exec_n code n_instrs fuel st.
Proof.
  intros code n_instrs fuel.
  induction fuel as [| fuel' IH]; intros st used; simpl; [reflexivity |].
  unfold vm_step_spec.
  pose proof (vm_step_detailed_used_indep code n_instrs st used 0) as Hind.
  destruct (vm_step_detailed code n_instrs st used) as [r1 | st1 u1'];
  destruct (vm_step_detailed code n_instrs st 0) as [r2 | st2 u2'];
  try contradiction.
  - destruct Hind as [Hst _]. exact Hst.
  - destruct Hind as [Heq _]. subst st2. apply IH.
Qed.

Theorem vm_run_detailed_status_eq : forall prog env fuel,
  vr_status (vm_run_detailed (nth_byte prog) (Z.of_nat (length prog) / 4)
                             (env_to_mem env) (Z.of_nat (length env))
                             (Int64.unsigned fuel) (Z.of_nat (length env))) =
  vm_run_spec prog env fuel.
Proof.
  intros prog env fuel.
  unfold vm_run_detailed, vm_run_spec, init_state.
  destruct (Z.gtb (Z.of_nat (length env)) MAX_CHK_ENV); [reflexivity |].
  apply vm_exec_n_detailed_status_eq.
Qed.

(* Read-only prefix [0..ro_end) frame invariance (Lock 1 §2.3 & §5.2) *)

Lemma mem_upd1_other : forall mem a b i, i <> a -> mem_upd1 mem a b i = mem i.
Proof. intros mem a b i H. unfold mem_upd1. destruct (Z.eqb_spec i a); [lia | reflexivity]. Qed.

Lemma mem_upd4_other : forall mem a v i, (i < a \/ i >= a + 4) -> mem_upd4 mem a v i = mem i.
Proof.
  intros mem a v i H. unfold mem_upd4.
  repeat match goal with |- context [Z.eqb i ?x] => destruct (Z.eqb_spec i x); [lia |] end.
  reflexivity.
Qed.

Lemma mem_upd8_other : forall mem a v i, (i < a \/ i >= a + 8) -> mem_upd8 mem a v i = mem i.
Proof.
  intros mem a v i H. unfold mem_upd8.
  repeat match goal with |- context [Z.eqb i ?x] => destruct (Z.eqb_spec i x); [lia |] end.
  reflexivity.
Qed.

Lemma vm_step_ro_frame : forall code n_instrs st used,
  match vm_step_detailed code n_instrs st used with
  | StepHalt res =>
      res.(vr_mem) = st.(vs_mem) /\ res.(vr_mem_hi) = st.(vs_mem_hi)
  | StepCont st' _ =>
      st'.(vs_ro_end) = st.(vs_ro_end) /\
      (forall i, i < st.(vs_ro_end) -> st'.(vs_mem) i = st.(vs_mem) i)
  end.
Proof.
  intros code n_instrs st used.
  unfold vm_step_detailed, mk_halt.
  destruct (Z.geb (vs_pc st) n_instrs); simpl_vm; [auto |].
  destruct (Z.geb _ NUM_OPCODES); simpl_vm; [auto |].
  destruct (Z.eqb _ 0); simpl_vm; [destruct (Z.geb _ 128); simpl_vm; auto |].
  destruct (Z.eqb _ 1); simpl_vm; [destruct (orb _ _); simpl_vm; auto |].
  destruct (Z.leb _ 13) eqn:Hle13; simpl_vm.
  - destruct (orb _ _); simpl_vm; [auto |].
    destruct (Z.eqb _ 5); simpl_vm; [destruct (Int64.eq _ _); simpl_vm; auto |].
    destruct (Z.eqb _ 6); simpl_vm; [destruct (Int64.eq _ _); simpl_vm; auto |].
    auto.
  - destruct (Z.leb _ 19) eqn:Hle19; simpl_vm.
    + destruct (orb _ _); simpl_vm; [auto |].
      destruct (Z.gtb _ _); simpl_vm; [auto |].
      destruct (andb (Z.geb _ 17) (Z.ltb _ (vs_ro_end st))) eqn:Hro; simpl_vm; [auto |].
      destruct (Z.eqb _ 14) eqn:Hop14; simpl_vm; [auto |].
      destruct (Z.eqb _ 15) eqn:Hop15; simpl_vm; [auto |].
      destruct (Z.eqb _ 16) eqn:Hop16; simpl_vm; [auto |].
      (* Store ops: op in {17, 18, 19} *)
      split; [reflexivity |].
      intros i Hi.
      apply andb_false_iff in Hro.
      assert (Hop17 : Z.geb (Byte.unsigned (code (4 * vs_pc st))) 17 = true).
      { apply Z.geb_le.
        apply Z.leb_gt in Hle13. apply Z.leb_le in Hle19.
        apply Z.eqb_neq in Hop14. apply Z.eqb_neq in Hop15. apply Z.eqb_neq in Hop16.
        lia. }
      destruct Hro as [Hro | Hro]; [congruence |].
      apply Z.ltb_ge in Hro.
      destruct (Z.eqb _ 17).
      * apply mem_upd1_other. lia.
      * destruct (Z.eqb _ 18).
        -- apply mem_upd4_other. lia.
        -- apply mem_upd8_other. lia.
    + destruct (Z.eqb _ 20); simpl_vm; [destruct (Z.geb _ 16); simpl_vm; auto |].
      destruct (Z.eqb _ 21); simpl_vm; [destruct (negb _); simpl_vm; auto |].
      destruct (orb _ _); simpl_vm; auto.
Qed.

Lemma vm_exec_n_ro_frame : forall code n_instrs fuel st used i,
  i < st.(vs_ro_end) ->
  (vm_exec_n_detailed code n_instrs fuel st used).(vr_mem) i = st.(vs_mem) i.
Proof.
  intros code n_instrs fuel.
  induction fuel as [| fuel' IH]; intros st used i Hi; simpl_vm; [reflexivity |].
  change (vm_exec_n_detailed code n_instrs (S fuel') st used) with
    (match vm_step_detailed code n_instrs st used with
     | StepHalt res => res
     | StepCont st' used' => vm_exec_n_detailed code n_instrs fuel' st' used'
     end).
  pose proof (vm_step_ro_frame code n_instrs st used) as Hstep.
  destruct (vm_step_detailed code n_instrs st used) as [res | st' used'].
  - destruct Hstep as [Hmem _]. rewrite Hmem. reflexivity.
  - destruct Hstep as [Hro Hmem].
    rewrite IH by lia. apply Hmem. exact Hi.
Qed.

Theorem vm_run_ro_frame : forall code n_instrs mem0 ro_end fuel mem_hi0 i,
  i < ro_end ->
  (vm_run_detailed code n_instrs mem0 ro_end fuel mem_hi0).(vr_mem) i = mem0 i.
Proof.
  intros code n_instrs mem0 ro_end fuel mem_hi0 i Hi.
  unfold vm_run_detailed.
  destruct (Z.gtb ro_end MAX_CHK_ENV); simpl_vm; [reflexivity |].
  apply vm_exec_n_ro_frame. simpl_vm. exact Hi.
Qed.

(* High-water mark and Rule 2.4 zeroing / out-of-range frame invariance *)

Lemma vm_step_mem_hi_frame : forall code n_instrs st used,
  st.(vs_mem_hi) <= VM_MEM_BYTES ->
  match vm_step_detailed code n_instrs st used with
  | StepHalt res =>
      res.(vr_mem) = st.(vs_mem) /\ res.(vr_mem_hi) = st.(vs_mem_hi)
  | StepCont st' _ =>
      st.(vs_mem_hi) <= st'.(vs_mem_hi) <= VM_MEM_BYTES /\
      st'.(vs_ro_end) = st.(vs_ro_end) /\
      (forall i, (i < st.(vs_ro_end) \/ i >= st'.(vs_mem_hi)) ->
        st'.(vs_mem) i = st.(vs_mem) i)
  end.
Proof.
  intros code n_instrs st used Hhi.
  unfold vm_step_detailed, mk_halt.
  destruct (Z.geb (vs_pc st) n_instrs); simpl_vm; [auto |].
  destruct (Z.geb _ NUM_OPCODES); simpl_vm; [auto |].
  destruct (Z.eqb _ 0); simpl_vm; [destruct (Z.geb _ 128); simpl_vm; auto; split; [lia | auto] |].
  destruct (Z.eqb _ 1); simpl_vm; [destruct (orb _ _); simpl_vm; auto; split; [lia | auto] |].
  destruct (Z.leb _ 13) eqn:Hle13; simpl_vm.
  - destruct (orb _ _); simpl_vm; [auto |].
    destruct (Z.eqb _ 5); simpl_vm; [destruct (Int64.eq _ _); simpl_vm; auto; split; [lia | auto] |].
    destruct (Z.eqb _ 6); simpl_vm; [destruct (Int64.eq _ _); simpl_vm; auto; split; [lia | auto] |].
    split; [lia | auto].
  - destruct (Z.leb _ 19) eqn:Hle19; simpl_vm.
    + destruct (orb _ _); simpl_vm; [auto |].
      destruct (Z.gtb _ _) eqn:Hoob; simpl_vm; [auto |].
      destruct (andb (Z.geb _ 17) (Z.ltb _ (vs_ro_end st))) eqn:Hro; simpl_vm; [auto |].
      destruct (Z.eqb _ 14) eqn:Hop14; simpl_vm; [split; [lia | auto] |].
      destruct (Z.eqb _ 15) eqn:Hop15; simpl_vm; [split; [lia | auto] |].
      destruct (Z.eqb _ 16) eqn:Hop16; simpl_vm; [split; [lia | auto] |].
      assert (Hbase_le : Int64.unsigned (vs_regs st (Byte.unsigned (code (4 * vs_pc st + 2)))) <=
                         VM_MEM_BYTES - mem_op_width (Byte.unsigned (code (4 * vs_pc st)))
                                      - Byte.unsigned (code (4 * vs_pc st + 3))).
      { destruct (Z.gtb_spec (Int64.unsigned (vs_regs st (Byte.unsigned (code (4 * vs_pc st + 2)))))
                             (VM_MEM_BYTES - mem_op_width (Byte.unsigned (code (4 * vs_pc st)))
                                           - Byte.unsigned (code (4 * vs_pc st + 3))));
        [discriminate | lia]. }
      assert (Hro_ge : Int64.unsigned (vs_regs st (Byte.unsigned (code (4 * vs_pc st + 2)))) +
                       Byte.unsigned (code (4 * vs_pc st + 3)) >= vs_ro_end st).
      { apply andb_false_iff in Hro.
        assert (Hop17 : Z.geb (Byte.unsigned (code (4 * vs_pc st))) 17 = true).
        { apply Z.geb_le.
          apply Z.leb_gt in Hle13. apply Z.leb_le in Hle19.
          apply Z.eqb_neq in Hop14. apply Z.eqb_neq in Hop15. apply Z.eqb_neq in Hop16. lia. }
        destruct Hro as [Hro | Hro]; [congruence |].
        apply Z.ltb_ge in Hro. lia. }
      split; [lia | split; [reflexivity |]].
      intros i Hi.
      destruct (Z.eqb (Byte.unsigned (code (4 * vs_pc st))) 17) eqn:Hop17.
      * assert (Hw : mem_op_width (Byte.unsigned (code (4 * vs_pc st))) = 1).
        { unfold mem_op_width. rewrite Hop14, Hop17. reflexivity. }
        rewrite Hw in *. apply mem_upd1_other. lia.
      * destruct (Z.eqb (Byte.unsigned (code (4 * vs_pc st))) 18) eqn:Hop18.
        -- assert (Hw : mem_op_width (Byte.unsigned (code (4 * vs_pc st))) = 4).
           { unfold mem_op_width. rewrite Hop14, Hop17, Hop15, Hop18. reflexivity. }
           rewrite Hw in *. apply mem_upd4_other. lia.
        -- assert (Hw : mem_op_width (Byte.unsigned (code (4 * vs_pc st))) = 8).
           { unfold mem_op_width. rewrite Hop14, Hop17, Hop15, Hop18. reflexivity. }
           rewrite Hw in *. apply mem_upd8_other. lia.
    + destruct (Z.eqb _ 20); simpl_vm; [destruct (Z.geb _ 16); simpl_vm; auto; split; [lia | auto] |].
      destruct (Z.eqb _ 21); simpl_vm; [destruct (negb _); simpl_vm; auto; split; [lia | auto] |].
      destruct (orb _ _); simpl_vm; auto.
Qed.

Lemma vm_exec_n_mem_hi_frame : forall code n_instrs fuel st used,
  st.(vs_mem_hi) <= VM_MEM_BYTES ->
  let res := vm_exec_n_detailed code n_instrs fuel st used in
  st.(vs_mem_hi) <= res.(vr_mem_hi) <= VM_MEM_BYTES /\
  (forall i, (i < st.(vs_ro_end) \/ i >= res.(vr_mem_hi)) ->
    res.(vr_mem) i = st.(vs_mem) i).
Proof.
  intros code n_instrs fuel.
  induction fuel as [| fuel' IH]; intros st used Hhi; simpl_vm.
  - split; [lia | auto].
  - change (vm_exec_n_detailed code n_instrs (S fuel') st used) with
      (match vm_step_detailed code n_instrs st used with
       | StepHalt res => res
       | StepCont st' used' => vm_exec_n_detailed code n_instrs fuel' st' used'
       end).
    pose proof (vm_step_mem_hi_frame code n_instrs st used Hhi) as Hstep.
    destruct (vm_step_detailed code n_instrs st used) as [res | st' used'].
    + destruct Hstep as [Hmem Hhi']. rewrite Hmem, Hhi'. split; [lia | auto].
    + destruct Hstep as [Hhi' [Hro Hmem]].
      destruct (IH st' used' (proj2 Hhi')) as [Hhi'' Hmem''].
      split; [lia |].
      intros i Hi.
      rewrite Hmem'' by lia.
      apply Hmem. lia.
Qed.

(* Rule 2.4 theorem: if [mem_hi0 .. VM_MEM_BYTES) is zero initially, then
   [vr_mem_hi .. VM_MEM_BYTES) remains zero after vm_run, so memset(mem, 0, mem_hi)
   restores the entire 8 MiB VM memory to zero. *)
Theorem vm_run_mem_hi_zero_invariant : forall code n_instrs mem0 ro_end fuel mem_hi0,
  mem_hi0 <= VM_MEM_BYTES ->
  (forall i, mem_hi0 <= i < VM_MEM_BYTES -> mem0 i = Byte.zero) ->
  let res := vm_run_detailed code n_instrs mem0 ro_end fuel mem_hi0 in
  mem_hi0 <= res.(vr_mem_hi) <= VM_MEM_BYTES /\
  (forall i, res.(vr_mem_hi) <= i < VM_MEM_BYTES -> res.(vr_mem) i = Byte.zero).
Proof.
  intros code n_instrs mem0 ro_end fuel mem_hi0 Hhi Hzero.
  unfold vm_run_detailed.
  destruct (Z.gtb ro_end MAX_CHK_ENV); simpl_vm.
  - split; [lia | exact Hzero].
  - pose proof (vm_exec_n_mem_hi_frame code n_instrs (Z.to_nat fuel)
                  (init_vm_state mem0 ro_end mem_hi0) 0 Hhi) as [Hhi' Hframe].
    cbn [init_vm_state vs_mem vs_ro_end vs_mem_hi] in Hhi', Hframe.
    split; [exact Hhi' |].
    intros i Hi. rewrite Hframe by lia. apply Hzero. lia.
Qed.

(* Fuel boundedness (Lock 1 §2.3 & MAX_CHK_FUEL) *)

Lemma vm_step_used_inc : forall code n_instrs st used,
  match vm_step_detailed code n_instrs st used with
  | StepHalt res => used <= res.(vr_fuel_used) <= used + 1
  | StepCont _ used' => used' = used + 1
  end.
Proof.
  intros code n_instrs st used.
  unfold vm_step_detailed, mk_halt.
  destruct (Z.geb (vs_pc st) n_instrs); simpl_vm; [lia |].
  destruct (Z.geb _ NUM_OPCODES); simpl_vm; [lia |].
  destruct (Z.eqb _ 0); simpl_vm; [destruct (Z.geb _ 128); simpl_vm; lia |].
  destruct (Z.eqb _ 1); simpl_vm; [destruct (orb _ _); simpl_vm; lia |].
  destruct (Z.leb _ 13); simpl_vm.
  - destruct (orb _ _); simpl_vm; [lia |].
    destruct (Z.eqb _ 5); simpl_vm; [destruct (Int64.eq _ _); simpl_vm; lia |].
    destruct (Z.eqb _ 6); simpl_vm; [destruct (Int64.eq _ _); simpl_vm; lia |].
    lia.
  - destruct (Z.leb _ 19); simpl_vm.
    + destruct (orb _ _); simpl_vm; [lia |].
      destruct (Z.gtb _ _); simpl_vm; [lia |].
      destruct (andb _ _); simpl_vm; [lia |].
      destruct (Z.eqb _ 14); simpl_vm; [lia |].
      destruct (Z.eqb _ 15); simpl_vm; [lia |].
      destruct (Z.eqb _ 16); simpl_vm; [lia |].
      lia.
    + destruct (Z.eqb _ 20); simpl_vm; [destruct (Z.geb _ 16); simpl_vm; lia |].
      destruct (Z.eqb _ 21); simpl_vm; [destruct (negb _); simpl_vm; lia |].
      destruct (orb _ _); simpl_vm; lia.
Qed.

Lemma vm_exec_n_fuel_bound : forall code n_instrs fuel st used,
  used <= (vm_exec_n_detailed code n_instrs fuel st used).(vr_fuel_used)
       <= used + Z.of_nat fuel.
Proof.
  intros code n_instrs fuel.
  induction fuel as [| fuel' IH]; intros st used; simpl_vm; [lia |].
  change (vm_exec_n_detailed code n_instrs (S fuel') st used) with
    (match vm_step_detailed code n_instrs st used with
     | StepHalt res => res
     | StepCont st' used' => vm_exec_n_detailed code n_instrs fuel' st' used'
     end).
  pose proof (vm_step_used_inc code n_instrs st used) as Hinc.
  destruct (vm_step_detailed code n_instrs st used) as [res | st' used'].
  - lia.
  - pose proof (IH st' used'). lia.
Qed.

Theorem vm_run_fuel_bound : forall code n_instrs mem0 ro_end fuel mem_hi0,
  0 <= fuel ->
  0 <= (vm_run_detailed code n_instrs mem0 ro_end fuel mem_hi0).(vr_fuel_used) <= fuel.
Proof.
  intros code n_instrs mem0 ro_end fuel mem_hi0 Hfuel.
  unfold vm_run_detailed.
  destruct (Z.gtb ro_end MAX_CHK_ENV); simpl_vm; [lia |].
  pose proof (vm_exec_n_fuel_bound code n_instrs (Z.to_nat fuel)
                (init_vm_state mem0 ro_end mem_hi0) 0) as H.
  rewrite Z2Nat.id in H by lia. lia.
Qed.

Corollary vm_run_max_chk_fuel_bound : forall code n_instrs mem0 ro_end fuel mem_hi0,
  0 <= fuel <= MAX_CHK_FUEL ->
  0 <= (vm_run_detailed code n_instrs mem0 ro_end fuel mem_hi0).(vr_fuel_used) <= MAX_CHK_FUEL.
Proof.
  intros code n_instrs mem0 ro_end fuel mem_hi0 [H0 Hmax].
  pose proof (vm_run_fuel_bound code n_instrs mem0 ro_end fuel mem_hi0 H0). lia.
Qed.

(* Determinism (pure functional specification) *)

Theorem vm_run_spec_determ : forall prog env fuel r1 r2,
  vm_run_spec prog env fuel = r1 ->
  vm_run_spec prog env fuel = r2 ->
  r1 = r2.
Proof. intros. congruence. Qed.

Theorem vm_run_detailed_determ : forall code n_instrs mem0 ro_end fuel mem_hi0 r1 r2,
  vm_run_detailed code n_instrs mem0 ro_end fuel mem_hi0 = r1 ->
  vm_run_detailed code n_instrs mem0 ro_end fuel mem_hi0 = r2 ->
  r1 = r2.
Proof. intros. congruence. Qed.

(* Lock 1 §5.2 compositional execution lemmas: vm_run_compose & vm_run_loop_ind *)

Fixpoint vm_exec_n_state (code : Z -> byte) (n_instrs : Z)
                         (fuel : nat) (st : VmState) : VmStatus + VmState :=
  match fuel with
  | O => inr st
  | S fuel' =>
      match vm_step_spec code n_instrs st with
      | inl r => inl r
      | inr st' => vm_exec_n_state code n_instrs fuel' st'
      end
  end.

Theorem vm_run_compose : forall code n_instrs k1 k2 st,
  vm_exec_n code n_instrs (k1 + k2) st =
  match vm_exec_n_state code n_instrs k1 st with
  | inl r   => r
  | inr st' => vm_exec_n code n_instrs k2 st'
  end.
Proof.
  intros code n_instrs k1.
  induction k1 as [| k1' IH]; intros k2 st; simpl; [reflexivity |].
  destruct (vm_step_spec code n_instrs st) as [r | st']; [reflexivity | apply IH].
Qed.

Corollary vm_run_compose_halt : forall code n_instrs k1 k2 st r,
  vm_exec_n_state code n_instrs k1 st = inl r ->
  vm_exec_n code n_instrs (k1 + k2) st = r.
Proof.
  intros code n_instrs k1 k2 st r H.
  rewrite vm_run_compose, H. reflexivity.
Qed.

Corollary vm_run_compose_cont : forall code n_instrs k1 k2 st st',
  vm_exec_n_state code n_instrs k1 st = inr st' ->
  vm_exec_n code n_instrs (k1 + k2) st = vm_exec_n code n_instrs k2 st'.
Proof.
  intros code n_instrs k1 k2 st st' H.
  rewrite vm_run_compose, H. reflexivity.
Qed.

Theorem vm_run_loop_ind : forall (code : Z -> byte) (n_instrs : Z)
                                 (Inv : VmState -> Prop) (Post : VmStatus -> Prop),
  Post VM_OOF ->
  (forall k st,
    Inv st ->
    (forall k' st', (k' < S k)%nat -> Inv st' -> Post (vm_exec_n code n_instrs k' st')) ->
    match vm_step_spec code n_instrs st with
    | inl r => Post r
    | inr st' => Post (vm_exec_n code n_instrs k st')
    end) ->
  forall fuel st, Inv st -> Post (vm_exec_n code n_instrs fuel st).
Proof.
  intros code n_instrs Inv Post Hoof Hstep fuel.
  induction fuel as [fuel IH] using lt_wf_ind.
  intros st Hinv.
  destruct fuel as [| k]; simpl; [exact Hoof |].
  assert (Hres : match vm_step_spec code n_instrs st with
                 | inl r => Post r
                 | inr st' => Post (vm_exec_n code n_instrs k st')
                 end).
  { eapply Hstep; [exact Hinv |].
    intros k' st' Hlt Hinv'. apply IH; assumption. }
  destruct (vm_step_spec code n_instrs st); exact Hres.
Qed.

(* Strong pc bound lemma *)

Lemma vm_step_pc_bound : forall code n_instrs st used,
  0 <= n_instrs <= MAX_CHK_INSTRS ->
  0 <= st.(vs_pc) <= 65536 ->
  match vm_step_detailed code n_instrs st used with
  | StepHalt res => 0 <= res.(vr_pc) <= 65536
  | StepCont st' _ => 0 <= st'.(vs_pc) <= 65536
  end.
Proof.
  intros code n_instrs st used Hni Hpc.
  unfold vm_step_detailed, mk_halt, MAX_CHK_INSTRS in *.
  destruct (Z.geb_spec (vs_pc st) n_instrs); simpl_vm; [lia |].
  pose proof (Byte.unsigned_range (code (4 * vs_pc st + 2))).
  pose proof (Byte.unsigned_range (code (4 * vs_pc st + 3))).
  change Byte.modulus with 256 in *.
  destruct (Z.geb _ NUM_OPCODES); simpl_vm; [lia |].
  destruct (Z.eqb _ 0); simpl_vm; [destruct (Z.geb _ 128); simpl_vm; lia |].
  destruct (Z.eqb _ 1); simpl_vm; [destruct (orb _ _); simpl_vm; lia |].
  destruct (Z.leb _ 13); simpl_vm.
  - destruct (orb _ _); simpl_vm; [lia |].
    destruct (Z.eqb _ 5); simpl_vm; [destruct (Int64.eq _ _); simpl_vm; lia |].
    destruct (Z.eqb _ 6); simpl_vm; [destruct (Int64.eq _ _); simpl_vm; lia |].
    lia.
  - destruct (Z.leb _ 19); simpl_vm.
    + destruct (orb _ _); simpl_vm; [lia |].
      destruct (Z.gtb _ _); simpl_vm; [lia |].
      destruct (andb _ _); simpl_vm; [lia |].
      destruct (Z.eqb _ 14); simpl_vm; [lia |].
      destruct (Z.eqb _ 15); simpl_vm; [lia |].
      destruct (Z.eqb _ 16); simpl_vm; [lia |].
      lia.
    + destruct (Z.eqb _ 20); simpl_vm.
      * destruct (Z.geb _ 16); simpl_vm; [lia |].
        destruct (Int64.eq _ _); simpl_vm; lia.
      * destruct (Z.eqb _ 21); simpl_vm; [destruct (negb _); simpl_vm; lia |].
        destruct (orb _ _); simpl_vm; lia.
Qed.

(* -------------------------------------------------------------------------- *)
(* 7. Concrete executable test traces across all 23 opcodes & all trap classes *)
(* -------------------------------------------------------------------------- *)

Section ConcreteTraces.
  Import ListNotations.

  Local Definition enc_ins (op dst a b : Z) : list byte :=
    [Byte.repr op; Byte.repr dst; Byte.repr a; Byte.repr b].

  Local Definition enc_const (reg lane keep imm16 : Z) : list byte :=
    enc_ins 0 (reg + 16 * lane + 64 * keep) (imm16 mod 256) ((imm16 / 256) mod 256).

  Local Definition mk_prog (insns : list (list byte)) : list byte :=
    concat insns.

  Local Definition run_det (p env : list byte) (fuel : Z) : VmResult :=
    vm_run_detailed (nth_byte p) (Z.of_nat (length p) / 4)
                    (env_to_mem env) (Z.of_nat (length env))
                    fuel (Z.of_nat (length env)).

  (* 1. CONST (op 0) MOVZ/MOVK lanes 0..3, MOV (op 1), EQ (op 12), JZ (op 20), HALT (op 22) *)
  Local Definition prog_const_mov : list byte :=
    mk_prog [
      enc_const 0 0 0 30600;       (* r0 = 0x7788 (MOVZ lane 0) *)
      enc_const 0 1 1 21862;       (* r0 |= 0x5566 << 16 (MOVK lane 1) *)
      enc_const 0 2 1 13124;       (* r0 |= 0x3344 << 32 (MOVK lane 2) *)
      enc_const 0 3 1 4386;        (* r0 |= 0x1122 << 48 (MOVK lane 3) *)
      enc_ins 1 1 0 0;             (* MOV r1 <- r0 *)
      enc_const 2 3 0 4386;        (* r2 = 0x1122 << 48 (MOVZ lane 3) *)
      enc_const 2 2 1 13124;       (* MOVK lane 2 *)
      enc_const 2 1 1 21862;       (* MOVK lane 1 *)
      enc_const 2 0 1 30600;       (* MOVK lane 0 *)
      enc_ins 12 3 1 2;            (* EQ r3 <- (r1 == r2) = 1 *)
      enc_ins 20 3 12 0;           (* JZ r3 -> pc 12 (not taken) *)
      enc_ins 22 1 0 0;            (* HALT ACCEPT *)
      enc_ins 22 0 0 0             (* HALT REJECT *)
    ].

  Example trace_const_mov_accept :
    vm_run_spec prog_const_mov [] (Int64.repr 20) = VM_ACCEPT.
  Proof. vm_compute. reflexivity. Qed.

  Example trace_halt_reject :
    vm_run_spec (enc_ins 22 0 0 0) [] (Int64.repr 5) = VM_REJECT.
  Proof. vm_compute. reflexivity. Qed.

  Example trace_halt_fallback :
    vm_run_spec (enc_ins 22 2 0 0) [] (Int64.repr 5) = VM_FALLBACK.
  Proof. vm_compute. reflexivity. Qed.

  (* 2. All 12 ALU opcodes (ops 2..13) including & 63u shift masking *)
  Local Definition prog_alu_all : list byte :=
    mk_prog [
      enc_const 0 0 0 7;           (* r0 = 7 *)
      enc_const 1 0 0 5;           (* r1 = 5 *)
      enc_ins 2 2 0 1;             (* ADD: r2 = 12 *)
      enc_ins 3 3 2 1;             (* SUB: r3 = 7 *)
      enc_ins 4 4 3 1;             (* MUL: r4 = 35 *)
      enc_ins 5 5 4 0;             (* DIVU: r5 = 35 / 7 = 5 *)
      enc_ins 6 6 2 1;             (* MODU: r6 = 12 % 5 = 2 *)
      enc_const 7 0 0 240;         (* r7 = 0xF0 *)
      enc_const 8 0 0 60;          (* r8 = 0x3C *)
      enc_ins 7 9 7 8;             (* AND: r9 = 0x30 = 48 *)
      enc_ins 8 10 9 1;            (* OR:  r10 = 0x35 = 53 *)
      enc_ins 9 11 10 7;           (* XOR: r11 = 0x35 ^ 0xF0 = 0xC5 = 197 *)
      enc_const 12 0 0 67;         (* r12 = 64 + 3 (tests & 63u) *)
      enc_ins 10 13 6 12;          (* SHL: r13 = 2 << (67 & 63) = 2 << 3 = 16 *)
      enc_const 14 0 0 130;        (* r14 = 128 + 2 (tests & 63u) *)
      enc_ins 11 15 13 14;         (* SHRU: r15 = 16 >> (130 & 63) = 16 >> 2 = 4 *)
      enc_ins 13 0 15 5;           (* LTU: r0 = (4 < 5) = 1 *)
      enc_ins 12 1 11 11;          (* EQ:  r1 = (197 == 197) = 1 *)
      enc_ins 7 2 0 1;             (* AND: r2 = 1 & 1 = 1 *)
      enc_const 3 0 0 197;         (* r3 = 197 *)
      enc_ins 12 4 11 3;           (* EQ:  r4 = (r11 == 197) = 1 *)
      enc_ins 7 2 2 4;             (* AND: r2 = 1 *)
      enc_ins 20 2 24 0;           (* JZ r2 -> 24 (not taken) *)
      enc_ins 22 1 0 0;            (* HALT ACCEPT *)
      enc_ins 22 0 0 0             (* HALT REJECT *)
    ].

  Example trace_alu_all_accept :
    vm_run_spec prog_alu_all [] (Int64.repr 40) = VM_ACCEPT.
  Proof. vm_compute. reflexivity. Qed.

  (* 3. All 6 memory opcodes (ops 14..19): LOAD8/32/64, STORE8/32/64 & mem_hi *)
  Local Definition env_mem_test : list byte :=
    [Byte.repr 1; Byte.repr 2; Byte.repr 3; Byte.repr 4;
     Byte.repr 5; Byte.repr 6; Byte.repr 7; Byte.repr 8;
     Byte.repr 9; Byte.repr 10; Byte.repr 11; Byte.repr 12;
     Byte.repr 13; Byte.repr 14; Byte.repr 15; Byte.repr 16].

  Local Definition prog_mem_all : list byte :=
    mk_prog [
      enc_const 0 0 0 0;           (* r0 = 0 (env base) *)
      enc_const 1 0 0 16;          (* r1 = 16 (scratch base == ro_end) *)
      enc_ins 14 2 0 0;            (* LOAD8  r2 = env[0] = 1 *)
      enc_ins 15 3 0 4;            (* LOAD32 r3 = le32(env[4..8)) *)
      enc_ins 16 4 0 8;            (* LOAD64 r4 = le64(env[8..16)) *)
      enc_ins 17 2 1 0;            (* STORE8  mem[16] = r2 *)
      enc_ins 18 3 1 4;            (* STORE32 mem[20..24) = r3 *)
      enc_ins 19 4 1 8;            (* STORE64 mem[24..32) = r4; mem_hi = 32 *)
      enc_ins 14 5 1 0;            (* LOAD8  r5 = mem[16] *)
      enc_ins 15 6 1 4;            (* LOAD32 r6 = mem[20..24) *)
      enc_ins 16 7 1 8;            (* LOAD64 r7 = mem[24..32) *)
      enc_ins 12 8 2 5;            (* EQ r8 = (r2 == r5) *)
      enc_ins 12 9 3 6;            (* EQ r9 = (r3 == r6) *)
      enc_ins 12 10 4 7;           (* EQ r10 = (r4 == r7) *)
      enc_ins 7 8 8 9;
      enc_ins 7 8 8 10;
      enc_ins 20 8 18 0;           (* JZ r8 -> reject *)
      enc_ins 22 1 0 0;            (* HALT ACCEPT *)
      enc_ins 22 0 0 0             (* HALT REJECT *)
    ].

  Example trace_mem_all_accept :
    let r := run_det prog_mem_all env_mem_test 30 in
    r.(vr_status) = VM_ACCEPT /\ r.(vr_trap) = TRAP_NONE /\
    r.(vr_mem_hi) = 32 /\ r.(vr_fuel_used) = 18.
  Proof. vm_compute. repeat split; reflexivity. Qed.

  (* 4. Loop with JZ (op 20) + JMP (op 21): sum 1 + 2 + 3 + 4 = 10 *)
  Local Definition prog_loop_sum : list byte :=
    mk_prog [
      enc_const 0 0 0 4;           (* pc 0: r0 = 4 (counter) *)
      enc_const 1 0 0 0;           (* pc 1: r1 = 0 (acc) *)
      enc_const 2 0 0 1;           (* pc 2: r2 = 1 *)
      enc_ins 20 0 7 0;            (* pc 3: JZ r0 -> pc 7 *)
      enc_ins 2 1 1 0;             (* pc 4: r1 += r0 *)
      enc_ins 3 0 0 2;             (* pc 5: r0 -= 1 *)
      enc_ins 21 0 3 0;            (* pc 6: JMP pc 3 *)
      enc_const 3 0 0 10;          (* pc 7: r3 = 10 *)
      enc_ins 12 4 1 3;            (* pc 8: r4 = (r1 == 10) *)
      enc_ins 20 4 11 0;           (* pc 9: JZ r4 -> pc 11 *)
      enc_ins 22 1 0 0;            (* pc 10: HALT ACCEPT *)
      enc_ins 22 0 0 0             (* pc 11: HALT REJECT *)
    ].

  Example trace_loop_sum_accept :
    vm_run_spec prog_loop_sum [] (Int64.repr 50) = VM_ACCEPT.
  Proof. vm_compute. reflexivity. Qed.

  (* 5. All 6 trap classes + VM_OOF + oversized ro_end *)
  Example trace_trap_pc :
    let r := run_det (enc_ins 21 0 5 0) [] 5 in
    r.(vr_status) = VM_TRAP /\ r.(vr_trap) = TRAP_PC /\ r.(vr_pc) = 5 /\ r.(vr_fuel_used) = 1.
  Proof. vm_compute. repeat split; reflexivity. Qed.

  Example trace_trap_bad_op :
    let r := run_det (enc_ins 23 0 0 0) [] 5 in
    r.(vr_status) = VM_TRAP /\ r.(vr_trap) = TRAP_BAD_OP /\ r.(vr_fuel_used) = 1.
  Proof. vm_compute. repeat split; reflexivity. Qed.

  Example trace_trap_bad_field_const :
    let r := run_det (enc_ins 0 128 0 0) [] 5 in
    r.(vr_status) = VM_TRAP /\ r.(vr_trap) = TRAP_BAD_FIELD.
  Proof. vm_compute. split; reflexivity. Qed.

  Example trace_trap_bad_field_halt :
    let r := run_det (enc_ins 22 3 0 0) [] 5 in
    r.(vr_status) = VM_TRAP /\ r.(vr_trap) = TRAP_BAD_FIELD.
  Proof. vm_compute. split; reflexivity. Qed.

  Example trace_trap_mem_oob :
    let p := mk_prog [
      enc_const 0 0 0 0;
      enc_const 0 1 1 128;         (* r0 = 0x00800000 = VM_MEM_BYTES *)
      enc_ins 14 1 0 0             (* LOAD8 at VM_MEM_BYTES -> OOB *)
    ] in
    let r := run_det p [] 10 in
    r.(vr_status) = VM_TRAP /\ r.(vr_trap) = TRAP_MEM_OOB.
  Proof. vm_compute. split; reflexivity. Qed.

  Example trace_trap_ro_write :
    let p := mk_prog [
      enc_const 0 0 0 0;
      enc_ins 17 0 0 15            (* STORE8 at 15 < ro_end=16 *)
    ] in
    let r := run_det p env_mem_test 10 in
    r.(vr_status) = VM_TRAP /\ r.(vr_trap) = TRAP_RO_WRITE.
  Proof. vm_compute. split; reflexivity. Qed.

  Example trace_trap_div_zero :
    let r1 := run_det (enc_ins 5 0 0 1) [] 5 in
    let r2 := run_det (enc_ins 6 0 0 1) [] 5 in
    r1.(vr_status) = VM_TRAP /\ r1.(vr_trap) = TRAP_DIV_ZERO /\
    r2.(vr_status) = VM_TRAP /\ r2.(vr_trap) = TRAP_DIV_ZERO.
  Proof. vm_compute. repeat split; reflexivity. Qed.

  Example trace_vm_oof :
    let r := run_det (enc_ins 21 0 0 0) [] 5 in
    r.(vr_status) = VM_OOF /\ r.(vr_trap) = TRAP_NONE /\ r.(vr_fuel_used) = 5.
  Proof. vm_compute. repeat split; reflexivity. Qed.

  Example trace_oversized_ro_end :
    let r := vm_run_detailed (nth_byte []) 0 (fun _ => Byte.zero) (MAX_CHK_ENV + 1) 10 0 in
    r.(vr_status) = VM_TRAP /\ r.(vr_trap) = TRAP_MEM_OOB /\ r.(vr_fuel_used) = 0.
  Proof. vm_compute. repeat split; reflexivity. Qed.

End ConcreteTraces.

