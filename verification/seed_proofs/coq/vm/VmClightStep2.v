(* ========================================================================== *)
(* Wrela Stage 4 PR-51 Shard 3: Single-Step Clight Refinement (Part 2)        *)
(*                                                                            *)
(* Completes single-iteration refinement of f_vm_run's `for (;;)` loop:       *)
(*   - Opcodes 14..19: LOAD8/32/64, STORE8/32/64, OOB, RO-prefix, mem_hi      *)
(*   - Opcodes 20..22: JZ, JMP, HALT                                          *)
(*   - Full `step_loop_body_correct` matching `vm_step_detailed` 1-to-1       *)
(* ========================================================================== *)

From Coq Require Import Bool List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory
                             Globalenvs Events Smallstep Ctypes Cop Clight Clightdefs.
Require Import VmSpec vm_clight VmClightMem VmClightHelpers VmClightStep.

Open Scope Z_scope.

(* -------------------------------------------------------------------------- *)
(* 1. Small arithmetic / memory helpers for MEM & fetch                       *)
(* -------------------------------------------------------------------------- *)

Lemma zero_ext_8_i64 : forall v : int64,
  Int.zero_ext 8 (Int.repr (Int64.unsigned v)) =
  Int.repr (Byte.unsigned (Byte.repr (Int64.unsigned v))).
Proof.
  intros v.
  rewrite zero_ext_8_and255.
  f_equal. f_equal. apply Byte.eqm_samerepr.
  rewrite Int.unsigned_repr_eq.
  unfold Byte.eqm, Zbits.eqmod.
  change Int.modulus with (16777216 * 256).
  change Byte.modulus with 256.
  exists (- ((Int64.unsigned v / (16777216 * 256)) * 16777216)).
  pose proof (Z.div_mod (Int64.unsigned v) (16777216 * 256) ltac:(lia)). lia.
Qed.

Lemma byte_array_rw_ext : forall m b ofs len f1 f2,
  (forall i, 0 <= i < len -> f1 i = f2 i) ->
  byte_array_rw m b ofs len f1 ->
  byte_array_rw m b ofs len f2.
Proof.
  intros m b ofs len f1 f2 Hext (Ho & Hmax & Hvb & Hperm & Hld).
  refine (conj Ho (conj Hmax (conj Hvb (conj Hperm _)))).
  intros i Hi. rewrite <- Hext by exact Hi. apply Hld. exact Hi.
Qed.

Lemma mem_upd4_low32 : forall mem ea v i,
  mem_upd4 mem ea (Int.unsigned (Int.repr v)) i = mem_upd4 mem ea v i.
Proof.
  intros mem ea v i. unfold mem_upd4.
  repeat match goal with |- context [Z.eqb i ?x] => destruct (Z.eqb_spec i x) end;
  try apply le_byte_of_Z_low32; try lia; reflexivity.
Qed.

Lemma eval_mem_ea_ptr : forall b_regs le m b_mem o_mem ea,
  le!_mem = Some (Vptr b_mem (Ptrofs.repr o_mem)) ->
  le!_ea = Some (Vint (Int.repr ea)) ->
  0 <= o_mem -> 0 <= ea <= VM_MEM_BYTES -> o_mem + VM_MEM_BYTES <= Ptrofs.max_unsigned ->
  eval_expr ge (vm_run_env b_regs) le m
    (Ebinop Oadd (Etempvar _mem (tptr tuchar)) (Etempvar _ea tuint) (tptr tuchar))
    (Vptr b_mem (Ptrofs.repr (o_mem + ea))).
Proof.
  intros b_regs le m b_mem o_mem ea Lmem Lea Ho Hea Hmax.
  eapply eval_Ebinop; [apply eval_Etempvar; exact Lmem | apply eval_Etempvar; exact Lea |].
  simpl. unfold Cop.sem_add, Cop.sem_add_ptr_int. simpl.
  rewrite ptrofs_of_intu_repr by (unfold VM_MEM_BYTES in *; change Int.max_unsigned with 4294967295; lia).
  rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  rewrite ptrofs_add_repr by lia. reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)
(* 2. Opcodes 14..19: LOAD8/32/64, STORE8/32/64, OOB, RO-prefix, mem_hi       *)
(* -------------------------------------------------------------------------- *)

Lemma step_op_mem_correct : forall L st fl1 used1 op dst a b le m,
  VmLayoutValid L ->
  vm_mem_inv L st m ->
  0 <= st.(vs_pc) < L.(vl_ni) ->
  0 <= fl1 -> 0 <= used1 -> fl1 + used1 <= Int64.max_unsigned ->
  14 <= op <= 19 -> 0 <= dst < 256 -> 0 <= a < 256 -> 0 <= b < 256 ->
  le_fetched_inv L st.(vs_pc) fl1 used1 op dst a b le ->
  let w := mem_op_width op in
  if orb (Z.geb dst 16) (Z.geb a 16) then
    exists m_end,
      exec_stmt_ret ge f_vm_run (vm_run_env L.(vl_regs)) s_op_mem le m
        (Vint (Int.repr (vm_status_to_Z VM_TRAP))) m_end /\
      vm_halt_post L
        {| vr_status := VM_TRAP; vr_trap := TRAP_BAD_FIELD;
           vr_pc := st.(vs_pc); vr_fuel_used := used1;
           vr_mem := st.(vs_mem); vr_mem_hi := st.(vs_mem_hi) |} m m_end
  else
    let base := Int64.unsigned (st.(vs_regs) a) in
    if Z.gtb base (VM_MEM_BYTES - w - b) then
      exists m_end,
        exec_stmt_ret ge f_vm_run (vm_run_env L.(vl_regs)) s_op_mem le m
          (Vint (Int.repr (vm_status_to_Z VM_TRAP))) m_end /\
        vm_halt_post L
          {| vr_status := VM_TRAP; vr_trap := TRAP_MEM_OOB;
             vr_pc := st.(vs_pc); vr_fuel_used := used1;
             vr_mem := st.(vs_mem); vr_mem_hi := st.(vs_mem_hi) |} m m_end
    else
      let ea := base + b in
      if andb (Z.geb op 17) (Z.ltb ea st.(vs_ro_end)) then
        exists m_end,
          exec_stmt_ret ge f_vm_run (vm_run_env L.(vl_regs)) s_op_mem le m
            (Vint (Int.repr (vm_status_to_Z VM_TRAP))) m_end /\
          vm_halt_post L
            {| vr_status := VM_TRAP; vr_trap := TRAP_RO_WRITE;
               vr_pc := st.(vs_pc); vr_fuel_used := used1;
               vr_mem := st.(vs_mem); vr_mem_hi := st.(vs_mem_hi) |} m m_end
      else
        let st' :=
          if Z.eqb op 14 then
            {| vs_regs := reg_upd st.(vs_regs) dst (Int64.repr (Byte.unsigned (st.(vs_mem) ea)));
               vs_mem := st.(vs_mem); vs_pc := st.(vs_pc) + 1;
               vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |}
          else if Z.eqb op 15 then
            {| vs_regs := reg_upd st.(vs_regs) dst (Int64.repr (le32_read st.(vs_mem) ea));
               vs_mem := st.(vs_mem); vs_pc := st.(vs_pc) + 1;
               vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |}
          else if Z.eqb op 16 then
            {| vs_regs := reg_upd st.(vs_regs) dst (Int64.repr (le64_read st.(vs_mem) ea));
               vs_mem := st.(vs_mem); vs_pc := st.(vs_pc) + 1;
               vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |}
          else
            let val := st.(vs_regs) dst in
            let mem' :=
              if Z.eqb op 17 then mem_upd1 st.(vs_mem) ea (Byte.repr (Int64.unsigned val))
              else if Z.eqb op 18 then mem_upd4 st.(vs_mem) ea (Int64.unsigned val)
              else mem_upd8 st.(vs_mem) ea (Int64.unsigned val) in
            {| vs_regs := st.(vs_regs); vs_mem := mem'; vs_pc := st.(vs_pc) + 1;
               vs_ro_end := st.(vs_ro_end); vs_mem_hi := Z.max st.(vs_mem_hi) (ea + w) |} in
        exists le' m',
          exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) s_op_mem le m le' m' /\
          vm_loop_inv L st' fl1 used1 le' m' /\
          Mem.unchanged_on (outside_vm_writes L) m m'.
Proof.
  intros L st fl1 used1 op dst a b le m Hval Hinv Hpc Hfl1 Hused1 Hsum Hop Hdst Ha Hb Hle.
  assert (Hni_max : L.(vl_ni) <= MAX_CHK_INSTRS) by (destruct Hval; lia).
  assert (Hro_max : 0 <= L.(vl_ro_end) <= MAX_CHK_ENV) by (destruct Hval; lia).
  pose proof Hle as (Hloop & Lop & Ldst & La & Lb & Limm).
  set (w := mem_op_width op).
  assert (Hw_val : (op = 14 \/ op = 17 -> w = 1) /\
                   (op = 15 \/ op = 18 -> w = 4) /\
                   (op = 16 \/ op = 19 -> w = 8)).
  { unfold w, mem_op_width.
    repeat split; intros [-> | ->]; reflexivity. }
  assert (Hw_r : w = 1 \/ w = 4 \/ w = 8).
  { assert (Hop_cases : op = 14 \/ op = 15 \/ op = 16 \/ op = 17 \/ op = 18 \/ op = 19) by lia.
    destruct Hw_val as (H1 & H4 & H8).
    destruct Hop_cases as [-> | [-> | [-> | [-> | [-> | ->]]]]]; auto. }
  (* Step 1: compute _w = w *)
  set (b1417 := orb (Z.eqb op 14) (Z.eqb op 17)).
  set (b1518 := orb (Z.eqb op 15) (Z.eqb op 18)).
  set (le_w0 :=
    if b1417 then
      PTree.set _t'18 (Vint (Int.repr 1)) (PTree.set _t'17 (Val.of_bool true) le)
    else if b1518 then
      PTree.set _t'18 (Vint (Int.repr 4))
        (PTree.set _t'18 (Vint (Int.repr 4))
          (PTree.set _t'19 (Val.of_bool true) (PTree.set _t'17 (Val.of_bool false) le)))
    else
      PTree.set _t'18 (Vint (Int.repr 8))
        (PTree.set _t'18 (Vint (Int.repr 8))
          (PTree.set _t'19 (Val.of_bool false) (PTree.set _t'17 (Val.of_bool false) le)))).
  set (le_w := PTree.set _w (Vint (Int.repr w)) le_w0).
  assert (Hle_w : le_fetched_inv L st.(vs_pc) fl1 used1 op dst a b le_w).
  { subst le_w le_w0.
    apply le_fetched_inv_set_scratch; try discriminate.
    destruct b1417; [| destruct b1518];
    repeat (apply le_fetched_inv_set_scratch; try discriminate); exact Hle. }
  assert (Hle_w_w : le_w!_w = Some (Vint (Int.repr w)))
    by (subst le_w; rewrite PTree.gss; reflexivity).
  assert (Hstep_w : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) (seq_l s_op_mem) le m le_w m).
  { unfold s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
    eapply exec_seq with (le1 := le_w0).
    - eapply exec_seq.
      + apply exec_short_or2; try reflexivity.
        * apply eval_u8_eq; [exact Lop | lia | change Int.max_unsigned with 4294967295; lia].
        * apply eval_u8_eq; [exact Lop | lia | change Int.max_unsigned with 4294967295; lia].
      + change (orb (op =? 14) (op =? 17)) with b1417.
        destruct b1417 eqn:Hb14.
        * eapply exec_ifthenelse_true; [apply eval_Etempvar; rewrite PTree.gss; reflexivity | apply bool_val_of_bool |].
          unfold le_w0. apply exec_set.
          eapply eval_Ecast; [apply eval_Econst_int | c_eval; reflexivity].
        * eapply exec_ifthenelse_false; [apply eval_Etempvar; rewrite PTree.gss; reflexivity | apply bool_val_of_bool |].
          eapply exec_seq.
          -- apply exec_short_or2; try reflexivity.
             ++ apply eval_u8_eq; [rewrite PTree.gso by discriminate; exact Lop | lia | change Int.max_unsigned with 4294967295; lia].
             ++ apply eval_u8_eq; [rewrite PTree.gso by discriminate; exact Lop | lia | change Int.max_unsigned with 4294967295; lia].
          -- change (orb (op =? 15) (op =? 18)) with b1518.
             destruct b1518 eqn:Hb15.
             ++ eapply exec_ifthenelse_true; [apply eval_Etempvar; rewrite PTree.gss; reflexivity | apply bool_val_of_bool |].
                unfold le_w0.
                eapply exec_seq;
                  [apply exec_set; eapply eval_Ecast; [apply eval_Econst_int | c_eval; reflexivity]
                  | apply exec_set; eapply eval_Ecast; [apply eval_Etempvar; rewrite PTree.gss; reflexivity | c_eval; reflexivity]].
             ++ eapply exec_ifthenelse_false; [apply eval_Etempvar; rewrite PTree.gss; reflexivity | apply bool_val_of_bool |].
                unfold le_w0.
                eapply exec_seq;
                  [apply exec_set; eapply eval_Ecast; [apply eval_Econst_int | c_eval; reflexivity]
                  | apply exec_set; eapply eval_Ecast; [apply eval_Etempvar; rewrite PTree.gss; reflexivity | c_eval; reflexivity]].
    - subst le_w. apply exec_set. apply eval_Etempvar.
      unfold le_w0, w, mem_op_width.
      change (orb (op =? 14) (op =? 17)) with b1417.
      change (orb (op =? 15) (op =? 18)) with b1518.
      destruct b1417; [rewrite PTree.gss; reflexivity |].
      destruct b1518; rewrite PTree.gss; reflexivity. }
  (* Step 2: check dst >= 16 || a >= 16 *)
  set (cond_f := orb (Z.geb dst 16) (Z.geb a 16)).
  set (le_f := PTree.set _t'21 (Val.of_bool cond_f) le_w).
  assert (Hle_f : le_fetched_inv L st.(vs_pc) fl1 used1 op dst a b le_f)
    by (apply le_fetched_inv_set_scratch; try discriminate; exact Hle_w).
  assert (Hle_f_w : le_f!_w = Some (Vint (Int.repr w)))
    by (subst le_f; rewrite PTree.gso by discriminate; exact Hle_w_w).
  assert (Hle_f_t21 : le_f!_t'21 = Some (Val.of_bool cond_f))
    by (subst le_f; rewrite PTree.gss; reflexivity).
  assert (Hstep_f : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs))
                      (seq_l (seq_l (seq_r s_op_mem))) le_w m le_f m).
  { pose proof Hle_w as (_ & _ & Ldst_w & La_w & _ & _).
    unfold s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
    apply exec_short_or2; try reflexivity.
    - apply eval_u8_ge; [exact Ldst_w | exact Hdst | change Int.max_unsigned with 4294967295; lia].
    - apply eval_u8_ge; [exact La_w | exact Ha | change Int.max_unsigned with 4294967295; lia]. }
  change (orb (dst >=? 16) (a >=? 16)) with cond_f.
  destruct cond_f eqn:Hcond_f.
  - (* TRAP_BAD_FIELD *)
    destruct Hle_f as (Hloop_f & _).
    destruct (exec_vm_ret_return L st m le_f _t'20
                (Econst_int (Int.repr 3) tint) (Econst_int (Int.repr 3) tint)
                (Etempvar _pc tuint) (Etempvar _used tulong)
                VM_TRAP TRAP_BAD_FIELD st.(vs_pc) used1
                Hval Hinv (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop_f))))))
                ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                ltac:(unfold MAX_CHK_INSTRS in *; change Int.max_unsigned with 4294967295; lia)
                ltac:(lia)
                (eval_vm_ret_args_std L _ _ _ _ _ 3 3 Hloop_f))
      as [m_end [Hret Hpost]].
    exists m_end. split; [| exact Hpost].
    change s_op_mem with
      (Ssequence (seq_l s_op_mem)
        (Ssequence (Ssequence (seq_l (seq_l (seq_r s_op_mem))) (seq_r (seq_l (seq_r s_op_mem))))
                   (seq_r (seq_r s_op_mem)))).
    eapply exec_seq_ret2; [exact Hstep_w |].
    eapply exec_seq_ret1.
    eapply exec_seq_ret2; [exact Hstep_f |].
    unfold s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
    eapply exec_ifthenelse_ret_true; [apply eval_Etempvar; exact Hle_f_t21 | apply bool_val_of_bool | exact Hret].
  - (* Valid dst, a < 16; Step 3: bounds check regs[a] > VM_MEM_BYTES - w - b *)
    assert (Hda : 0 <= dst < 16 /\ 0 <= a < 16).
    { unfold cond_f in Hcond_f. rewrite orb_false_iff in Hcond_f. destruct Hcond_f as [Hd Ha'].
      destruct (Z.geb_spec dst 16); [discriminate |].
      destruct (Z.geb_spec a 16); [discriminate | lia]. }
    destruct Hda as [Hdst16 Ha16].
    assert (Hstep_f_all : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs))
                            (seq_l (seq_r s_op_mem)) le_w m le_f m).
    { change (seq_l (seq_r s_op_mem)) with (Ssequence (seq_l (seq_l (seq_r s_op_mem))) (seq_r (seq_l (seq_r s_op_mem)))).
      eapply exec_seq; [exact Hstep_f |].
      unfold s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      eapply exec_ifthenelse_false; [apply eval_Etempvar; exact Hle_f_t21 | apply bool_val_of_bool | apply exec_skip]. }
    set (base_v := st.(vs_regs) a).
    set (base := Int64.unsigned base_v).
    set (le_oob := PTree.set _t'41 (Vlong base_v) le_f).
    assert (Hle_oob : le_fetched_inv L st.(vs_pc) fl1 used1 op dst a b le_oob)
      by (apply le_fetched_inv_set_scratch; try discriminate; exact Hle_f).
    assert (Hle_oob_w : le_oob!_w = Some (Vint (Int.repr w)))
      by (subst le_oob; rewrite PTree.gso by discriminate; exact Hle_f_w).
    assert (Hstep_t41 : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs))
                          (seq_l (seq_l (seq_r (seq_r s_op_mem)))) le_f m le_oob m).
    { pose proof Hinv as (_&_&_&Hregs&_&_).
      pose proof Hle_f as (_&_&_&La_f&_&_).
      unfold s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      apply exec_set. eapply eval_regs_load; [left; reflexivity | exact Hregs | exact La_f | exact Ha16]. }
    assert (Hlim_r : 0 <= VM_MEM_BYTES - w - b <= Int.max_unsigned)
      by (unfold VM_MEM_BYTES; change Int.max_unsigned with 4294967295; lia).
    assert (Hoob_eval :
      eval_expr ge (vm_run_env L.(vl_regs)) le_oob m
        (Ebinop Ogt (Etempvar _t'41 tulong)
          (Ecast (Ebinop Osub (Ebinop Osub (Econst_int (Int.repr 8388608) tint) (Etempvar _w tuint) tuint)
                              (Ecast (Etempvar _b tuchar) tuint) tuint) tulong) tint)
        (Val.of_bool (Z.gtb base (VM_MEM_BYTES - w - b)))).
    { pose proof Hle_oob as (_&_&_&_&Lb_o&_).
      eapply eval_Ebinop; [apply eval_Etempvar; subst le_oob; rewrite PTree.gss; reflexivity | |].
      - eapply eval_Ecast.
        + eapply eval_Ebinop.
          * eapply eval_Ebinop; [apply eval_Econst_int | apply eval_Etempvar; exact Hle_oob_w | c_eval; rewrite int_sub_repr; reflexivity].
          * eapply eval_Ecast; [apply eval_Etempvar; exact Lb_o | c_eval; reflexivity].
          * c_eval. rewrite int_sub_repr. reflexivity.
        + c_eval.
          rewrite Int.unsigned_repr by (unfold VM_MEM_BYTES in *; lia). reflexivity.
      - c_eval.
        unfold Int64.ltu, base.
        rewrite (Int64.unsigned_repr (8388608 - w - b)) by
          (unfold VM_MEM_BYTES in *; change Int64.max_unsigned with 18446744073709551615; lia).
        change 8388608 with VM_MEM_BYTES.
        destruct (zlt (VM_MEM_BYTES - w - b) (Int64.unsigned base_v));
        destruct (Z.gtb_spec (Int64.unsigned base_v) (VM_MEM_BYTES - w - b)); try lia; reflexivity. }
    cbn zeta.
    change (mem_op_width op) with w.
    change (Int64.unsigned (vs_regs st a)) with base.
    destruct (Z.gtb base (VM_MEM_BYTES - w - b)) eqn:Hoob.
    + (* TRAP_MEM_OOB *)
      destruct Hle_oob as (Hloop_o & _).
      destruct (exec_vm_ret_return L st m le_oob _t'22
                  (Econst_int (Int.repr 3) tint) (Econst_int (Int.repr 4) tint)
                  (Etempvar _pc tuint) (Etempvar _used tulong)
                  VM_TRAP TRAP_MEM_OOB st.(vs_pc) used1
                  Hval Hinv (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop_o))))))
                  ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                  ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                  ltac:(unfold MAX_CHK_INSTRS in *; change Int.max_unsigned with 4294967295; lia)
                  ltac:(lia)
                  (eval_vm_ret_args_std L _ _ _ _ _ 3 4 Hloop_o))
        as [m_end [Hret Hpost]].
      exists m_end. split; [| exact Hpost].
      change s_op_mem with
        (Ssequence (seq_l s_op_mem)
          (Ssequence (seq_l (seq_r s_op_mem))
            (Ssequence (Ssequence (seq_l (seq_l (seq_r (seq_r s_op_mem))))
                                  (seq_r (seq_l (seq_r (seq_r s_op_mem)))))
                       (seq_r (seq_r (seq_r s_op_mem)))))).
      eapply exec_seq_ret2; [exact Hstep_w |].
      eapply exec_seq_ret2; [exact Hstep_f_all |].
      eapply exec_seq_ret1.
      eapply exec_seq_ret2; [exact Hstep_t41 |].
      unfold s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      eapply exec_ifthenelse_ret_true; [exact Hoob_eval | apply bool_val_of_bool | exact Hret].
    + (* In bounds: compute ea = base + b; check RO prefix *)
      assert (Hbase_le : 0 <= base <= VM_MEM_BYTES - w - b).
      { pose proof (Int64.unsigned_range base_v).
        destruct (Z.gtb_spec base (VM_MEM_BYTES - w - b)); [discriminate | unfold base in *; lia]. }
      set (ea := base + b).
      assert (Hea_r : 0 <= ea /\ ea + w <= VM_MEM_BYTES) by (unfold ea, VM_MEM_BYTES in *; lia).
      assert (Hstep_oob_all : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs))
                                (seq_l (seq_r (seq_r s_op_mem))) le_f m le_oob m).
      { change (seq_l (seq_r (seq_r s_op_mem))) with
          (Ssequence (seq_l (seq_l (seq_r (seq_r s_op_mem)))) (seq_r (seq_l (seq_r (seq_r s_op_mem))))).
        eapply exec_seq; [exact Hstep_t41 |].
        unfold s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
        eapply exec_ifthenelse_false; [exact Hoob_eval | apply bool_val_of_bool | apply exec_skip]. }
      set (le_t40 := PTree.set _t'40 (Vlong base_v) le_oob).
      set (le_ea  := PTree.set _ea (Vint (Int.repr ea)) le_t40).
      assert (Hle_ea : le_fetched_inv L st.(vs_pc) fl1 used1 op dst a b le_ea)
        by (do 2 (apply le_fetched_inv_set_scratch; try discriminate); exact Hle_oob).
      assert (Hle_ea_ea : le_ea!_ea = Some (Vint (Int.repr ea)))
        by (subst le_ea; rewrite PTree.gss; reflexivity).
      assert (Hle_ea_w : le_ea!_w = Some (Vint (Int.repr w)))
        by (subst le_ea le_t40; rewrite !PTree.gso by discriminate; exact Hle_oob_w).
      assert (Hstep_ea : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs))
                           (seq_l (seq_r (seq_r (seq_r s_op_mem)))) le_oob m le_ea m).
      { pose proof Hinv as (_&_&_&Hregs&_&_).
        pose proof Hle_oob as (_&_&_&La_o&Lb_o&_).
        unfold s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
        eapply exec_seq.
        - apply exec_set. eapply eval_regs_load; [left; reflexivity | exact Hregs | exact La_o | exact Ha16].
        - subst le_ea. apply exec_set.
          eapply eval_Ebinop.
          + eapply eval_Ecast; [apply eval_Etempvar; subst le_t40; rewrite PTree.gss; reflexivity | c_eval; reflexivity].
          + eapply eval_Ecast; [apply eval_Etempvar; subst le_t40; rewrite PTree.gso by discriminate; exact Lb_o | c_eval; reflexivity].
          + c_eval. rewrite int_add_repr. reflexivity. }
      (* Step 4: RO-prefix check: op >= 17 && ea < ro_end *)
      set (cond_ro := andb (Z.geb op 17) (Z.ltb ea st.(vs_ro_end))).
      set (le_ro := PTree.set _t'24 (Val.of_bool cond_ro) le_ea).
      assert (Hle_ro : le_fetched_inv L st.(vs_pc) fl1 used1 op dst a b le_ro)
        by (apply le_fetched_inv_set_scratch; try discriminate; exact Hle_ea).
      assert (Hle_ro_ea : le_ro!_ea = Some (Vint (Int.repr ea)))
        by (subst le_ro; rewrite PTree.gso by discriminate; exact Hle_ea_ea).
      assert (Hle_ro_w : le_ro!_w = Some (Vint (Int.repr w)))
        by (subst le_ro; rewrite PTree.gso by discriminate; exact Hle_ea_w).
      assert (Hle_ro_t24 : le_ro!_t'24 = Some (Val.of_bool cond_ro))
        by (subst le_ro; rewrite PTree.gss; reflexivity).
      assert (Hstep_ro_c : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs))
                             (seq_l (seq_l (seq_r (seq_r (seq_r (seq_r s_op_mem)))))) le_ea m le_ro m).
      { pose proof Hinv as (Hroe & _).
        pose proof Hle_ea as ((_&_&_&Lro_e&_&_&_&_&_) & Lop_e & _).
        unfold s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
        apply exec_short_and2; try reflexivity.
        - apply eval_u8_ge; [exact Lop_e | lia | change Int.max_unsigned with 4294967295; lia].
        - eapply eval_Ebinop; [apply eval_Etempvar; exact Hle_ea_ea | apply eval_Etempvar; exact Lro_e |].
          c_eval. rewrite Hroe.
          rewrite int_ltu_repr by (unfold VM_MEM_BYTES, MAX_CHK_ENV in *; change Int.max_unsigned with 4294967295; lia).
          reflexivity. }
      cbn zeta.
      change (base + b) with ea.
      change (andb (op >=? 17) (ea <? vs_ro_end st)) with cond_ro.
      destruct cond_ro eqn:Hcond_ro.
      * (* TRAP_RO_WRITE *)
        destruct Hle_ro as (Hloop_r & _).
        destruct (exec_vm_ret_return L st m le_ro _t'23
                    (Econst_int (Int.repr 3) tint) (Econst_int (Int.repr 5) tint)
                    (Etempvar _pc tuint) (Etempvar _used tulong)
                    VM_TRAP TRAP_RO_WRITE st.(vs_pc) used1
                    Hval Hinv (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop_r))))))
                    ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                    ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                    ltac:(unfold MAX_CHK_INSTRS in *; change Int.max_unsigned with 4294967295; lia)
                    ltac:(lia)
                    (eval_vm_ret_args_std L _ _ _ _ _ 3 5 Hloop_r))
          as [m_end [Hret Hpost]].
        exists m_end. split; [| exact Hpost].
        change s_op_mem with
          (Ssequence (seq_l s_op_mem)
            (Ssequence (seq_l (seq_r s_op_mem))
              (Ssequence (seq_l (seq_r (seq_r s_op_mem)))
                (Ssequence (seq_l (seq_r (seq_r (seq_r s_op_mem))))
                  (Ssequence (Ssequence (seq_l (seq_l (seq_r (seq_r (seq_r (seq_r s_op_mem))))))
                                        (seq_r (seq_l (seq_r (seq_r (seq_r (seq_r s_op_mem)))))))
                             (seq_r (seq_r (seq_r (seq_r (seq_r s_op_mem)))))))))).
        eapply exec_seq_ret2; [exact Hstep_w |].
        eapply exec_seq_ret2; [exact Hstep_f_all |].
        eapply exec_seq_ret2; [exact Hstep_oob_all |].
        eapply exec_seq_ret2; [exact Hstep_ea |].
        eapply exec_seq_ret1.
        eapply exec_seq_ret2; [exact Hstep_ro_c |].
        unfold s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
        eapply exec_ifthenelse_ret_true; [apply eval_Etempvar; exact Hle_ro_t24 | apply bool_val_of_bool | exact Hret].
      * (* Valid LOAD or STORE! *)
        assert (Hstep_ro_all : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs))
                                 (seq_l (seq_r (seq_r (seq_r (seq_r s_op_mem))))) le_ea m le_ro m).
        { change (seq_l (seq_r (seq_r (seq_r (seq_r s_op_mem))))) with
            (Ssequence (seq_l (seq_l (seq_r (seq_r (seq_r (seq_r s_op_mem))))))
                       (seq_r (seq_l (seq_r (seq_r (seq_r (seq_r s_op_mem))))))).
          eapply exec_seq; [exact Hstep_ro_c |].
          unfold s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
          eapply exec_ifthenelse_false; [apply eval_Etempvar; exact Hle_ro_t24 | apply bool_val_of_bool | apply exec_skip]. }
        set (s_mem_body := seq_l (seq_r (seq_r (seq_r (seq_r (seq_r s_op_mem)))))).
        set (s_mem_pc   := seq_r (seq_r (seq_r (seq_r (seq_r (seq_r s_op_mem)))))).
        assert (Hmem_eq : s_op_mem =
          Ssequence (seq_l s_op_mem)
            (Ssequence (seq_l (seq_r s_op_mem))
              (Ssequence (seq_l (seq_r (seq_r s_op_mem)))
                (Ssequence (seq_l (seq_r (seq_r (seq_r s_op_mem))))
                  (Ssequence (seq_l (seq_r (seq_r (seq_r (seq_r s_op_mem)))))
                    (Ssequence s_mem_body s_mem_pc)))))).
        { reflexivity. }
        pose proof Hle_ro as (Hloop_ro & Lop_ro & Ldst_ro & _ & _ & _).
        pose proof Hloop_ro as (_&_&Lmem_ro&_&Lhi_ro&_&_&_&_).
        pose proof Hinv as (Hroe & Hcode_m & Hmem_m & Hregs_m & Hhi_m & Hout_m).
        pose proof Hmem_m as (Homem0 & Homem_max & _ & _ & Hmem_ld).
        assert (Hfinish_mem : forall st_mid le_after m',
          st_mid.(vs_pc) = st.(vs_pc) ->
          exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) s_mem_body le_ro m le_after m' ->
          le_loop_inv L st.(vs_pc) fl1 used1 le_after ->
          vm_mem_inv L st_mid m' ->
          Mem.unchanged_on (outside_vm_writes L) m m' ->
          exists le' m'',
            exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) s_op_mem le m le' m'' /\
            vm_loop_inv L {| vs_regs := st_mid.(vs_regs); vs_mem := st_mid.(vs_mem);
                             vs_pc := st.(vs_pc) + 1; vs_ro_end := st_mid.(vs_ro_end);
                             vs_mem_hi := st_mid.(vs_mem_hi) |} fl1 used1 le' m'' /\
            Mem.unchanged_on (outside_vm_writes L) m m'').
        { intros st_mid le_after m' Hpc_eq Hbody Hloop_a Hinv_a Hunc_a.
          exists (PTree.set _pc (Vint (Int.repr (st.(vs_pc) + 1))) le_after), m'.
          refine (conj _ (conj _ Hunc_a)).
          - rewrite Hmem_eq.
            eapply exec_seq; [exact Hstep_w |].
            eapply exec_seq; [exact Hstep_f_all |].
            eapply exec_seq; [exact Hstep_oob_all |].
            eapply exec_seq; [exact Hstep_ea |].
            eapply exec_seq; [exact Hstep_ro_all |].
            eapply exec_seq; [exact Hbody |].
            unfold s_mem_pc, s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
            apply exec_set. eapply eval_Ebinop;
              [apply eval_Etempvar; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop_a))))))))
              | apply eval_Econst_int | c_eval; rewrite int_add_repr; reflexivity].
          - unfold vm_loop_inv; simpl.
            refine (conj _ (conj Hfl1 (conj Hused1 (conj Hsum (conj _ _))))).
            + unfold MAX_CHK_INSTRS in *. lia.
            + apply le_loop_inv_set_pc with (pc := st.(vs_pc)). exact Hloop_a.
            + destruct Hinv_a as (R1&R2&R3&R4&R5&R6). exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 R6))))). }
        assert (Hskip_op : forall k, 14 <= k <= 19 -> op <> k ->
          eval_expr ge (vm_run_env L.(vl_regs)) le_ro m
            (Ebinop Oeq (Etempvar _op tuchar) (Econst_int (Int.repr k) tuint) tint)
            (Val.of_bool false)).
        { intros k Hk Hne.
          replace false with (Z.eqb op k) by (exact (proj2 (Z.eqb_neq op k) Hne)).
          apply eval_u8_eq; [exact Lop_ro | lia | change Int.max_unsigned with 4294967295; lia]. }
        assert (Hhit_op : forall k, 14 <= k <= 19 -> op = k ->
          eval_expr ge (vm_run_env L.(vl_regs)) le_ro m
            (Ebinop Oeq (Etempvar _op tuchar) (Econst_int (Int.repr k) tuint) tint)
            (Val.of_bool true)).
        { intros k Hk Heq.
          replace true with (Z.eqb op k) by (exact (proj2 (Z.eqb_eq op k) Heq)).
          apply eval_u8_eq; [exact Lop_ro | lia | change Int.max_unsigned with 4294967295; lia]. }
        destruct (Z.eqb_spec op 14) as [-> | Hne14];
        [| destruct (Z.eqb_spec op 15) as [-> | Hne15];
        [| destruct (Z.eqb_spec op 16) as [-> | Hne16]]].
        -- (* op = 14: LOAD8 *)
           assert (Hw1 : w = 1) by (apply (proj1 Hw_val); left; reflexivity).
           set (bval := st.(vs_mem) ea).
           set (le1 := PTree.set _t'39 (Vint (Int.repr (Byte.unsigned bval))) le_ro).
           assert (Hle1_loop : le_loop_inv L st.(vs_pc) fl1 used1 le1)
             by (apply le_loop_inv_set_scratch; try discriminate; exact Hloop_ro).
           assert (Hle1_dst : le1!_dst = Some (Vint (Int.repr dst)))
             by (subst le1; rewrite PTree.gso by discriminate; exact Ldst_ro).
           destruct (exec_regs_store L st m le1 _dst tuchar dst
                       (Ecast (Etempvar _t'39 tuchar) tulong)
                       (Vlong (Int64.repr (Byte.unsigned bval))) (Int64.repr (Byte.unsigned bval))
                       Hval Hinv (or_introl eq_refl) Hle1_dst Hdst16
                       ltac:(eapply eval_Ecast; [apply eval_Etempvar; subst le1; rewrite PTree.gss; reflexivity | c_eval; rewrite Int.unsigned_repr by (pose proof (Byte.unsigned_range bval); change Byte.modulus with 256 in *; change Int.max_unsigned with 4294967295; lia); reflexivity])
                       ltac:(c_eval; reflexivity))
             as [m' [Hst_r [Hinv' Hunc']]].
           eapply Hfinish_mem with (st_mid := {| vs_regs := reg_upd st.(vs_regs) dst (Int64.repr (Byte.unsigned bval));
                                                 vs_mem := st.(vs_mem); vs_pc := st.(vs_pc);
                                                 vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |});
             [reflexivity | | exact Hle1_loop | exact Hinv' | exact Hunc'].
           unfold s_mem_body, s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
           eapply exec_ifthenelse_true; [apply Hhit_op; lia | apply bool_val_of_bool |].
           eapply exec_seq; [| exact Hst_r].
           subst le1. apply exec_set.
           eapply eval_Elvalue.
           ++ apply eval_Ederef. eapply eval_mem_ea_ptr; [exact Lmem_ro | exact Hle_ro_ea | lia | lia | lia].
           ++ eapply deref_loc_value; [reflexivity |].
              cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by lia.
              apply Hmem_ld. lia.
        -- (* op = 15: LOAD32 *)
           assert (Hw4 : w = 4) by (apply (proj1 (proj2 Hw_val)); left; reflexivity).
           destruct find_funct_le_rd32 as [b_rd32 [Hsym_rd32 Hfun_rd32]].
           set (v32 := le32_read st.(vs_mem) ea).
           assert (Hv32_r : 0 <= v32 < Int.modulus) by (unfold v32, le32_read; apply le32_dec_range).
           set (le1 := PTree.set _t'25 (Vint (Int.repr v32)) le_ro).
           assert (Hle1_loop : le_loop_inv L st.(vs_pc) fl1 used1 le1)
             by (apply le_loop_inv_set_scratch; try discriminate; exact Hloop_ro).
           assert (Hle1_dst : le1!_dst = Some (Vint (Int.repr dst)))
             by (subst le1; rewrite PTree.gso by discriminate; exact Ldst_ro).
           destruct (exec_regs_store L st m le1 _dst tuchar dst
                       (Ecast (Etempvar _t'25 tuint) tulong)
                       (Vlong (Int64.repr v32)) (Int64.repr v32)
                       Hval Hinv (or_introl eq_refl) Hle1_dst Hdst16
                       ltac:(eapply eval_Ecast; [apply eval_Etempvar; subst le1; rewrite PTree.gss; reflexivity | c_eval; rewrite Int.unsigned_repr by (change Int.modulus with 4294967296 in Hv32_r; change Int.max_unsigned with 4294967295; lia); reflexivity])
                       ltac:(c_eval; reflexivity))
             as [m' [Hst_r [Hinv' Hunc']]].
           eapply Hfinish_mem with (st_mid := {| vs_regs := reg_upd st.(vs_regs) dst (Int64.repr v32);
                                                 vs_mem := st.(vs_mem); vs_pc := st.(vs_pc);
                                                 vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |});
             [reflexivity | | exact Hle1_loop | exact Hinv' | exact Hunc'].
           unfold s_mem_body, s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
           eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
           eapply exec_ifthenelse_true; [apply Hhit_op; lia | apply bool_val_of_bool |].
           eapply exec_seq; [| exact Hst_r].
           change le1 with (set_opttemp (Some _t'25) (Vint (Int.repr v32)) le_ro).
           eapply exec_call_stmt with (fd := Internal f_le_rd32);
             [reflexivity | apply eval_vm_global_fun; [discriminate | exact Hsym_rd32 | reflexivity] | | exact Hfun_rd32 | reflexivity |].
           ++ econstructor; [eapply eval_mem_ea_ptr; [exact Lmem_ro | exact Hle_ro_ea | lia | lia | lia] | reflexivity | constructor].
           ++ eapply f_le_rd32_correct; try lia;
              try (rewrite Z.add_0_r; apply Hmem_ld; lia);
              rewrite <- Z.add_assoc; apply Hmem_ld; lia.
        -- (* op = 16: LOAD64 *)
           assert (Hw8 : w = 8) by (apply (proj2 (proj2 Hw_val)); left; reflexivity).
           destruct find_funct_le_rd64 as [b_rd64 [Hsym_rd64 Hfun_rd64]].
           set (v64 := le64_read st.(vs_mem) ea).
           set (le1 := PTree.set _t'26 (Vlong (Int64.repr v64)) le_ro).
           assert (Hle1_loop : le_loop_inv L st.(vs_pc) fl1 used1 le1)
             by (apply le_loop_inv_set_scratch; try discriminate; exact Hloop_ro).
           assert (Hle1_dst : le1!_dst = Some (Vint (Int.repr dst)))
             by (subst le1; rewrite PTree.gso by discriminate; exact Ldst_ro).
           destruct (exec_regs_store L st m le1 _dst tuchar dst
                       (Etempvar _t'26 tulong)
                       (Vlong (Int64.repr v64)) (Int64.repr v64)
                       Hval Hinv (or_introl eq_refl) Hle1_dst Hdst16
                       (eval_Etempvar _ _ _ _ _ _ _ (PTree.gss _ _ _)) ltac:(c_eval; reflexivity))
             as [m' [Hst_r [Hinv' Hunc']]].
           eapply Hfinish_mem with (st_mid := {| vs_regs := reg_upd st.(vs_regs) dst (Int64.repr v64);
                                                 vs_mem := st.(vs_mem); vs_pc := st.(vs_pc);
                                                 vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |});
             [reflexivity | | exact Hle1_loop | exact Hinv' | exact Hunc'].
           unfold s_mem_body, s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
           eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
           eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
           eapply exec_ifthenelse_true; [apply Hhit_op; lia | apply bool_val_of_bool |].
           eapply exec_seq; [| exact Hst_r].
           change le1 with (set_opttemp (Some _t'26) (Vlong (Int64.repr v64)) le_ro).
           eapply exec_call_stmt with (fd := Internal f_le_rd64);
             [reflexivity | apply eval_vm_global_fun; [discriminate | exact Hsym_rd64 | reflexivity] | | exact Hfun_rd64 | reflexivity |].
           ++ econstructor; [eapply eval_mem_ea_ptr; [exact Lmem_ro | exact Hle_ro_ea | lia | lia | lia] | reflexivity | constructor].
           ++ eapply f_le_rd64_correct; try lia;
              try (rewrite Z.add_0_r; apply Hmem_ld; lia);
              rewrite <- Z.add_assoc; apply Hmem_ld; lia.
        -- (* op in {17, 18, 19}: STORE8, STORE32, STORE64 + mem_hi update *)
           assert (Hop_st : op = 17 \/ op = 18 \/ op = 19) by lia.
           assert (Hea_ge_ro : L.(vl_ro_end) <= ea).
           { unfold cond_ro in Hcond_ro.
             assert (Hge17 : Z.geb op 17 = true) by (apply Z.geb_le; lia).
             rewrite Hge17 in Hcond_ro. simpl in Hcond_ro.
             apply Z.ltb_ge in Hcond_ro. rewrite <- Hroe. exact Hcond_ro. }
           set (val := st.(vs_regs) dst).
           set (mem' :=
             if Z.eqb op 17 then mem_upd1 st.(vs_mem) ea (Byte.repr (Int64.unsigned val))
             else if Z.eqb op 18 then mem_upd4 st.(vs_mem) ea (Int64.unsigned val)
             else mem_upd8 st.(vs_mem) ea (Int64.unsigned val)).
           (* Execute the store into mem', obtaining le_st, m1 *)
           assert (Hstore_step : exists le_st m1,
             exec_stmt ge f_vm_run (vm_run_env L.(vl_regs))
               (seq_l (if_e (if_e (if_e s_mem_body)))) le_ro m le_st m1 /\
             le_loop_inv L st.(vs_pc) fl1 used1 le_st /\
             le_st!_ea = Some (Vint (Int.repr ea)) /\
             le_st!_w = Some (Vint (Int.repr w)) /\
             vm_mem_inv L {| vs_regs := st.(vs_regs); vs_mem := mem'; vs_pc := st.(vs_pc);
                             vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} m1 /\
             Mem.unchanged_on (outside_vm_writes L) m m1).
           { destruct (Z.eqb_spec op 17) as [-> | Hne17];
             [| destruct (Z.eqb_spec op 18) as [-> | Hne18]].
             - (* STORE8 *)
               assert (Hw1 : w = 1) by (apply (proj1 Hw_val); right; reflexivity).
               destruct (byte_array_rw_store1 m L.(vl_mem) L.(vl_omem) VM_MEM_BYTES st.(vs_mem) ea
                           (Byte.repr (Int64.unsigned val)) Hmem_m ltac:(lia))
                 as [m1 [Hst1 [Hmem1 Hunc1]]].
               set (le1 := PTree.set _t'38 (Vlong val) le_ro).
               exists le1, m1.
               refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
               + unfold s_mem_body, s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
                 eapply exec_ifthenelse_true; [apply Hhit_op; lia | apply bool_val_of_bool |].
                 eapply exec_seq.
                 * apply exec_set. eapply eval_regs_load; [left; reflexivity | exact Hregs_m | exact Ldst_ro | exact Hdst16].
                 * eapply exec_assign.
                   -- apply eval_Ederef. eapply eval_mem_ea_ptr;
                        [subst le1; rewrite PTree.gso by discriminate; exact Lmem_ro
                        | subst le1; rewrite PTree.gso by discriminate; exact Hle_ro_ea
                        | lia | lia | lia].
                   -- eapply eval_Ecast; [apply eval_Etempvar; subst le1; rewrite PTree.gss; reflexivity | c_eval; rewrite zero_ext_8_i64; reflexivity].
                   -- c_eval. rewrite zero_ext_8_byte. reflexivity.
                   -- eapply assign_loc_value; [reflexivity |].
                      cbn [Mem.storev]. rewrite Ptrofs.unsigned_repr by lia. exact Hst1.
               + apply le_loop_inv_set_scratch; try discriminate; exact Hloop_ro.
               + subst le1; rewrite PTree.gso by discriminate; exact Hle_ro_ea.
               + subst le1; rewrite PTree.gso by discriminate; exact Hle_ro_w.
               + eapply vm_mem_inv_mem_upd with (ea := ea) (w := 1); [exact Hval | exact Hinv | lia | lia | exact Hmem1 | exact Hunc1].
               + eapply unchanged_on_outside_of_mem with (ea := ea) (w := 1); [lia | lia | exact Hunc1].
             - (* STORE32 *)
               assert (Hw4 : w = 4) by (apply (proj1 (proj2 Hw_val)); right; reflexivity).
               destruct find_funct_le_wr32 as [b_wr32 [Hsym_wr32 Hfun_wr32]].
               destruct (f_le_wr32_correct m L.(vl_mem) L.(vl_omem) VM_MEM_BYTES st.(vs_mem) ea
                           (Int.repr (Int64.unsigned val)) Hmem_m ltac:(lia) ltac:(lia))
                 as [m1 [Hcall1 [Hmem1 Hunc1]]].
               assert (Hmem1' : byte_array_rw m1 L.(vl_mem) L.(vl_omem) VM_MEM_BYTES mem').
               { eapply byte_array_rw_ext; [| exact Hmem1].
                 intros i _. unfold mem'. simpl. apply mem_upd4_low32. }
               set (le1 := PTree.set _t'37 (Vlong val) le_ro).
               exists le1, m1.
               refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
               + unfold s_mem_body, s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
                 eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
                 eapply exec_ifthenelse_true; [apply Hhit_op; lia | apply bool_val_of_bool |].
                 eapply exec_seq.
                 * apply exec_set. eapply eval_regs_load; [left; reflexivity | exact Hregs_m | exact Ldst_ro | exact Hdst16].
                 * change le1 with (set_opttemp None Vundef le1).
                   eapply exec_call_stmt with (fd := Internal f_le_wr32);
                     [reflexivity | apply eval_vm_global_fun; [discriminate | exact Hsym_wr32 | reflexivity] | | exact Hfun_wr32 | reflexivity | exact Hcall1].
                   econstructor.
                   -- eapply eval_mem_ea_ptr;
                        [subst le1; rewrite PTree.gso by discriminate; exact Lmem_ro
                        | subst le1; rewrite PTree.gso by discriminate; exact Hle_ro_ea
                        | lia | lia | lia].
                   -- reflexivity.
                   -- econstructor; [eapply eval_Ecast; [apply eval_Etempvar; subst le1; rewrite PTree.gss; reflexivity | c_eval; reflexivity] | c_eval; reflexivity | constructor].
               + apply le_loop_inv_set_scratch; try discriminate; exact Hloop_ro.
               + subst le1; rewrite PTree.gso by discriminate; exact Hle_ro_ea.
               + subst le1; rewrite PTree.gso by discriminate; exact Hle_ro_w.
               + eapply vm_mem_inv_mem_upd with (ea := ea) (w := 4); [exact Hval | exact Hinv | lia | lia | exact Hmem1' | exact Hunc1].
               + eapply unchanged_on_outside_of_mem with (ea := ea) (w := 4); [lia | lia | exact Hunc1].
             - (* STORE64 *)
               assert (Hop19 : op = 19) by lia. subst op.
               assert (Hw8 : w = 8) by (apply (proj2 (proj2 Hw_val)); right; reflexivity).
               destruct find_funct_le_wr64 as [b_wr64 [Hsym_wr64 Hfun_wr64]].
               destruct (f_le_wr64_correct m L.(vl_mem) L.(vl_omem) VM_MEM_BYTES st.(vs_mem) ea
                           val Hmem_m ltac:(lia) ltac:(lia))
                 as [m1 [Hcall1 [Hmem1 Hunc1]]].
               set (le1 := PTree.set _t'36 (Vlong val) le_ro).
               exists le1, m1.
               refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
               + unfold s_mem_body, s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
                 eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
                 eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
                 eapply exec_seq.
                 * apply exec_set. eapply eval_regs_load; [left; reflexivity | exact Hregs_m | exact Ldst_ro | exact Hdst16].
                 * change le1 with (set_opttemp None Vundef le1).
                   eapply exec_call_stmt with (fd := Internal f_le_wr64);
                     [reflexivity | apply eval_vm_global_fun; [discriminate | exact Hsym_wr64 | reflexivity] | | exact Hfun_wr64 | reflexivity | exact Hcall1].
                   econstructor.
                   -- eapply eval_mem_ea_ptr;
                        [subst le1; rewrite PTree.gso by discriminate; exact Lmem_ro
                        | subst le1; rewrite PTree.gso by discriminate; exact Hle_ro_ea
                        | lia | lia | lia].
                   -- reflexivity.
                   -- econstructor; [apply eval_Etempvar; subst le1; rewrite PTree.gss; reflexivity | c_eval; reflexivity | constructor].
               + apply le_loop_inv_set_scratch; try discriminate; exact Hloop_ro.
               + subst le1; rewrite PTree.gso by discriminate; exact Hle_ro_ea.
               + subst le1; rewrite PTree.gso by discriminate; exact Hle_ro_w.
               + eapply vm_mem_inv_mem_upd with (ea := ea) (w := 8); [exact Hval | exact Hinv | lia | lia | exact Hmem1 | exact Hunc1].
               + eapply unchanged_on_outside_of_mem with (ea := ea) (w := 8); [lia | lia | exact Hunc1]. }
           destruct Hstore_step as [le_st [m1 [Hst_exec [Hloop_st [Lea_st [Lw_st [Hinv1 Hunc1]]]]]]].
           (* Now execute: _t'35 = *mem_hi; if (ea + w > _t'35) *mem_hi = ea + w; *)
           pose proof Hinv1 as (_&_&_&_&Hhi1&_).
           cbn [vs_mem_hi] in Hhi1.
           pose proof Hhi1 as (Hhi_r & Hhi_al & Hhi_o & Hhi_max & _ & _ & Hhi_ld).
           pose proof Hloop_st as (_&_&_&_&Lhi_st&_&_&_&_).
           set (le_t35 := PTree.set _t'35 (Vint (Int.repr st.(vs_mem_hi))) le_st).
           assert (Hle_t35_loop : le_loop_inv L st.(vs_pc) fl1 used1 le_t35)
             by (apply le_loop_inv_set_scratch; try discriminate; exact Hloop_st).
           assert (Hstep_t35 : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs))
                                 (Sset _t'35 (Ederef (Etempvar _mem_hi (tptr tuint)) tuint))
                                 le_st m1 le_t35 m1).
           { apply exec_set. eapply eval_Elvalue.
             - apply eval_Ederef. apply eval_Etempvar. exact Lhi_st.
             - eapply deref_loc_value; [reflexivity |].
               cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by lia. exact Hhi_ld. }
           assert (Heaw_r : 0 <= ea + w <= Int.max_unsigned)
             by (unfold VM_MEM_BYTES in *; change Int.max_unsigned with 4294967295; lia).
           assert (Hgt_eval :
             eval_expr ge (vm_run_env L.(vl_regs)) le_t35 m1
               (Ebinop Ogt (Ebinop Oadd (Etempvar _ea tuint) (Etempvar _w tuint) tuint)
                           (Etempvar _t'35 tuint) tint)
               (Val.of_bool (Z.gtb (ea + w) st.(vs_mem_hi)))).
           { eapply eval_Ebinop.
             - eapply eval_Ebinop;
                 [apply eval_Etempvar; subst le_t35; rewrite PTree.gso by discriminate; exact Lea_st
                 | apply eval_Etempvar; subst le_t35; rewrite PTree.gso by discriminate; exact Lw_st
                 | c_eval; rewrite int_add_repr; reflexivity].
             - apply eval_Etempvar; subst le_t35; rewrite PTree.gss; reflexivity.
             - c_eval. rewrite int_ltu_repr by lia.
               destruct (Z.ltb_spec (vs_mem_hi st) (ea + w));
               destruct (Z.gtb_spec (ea + w) (vs_mem_hi st)); try lia; reflexivity. }
           destruct (Z.gtb (ea + w) st.(vs_mem_hi)) eqn:Hhi_gt.
           ++ (* Update *mem_hi = ea + w *)
              assert (Hmax_eq : Z.max st.(vs_mem_hi) (ea + w) = ea + w)
                by (destruct (Z.gtb_spec (ea + w) st.(vs_mem_hi)); [lia | discriminate]).
              destruct (u32_cell_rw_store m1 L.(vl_hi) L.(vl_ohi) st.(vs_mem_hi) (ea + w) Hhi1 Heaw_r)
                as [m2 [Hst_hi [Hhi2 Hunc2]]].
              assert (Hinv2 : vm_mem_inv L {| vs_regs := st.(vs_regs); vs_mem := mem'; vs_pc := st.(vs_pc);
                                              vs_ro_end := st.(vs_ro_end); vs_mem_hi := Z.max st.(vs_mem_hi) (ea + w) |} m2).
              { rewrite Hmax_eq. exact (vm_mem_inv_hi_upd L _ m1 (ea + w) m2 Hval Hinv1 Hhi2 Hunc2). }
              assert (Hunc_all : Mem.unchanged_on (outside_vm_writes L) m m2)
                by (eapply Mem.unchanged_on_trans; [exact Hunc1 | apply unchanged_on_outside_of_hi; exact Hunc2]).
              eapply Hfinish_mem with (st_mid := {| vs_regs := st.(vs_regs); vs_mem := mem'; vs_pc := st.(vs_pc);
                                                    vs_ro_end := st.(vs_ro_end); vs_mem_hi := Z.max st.(vs_mem_hi) (ea + w) |});
                [reflexivity | | exact Hle_t35_loop | exact Hinv2 | exact Hunc_all].
              change s_mem_body with
                (Sifthenelse (Ebinop Oeq (Etempvar _op tuchar) (Econst_int (Int.repr 14) tuint) tint)
                  (if_t s_mem_body)
                  (Sifthenelse (Ebinop Oeq (Etempvar _op tuchar) (Econst_int (Int.repr 15) tuint) tint)
                    (if_t (if_e s_mem_body))
                    (Sifthenelse (Ebinop Oeq (Etempvar _op tuchar) (Econst_int (Int.repr 16) tuint) tint)
                      (if_t (if_e (if_e s_mem_body)))
                      (Ssequence (seq_l (if_e (if_e (if_e s_mem_body))))
                                 (seq_r (if_e (if_e (if_e s_mem_body)))))))).
              eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
              eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
              eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
              eapply exec_seq; [exact Hst_exec |].
              unfold s_mem_body, s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
              eapply exec_seq; [exact Hstep_t35 |].
              eapply exec_ifthenelse_true; [exact Hgt_eval | apply bool_val_of_bool |].
              eapply exec_assign.
              ** apply eval_Ederef. apply eval_Etempvar. subst le_t35. rewrite PTree.gso by discriminate. exact Lhi_st.
              ** eapply eval_Ebinop;
                   [apply eval_Etempvar; subst le_t35; rewrite PTree.gso by discriminate; exact Lea_st
                   | apply eval_Etempvar; subst le_t35; rewrite PTree.gso by discriminate; exact Lw_st
                   | c_eval; rewrite int_add_repr; reflexivity].
              ** c_eval. reflexivity.
              ** eapply assign_loc_value; [reflexivity |].
                 cbn [Mem.storev]. rewrite Ptrofs.unsigned_repr by lia. exact Hst_hi.
           ++ (* Keep *mem_hi unchanged *)
              assert (Hmax_eq : Z.max st.(vs_mem_hi) (ea + w) = st.(vs_mem_hi))
                by (destruct (Z.gtb_spec (ea + w) st.(vs_mem_hi)); [discriminate | lia]).
              eapply Hfinish_mem with (st_mid := {| vs_regs := st.(vs_regs); vs_mem := mem'; vs_pc := st.(vs_pc);
                                                    vs_ro_end := st.(vs_ro_end); vs_mem_hi := Z.max st.(vs_mem_hi) (ea + w) |});
                [reflexivity | | exact Hle_t35_loop | rewrite Hmax_eq; exact Hinv1 | exact Hunc1].
              change s_mem_body with
                (Sifthenelse (Ebinop Oeq (Etempvar _op tuchar) (Econst_int (Int.repr 14) tuint) tint)
                  (if_t s_mem_body)
                  (Sifthenelse (Ebinop Oeq (Etempvar _op tuchar) (Econst_int (Int.repr 15) tuint) tint)
                    (if_t (if_e s_mem_body))
                    (Sifthenelse (Ebinop Oeq (Etempvar _op tuchar) (Econst_int (Int.repr 16) tuint) tint)
                      (if_t (if_e (if_e s_mem_body)))
                      (Ssequence (seq_l (if_e (if_e (if_e s_mem_body))))
                                 (seq_r (if_e (if_e (if_e s_mem_body)))))))).
              eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
              eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
              eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
              eapply exec_seq; [exact Hst_exec |].
              unfold s_mem_body, s_op_mem, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
              eapply exec_seq; [exact Hstep_t35 |].
              eapply exec_ifthenelse_false; [exact Hgt_eval | apply bool_val_of_bool | apply exec_skip].
Qed.

(* -------------------------------------------------------------------------- *)
(* 3. Opcodes 20..22: JZ, JMP, HALT                                           *)
(* -------------------------------------------------------------------------- *)

Lemma step_op_jz_correct : forall L st fl1 used1 dst a b le m,
  VmLayoutValid L ->
  vm_mem_inv L st m ->
  0 <= st.(vs_pc) < L.(vl_ni) ->
  0 <= fl1 -> 0 <= used1 -> fl1 + used1 <= Int64.max_unsigned ->
  0 <= dst < 256 -> 0 <= a < 256 -> 0 <= b < 256 ->
  le_fetched_inv L st.(vs_pc) fl1 used1 20 dst a b le ->
  let imm16 := a + 256 * b in
  if Z.geb dst 16 then
    exists m_end,
      exec_stmt_ret ge f_vm_run (vm_run_env L.(vl_regs)) s_op_jz le m
        (Vint (Int.repr (vm_status_to_Z VM_TRAP))) m_end /\
      vm_halt_post L
        {| vr_status := VM_TRAP; vr_trap := TRAP_BAD_FIELD;
           vr_pc := st.(vs_pc); vr_fuel_used := used1;
           vr_mem := st.(vs_mem); vr_mem_hi := st.(vs_mem_hi) |} m m_end
  else
    let next_pc := if Int64.eq (st.(vs_regs) dst) Int64.zero then imm16 else st.(vs_pc) + 1 in
    let st' := {| vs_regs := st.(vs_regs); vs_mem := st.(vs_mem); vs_pc := next_pc;
                  vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} in
    exists le',
      exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) s_op_jz le m le' m /\
      vm_loop_inv L st' fl1 used1 le' m.
Proof.
  intros L st fl1 used1 dst a b le m Hval Hinv Hpc Hfl1 Hused1 Hsum Hdst Ha Hb Hle.
  assert (Hni_max : L.(vl_ni) <= MAX_CHK_INSTRS) by (destruct Hval; lia).
  pose proof Hle as (Hloop & Lop & Ldst & La & Lb & Limm).
  destruct (Z.geb dst 16) eqn:Hdst16.
  - destruct (exec_vm_ret_return L st m le _t'27
                (Econst_int (Int.repr 3) tint) (Econst_int (Int.repr 3) tint)
                (Etempvar _pc tuint) (Etempvar _used tulong)
                VM_TRAP TRAP_BAD_FIELD st.(vs_pc) used1
                Hval Hinv (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop))))))
                ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                ltac:(unfold MAX_CHK_INSTRS in *; change Int.max_unsigned with 4294967295; lia)
                ltac:(lia)
                (eval_vm_ret_args_std L _ _ _ _ _ 3 3 Hloop))
      as [m_end [Hret Hpost]].
    exists m_end. split; [| exact Hpost].
    unfold s_op_jz, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
    eapply exec_seq_ret1.
    eapply exec_ifthenelse_ret_true;
      [apply eval_u8_ge; [exact Ldst | exact Hdst | change Int.max_unsigned with 4294967295; lia]
      | rewrite Hdst16; apply bool_val_of_bool | exact Hret].
  - assert (Hd16 : 0 <= dst < 16) by (destruct (Z.geb_spec dst 16); [discriminate | lia]).
    set (imm16 := a + 256 * b).
    set (next_pc := if Int64.eq (st.(vs_regs) dst) Int64.zero then imm16 else st.(vs_pc) + 1).
    set (le1 := PTree.set _t'34 (Vlong (st.(vs_regs) dst)) le).
    set (le2 := PTree.set _t'28 (Vint (Int.repr next_pc)) le1).
    set (le_end := PTree.set _pc (Vint (Int.repr next_pc)) le2).
    exists le_end.
    split.
    + unfold s_op_jz, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      eapply exec_seq.
      * eapply exec_ifthenelse_false;
          [apply eval_u8_ge; [exact Ldst | exact Hdst | change Int.max_unsigned with 4294967295; lia]
          | rewrite Hdst16; apply bool_val_of_bool | apply exec_skip].
      * eapply exec_seq with (le1 := le2).
        -- eapply exec_seq.
           ++ apply exec_set. pose proof Hinv as (_&_&_&Hregs&_&_).
              eapply eval_regs_load; [left; reflexivity | exact Hregs | exact Ldst | exact Hd16].
           ++ assert (Hev_z : eval_expr ge (vm_run_env L.(vl_regs)) le1 m
                                (Ebinop Oeq (Etempvar _t'34 tulong) (Econst_int (Int.repr 0) tuint) tint)
                                (Val.of_bool (Int64.eq (st.(vs_regs) dst) Int64.zero))).
              { eapply eval_Ebinop; [apply eval_Etempvar; subst le1; rewrite PTree.gss; reflexivity | apply eval_Econst_int | c_eval; reflexivity]. }
              unfold le2, next_pc. destruct (Int64.eq (st.(vs_regs) dst) Int64.zero).
              ** eapply exec_ifthenelse_true; [exact Hev_z | apply bool_val_of_bool |].
                 apply exec_set. eapply eval_Ecast; [apply eval_Etempvar; subst le1; rewrite PTree.gso by discriminate; exact Limm | c_eval; reflexivity].
              ** eapply exec_ifthenelse_false; [exact Hev_z | apply bool_val_of_bool |].
                 apply exec_set. eapply eval_Ecast.
                 --- eapply eval_Ebinop;
                       [apply eval_Etempvar; subst le1; rewrite PTree.gso by discriminate; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop))))))))
                       | apply eval_Econst_int | c_eval; rewrite int_add_repr; reflexivity].
                 --- c_eval; reflexivity.
        -- subst le_end. apply exec_set. apply eval_Etempvar. subst le2. rewrite PTree.gss. reflexivity.
    + unfold vm_loop_inv; simpl.
      refine (conj _ (conj Hfl1 (conj Hused1 (conj Hsum (conj _ _))))).
      * unfold next_pc, imm16, MAX_CHK_INSTRS in *. destruct (Int64.eq _ _); lia.
      * apply le_loop_inv_set_pc with (pc := st.(vs_pc)).
        do 2 (apply le_loop_inv_set_scratch; try discriminate). exact Hloop.
      * destruct Hinv as (R1&R2&R3&R4&R5&R6). exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 R6))))).
Qed.

Lemma step_op_jmp_correct : forall L st fl1 used1 dst a b le m,
  VmLayoutValid L ->
  vm_mem_inv L st m ->
  0 <= st.(vs_pc) < L.(vl_ni) ->
  0 <= fl1 -> 0 <= used1 -> fl1 + used1 <= Int64.max_unsigned ->
  0 <= dst < 256 -> 0 <= a < 256 -> 0 <= b < 256 ->
  le_fetched_inv L st.(vs_pc) fl1 used1 21 dst a b le ->
  let imm16 := a + 256 * b in
  if negb (Z.eqb dst 0) then
    exists m_end,
      exec_stmt_ret ge f_vm_run (vm_run_env L.(vl_regs)) s_op_jmp le m
        (Vint (Int.repr (vm_status_to_Z VM_TRAP))) m_end /\
      vm_halt_post L
        {| vr_status := VM_TRAP; vr_trap := TRAP_BAD_FIELD;
           vr_pc := st.(vs_pc); vr_fuel_used := used1;
           vr_mem := st.(vs_mem); vr_mem_hi := st.(vs_mem_hi) |} m m_end
  else
    let st' := {| vs_regs := st.(vs_regs); vs_mem := st.(vs_mem); vs_pc := imm16;
                  vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} in
    exists le',
      exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) s_op_jmp le m le' m /\
      vm_loop_inv L st' fl1 used1 le' m.
Proof.
  intros L st fl1 used1 dst a b le m Hval Hinv Hpc Hfl1 Hused1 Hsum Hdst Ha Hb Hle.
  assert (Hni_max : L.(vl_ni) <= MAX_CHK_INSTRS) by (destruct Hval; lia).
  pose proof Hle as (Hloop & Lop & Ldst & La & Lb & Limm).
  destruct (negb (Z.eqb dst 0)) eqn:Hdst0.
  - destruct (exec_vm_ret_return L st m le _t'29
                (Econst_int (Int.repr 3) tint) (Econst_int (Int.repr 3) tint)
                (Etempvar _pc tuint) (Etempvar _used tulong)
                VM_TRAP TRAP_BAD_FIELD st.(vs_pc) used1
                Hval Hinv (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop))))))
                ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                ltac:(unfold MAX_CHK_INSTRS in *; change Int.max_unsigned with 4294967295; lia)
                ltac:(lia)
                (eval_vm_ret_args_std L _ _ _ _ _ 3 3 Hloop))
      as [m_end [Hret Hpost]].
    exists m_end. split; [| exact Hpost].
    unfold s_op_jmp, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
    eapply exec_seq_ret1.
    eapply exec_ifthenelse_ret_true;
      [apply eval_u8_ne; [exact Ldst | exact Hdst | change Int.max_unsigned with 4294967295; lia]
      | rewrite Hdst0; apply bool_val_of_bool | exact Hret].
  - set (imm16 := a + 256 * b).
    exists (PTree.set _pc (Vint (Int.repr imm16)) le).
    split.
    + unfold s_op_jmp, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      eapply exec_seq.
      * eapply exec_ifthenelse_false;
          [apply eval_u8_ne; [exact Ldst | exact Hdst | change Int.max_unsigned with 4294967295; lia]
          | rewrite Hdst0; apply bool_val_of_bool | apply exec_skip].
      * apply exec_set. apply eval_Etempvar. exact Limm.
    + unfold vm_loop_inv; simpl.
      refine (conj _ (conj Hfl1 (conj Hused1 (conj Hsum (conj _ _))))).
      * unfold imm16; lia.
      * apply le_loop_inv_set_pc with (pc := st.(vs_pc)). exact Hloop.
      * destruct Hinv as (R1&R2&R3&R4&R5&R6). exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 R6))))).
Qed.

Lemma step_op_halt_correct : forall L st fl1 used1 dst a b le m,
  VmLayoutValid L ->
  vm_mem_inv L st m ->
  0 <= st.(vs_pc) < L.(vl_ni) ->
  0 <= fl1 -> 0 <= used1 -> fl1 + used1 <= Int64.max_unsigned ->
  0 <= dst < 256 -> 0 <= a < 256 -> 0 <= b < 256 ->
  le_fetched_inv L st.(vs_pc) fl1 used1 22 dst a b le ->
  let res :=
    if orb (orb (Z.gtb dst 2) (negb (Z.eqb a 0))) (negb (Z.eqb b 0)) then
      {| vr_status := VM_TRAP; vr_trap := TRAP_BAD_FIELD;
         vr_pc := st.(vs_pc); vr_fuel_used := used1;
         vr_mem := st.(vs_mem); vr_mem_hi := st.(vs_mem_hi) |}
    else
      let st_code := if Z.eqb dst 0 then VM_REJECT else if Z.eqb dst 1 then VM_ACCEPT else VM_FALLBACK in
      {| vr_status := st_code; vr_trap := TRAP_NONE;
         vr_pc := st.(vs_pc); vr_fuel_used := used1;
         vr_mem := st.(vs_mem); vr_mem_hi := st.(vs_mem_hi) |} in
  exists m_end,
    exec_stmt_ret ge f_vm_run (vm_run_env L.(vl_regs)) s_op_halt le m
      (Vint (Int.repr (vm_status_to_Z res.(vr_status)))) m_end /\
    vm_halt_post L res m m_end.
Proof.
  intros L st fl1 used1 dst a b le m Hval Hinv Hpc Hfl1 Hused1 Hsum Hdst Ha Hb Hle.
  assert (Hni_max : L.(vl_ni) <= MAX_CHK_INSTRS) by (destruct Hval; lia).
  pose proof Hle as (Hloop & Lop & Ldst & La & Lb & Limm).
  set (c1 := orb (Z.gtb dst 2) (negb (Z.eqb a 0))).
  set (c2 := orb c1 (negb (Z.eqb b 0))).
  set (le1 := PTree.set _t'31 (Val.of_bool c1) le).
  set (le2 := PTree.set _t'32 (Val.of_bool c2) le1).
  assert (Hle2 : le_fetched_inv L st.(vs_pc) fl1 used1 22 dst a b le2)
    by (repeat (apply le_fetched_inv_set_scratch; try discriminate); exact Hle).
  assert (Hchk : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs))
                   (seq_l (seq_l s_op_halt)) le m le2 m).
  { unfold s_op_halt, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
    eapply exec_seq.
    - apply exec_short_or2; try reflexivity.
      + apply eval_u8_gt; [exact Ldst | exact Hdst | change Int.max_unsigned with 4294967295; lia].
      + apply eval_u8_ne; [exact La | exact Ha | change Int.max_unsigned with 4294967295; lia].
    - apply exec_short_or2; try reflexivity.
      + apply eval_Etempvar. subst le1. rewrite PTree.gss. reflexivity.
      + apply eval_u8_ne; [subst le1; rewrite PTree.gso by discriminate; exact Lb | exact Hb | change Int.max_unsigned with 4294967295; lia]. }
  assert (Hle2_t32 : le2!_t'32 = Some (Val.of_bool c2))
    by (subst le2; rewrite PTree.gss; reflexivity).
  change (orb (orb (dst >? 2) (negb (a =? 0))) (negb (b =? 0))) with c2.
  destruct Hle2 as (Hloop2 & _ & Ldst2 & _ & _ & _).
  destruct c2 eqn:Hc2.
  - destruct (exec_vm_ret_return L st m le2 _t'30
                (Econst_int (Int.repr 3) tint) (Econst_int (Int.repr 3) tint)
                (Etempvar _pc tuint) (Etempvar _used tulong)
                VM_TRAP TRAP_BAD_FIELD st.(vs_pc) used1
                Hval Hinv (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop2))))))
                ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                ltac:(unfold MAX_CHK_INSTRS in *; change Int.max_unsigned with 4294967295; lia)
                ltac:(lia)
                (eval_vm_ret_args_std L _ _ _ _ _ 3 3 Hloop2))
      as [m_end [Hret Hpost]].
    exists m_end. split; [| exact Hpost].
    change s_op_halt with (Ssequence (Ssequence (seq_l (seq_l s_op_halt)) (seq_r (seq_l s_op_halt))) (seq_r s_op_halt)).
    eapply exec_seq_ret1.
    eapply exec_seq_ret2; [exact Hchk |].
    unfold s_op_halt, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
    eapply exec_ifthenelse_ret_true; [apply eval_Etempvar; exact Hle2_t32 | apply bool_val_of_bool | exact Hret].
  - assert (Hdst2 : 0 <= dst <= 2).
    { unfold c2, c1 in Hc2. rewrite !orb_false_iff in Hc2. destruct Hc2 as [[Hd _] _].
      destruct (Z.gtb_spec dst 2); [discriminate | lia]. }
    set (st_code := if Z.eqb dst 0 then VM_REJECT else if Z.eqb dst 1 then VM_ACCEPT else VM_FALLBACK).
    assert (Hst_eq : vm_status_to_Z st_code = dst).
    { unfold st_code.
      destruct (Z.eqb_spec dst 0) as [-> | H0]; [reflexivity |].
      destruct (Z.eqb_spec dst 1) as [-> | H1]; [reflexivity |].
      assert (dst = 2) by lia. subst dst. reflexivity. }
    assert (Hargs_h : eval_exprlist ge (vm_run_env L.(vl_regs)) le2 m
                        (Etempvar _out (tptr (Tstruct __323 noattr)) ::
                         Ecast (Etempvar _dst tuchar) tuint ::
                         Econst_int (Int.repr 0) tint ::
                         Etempvar _pc tuint ::
                         Etempvar _used tulong :: nil)
                        (tptr (Tstruct __323 noattr) :: tuint :: tuint :: tuint :: tulong :: nil)
                        (Vptr L.(vl_out) (Ptrofs.repr L.(vl_oout)) ::
                         Vint (Int.repr (vm_status_to_Z st_code)) ::
                         Vint (Int.repr (vm_trap_to_Z TRAP_NONE)) ::
                         Vint (Int.repr st.(vs_pc)) ::
                         Vlong (Int64.repr used1) :: nil)).
    { pose proof Hloop2 as (_&_&_&_&_&Hout2&_&Hused2&Hpc2).
      econstructor; [apply eval_Etempvar; exact Hout2 | reflexivity |].
      econstructor; [eapply eval_Ecast; [apply eval_Etempvar; exact Ldst2 | c_eval; reflexivity] | c_eval; rewrite Hst_eq; reflexivity |].
      econstructor; [apply eval_Econst_int | c_eval; reflexivity |].
      econstructor; [apply eval_Etempvar; exact Hpc2 | c_eval; reflexivity |].
      econstructor; [apply eval_Etempvar; exact Hused2 | c_eval; reflexivity |].
      constructor. }
    destruct (exec_vm_ret_return L st m le2 _t'33
                (Ecast (Etempvar _dst tuchar) tuint) (Econst_int (Int.repr 0) tint)
                (Etempvar _pc tuint) (Etempvar _used tulong)
                st_code TRAP_NONE st.(vs_pc) used1
                Hval Hinv (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop2))))))
                ltac:(rewrite Hst_eq; change Int.max_unsigned with 4294967295; lia)
                ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                ltac:(unfold MAX_CHK_INSTRS in *; change Int.max_unsigned with 4294967295; lia)
                ltac:(lia) Hargs_h)
      as [m_end [Hret Hpost]].
    exists m_end. split; [| exact Hpost].
    change s_op_halt with (Ssequence (Ssequence (seq_l (seq_l s_op_halt)) (seq_r (seq_l s_op_halt))) (seq_r s_op_halt)).
    eapply exec_seq_ret2.
    + eapply exec_seq; [exact Hchk |].
      unfold s_op_halt, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      eapply exec_ifthenelse_false; [apply eval_Etempvar; exact Hle2_t32 | apply bool_val_of_bool | apply exec_skip].
    + exact Hret.
Qed.

(* -------------------------------------------------------------------------- *)
(* 4. Full single-iteration refinement of `s_vm_loop_body`                    *)
(* -------------------------------------------------------------------------- *)

Lemma eval_code_byte : forall L st m le pc fl used k,
  vm_mem_inv L st m ->
  le_loop_inv L pc fl used le ->
  0 <= pc < L.(vl_ni) -> L.(vl_ni) <= MAX_CHK_INSTRS ->
  0 <= k < 4 ->
  eval_expr ge (vm_run_env L.(vl_regs)) le m
    (Ederef
      (Ebinop Oadd (Etempvar _code (tptr tuchar))
        (if Z.eqb k 0 then
           Ebinop Omul (Econst_int (Int.repr 4) tuint) (Etempvar _pc tuint) tuint
         else
           Ebinop Oadd (Ebinop Omul (Econst_int (Int.repr 4) tuint) (Etempvar _pc tuint) tuint)
                       (Econst_int (Int.repr k) tuint) tuint)
        (tptr tuchar))
      tuchar)
    (Vint (Int.repr (Byte.unsigned (L.(vl_code_fn) (4 * pc + k))))).
Proof.
  intros L st m le pc fl used k (_ & (Ho & Hmax & _ & Hld) & _)
         (Lcode & _ & _ & _ & _ & _ & _ & _ & Lpc) Hpc Hni Hk.
  destruct (Z.eqb_spec k 0) as [-> | Hne].
  - eapply eval_Elvalue.
    + apply eval_Ederef.
      eapply eval_Ebinop; [apply eval_Etempvar; exact Lcode | |].
      * eapply eval_Ebinop; [apply eval_Econst_int | apply eval_Etempvar; exact Lpc | c_eval; rewrite int_mul_repr; reflexivity].
      * cbv beta iota zeta delta [sem_binary_operation sem_add sem_add_ptr_int classify_add typeof typeconv remove_attributes change_attributes tptr tuchar tuint Archi.ptr64 sizeof].
        rewrite ptrofs_of_intu_repr by (unfold MAX_CHK_INSTRS in *; change Int.max_unsigned with 4294967295; lia).
        rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
        rewrite ptrofs_add_repr by lia. reflexivity.
    + eapply deref_loc_value; [reflexivity |].
      cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by lia.
      rewrite Z.add_0_r. apply Hld. lia.
  - eapply eval_Elvalue.
    + apply eval_Ederef.
      eapply eval_Ebinop; [apply eval_Etempvar; exact Lcode | |].
      * eapply eval_Ebinop;
          [eapply eval_Ebinop; [apply eval_Econst_int | apply eval_Etempvar; exact Lpc | c_eval; rewrite int_mul_repr; reflexivity]
          | apply eval_Econst_int | c_eval; rewrite int_add_repr; reflexivity].
      * cbv beta iota zeta delta [sem_binary_operation sem_add sem_add_ptr_int classify_add typeof typeconv remove_attributes change_attributes tptr tuchar tuint Archi.ptr64 sizeof].
        rewrite ptrofs_of_intu_repr by (unfold MAX_CHK_INSTRS in *; change Int.max_unsigned with 4294967295; lia).
        rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
        rewrite ptrofs_add_repr by lia. reflexivity.
    + eapply deref_loc_value; [reflexivity |].
      cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by lia.
      apply Hld. lia.
Qed.

Theorem step_loop_body_oof : forall L st used le m,
  VmLayoutValid L ->
  vm_loop_inv L st 0 used le m ->
  exists m_end,
    exec_stmt_ret ge f_vm_run (vm_run_env L.(vl_regs)) s_vm_loop_body le m
      (Vint (Int.repr (vm_status_to_Z VM_OOF))) m_end /\
    vm_halt_post L
      {| vr_status := VM_OOF; vr_trap := TRAP_NONE;
         vr_pc := st.(vs_pc); vr_fuel_used := used;
         vr_mem := st.(vs_mem); vr_mem_hi := st.(vs_mem_hi) |} m m_end.
Proof.
  intros L st used le m Hval (Hpc & _ & Hused & Hsum & Hloop & Hinv).
  destruct (exec_vm_ret_return L st m le _t'2
              (Econst_int (Int.repr 4) tint) (Econst_int (Int.repr 0) tint)
              (Etempvar _pc tuint) (Etempvar _used tulong)
              VM_OOF TRAP_NONE st.(vs_pc) used
              Hval Hinv (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop))))))
              ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
              ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
              ltac:(change Int.max_unsigned with 4294967295; lia)
              ltac:(lia)
              (eval_vm_ret_args_std L _ _ _ _ _ 4 0 Hloop))
    as [m_end [Hret Hpost]].
  exists m_end. split; [| exact Hpost].
  unfold s_vm_loop_body, s_vm_loop; simpl.
  eapply exec_seq_ret2; [apply exec_skip |].
  eapply exec_seq_ret1.
  eapply exec_ifthenelse_ret_true; [| apply bool_val_of_bool | exact Hret].
  eapply eval_Ebinop;
    [apply eval_Etempvar; exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop)))))))
    | apply eval_Econst_int | c_eval; reflexivity].
Qed.

Theorem step_loop_body_pos : forall L st fl used le m,
  VmLayoutValid L ->
  vm_loop_inv L st fl used le m ->
  fl > 0 ->
  match vm_step_detailed L.(vl_code_fn) L.(vl_ni) st used with
  | StepHalt res =>
      exists m_end,
        exec_stmt_ret ge f_vm_run (vm_run_env L.(vl_regs)) s_vm_loop_body le m
          (Vint (Int.repr (vm_status_to_Z res.(vr_status)))) m_end /\
        vm_halt_post L res m m_end
  | StepCont st' used' =>
      exists le' m',
        exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) s_vm_loop_body le m le' m' /\
        vm_loop_inv L st' (fl - 1) used' le' m' /\
        Mem.unchanged_on (outside_vm_writes L) m m'
  end.
Proof.
  intros L st fl used le m Hval (Hpc & Hfl0 & Hused0 & Hsum & Hloop & Hinv) Hfl_pos.
  assert (Hni_max : 0 <= L.(vl_ni) <= MAX_CHK_INSTRS) by (destruct Hval; lia).
  (* Step A: pass Sskip and `if (fl == 0)` (false) *)
  assert (Hfl_nz : Int64.eq (Int64.repr fl) Int64.zero = false).
  { change Int64.zero with (Int64.repr 0).
    rewrite int64_eq_repr by lia. apply Z.eqb_neq. lia. }
  assert (Hskip_fl : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs))
                       (seq_l (seq_r s_vm_loop_body)) le m le m).
  { unfold s_vm_loop_body, s_vm_loop; simpl.
    eapply exec_ifthenelse_false; [| apply bool_val_of_bool | apply exec_skip].
    eapply eval_Ebinop;
      [apply eval_Etempvar; exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop)))))))
      | apply eval_Econst_int | c_eval; change (Int64.repr (Int.unsigned (Int.repr 0))) with Int64.zero; rewrite Hfl_nz; reflexivity]. }
  (* Step B: check `if (pc >= n_instrs)` *)
  assert (Hpc_cmp :
    eval_expr ge (vm_run_env L.(vl_regs)) le m
      (Ebinop Oge (Etempvar _pc tuint) (Etempvar _n_instrs tuint) tint)
      (Val.of_bool (Z.geb st.(vs_pc) L.(vl_ni)))).
  { pose proof Hloop as (_ & Lni & _ & _ & _ & _ & _ & _ & Lpc).
    eapply eval_Ebinop; [apply eval_Etempvar; exact Lpc | apply eval_Etempvar; exact Lni |].
    c_eval. rewrite int_ltu_repr by (unfold MAX_CHK_INSTRS in *; change Int.max_unsigned with 4294967295; lia).
    destruct (Z.ltb_spec (vs_pc st) (vl_ni L)); destruct (Z.geb_spec (vs_pc st) (vl_ni L)); try lia; reflexivity. }
  unfold vm_step_detailed.
  destruct (Z.geb st.(vs_pc) L.(vl_ni)) eqn:Hpc_ge.
  - (* TRAP_PC *)
    simpl.
    destruct (exec_vm_ret_return L st m le _t'3
                (Econst_int (Int.repr 3) tint) (Econst_int (Int.repr 1) tint)
                (Etempvar _pc tuint) (Etempvar _used tulong)
                VM_TRAP TRAP_PC st.(vs_pc) used
                Hval Hinv (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop))))))
                ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                ltac:(change Int.max_unsigned with 4294967295; lia)
                ltac:(lia)
                (eval_vm_ret_args_std L _ _ _ _ _ 3 1 Hloop))
      as [m_end [Hret Hpost]].
    exists m_end. split; [| exact Hpost].
    change s_vm_loop_body with
      (Ssequence Sskip
        (Ssequence (seq_l (seq_r s_vm_loop_body))
          (Ssequence (seq_l (seq_r (seq_r s_vm_loop_body)))
                     (seq_r (seq_r (seq_r s_vm_loop_body)))))).
    eapply exec_seq_ret2; [apply exec_skip |].
    eapply exec_seq_ret2; [exact Hskip_fl |].
    eapply exec_seq_ret1.
    unfold s_vm_loop_body, s_vm_loop; simpl.
    eapply exec_ifthenelse_ret_true; [exact Hpc_cmp | apply bool_val_of_bool | exact Hret].
  - (* pc < n_instrs: decrement fl, increment used, fetch op/dst/a/b/imm16 *)
    assert (Hpc_lt : 0 <= st.(vs_pc) < L.(vl_ni))
      by (destruct (Z.geb_spec st.(vs_pc) L.(vl_ni)); [discriminate | lia]).
    set (fl1 := fl - 1).
    set (used1 := used + 1).
    set (b_op  := L.(vl_code_fn) (4 * st.(vs_pc))).
    set (b_dst := L.(vl_code_fn) (4 * st.(vs_pc) + 1)).
    set (b_a   := L.(vl_code_fn) (4 * st.(vs_pc) + 2)).
    set (b_b   := L.(vl_code_fn) (4 * st.(vs_pc) + 3)).
    set (op  := Byte.unsigned b_op).
    set (dst := Byte.unsigned b_dst).
    set (a   := Byte.unsigned b_a).
    set (b   := Byte.unsigned b_b).
    assert (Hb_r : 0 <= op < 256 /\ 0 <= dst < 256 /\ 0 <= a < 256 /\ 0 <= b < 256).
    { pose proof (Byte.unsigned_range b_op).
      pose proof (Byte.unsigned_range b_dst).
      pose proof (Byte.unsigned_range b_a).
      pose proof (Byte.unsigned_range b_b).
      change Byte.modulus with 256 in *. unfold op, dst, a, b; lia. }
    destruct Hb_r as (Hop_r & Hdst_r & Ha_r & Hb_r).
    set (le_f1 := PTree.set _fl (Vlong (Int64.repr fl1)) le).
    set (le_u1 := PTree.set _used (Vlong (Int64.repr used1)) le_f1).
    assert (Hloop_u1 : le_loop_inv L st.(vs_pc) fl1 used1 le_u1).
    { destruct Hloop as (L1&L2&L3&L4&L5&L6&L7&L8&L9).
      subst le_u1 le_f1.
      repeat split; try (rewrite !PTree.gso by discriminate; assumption);
      try (rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity);
      rewrite PTree.gss; reflexivity. }
    set (le_op  := PTree.set _op  (Vint (Int.repr op))  (PTree.set _t'47 (Vint (Int.repr op))  le_u1)).
    set (le_dst := PTree.set _dst (Vint (Int.repr dst)) (PTree.set _t'46 (Vint (Int.repr dst)) le_op)).
    set (le_a   := PTree.set _a   (Vint (Int.repr a))   (PTree.set _t'45 (Vint (Int.repr a))   le_dst)).
    set (le_b   := PTree.set _b   (Vint (Int.repr b))   (PTree.set _t'44 (Vint (Int.repr b))   le_a)).
    set (le_fet := PTree.set _imm16 (Vint (Int.repr (a + 256 * b))) le_b).
    assert (Hloop_op : le_loop_inv L st.(vs_pc) fl1 used1 le_op)
      by (do 2 (apply le_loop_inv_set_scratch; try discriminate); exact Hloop_u1).
    assert (Hloop_dst : le_loop_inv L st.(vs_pc) fl1 used1 le_dst)
      by (do 2 (apply le_loop_inv_set_scratch; try discriminate); exact Hloop_op).
    assert (Hloop_a : le_loop_inv L st.(vs_pc) fl1 used1 le_a)
      by (do 2 (apply le_loop_inv_set_scratch; try discriminate); exact Hloop_dst).
    assert (Hloop_b : le_loop_inv L st.(vs_pc) fl1 used1 le_b)
      by (do 2 (apply le_loop_inv_set_scratch; try discriminate); exact Hloop_a).
    assert (Hle_fet : le_fetched_inv L st.(vs_pc) fl1 used1 op dst a b le_fet).
    { split; [apply le_loop_inv_set_scratch; try discriminate; exact Hloop_b |].
      subst le_fet le_b le_a le_dst le_op.
      repeat split; repeat (rewrite PTree.gso by discriminate); rewrite PTree.gss; reflexivity. }
    (* Execute fetch prefix (steps 1..10 of s_vm_loop_body) *)
    assert (Hp_pc  : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) (seq_l (seq_r (seq_r s_vm_loop_body))) le m le m).
    { unfold s_vm_loop_body, s_vm_loop; simpl.
      eapply exec_ifthenelse_false; [exact Hpc_cmp | apply bool_val_of_bool | apply exec_skip]. }
    assert (Hp_fl  : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) (seq_l (seq_r (seq_r (seq_r s_vm_loop_body)))) le m le_f1 m).
    { unfold s_vm_loop_body, s_vm_loop; simpl.
      subst le_f1. apply exec_set.
      eapply eval_Ebinop; [apply eval_Etempvar; exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop)))))))
                          | apply eval_Econst_int | c_eval; rewrite int64_sub_repr; reflexivity]. }
    assert (Hp_us  : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) (seq_l (seq_r (seq_r (seq_r (seq_r s_vm_loop_body))))) le_f1 m le_u1 m).
    { unfold s_vm_loop_body, s_vm_loop; simpl.
      subst le_u1. apply exec_set.
      eapply eval_Ebinop; [apply eval_Etempvar; subst le_f1; rewrite PTree.gso by discriminate; exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop))))))))
                          | apply eval_Econst_int | c_eval; rewrite int64_add_repr; reflexivity]. }
    assert (Hp_op  : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) (seq_l (seq_r (seq_r (seq_r (seq_r (seq_r s_vm_loop_body)))))) le_u1 m le_op m).
    { unfold s_vm_loop_body, s_vm_loop; simpl.
      eapply exec_seq.
      - apply exec_set.
        pose proof (eval_code_byte L st m le_u1 st.(vs_pc) fl1 used1 0 Hinv Hloop_u1 Hpc_lt (proj2 Hni_max) ltac:(lia)) as Hcb.
        cbn [Z.eqb] in Hcb. rewrite Z.add_0_r in Hcb. exact Hcb.
      - apply exec_set. eapply eval_Ecast; [apply eval_Etempvar; rewrite PTree.gss; reflexivity | c_eval; unfold op; rewrite zero_ext_8_byte; reflexivity]. }
    assert (Hp_dst : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) (seq_l (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r s_vm_loop_body))))))) le_op m le_dst m).
    { unfold s_vm_loop_body, s_vm_loop; simpl.
      eapply exec_seq.
      - apply exec_set.
        pose proof (eval_code_byte L st m le_op st.(vs_pc) fl1 used1 1 Hinv Hloop_op Hpc_lt (proj2 Hni_max) ltac:(lia)) as Hcb.
        cbn [Z.eqb] in Hcb. exact Hcb.
      - apply exec_set. eapply eval_Ecast; [apply eval_Etempvar; rewrite PTree.gss; reflexivity | c_eval; unfold dst; rewrite zero_ext_8_byte; reflexivity]. }
    assert (Hp_a   : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) (seq_l (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r s_vm_loop_body)))))))) le_dst m le_a m).
    { unfold s_vm_loop_body, s_vm_loop; simpl.
      eapply exec_seq.
      - apply exec_set.
        pose proof (eval_code_byte L st m le_dst st.(vs_pc) fl1 used1 2 Hinv Hloop_dst Hpc_lt (proj2 Hni_max) ltac:(lia)) as Hcb.
        cbn [Z.eqb] in Hcb. exact Hcb.
      - apply exec_set. eapply eval_Ecast; [apply eval_Etempvar; rewrite PTree.gss; reflexivity | c_eval; unfold a; rewrite zero_ext_8_byte; reflexivity]. }
    assert (Hp_b   : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) (seq_l (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r s_vm_loop_body))))))))) le_a m le_b m).
    { unfold s_vm_loop_body, s_vm_loop; simpl.
      eapply exec_seq.
      - apply exec_set.
        pose proof (eval_code_byte L st m le_a st.(vs_pc) fl1 used1 3 Hinv Hloop_a Hpc_lt (proj2 Hni_max) ltac:(lia)) as Hcb.
        cbn [Z.eqb] in Hcb. exact Hcb.
      - apply exec_set. eapply eval_Ecast; [apply eval_Etempvar; rewrite PTree.gss; reflexivity | c_eval; unfold b; rewrite zero_ext_8_byte; reflexivity]. }
    assert (Hp_imm : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) (seq_l (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r s_vm_loop_body)))))))))) le_b m le_fet m).
    { unfold s_vm_loop_body, s_vm_loop; simpl.
      subst le_fet. apply exec_set.
      eapply eval_Ebinop.
      - eapply eval_Ecast; [apply eval_Etempvar; subst le_b le_a; rewrite !PTree.gso by discriminate; rewrite PTree.gss; reflexivity | c_eval; reflexivity].
      - eapply eval_Ebinop; [eapply eval_Ecast; [apply eval_Etempvar; subst le_b; rewrite PTree.gss; reflexivity | c_eval; reflexivity]
                            | apply eval_Econst_int | c_eval; reflexivity].
      - c_eval. unfold a, b. rewrite le16_or_shl_eq. unfold le16_dec. reflexivity. }
    set (s_badop := seq_l (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r s_vm_loop_body))))))))))).
    assert (Hbody_eq : s_vm_loop_body =
      Ssequence Sskip
        (Ssequence (seq_l (seq_r s_vm_loop_body))
          (Ssequence (seq_l (seq_r (seq_r s_vm_loop_body)))
            (Ssequence (seq_l (seq_r (seq_r (seq_r s_vm_loop_body))))
              (Ssequence (seq_l (seq_r (seq_r (seq_r (seq_r s_vm_loop_body)))))
                (Ssequence (seq_l (seq_r (seq_r (seq_r (seq_r (seq_r s_vm_loop_body))))))
                  (Ssequence (seq_l (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r s_vm_loop_body)))))))
                    (Ssequence (seq_l (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r s_vm_loop_body))))))))
                      (Ssequence (seq_l (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r s_vm_loop_body)))))))))
                        (Ssequence (seq_l (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r s_vm_loop_body))))))))))
                          (Ssequence s_badop s_dispatch))))))))))).
    { reflexivity. }
    pose proof Hle_fet as (Hloop_f & Lop_f & _).
    (* Helper to attach prefix to either halt or cont from s_badop; s_dispatch *)
    assert (Hwrap_ret : forall vret m_end,
      exec_stmt_ret ge f_vm_run (vm_run_env L.(vl_regs)) (Ssequence s_badop s_dispatch) le_fet m vret m_end ->
      exec_stmt_ret ge f_vm_run (vm_run_env L.(vl_regs)) s_vm_loop_body le m vret m_end).
    { intros vret m_end Ht. rewrite Hbody_eq.
      eapply exec_seq_ret2; [apply exec_skip |].
      eapply exec_seq_ret2; [exact Hskip_fl |].
      eapply exec_seq_ret2; [exact Hp_pc |].
      eapply exec_seq_ret2; [exact Hp_fl |].
      eapply exec_seq_ret2; [exact Hp_us |].
      eapply exec_seq_ret2; [exact Hp_op |].
      eapply exec_seq_ret2; [exact Hp_dst |].
      eapply exec_seq_ret2; [exact Hp_a |].
      eapply exec_seq_ret2; [exact Hp_b |].
      eapply exec_seq_ret2; [exact Hp_imm | exact Ht]. }
    assert (Hwrap_cont : forall le' m',
      exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) (Ssequence s_badop s_dispatch) le_fet m le' m' ->
      exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) s_vm_loop_body le m le' m').
    { intros le' m' Ht. rewrite Hbody_eq.
      eapply exec_seq; [apply exec_skip |].
      eapply exec_seq; [exact Hskip_fl |].
      eapply exec_seq; [exact Hp_pc |].
      eapply exec_seq; [exact Hp_fl |].
      eapply exec_seq; [exact Hp_us |].
      eapply exec_seq; [exact Hp_op |].
      eapply exec_seq; [exact Hp_dst |].
      eapply exec_seq; [exact Hp_a |].
      eapply exec_seq; [exact Hp_b |].
      eapply exec_seq; [exact Hp_imm | exact Ht]. }
    (* Step C: check op >= 23 *)
    change (Byte.unsigned (vl_code_fn L (4 * vs_pc st))) with op.
    change (Byte.unsigned (vl_code_fn L (4 * vs_pc st + 1))) with dst.
    change (Byte.unsigned (vl_code_fn L (4 * vs_pc st + 2))) with a.
    change (Byte.unsigned (vl_code_fn L (4 * vs_pc st + 3))) with b.
    change NUM_OPCODES with 23.
    destruct (Z.geb op 23) eqn:Hbadop.
    + (* TRAP_BAD_OP *)
      simpl.
      destruct (exec_vm_ret_return L st m le_fet _t'4
                  (Econst_int (Int.repr 3) tint) (Econst_int (Int.repr 2) tint)
                  (Etempvar _pc tuint) (Etempvar _used tulong)
                  VM_TRAP TRAP_BAD_OP st.(vs_pc) used1
                  Hval Hinv (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop_f))))))
                  ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                  ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                  ltac:(change Int.max_unsigned with 4294967295; lia)
                  ltac:(lia)
                  (eval_vm_ret_args_std L _ _ _ _ _ 3 2 Hloop_f))
        as [m_end [Hret Hpost]].
      exists m_end. split; [| exact Hpost].
      apply Hwrap_ret. eapply exec_seq_ret1.
      unfold s_badop, s_vm_loop_body, s_vm_loop; simpl.
      eapply exec_ifthenelse_ret_true;
        [apply eval_u8_ge; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia]
        | rewrite Hbadop; apply bool_val_of_bool | exact Hret].
    + (* op < 23: pass s_badop and dispatch to the 7 per-group lemmas *)
      assert (Hop23 : 0 <= op < 23) by (destruct (Z.geb_spec op 23); [discriminate | lia]).
      assert (Hp_badop : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) s_badop le_fet m le_fet m).
      { unfold s_badop, s_vm_loop_body, s_vm_loop; simpl.
        eapply exec_ifthenelse_false;
          [apply eval_u8_ge; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia]
          | rewrite Hbadop; apply bool_val_of_bool | apply exec_skip]. }
      assert (Hdisp_eq : s_dispatch =
        Sifthenelse (Ebinop Oeq (Etempvar _op tuchar) (Econst_int (Int.repr 0) tuint) tint) s_op_const
        (Sifthenelse (Ebinop Oeq (Etempvar _op tuchar) (Econst_int (Int.repr 1) tuint) tint) s_op_mov
        (Sifthenelse (Ebinop Ole (Etempvar _op tuchar) (Econst_int (Int.repr 13) tuint) tint) s_op_alu
        (Sifthenelse (Ebinop Ole (Etempvar _op tuchar) (Econst_int (Int.repr 19) tuint) tint) s_op_mem
        (Sifthenelse (Ebinop Oeq (Etempvar _op tuchar) (Econst_int (Int.repr 20) tuint) tint) s_op_jz
        (Sifthenelse (Ebinop Oeq (Etempvar _op tuchar) (Econst_int (Int.repr 21) tuint) tint) s_op_jmp
          s_op_halt)))))).
      { reflexivity. }
      assert (Hfl1_r : 0 <= fl1 /\ 0 <= used1 /\ fl1 + used1 <= Int64.max_unsigned)
        by (unfold fl1, used1; lia).
      destruct Hfl1_r as (Hfl1_0 & Hused1_0 & Hsum1).
      destruct (Z.eqb_spec op 0) as [-> | Hne0].
      * (* op = 0: CONST *)
        pose proof (step_op_const_correct L st fl1 used1 dst a b le_fet m
                      Hval Hinv Hpc_lt Hfl1_0 Hused1_0 Hsum1 Hdst_r Ha_r Hb_r Hle_fet) as Hc.
        destruct (Z.geb dst 128).
        -- destruct Hc as [m_end [Hret Hpost]]. exists m_end. split; [| exact Hpost].
           apply Hwrap_ret. eapply exec_seq_ret2; [exact Hp_badop |].
           rewrite Hdisp_eq.
           eapply exec_ifthenelse_ret_true;
             [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia]
             | apply bool_val_of_bool | exact Hret].
        -- destruct Hc as [le' [m' [Hex [Hinv' Hunc']]]]. exists le', m'.
           refine (conj _ (conj Hinv' Hunc')).
           apply Hwrap_cont. eapply exec_seq; [exact Hp_badop |].
           rewrite Hdisp_eq.
           eapply exec_ifthenelse_true;
             [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia]
             | apply bool_val_of_bool | exact Hex].
      * destruct (Z.eqb_spec op 1) as [-> | Hne1].
        -- (* op = 1: MOV *)
           pose proof (step_op_mov_correct L st fl1 used1 dst a b le_fet m
                         Hval Hinv Hpc_lt Hfl1_0 Hused1_0 Hsum1 Hdst_r Ha_r Hb_r Hle_fet) as Hm.
           destruct (orb (orb (Z.geb dst 16) (Z.geb a 16)) (negb (Z.eqb b 0))).
           ++ destruct Hm as [m_end [Hret Hpost]]. exists m_end. split; [| exact Hpost].
              apply Hwrap_ret. eapply exec_seq_ret2; [exact Hp_badop |].
              rewrite Hdisp_eq.
              eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
              eapply exec_ifthenelse_ret_true; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool | exact Hret].
           ++ destruct Hm as [le' [m' [Hex [Hinv' Hunc']]]]. exists le', m'.
              refine (conj _ (conj Hinv' Hunc')).
              apply Hwrap_cont. eapply exec_seq; [exact Hp_badop |].
              rewrite Hdisp_eq.
              eapply exec_ifthenelse_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
              eapply exec_ifthenelse_true; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool | exact Hex].
        -- destruct (Z.leb_spec op 13) as [Hle13 | Hgt13].
           ++ (* 2 <= op <= 13: ALU *)
              pose proof (step_op_alu_correct L st fl1 used1 op dst a b le_fet m
                            Hval Hinv Hpc_lt Hfl1_0 Hused1_0 Hsum1 ltac:(lia) Hdst_r Ha_r Hb_r Hle_fet) as Ha.
              assert (H0f : Z.eqb op 0 = false) by (apply Z.eqb_neq; lia).
              assert (H1f : Z.eqb op 1 = false) by (apply Z.eqb_neq; lia).
              assert (H13t : Z.leb op 13 = true) by (apply Z.leb_le; lia).
              destruct (orb (orb (Z.geb dst 16) (Z.geb a 16)) (Z.geb b 16)).
              ** destruct Ha as [m_end [Hret Hpost]]. exists m_end. split; [| exact Hpost].
                 apply Hwrap_ret. eapply exec_seq_ret2; [exact Hp_badop |].
                 rewrite Hdisp_eq.
                 eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H0f; apply bool_val_of_bool |].
                 eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H1f; apply bool_val_of_bool |].
                 eapply exec_ifthenelse_ret_true; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H13t; apply bool_val_of_bool | exact Hret].
              ** (* Align op=5/op=6 div-by-zero structure between vm_step_detailed and step_op_alu_correct *)
                 destruct (Z.eqb_spec op 5) as [-> | Hne5].
                 --- simpl in Ha. destruct (Int64.eq (vs_regs st b) Int64.zero).
                     +++ destruct Ha as [m_end [Hret Hpost]]. exists m_end. split; [| exact Hpost].
                         apply Hwrap_ret. eapply exec_seq_ret2; [exact Hp_badop |]. rewrite Hdisp_eq.
                         eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                         eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                         eapply exec_ifthenelse_ret_true; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool | exact Hret].
                     +++ destruct Ha as [le' [m' [Hex [Hinv' Hunc']]]]. exists le', m'. refine (conj _ (conj Hinv' Hunc')).
                         apply Hwrap_cont. eapply exec_seq; [exact Hp_badop |]. rewrite Hdisp_eq.
                         eapply exec_ifthenelse_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                         eapply exec_ifthenelse_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                         eapply exec_ifthenelse_true; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool | exact Hex].
                 --- destruct (Z.eqb_spec op 6) as [-> | Hne6].
                     +++ simpl in Ha. destruct (Int64.eq (vs_regs st b) Int64.zero).
                         *** destruct Ha as [m_end [Hret Hpost]]. exists m_end. split; [| exact Hpost].
                             apply Hwrap_ret. eapply exec_seq_ret2; [exact Hp_badop |]. rewrite Hdisp_eq.
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_true; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool | exact Hret].
                         *** destruct Ha as [le' [m' [Hex [Hinv' Hunc']]]]. exists le', m'. refine (conj _ (conj Hinv' Hunc')).
                             apply Hwrap_cont. eapply exec_seq; [exact Hp_badop |]. rewrite Hdisp_eq.
                             eapply exec_ifthenelse_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_true; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool | exact Hex].
                     +++ cbn [orb andb] in Ha.
                         destruct Ha as [le' [m' [Hex [Hinv' Hunc']]]]. exists le', m'. refine (conj _ (conj Hinv' Hunc')).
                         apply Hwrap_cont. eapply exec_seq; [exact Hp_badop |]. rewrite Hdisp_eq.
                         eapply exec_ifthenelse_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H0f; apply bool_val_of_bool |].
                         eapply exec_ifthenelse_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H1f; apply bool_val_of_bool |].
                         eapply exec_ifthenelse_true; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H13t; apply bool_val_of_bool | exact Hex].
           ++ assert (H0f : Z.eqb op 0 = false) by (apply Z.eqb_neq; lia).
              assert (H1f : Z.eqb op 1 = false) by (apply Z.eqb_neq; lia).
              assert (H13f : Z.leb op 13 = false) by (apply Z.leb_gt; lia).
              destruct (Z.leb_spec op 19) as [Hle19 | Hgt19].
              ** (* 14 <= op <= 19: MEM *)
                 assert (H19t : Z.leb op 19 = true) by (apply Z.leb_le; lia).
                 pose proof (step_op_mem_correct L st fl1 used1 op dst a b le_fet m
                               Hval Hinv Hpc_lt Hfl1_0 Hused1_0 Hsum1 ltac:(lia) Hdst_r Ha_r Hb_r Hle_fet) as Hmem_s.
                 cbv zeta in Hmem_s.
                 destruct (orb (Z.geb dst 16) (Z.geb a 16)).
                 --- destruct Hmem_s as [m_end [Hret Hpost]]. exists m_end. split; [| exact Hpost].
                     apply Hwrap_ret. eapply exec_seq_ret2; [exact Hp_badop |]. rewrite Hdisp_eq.
                     eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H0f; apply bool_val_of_bool |].
                     eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H1f; apply bool_val_of_bool |].
                     eapply exec_ifthenelse_ret_false; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H13f; apply bool_val_of_bool |].
                     eapply exec_ifthenelse_ret_true; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H19t; apply bool_val_of_bool | exact Hret].
                 --- destruct (Z.gtb (Int64.unsigned (vs_regs st a)) (VM_MEM_BYTES - mem_op_width op - b)).
                     +++ destruct Hmem_s as [m_end [Hret Hpost]]. exists m_end. split; [| exact Hpost].
                         apply Hwrap_ret. eapply exec_seq_ret2; [exact Hp_badop |]. rewrite Hdisp_eq.
                         eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H0f; apply bool_val_of_bool |].
                         eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H1f; apply bool_val_of_bool |].
                         eapply exec_ifthenelse_ret_false; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H13f; apply bool_val_of_bool |].
                         eapply exec_ifthenelse_ret_true; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H19t; apply bool_val_of_bool | exact Hret].
                     +++ destruct (andb (Z.geb op 17) (Z.ltb (Int64.unsigned (vs_regs st a) + b) st.(vs_ro_end))).
                         *** destruct Hmem_s as [m_end [Hret Hpost]]. exists m_end. split; [| exact Hpost].
                             apply Hwrap_ret. eapply exec_seq_ret2; [exact Hp_badop |]. rewrite Hdisp_eq.
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H0f; apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H1f; apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H13f; apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_true; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H19t; apply bool_val_of_bool | exact Hret].
                         *** destruct Hmem_s as [le' [m' [Hex [Hinv' Hunc']]]].
                             assert (Hst_eq :
                               match if op =? 14 then StepCont {| vs_regs := reg_upd (vs_regs st) dst (Int64.repr (Byte.unsigned (vs_mem st (Int64.unsigned (vs_regs st a) + b)))); vs_mem := vs_mem st; vs_pc := vs_pc st + 1; vs_ro_end := vs_ro_end st; vs_mem_hi := vs_mem_hi st |} used1
                                     else if op =? 15 then StepCont {| vs_regs := reg_upd (vs_regs st) dst (Int64.repr (le32_read (vs_mem st) (Int64.unsigned (vs_regs st a) + b))); vs_mem := vs_mem st; vs_pc := vs_pc st + 1; vs_ro_end := vs_ro_end st; vs_mem_hi := vs_mem_hi st |} used1
                                     else if op =? 16 then StepCont {| vs_regs := reg_upd (vs_regs st) dst (Int64.repr (le64_read (vs_mem st) (Int64.unsigned (vs_regs st a) + b))); vs_mem := vs_mem st; vs_pc := vs_pc st + 1; vs_ro_end := vs_ro_end st; vs_mem_hi := vs_mem_hi st |} used1
                                     else StepCont {| vs_regs := vs_regs st; vs_mem := if op =? 17 then mem_upd1 (vs_mem st) (Int64.unsigned (vs_regs st a) + b) (Byte.repr (Int64.unsigned (vs_regs st dst))) else if op =? 18 then mem_upd4 (vs_mem st) (Int64.unsigned (vs_regs st a) + b) (Int64.unsigned (vs_regs st dst)) else mem_upd8 (vs_mem st) (Int64.unsigned (vs_regs st a) + b) (Int64.unsigned (vs_regs st dst)); vs_pc := vs_pc st + 1; vs_ro_end := vs_ro_end st; vs_mem_hi := Z.max (vs_mem_hi st) (Int64.unsigned (vs_regs st a) + b + mem_op_width op) |} used1 with
                               | StepHalt _ => False
                               | StepCont st' u' => exists le' m', exec_stmt ge f_vm_run (vm_run_env (vl_regs L)) s_vm_loop_body le m le' m' /\ vm_loop_inv L st' fl1 u' le' m' /\ Mem.unchanged_on (outside_vm_writes L) m m'
                               end).
                             { assert (Hex_full : exec_stmt ge f_vm_run (vm_run_env (vl_regs L)) s_vm_loop_body le m le' m').
                               { apply Hwrap_cont. eapply exec_seq; [exact Hp_badop |]. rewrite Hdisp_eq.
                                 eapply exec_ifthenelse_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H0f; apply bool_val_of_bool |].
                                 eapply exec_ifthenelse_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H1f; apply bool_val_of_bool |].
                                 eapply exec_ifthenelse_false; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H13f; apply bool_val_of_bool |].
                                 eapply exec_ifthenelse_true; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | rewrite H19t; apply bool_val_of_bool | exact Hex]. }
                               destruct (op =? 14); [exists le', m'; exact (conj Hex_full (conj Hinv' Hunc')) |].
                               destruct (op =? 15); [exists le', m'; exact (conj Hex_full (conj Hinv' Hunc')) |].
                               destruct (op =? 16); [exists le', m'; exact (conj Hex_full (conj Hinv' Hunc')) |].
                               exists le', m'; exact (conj Hex_full (conj Hinv' Hunc')). }
                             destruct (op =? 14); [exact Hst_eq |].
                             destruct (op =? 15); [exact Hst_eq |].
                             destruct (op =? 16); [exact Hst_eq |].
                             exact Hst_eq.
              ** assert (H19f : Z.leb op 19 = false) by (apply Z.leb_gt; lia).
                 destruct (Z.eqb_spec op 20) as [-> | Hne20].
                 --- (* op = 20: JZ *)
                     pose proof (step_op_jz_correct L st fl1 used1 dst a b le_fet m
                                   Hval Hinv Hpc_lt Hfl1_0 Hused1_0 Hsum1 Hdst_r Ha_r Hb_r Hle_fet) as Hjz.
                     cbv zeta in Hjz.
                     destruct (Z.geb dst 16).
                     +++ destruct Hjz as [m_end [Hret Hpost]]. exists m_end. split; [| exact Hpost].
                         apply Hwrap_ret. eapply exec_seq_ret2; [exact Hp_badop |]. rewrite Hdisp_eq.
                         eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                         eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                         eapply exec_ifthenelse_ret_false; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                         eapply exec_ifthenelse_ret_false; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                         eapply exec_ifthenelse_ret_true; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool | exact Hret].
                     +++ destruct Hjz as [le' [Hex Hinv']]. exists le', m.
                         refine (conj _ (conj Hinv' (Mem.unchanged_on_refl _ _))).
                         apply Hwrap_cont. eapply exec_seq; [exact Hp_badop |]. rewrite Hdisp_eq.
                         eapply exec_ifthenelse_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                         eapply exec_ifthenelse_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                         eapply exec_ifthenelse_false; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                         eapply exec_ifthenelse_false; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                         eapply exec_ifthenelse_true; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool | exact Hex].
                 --- assert (H20f : Z.eqb op 20 = false) by (apply Z.eqb_neq; lia).
                     destruct (Z.eqb_spec op 21) as [-> | Hne21].
                     +++ (* op = 21: JMP *)
                         pose proof (step_op_jmp_correct L st fl1 used1 dst a b le_fet m
                                       Hval Hinv Hpc_lt Hfl1_0 Hused1_0 Hsum1 Hdst_r Ha_r Hb_r Hle_fet) as Hjmp.
                         cbv zeta in Hjmp.
                         destruct (negb (Z.eqb dst 0)).
                         *** destruct Hjmp as [m_end [Hret Hpost]]. exists m_end. split; [| exact Hpost].
                             apply Hwrap_ret. eapply exec_seq_ret2; [exact Hp_badop |]. rewrite Hdisp_eq.
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_true; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool | exact Hret].
                         *** destruct Hjmp as [le' [Hex Hinv']]. exists le', m.
                             refine (conj _ (conj Hinv' (Mem.unchanged_on_refl _ _))).
                             apply Hwrap_cont. eapply exec_seq; [exact Hp_badop |]. rewrite Hdisp_eq.
                             eapply exec_ifthenelse_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_false; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_false; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_true; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool | exact Hex].
                     +++ (* op = 22: HALT *)
                         assert (Hop22 : op = 22) by lia.
                         rewrite Hop22 in Hle_fet, Lop_f.
                         pose proof (step_op_halt_correct L st fl1 used1 dst a b le_fet m
                                       Hval Hinv Hpc_lt Hfl1_0 Hused1_0 Hsum1 Hdst_r Ha_r Hb_r Hle_fet) as Hhalt.
                         cbv zeta in Hhalt.
                         destruct (orb (orb (Z.gtb dst 2) (negb (Z.eqb a 0))) (negb (Z.eqb b 0))).
                         *** destruct Hhalt as [m_end [Hret Hpost]]. exists m_end. split; [| exact Hpost].
                             apply Hwrap_ret. eapply exec_seq_ret2; [exact Hp_badop |]. rewrite Hdisp_eq.
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool | exact Hret].
                         *** destruct Hhalt as [m_end [Hret Hpost]]. exists m_end. split; [| exact Hpost].
                             apply Hwrap_ret. eapply exec_seq_ret2; [exact Hp_badop |]. rewrite Hdisp_eq.
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_le; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool |].
                             eapply exec_ifthenelse_ret_false; [apply eval_u8_eq; [exact Lop_f | lia | change Int.max_unsigned with 4294967295; lia] | apply bool_val_of_bool | exact Hret].
Qed.
