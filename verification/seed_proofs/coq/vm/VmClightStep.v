(* ========================================================================== *)
(* Wrela Stage 4 PR-51 Shard 3: Single-Step Clight Refinement of f_vm_run     *)
(*                                                                            *)
(* Proves that one iteration of f_vm_run's `for (;;)` loop refines            *)
(* `vm_step_detailed` across all 23 ChkISA opcodes (0..22) and all 6 trap     *)
(* classes, preserving [0..ro_end) and all memory outside the VM write zone.  *)
(* ========================================================================== *)

From Coq Require Import Bool List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory
                             Globalenvs Events Smallstep Ctypes Cop Clight Clightdefs.
Require Import VmSpec vm_clight VmClightMem VmClightHelpers.

Open Scope Z_scope.

(* -------------------------------------------------------------------------- *)
(* 1. VM memory layout, write-zone frame, and loop invariant                  *)
(* -------------------------------------------------------------------------- *)

Record VmLayout : Type := {
  vl_code    : block;
  vl_ocode   : Z;
  vl_ni      : Z;
  vl_mem     : block;
  vl_omem    : Z;
  vl_ro_end  : Z;
  vl_hi      : block;
  vl_ohi     : Z;
  vl_out     : block;
  vl_oout    : Z;
  vl_regs    : block;
  vl_code_fn : Z -> byte
}.

Definition VmLayoutValid (L : VmLayout) : Prop :=
  0 <= L.(vl_ni) <= MAX_CHK_INSTRS /\
  0 <= L.(vl_ro_end) <= MAX_CHK_ENV /\
  range_disjoint L.(vl_code) L.(vl_ocode) (L.(vl_ocode) + 4 * L.(vl_ni))
                 L.(vl_mem)  L.(vl_omem)  (L.(vl_omem) + VM_MEM_BYTES) /\
  range_disjoint L.(vl_code) L.(vl_ocode) (L.(vl_ocode) + 4 * L.(vl_ni))
                 L.(vl_hi)   L.(vl_ohi)   (L.(vl_ohi) + 4) /\
  range_disjoint L.(vl_code) L.(vl_ocode) (L.(vl_ocode) + 4 * L.(vl_ni))
                 L.(vl_out)  L.(vl_oout)  (L.(vl_oout) + 24) /\
  range_disjoint L.(vl_mem)  L.(vl_omem)  (L.(vl_omem) + VM_MEM_BYTES)
                 L.(vl_hi)   L.(vl_ohi)   (L.(vl_ohi) + 4) /\
  range_disjoint L.(vl_mem)  L.(vl_omem)  (L.(vl_omem) + VM_MEM_BYTES)
                 L.(vl_out)  L.(vl_oout)  (L.(vl_oout) + 24) /\
  range_disjoint L.(vl_hi)   L.(vl_ohi)   (L.(vl_ohi) + 4)
                 L.(vl_out)  L.(vl_oout)  (L.(vl_oout) + 24) /\
  L.(vl_regs) <> L.(vl_code) /\
  L.(vl_regs) <> L.(vl_mem) /\
  L.(vl_regs) <> L.(vl_hi) /\
  L.(vl_regs) <> L.(vl_out).

(* Every byte outside regs, mem[ro_end..8MiB), *mem_hi, and *out is untouched *)
Definition outside_vm_writes (L : VmLayout) (b : block) (p : Z) : Prop :=
  b <> L.(vl_regs) /\
  not_in_range L.(vl_mem) (L.(vl_omem) + L.(vl_ro_end)) (L.(vl_omem) + VM_MEM_BYTES) b p /\
  not_in_range L.(vl_hi)  L.(vl_ohi)  (L.(vl_ohi) + 4) b p /\
  not_in_range L.(vl_out) L.(vl_oout) (L.(vl_oout) + 24) b p.

Definition vm_run_env (b_regs : block) : env :=
  PTree.set _regs (b_regs, tarray tulong 16) empty_env.

Lemma blocks_of_vm_run_env : forall b_regs,
  blocks_of_env ge (vm_run_env b_regs) = (b_regs, 0, 128) :: nil.
Proof.
  intros b_regs.
  unfold blocks_of_env, vm_run_env, empty_env.
  assert (Hel : PTree.elements (PTree.set _regs (b_regs, tarray tulong 16) (PTree.empty (block * type))) =
                (_regs, (b_regs, tarray tulong 16)) :: nil).
  { vm_compute. reflexivity. }
  rewrite Hel. reflexivity.
Qed.

Definition le_loop_inv (L : VmLayout) (pc fl used : Z) (le : temp_env) : Prop :=
  le!_code     = Some (Vptr L.(vl_code) (Ptrofs.repr L.(vl_ocode))) /\
  le!_n_instrs = Some (Vint (Int.repr L.(vl_ni))) /\
  le!_mem      = Some (Vptr L.(vl_mem) (Ptrofs.repr L.(vl_omem))) /\
  le!_ro_end   = Some (Vint (Int.repr L.(vl_ro_end))) /\
  le!_mem_hi   = Some (Vptr L.(vl_hi) (Ptrofs.repr L.(vl_ohi))) /\
  le!_out      = Some (Vptr L.(vl_out) (Ptrofs.repr L.(vl_oout))) /\
  le!_fl       = Some (Vlong (Int64.repr fl)) /\
  le!_used     = Some (Vlong (Int64.repr used)) /\
  le!_pc       = Some (Vint (Int.repr pc)).

Definition le_fetched_inv (L : VmLayout) (pc fl1 used1 op dst a b : Z) (le : temp_env) : Prop :=
  le_loop_inv L pc fl1 used1 le /\
  le!_op    = Some (Vint (Int.repr op)) /\
  le!_dst   = Some (Vint (Int.repr dst)) /\
  le!_a     = Some (Vint (Int.repr a)) /\
  le!_b     = Some (Vint (Int.repr b)) /\
  le!_imm16 = Some (Vint (Int.repr (a + 256 * b))).

Definition vm_mem_inv (L : VmLayout) (st : VmState) (m : mem) : Prop :=
  st.(vs_ro_end) = L.(vl_ro_end) /\
  byte_array_ro m L.(vl_code) L.(vl_ocode) (4 * L.(vl_ni)) L.(vl_code_fn) /\
  byte_array_rw m L.(vl_mem) L.(vl_omem) VM_MEM_BYTES st.(vs_mem) /\
  regs_at m L.(vl_regs) st.(vs_regs) /\
  u32_cell_rw m L.(vl_hi) L.(vl_ohi) st.(vs_mem_hi) /\
  vm_out_writable m L.(vl_out) L.(vl_oout).

Definition vm_loop_inv (L : VmLayout) (st : VmState) (fl used : Z)
                       (le : temp_env) (m : mem) : Prop :=
  0 <= st.(vs_pc) <= 65536 /\
  0 <= fl /\ 0 <= used /\ fl + used <= Int64.max_unsigned /\
  le_loop_inv L st.(vs_pc) fl used le /\
  vm_mem_inv L st m.

Definition vm_halt_post (L : VmLayout) (res : VmResult) (m0 m_end : mem) : Prop :=
  byte_array_rw m_end L.(vl_mem) L.(vl_omem) VM_MEM_BYTES res.(vr_mem) /\
  u32_cell_rw m_end L.(vl_hi) L.(vl_ohi) res.(vr_mem_hi) /\
  vm_out_at m_end L.(vl_out) L.(vl_oout)
    (vm_status_to_Z res.(vr_status)) (vm_trap_to_Z res.(vr_trap))
    res.(vr_pc) res.(vr_fuel_used) /\
  Mem.unchanged_on (outside_vm_writes L) m0 m_end.

(* -------------------------------------------------------------------------- *)
(* 2. Helper lemmas for framing, temp_env updates, regs access, and vm_ret    *)
(* -------------------------------------------------------------------------- *)

Lemma le_loop_inv_set_scratch : forall L pc fl used le id v,
  id <> _code -> id <> _n_instrs -> id <> _mem -> id <> _ro_end ->
  id <> _mem_hi -> id <> _out -> id <> _fl -> id <> _used -> id <> _pc ->
  le_loop_inv L pc fl used le ->
  le_loop_inv L pc fl used (PTree.set id v le).
Proof.
  intros L pc fl used le id v H1 H2 H3 H4 H5 H6 H7 H8 H9
         (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9).
  repeat split; rewrite PTree.gso by congruence; assumption.
Qed.

Lemma le_loop_inv_set_pc : forall L pc pc' fl used le,
  le_loop_inv L pc fl used le ->
  le_loop_inv L pc' fl used (PTree.set _pc (Vint (Int.repr pc')) le).
Proof.
  intros L pc pc' fl used le (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9).
  repeat split; try (rewrite PTree.gso by discriminate; assumption).
  rewrite PTree.gss. reflexivity.
Qed.

Lemma le_fetched_inv_set_scratch : forall L pc fl1 used1 op dst a b le id v,
  id <> _code -> id <> _n_instrs -> id <> _mem -> id <> _ro_end ->
  id <> _mem_hi -> id <> _out -> id <> _fl -> id <> _used -> id <> _pc ->
  id <> _op -> id <> _dst -> id <> _a -> id <> _b -> id <> _imm16 ->
  le_fetched_inv L pc fl1 used1 op dst a b le ->
  le_fetched_inv L pc fl1 used1 op dst a b (PTree.set id v le).
Proof.
  intros L pc fl1 used1 op dst a b le id v
         H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
         (Hloop & F1 & F2 & F3 & F4 & F5).
  refine (conj (le_loop_inv_set_scratch _ _ _ _ _ _ _ H1 H2 H3 H4 H5 H6 H7 H8 H9 Hloop) _).
  repeat split; rewrite PTree.gso by congruence; assumption.
Qed.

Lemma unchanged_on_outside_of_regs : forall L m m',
  Mem.unchanged_on (fun b _ => b <> L.(vl_regs)) m m' ->
  Mem.unchanged_on (outside_vm_writes L) m m'.
Proof.
  intros L m m' H. eapply Mem.unchanged_on_implies; [exact H |].
  intros b p [Hne _] _. exact Hne.
Qed.

Lemma unchanged_on_outside_of_mem : forall L ea w m m',
  L.(vl_ro_end) <= ea -> ea + w <= VM_MEM_BYTES ->
  Mem.unchanged_on (not_in_range L.(vl_mem) (L.(vl_omem) + ea) (L.(vl_omem) + ea + w)) m m' ->
  Mem.unchanged_on (outside_vm_writes L) m m'.
Proof.
  intros L ea w m m' Hro Hhi H. eapply Mem.unchanged_on_implies; [exact H |].
  intros b p (_ & [Hne | [Hlt | Hge]] & _ & _) _; unfold not_in_range;
  [left; exact Hne | right; left; lia | right; right; lia].
Qed.

Lemma unchanged_on_outside_of_hi : forall L m m',
  Mem.unchanged_on (not_in_range L.(vl_hi) L.(vl_ohi) (L.(vl_ohi) + 4)) m m' ->
  Mem.unchanged_on (outside_vm_writes L) m m'.
Proof.
  intros L m m' H. eapply Mem.unchanged_on_implies; [exact H |].
  intros b p (_ & _ & Hhi & _) _. exact Hhi.
Qed.

Lemma unchanged_on_outside_of_out : forall L m m',
  Mem.unchanged_on (not_in_range L.(vl_out) L.(vl_oout) (L.(vl_oout) + 24)) m m' ->
  Mem.unchanged_on (outside_vm_writes L) m m'.
Proof.
  intros L m m' H. eapply Mem.unchanged_on_implies; [exact H |].
  intros b p (_ & _ & _ & Hout) _. exact Hout.
Qed.

Lemma vm_mem_inv_regs_upd : forall L st m r' m',
  VmLayoutValid L ->
  vm_mem_inv L st m ->
  regs_at m' L.(vl_regs) r' ->
  Mem.unchanged_on (fun b _ => b <> L.(vl_regs)) m m' ->
  vm_mem_inv L {| vs_regs := r'; vs_mem := st.(vs_mem); vs_pc := st.(vs_pc);
                  vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} m'.
Proof.
  intros L st m r' m' (_&_&_&_&_&_&_&_&Hrc&Hrm&Hrh&Hro)
         (Hroe & Hcode & Hmem & Hregs & Hhi & Hout) Hregs' Hunc.
  refine (conj Hroe (conj _ (conj _ (conj Hregs' (conj _ _))))).
  - eapply byte_array_ro_unchanged; [exact Hunc | intros; congruence | exact Hcode].
  - eapply byte_array_rw_unchanged; [exact Hunc | intros; congruence | exact Hmem].
  - eapply u32_cell_rw_unchanged; [exact Hunc | intros; congruence | exact Hhi].
  - eapply vm_out_writable_unchanged; [exact Hunc | intros; congruence | exact Hout].
Qed.

Lemma vm_mem_inv_mem_upd : forall L st m mem' m' ea w,
  VmLayoutValid L ->
  vm_mem_inv L st m ->
  0 <= ea -> ea + w <= VM_MEM_BYTES ->
  byte_array_rw m' L.(vl_mem) L.(vl_omem) VM_MEM_BYTES mem' ->
  Mem.unchanged_on (not_in_range L.(vl_mem) (L.(vl_omem) + ea) (L.(vl_omem) + ea + w)) m m' ->
  vm_mem_inv L {| vs_regs := st.(vs_regs); vs_mem := mem'; vs_pc := st.(vs_pc);
                  vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} m'.
Proof.
  intros L st m mem' m' ea w (_&_&Hcm&_&_&Hmh&Hmo&_&_&Hrm&_&_)
         (Hroe & Hcode & Hmem & Hregs & Hhi & Hout) Hea Hw Hmem' Hunc.
  refine (conj Hroe (conj _ (conj Hmem' (conj _ (conj _ _))))).
  - eapply byte_array_ro_unchanged; [exact Hunc | | exact Hcode].
    intros i Hi. destruct Hcm as [Hne|[Hlt|Hge]]; unfold not_in_range;
    [left; exact Hne | right; left; lia | right; right; lia].
  - eapply regs_at_unchanged; [exact Hunc | | exact Hregs].
    intros p _. left. exact Hrm.
  - eapply u32_cell_rw_unchanged; [exact Hunc | | exact Hhi].
    intros p Hp. destruct Hmh as [Hne|[Hlt|Hge]]; unfold not_in_range;
    [left; congruence | right; right; lia | right; left; lia].
  - eapply vm_out_writable_unchanged; [exact Hunc | | exact Hout].
    intros p Hp. destruct Hmo as [Hne|[Hlt|Hge]]; unfold not_in_range;
    [left; congruence | right; right; lia | right; left; lia].
Qed.

Lemma vm_mem_inv_hi_upd : forall L st m hi' m',
  VmLayoutValid L ->
  vm_mem_inv L st m ->
  u32_cell_rw m' L.(vl_hi) L.(vl_ohi) hi' ->
  Mem.unchanged_on (not_in_range L.(vl_hi) L.(vl_ohi) (L.(vl_ohi) + 4)) m m' ->
  vm_mem_inv L {| vs_regs := st.(vs_regs); vs_mem := st.(vs_mem); vs_pc := st.(vs_pc);
                  vs_ro_end := st.(vs_ro_end); vs_mem_hi := hi' |} m'.
Proof.
  intros L st m hi' m' (_&_&_&Hch&_&Hmh&_&Hho&_&_&Hrh&_)
         (Hroe & Hcode & Hmem & Hregs & Hhi & Hout) Hhi' Hunc.
  refine (conj Hroe (conj _ (conj _ (conj _ (conj Hhi' _))))).
  - eapply byte_array_ro_unchanged; [exact Hunc | | exact Hcode].
    intros i Hi. destruct Hch as [Hne|[Hlt|Hge]]; unfold not_in_range;
    [left; exact Hne | right; left; lia | right; right; lia].
  - eapply byte_array_rw_unchanged; [exact Hunc | | exact Hmem].
    intros i Hi. destruct Hmh as [Hne|[Hlt|Hge]]; unfold not_in_range;
    [left; exact Hne | right; left; lia | right; right; lia].
  - eapply regs_at_unchanged; [exact Hunc | | exact Hregs].
    intros p _. left. exact Hrh.
  - eapply vm_out_writable_unchanged; [exact Hunc | | exact Hout].
    intros p Hp. destruct Hho as [Hne|[Hlt|Hge]]; unfold not_in_range;
    [left; congruence | right; right; lia | right; left; lia].
Qed.

(* Global function reference inside f_vm_run (where e = vm_run_env b_regs) *)
Lemma eval_vm_global_fun : forall b_regs le m id ty b,
  id <> _regs ->
  Genv.find_symbol ge id = Some b ->
  access_mode ty = By_reference ->
  eval_expr ge (vm_run_env b_regs) le m (Evar id ty) (Vptr b Ptrofs.zero).
Proof.
  intros b_regs le m id ty b Hne Hsym Hacc.
  eapply eval_Elvalue.
  - eapply eval_Evar_global; [unfold vm_run_env; rewrite PTree.gso by exact Hne; apply PTree.gempty | exact Hsym].
  - apply deref_loc_reference. exact Hacc.
Qed.

(* Loading regs[idx] for index temp of type tuchar or tuint *)
Lemma eval_regs_addr : forall b_regs le m id ty idx,
  (ty = tuchar \/ ty = tuint) ->
  le!id = Some (Vint (Int.repr idx)) ->
  0 <= idx < 16 ->
  eval_expr ge (vm_run_env b_regs) le m
    (Ebinop Oadd (Evar _regs (tarray tulong 16)) (Etempvar id ty) (tptr tulong))
    (Vptr b_regs (Ptrofs.repr (8 * idx))).
Proof.
  intros b_regs le m id ty idx Hty Hle Hidx.
  eapply eval_Ebinop.
  - eapply eval_Elvalue.
    + apply eval_Evar_local. unfold vm_run_env. rewrite PTree.gss. reflexivity.
    + apply deref_loc_reference. reflexivity.
  - apply eval_Etempvar. exact Hle.
  - destruct Hty as [-> | ->].
    + simpl. unfold Cop.sem_add, Cop.sem_add_ptr_int. simpl.
      rewrite ptrofs_of_ints_repr by (change Int.max_signed with 2147483647; lia).
      rewrite Ptrofs.add_zero_l.
      unfold Ptrofs.mul. rewrite !Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 18446744073709551615; lia).
      reflexivity.
    + simpl. unfold Cop.sem_add, Cop.sem_add_ptr_int. simpl.
      rewrite ptrofs_of_intu_repr by (change Int.max_unsigned with 4294967295; lia).
      rewrite Ptrofs.add_zero_l.
      unfold Ptrofs.mul. rewrite !Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 18446744073709551615; lia).
      reflexivity.
Qed.

Lemma eval_regs_load : forall b_regs le m r id ty idx,
  (ty = tuchar \/ ty = tuint) ->
  regs_at m b_regs r ->
  le!id = Some (Vint (Int.repr idx)) ->
  0 <= idx < 16 ->
  eval_expr ge (vm_run_env b_regs) le m
    (Ederef (Ebinop Oadd (Evar _regs (tarray tulong 16)) (Etempvar id ty) (tptr tulong)) tulong)
    (Vlong (r idx)).
Proof.
  intros b_regs le m r id ty idx Hty (_ & _ & Hld) Hle Hidx.
  eapply eval_Elvalue.
  - apply eval_Ederef. eapply eval_regs_addr; eauto.
  - eapply deref_loc_value; [reflexivity |].
    cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 18446744073709551615; lia).
    apply Hld. exact Hidx.
Qed.

Lemma exec_regs_store : forall L st m le id ty idx a2 v2 v,
  VmLayoutValid L ->
  vm_mem_inv L st m ->
  (ty = tuchar \/ ty = tuint) ->
  le!id = Some (Vint (Int.repr idx)) ->
  0 <= idx < 16 ->
  eval_expr ge (vm_run_env L.(vl_regs)) le m a2 v2 ->
  sem_cast v2 (typeof a2) tulong m = Some (Vlong v) ->
  exists m',
    exec_stmt ge f_vm_run (vm_run_env L.(vl_regs))
      (Sassign
        (Ederef (Ebinop Oadd (Evar _regs (tarray tulong 16)) (Etempvar id ty) (tptr tulong)) tulong)
        a2)
      le m le m' /\
    vm_mem_inv L {| vs_regs := reg_upd st.(vs_regs) idx v;
                    vs_mem := st.(vs_mem); vs_pc := st.(vs_pc);
                    vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} m' /\
    Mem.unchanged_on (outside_vm_writes L) m m'.
Proof.
  intros L st m le id ty idx a2 v2 v Hval Hinv Hty Hle Hidx Heval Hcast.
  pose proof Hinv as (_ & _ & _ & Hregs & _ & _).
  destruct (regs_at_store m L.(vl_regs) st.(vs_regs) idx v Hregs Hidx)
    as [m' [Hst [Hregs' Hunc]]].
  exists m'.
  refine (conj _ (conj (vm_mem_inv_regs_upd L st m _ m' Hval Hinv Hregs' Hunc)
                       (unchanged_on_outside_of_regs L m m' Hunc))).
  eapply exec_assign.
  - apply eval_Ederef. eapply eval_regs_addr; eauto.
  - exact Heval.
  - exact Hcast.
  - eapply assign_loc_value; [reflexivity |].
    cbn [Mem.storev]. rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 18446744073709551615; lia).
    exact Hst.
Qed.

(* Reusable early-return lemma for ALL 16 `return vm_ret(out, ...)` sites *)
Lemma exec_vm_ret_return : forall L st m le tmp e_st e_trap e_pc e_used
                                  st_code trap_code pc_val used_val,
  VmLayoutValid L ->
  vm_mem_inv L st m ->
  le!_out = Some (Vptr L.(vl_out) (Ptrofs.repr L.(vl_oout))) ->
  0 <= vm_status_to_Z st_code <= Int.max_unsigned ->
  0 <= vm_trap_to_Z trap_code <= Int.max_unsigned ->
  0 <= pc_val <= Int.max_unsigned ->
  0 <= used_val <= Int64.max_unsigned ->
  eval_exprlist ge (vm_run_env L.(vl_regs)) le m
    (Etempvar _out (tptr (Tstruct __323 noattr)) :: e_st :: e_trap :: e_pc :: e_used :: nil)
    (tptr (Tstruct __323 noattr) :: tuint :: tuint :: tuint :: tulong :: nil)
    (Vptr L.(vl_out) (Ptrofs.repr L.(vl_oout)) ::
     Vint (Int.repr (vm_status_to_Z st_code)) ::
     Vint (Int.repr (vm_trap_to_Z trap_code)) ::
     Vint (Int.repr pc_val) ::
     Vlong (Int64.repr used_val) :: nil) ->
  exists m_end,
    exec_stmt_ret ge f_vm_run (vm_run_env L.(vl_regs))
      (Ssequence
        (Scall (Some tmp)
          (Evar _vm_ret (Tfunction
            (tptr (Tstruct __323 noattr) :: tuint :: tuint :: tuint :: tulong :: nil)
            tuint cc_default))
          (Etempvar _out (tptr (Tstruct __323 noattr)) :: e_st :: e_trap :: e_pc :: e_used :: nil))
        (Sreturn (Some (Etempvar tmp tuint))))
      le m (Vint (Int.repr (vm_status_to_Z st_code))) m_end /\
    vm_halt_post L
      {| vr_status := st_code; vr_trap := trap_code; vr_pc := pc_val;
         vr_fuel_used := used_val; vr_mem := st.(vs_mem); vr_mem_hi := st.(vs_mem_hi) |}
      m m_end.
Proof.
  intros L st m le tmp e_st e_trap e_pc e_used st_code trap_code pc_val used_val
         Hval Hinv Hout_le Hst Htr Hpc Hused Hargs.
  destruct find_funct_vm_ret as [b_ret [Hsym_ret Hfun_ret]].
  destruct Hval as (_&_&_&_&_&Hmh&Hmo&Hho&Hrc&Hrm&Hrh&Hro).
  destruct Hinv as (Hroe & Hcode & Hmem & Hregs & Hhi & Hout).
  destruct (f_vm_ret_correct m L.(vl_out) L.(vl_oout)
              (vm_status_to_Z st_code) (vm_trap_to_Z trap_code) pc_val used_val
              Hout Hst Htr Hpc Hused)
    as [m1 [Hcall1 [Hout1 Hunc1]]].
  assert (Hregs1 : regs_at m1 L.(vl_regs) st.(vs_regs)).
  { eapply regs_at_unchanged; [exact Hunc1 | intros p _; left; exact Hro | exact Hregs]. }
  destruct (regs_free m1 L.(vl_regs) st.(vs_regs) Hregs1) as [m2 [Hfree2 Hunc2]].
  exists m2.
  assert (Hunc_all : Mem.unchanged_on (outside_vm_writes L) m m2).
  { eapply Mem.unchanged_on_trans.
    - apply unchanged_on_outside_of_out. exact Hunc1.
    - apply unchanged_on_outside_of_regs. exact Hunc2. }
  assert (Hmem2 : byte_array_rw m2 L.(vl_mem) L.(vl_omem) VM_MEM_BYTES st.(vs_mem)).
  { eapply byte_array_rw_unchanged; [exact Hunc2 | intros; congruence |].
    eapply byte_array_rw_unchanged; [exact Hunc1 | | exact Hmem].
    intros i Hi. destruct Hmo as [Hne|[Hlt|Hge]]; unfold not_in_range;
    [left; exact Hne | right; left; lia | right; right; lia]. }
  assert (Hhi2 : u32_cell_rw m2 L.(vl_hi) L.(vl_ohi) st.(vs_mem_hi)).
  { eapply u32_cell_rw_unchanged; [exact Hunc2 | intros; congruence |].
    eapply u32_cell_rw_unchanged; [exact Hunc1 | | exact Hhi].
    intros p Hp. destruct Hho as [Hne|[Hlt|Hge]]; unfold not_in_range;
    [left; exact Hne | right; left; lia | right; right; lia]. }
  assert (Hout2 : vm_out_at m2 L.(vl_out) L.(vl_oout)
                    (vm_status_to_Z st_code) (vm_trap_to_Z trap_code) pc_val used_val).
  { destruct Hout1 as (Hw1 & L0 & L4 & L8 & L12 & L16).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    - eapply vm_out_writable_unchanged; [exact Hunc2 | intros; congruence | exact Hw1].
    - eapply Mem.load_unchanged_on; [exact Hunc2 | intros; congruence | exact L0].
    - eapply Mem.load_unchanged_on; [exact Hunc2 | intros; congruence | exact L4].
    - eapply Mem.load_unchanged_on; [exact Hunc2 | intros; congruence | exact L8].
    - eapply Mem.load_unchanged_on; [exact Hunc2 | intros; congruence | exact L12].
    - eapply Mem.load_unchanged_on; [exact Hunc2 | intros; congruence | exact L16]. }
  split.
  - eapply exec_seq_ret2.
    + eapply exec_call_stmt with (fd := Internal f_vm_ret);
        [reflexivity
        | apply eval_vm_global_fun; [discriminate | exact Hsym_ret | reflexivity]
        | exact Hargs | exact Hfun_ret | reflexivity | exact Hcall1].
    + eapply exec_return_some with (v := Vint (Int.repr (vm_status_to_Z st_code))).
      * apply eval_Etempvar. simpl. rewrite PTree.gss. reflexivity.
      * c_eval. reflexivity.
      * rewrite blocks_of_vm_run_env. simpl. rewrite Hfree2. reflexivity.
  - exact (conj Hmem2 (conj Hhi2 (conj Hout2 Hunc_all))).
Qed.

(* Convenient expression-list builder for standard `vm_ret(out, st, trap, pc, used)` *)
Lemma eval_vm_ret_args_std : forall L pc fl used le m st_z trap_z,
  le_loop_inv L pc fl used le ->
  eval_exprlist ge (vm_run_env L.(vl_regs)) le m
    (Etempvar _out (tptr (Tstruct __323 noattr)) ::
     Econst_int (Int.repr st_z) tint ::
     Econst_int (Int.repr trap_z) tint ::
     Etempvar _pc tuint ::
     Etempvar _used tulong :: nil)
    (tptr (Tstruct __323 noattr) :: tuint :: tuint :: tuint :: tulong :: nil)
    (Vptr L.(vl_out) (Ptrofs.repr L.(vl_oout)) ::
     Vint (Int.repr st_z) ::
     Vint (Int.repr trap_z) ::
     Vint (Int.repr pc) ::
     Vlong (Int64.repr used) :: nil).
Proof.
  intros L pc fl used le m st_z trap_z (_&_&_&_&_&Hout&_&Hused&Hpc).
  econstructor; [apply eval_Etempvar; exact Hout | reflexivity |].
  econstructor; [apply eval_Econst_int | c_eval; reflexivity |].
  econstructor; [apply eval_Econst_int | c_eval; reflexivity |].
  econstructor; [apply eval_Etempvar; exact Hpc | c_eval; reflexivity |].
  econstructor; [apply eval_Etempvar; exact Hused | c_eval; reflexivity |].
  constructor.
Qed.

(* -------------------------------------------------------------------------- *)
(* 3. Structural AST projections of f_vm_run (definitionally exact, zero copy)*)
(* -------------------------------------------------------------------------- *)

Definition seq_l (s : statement) : statement :=
  match s with Ssequence s1 _ => s1 | _ => Sskip end.
Definition seq_r (s : statement) : statement :=
  match s with Ssequence _ s2 => s2 | _ => Sskip end.
Definition if_t (s : statement) : statement :=
  match s with Sifthenelse _ s1 _ => s1 | _ => Sskip end.
Definition if_e (s : statement) : statement :=
  match s with Sifthenelse _ _ s2 => s2 | _ => Sskip end.
Definition loop_b (s : statement) : statement :=
  match s with Sloop s1 _ => s1 | _ => Sskip end.

Definition s_vm_loop      : statement := seq_r (seq_r (seq_r (seq_r (seq_r f_vm_run.(fn_body))))).
Definition s_vm_loop_body : statement := loop_b s_vm_loop.

Definition s_dispatch : statement :=
  seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r (seq_r s_vm_loop_body)))))))))).

Definition s_op_const : statement := if_t s_dispatch.
Definition s_op_mov   : statement := if_t (if_e s_dispatch).
Definition s_op_alu   : statement := if_t (if_e (if_e s_dispatch)).
Definition s_op_mem   : statement := if_t (if_e (if_e (if_e s_dispatch))).
Definition s_op_jz    : statement := if_t (if_e (if_e (if_e (if_e s_dispatch)))).
Definition s_op_jmp   : statement := if_t (if_e (if_e (if_e (if_e (if_e s_dispatch))))).
Definition s_op_halt  : statement := if_e (if_e (if_e (if_e (if_e (if_e s_dispatch))))).

(* Integer comparison bridge lemmas *)
Lemma int_ltu_repr : forall x y,
  0 <= x <= Int.max_unsigned ->
  0 <= y <= Int.max_unsigned ->
  Int.ltu (Int.repr x) (Int.repr y) = Z.ltb x y.
Proof.
  intros x y Hx Hy. unfold Int.ltu.
  rewrite !Int.unsigned_repr by assumption.
  destruct (zlt x y); destruct (Z.ltb_spec x y); try lia; reflexivity.
Qed.

Lemma int_eq_repr : forall x y,
  0 <= x <= Int.max_unsigned ->
  0 <= y <= Int.max_unsigned ->
  Int.eq (Int.repr x) (Int.repr y) = Z.eqb x y.
Proof.
  intros x y Hx Hy. unfold Int.eq.
  rewrite !Int.unsigned_repr by assumption.
  destruct (zeq x y); destruct (Z.eqb_spec x y); try lia; reflexivity.
Qed.

Lemma int64_ltu_repr : forall x y,
  0 <= x <= Int64.max_unsigned ->
  0 <= y <= Int64.max_unsigned ->
  Int64.ltu (Int64.repr x) (Int64.repr y) = Z.ltb x y.
Proof.
  intros x y Hx Hy. unfold Int64.ltu.
  rewrite !Int64.unsigned_repr by assumption.
  destruct (zlt x y); destruct (Z.ltb_spec x y); try lia; reflexivity.
Qed.

Lemma int64_eq_repr : forall x y,
  0 <= x <= Int64.max_unsigned ->
  0 <= y <= Int64.max_unsigned ->
  Int64.eq (Int64.repr x) (Int64.repr y) = Z.eqb x y.
Proof.
  intros x y Hx Hy. unfold Int64.eq.
  rewrite !Int64.unsigned_repr by assumption.
  destruct (zeq x y); destruct (Z.eqb_spec x y); try lia; reflexivity.
Qed.

Lemma int_add_repr : forall x y,
  Int.add (Int.repr x) (Int.repr y) = Int.repr (x + y).
Proof. intros. unfold Int.add. apply Int.eqm_samerepr. apply Int.eqm_add; apply Int.eqm_sym, Int.eqm_unsigned_repr. Qed.

Lemma int_sub_repr : forall x y,
  Int.sub (Int.repr x) (Int.repr y) = Int.repr (x - y).
Proof. intros. unfold Int.sub. apply Int.eqm_samerepr. apply Int.eqm_sub; apply Int.eqm_sym, Int.eqm_unsigned_repr. Qed.

Lemma int_mul_repr : forall x y,
  Int.mul (Int.repr x) (Int.repr y) = Int.repr (x * y).
Proof. intros. unfold Int.mul. apply Int.eqm_samerepr. apply Int.eqm_mult; apply Int.eqm_sym, Int.eqm_unsigned_repr. Qed.

Lemma int64_add_repr : forall x y,
  Int64.add (Int64.repr x) (Int64.repr y) = Int64.repr (x + y).
Proof. intros. unfold Int64.add. apply Int64.eqm_samerepr. apply Int64.eqm_add; apply Int64.eqm_sym, Int64.eqm_unsigned_repr. Qed.

Lemma int64_sub_repr : forall x y,
  Int64.sub (Int64.repr x) (Int64.repr y) = Int64.repr (x - y).
Proof. intros. unfold Int64.sub. apply Int64.eqm_samerepr. apply Int64.eqm_sub; apply Int64.eqm_sym, Int64.eqm_unsigned_repr. Qed.

(* Fast temp-lookup helper *)
Ltac lookup_t :=
  repeat (rewrite PTree.gso by discriminate);
  try (rewrite PTree.gss; reflexivity);
  eassumption.

(* -------------------------------------------------------------------------- *)
(* 4. Per-opcode-group refinement lemmas                                      *)
(* -------------------------------------------------------------------------- *)

Lemma int64_shl_shl' : forall x y,
  Int64.shl x (Int64.repr (Int.unsigned y)) = Int64.shl' x y.
Proof.
  intros x y. unfold Int64.shl, Int64.shl'.
  rewrite Int64.unsigned_repr by
    (pose proof (Int.unsigned_range y); change Int.modulus with 4294967296 in H;
     change Int64.max_unsigned with 18446744073709551615; lia).
  reflexivity.
Qed.

(* 4a. Opcode 0: CONST (MOVZ / MOVK, lanes 0..3, bit-7 trap) *)
Lemma step_op_const_correct : forall L st fl1 used1 dst a b le m,
  VmLayoutValid L ->
  vm_mem_inv L st m ->
  0 <= st.(vs_pc) < L.(vl_ni) ->
  0 <= fl1 -> 0 <= used1 -> fl1 + used1 <= Int64.max_unsigned ->
  0 <= dst < 256 -> 0 <= a < 256 -> 0 <= b < 256 ->
  le_fetched_inv L st.(vs_pc) fl1 used1 0 dst a b le ->
  let imm16 := a + 256 * b in
  let reg := dst mod 16 in
  let sh  := ((dst / 16) mod 4) * 16 in
  let v   := Int64.shl' (Int64.repr imm16) (Int.repr sh) in
  if Z.geb dst 128 then
    exists m_end,
      exec_stmt_ret ge f_vm_run (vm_run_env L.(vl_regs)) s_op_const le m
        (Vint (Int.repr (vm_status_to_Z VM_TRAP))) m_end /\
      vm_halt_post L
        {| vr_status := VM_TRAP; vr_trap := TRAP_BAD_FIELD;
           vr_pc := st.(vs_pc); vr_fuel_used := used1;
           vr_mem := st.(vs_mem); vr_mem_hi := st.(vs_mem_hi) |} m m_end
  else
    let new_val :=
      if Z.eqb ((dst / 64) mod 2) 1 then
        Int64.or (Int64.and (st.(vs_regs) reg)
                            (Int64.not (Int64.shl' (Int64.repr 65535) (Int.repr sh)))) v
      else v in
    let st' := {| vs_regs := reg_upd st.(vs_regs) reg new_val;
                  vs_mem := st.(vs_mem); vs_pc := st.(vs_pc) + 1;
                  vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} in
    exists le' m',
      exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) s_op_const le m le' m' /\
      vm_loop_inv L st' fl1 used1 le' m' /\
      Mem.unchanged_on (outside_vm_writes L) m m'.
Proof.
  intros L st fl1 used1 dst a b le m Hval Hinv Hpc Hfl1 Hused1 Hsum Hdst Ha Hb Hle.
  set (imm16 := a + 256 * b).
  set (reg := dst mod 16).
  set (sh := ((dst / 16) mod 4) * 16).
  set (v := Int64.shl' (Int64.repr imm16) (Int.repr sh)).
  assert (Hni_max : L.(vl_ni) <= MAX_CHK_INSTRS) by (destruct Hval; lia).
  assert (Hreg_r : 0 <= reg < 16) by (unfold reg; apply Z.mod_pos_bound; lia).
  assert (Hlane_r : 0 <= (dst / 16) mod 4 < 4) by (apply Z.mod_pos_bound; lia).
  assert (Hsh_r : 0 <= sh <= 48) by (unfold sh; lia).
  assert (Hsh_lt64 : Int.ltu (Int.repr sh) Int64.iwordsize' = true).
  { unfold Int.ltu. rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
    change (Int.unsigned Int64.iwordsize') with 64. rewrite zlt_true by lia. reflexivity. }
  assert (Himm_r : 0 <= imm16 < 65536) by (unfold imm16; lia).
  pose proof Hle as (Hloop & Lop & Ldst & La & Lb & Limm).
  (* Step 1: reg = dst & 15; sh = ((dst >> 4) & 3) * 16; v = (u64)imm16 << sh *)
  set (le1 := PTree.set _reg (Vint (Int.repr reg)) le).
  set (le2 := PTree.set _sh (Vint (Int.repr sh)) le1).
  set (le3 := PTree.set _v (Vlong v) le2).
  assert (Hle3 : le_fetched_inv L (vs_pc st) fl1 used1 0 dst a b le3).
  { apply le_fetched_inv_set_scratch; try discriminate.
    apply le_fetched_inv_set_scratch; try discriminate.
    apply le_fetched_inv_set_scratch; try discriminate. exact Hle. }
  assert (Hpre1 : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) (seq_l s_op_const) le m le1 m).
  { unfold s_op_const, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
    apply exec_set. eapply eval_Ecast.
    - eapply eval_Ebinop; [apply eval_Etempvar; exact Ldst | apply eval_Econst_int | c_eval; reflexivity].
    - c_eval. rewrite const_dst_reg by exact Hdst. reflexivity. }
  assert (Hpre2 : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) (seq_l (seq_r s_op_const)) le1 m le2 m).
  { unfold s_op_const, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
    apply exec_set. eapply eval_Ebinop.
    - eapply eval_Ecast.
      + eapply eval_Ebinop.
        * eapply eval_Ebinop;
            [apply eval_Etempvar; subst le1; rewrite PTree.gso by discriminate; exact Ldst
            | apply eval_Econst_int | c_eval; reflexivity].
        * apply eval_Econst_int.
        * c_eval; reflexivity.
      + c_eval; reflexivity.
    - apply eval_Econst_int.
    - c_eval. rewrite const_dst_lane by exact Hdst. reflexivity. }
  assert (Hpre3 : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) (seq_l (seq_r (seq_r s_op_const))) le2 m le3 m).
  { unfold s_op_const, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
    apply exec_set. eapply eval_Ebinop.
    - eapply eval_Ecast.
      + apply eval_Etempvar. subst le2 le1. rewrite !PTree.gso by discriminate. exact Limm.
      + c_eval. rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). reflexivity.
    - apply eval_Etempvar. subst le2. rewrite PTree.gss. reflexivity.
    - c_eval. rewrite Hsh_lt64, int64_shl_shl'. reflexivity. }
  assert (Hle3_reg : le3!_reg = Some (Vint (Int.repr reg)))
    by (subst le3 le2 le1; rewrite !PTree.gso by discriminate; rewrite PTree.gss; reflexivity).
  assert (Hle3_sh : le3!_sh = Some (Vint (Int.repr sh)))
    by (subst le3 le2; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity).
  assert (Hle3_v : le3!_v = Some (Vlong v))
    by (subst le3; rewrite PTree.gss; reflexivity).
  assert (Hle3_dst : le3!_dst = Some (Vint (Int.repr dst)))
    by (destruct Hle3 as (_ & _ & Hd & _); exact Hd).
  assert (Hs_eq : s_op_const =
    Ssequence (seq_l s_op_const)
      (Ssequence (seq_l (seq_r s_op_const))
        (Ssequence (seq_l (seq_r (seq_r s_op_const)))
                   (seq_r (seq_r (seq_r s_op_const)))))).
  { reflexivity. }
  destruct (Z.geb dst 128) eqn:Hbit7.
  - (* TRAP_BAD_FIELD: bit 7 is set *)
    destruct Hle3 as (Hloop3 & _).
    destruct (exec_vm_ret_return L st m le3 _t'5
                (Econst_int (Int.repr 3) tint) (Econst_int (Int.repr 3) tint)
                (Etempvar _pc tuint) (Etempvar _used tulong)
                VM_TRAP TRAP_BAD_FIELD st.(vs_pc) used1
                Hval Hinv (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop3))))))
                ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                ltac:(unfold MAX_CHK_INSTRS in *; change Int.max_unsigned with 4294967295; lia)
                ltac:(lia)
                (eval_vm_ret_args_std L _ _ _ _ _ 3 3 Hloop3))
      as [m_end [Hret Hpost]].
    exists m_end. split; [| exact Hpost].
    rewrite Hs_eq.
    eapply exec_seq_ret2; [exact Hpre1 |].
    eapply exec_seq_ret2; [exact Hpre2 |].
    eapply exec_seq_ret2; [exact Hpre3 |].
    unfold s_op_const, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
    eapply exec_seq_ret1.
    eapply exec_ifthenelse_ret_true; [| | exact Hret].
    + eapply eval_Ebinop; [apply eval_Etempvar; exact Hle3_dst | apply eval_Econst_int | c_eval; reflexivity].
    + c_eval. rewrite const_dst_bit7 by exact Hdst. rewrite Hbit7. reflexivity.
  - (* Valid CONST: bit 7 == 0, execute MOVZ or MOVK and pc++ *)
    set (new_val :=
      if Z.eqb ((dst / 64) mod 2) 1 then
        Int64.or (Int64.and (st.(vs_regs) reg)
                            (Int64.not (Int64.shl' (Int64.repr 65535) (Int.repr sh)))) v
      else v).
    set (le_t6 :=
      if Z.eqb ((dst / 64) mod 2) 1 then
        PTree.set _t'6 (Vlong new_val) (PTree.set _t'43 (Vlong (st.(vs_regs) reg)) le3)
      else PTree.set _t'6 (Vlong new_val) le3).
    assert (Hle_t6_loop : le_loop_inv L st.(vs_pc) fl1 used1 le_t6).
    { unfold le_t6. destruct (Z.eqb ((dst / 64) mod 2) 1);
      repeat (apply le_loop_inv_set_scratch; try discriminate); exact Hloop. }
    assert (Hle_t6_reg : le_t6!_reg = Some (Vint (Int.repr reg))).
    { unfold le_t6. destruct (Z.eqb ((dst / 64) mod 2) 1);
      rewrite !PTree.gso by discriminate; exact Hle3_reg. }
    assert (Hle_t6_v : le_t6!_t'6 = Some (Vlong new_val)).
    { unfold le_t6. destruct (Z.eqb ((dst / 64) mod 2) 1); rewrite PTree.gss; reflexivity. }
    destruct (exec_regs_store L st m le_t6 _reg tuint reg (Etempvar _t'6 tulong) (Vlong new_val) new_val
                Hval Hinv (or_intror eq_refl) Hle_t6_reg Hreg_r
                (eval_Etempvar _ _ _ _ _ _ _ Hle_t6_v) ltac:(c_eval; reflexivity))
      as [m' [Hst_reg [Hinv' Hunc']]].
    set (le_end := PTree.set _pc (Vint (Int.repr (st.(vs_pc) + 1))) le_t6).
    exists le_end, m'.
    refine (conj _ (conj _ Hunc')).
    + rewrite Hs_eq.
      eapply exec_seq; [exact Hpre1 |].
      eapply exec_seq; [exact Hpre2 |].
      eapply exec_seq; [exact Hpre3 |].
      unfold s_op_const, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      eapply exec_seq.
      * eapply exec_ifthenelse_false; [| | apply exec_skip].
        -- eapply eval_Ebinop; [apply eval_Etempvar; exact Hle3_dst | apply eval_Econst_int | c_eval; reflexivity].
        -- c_eval. rewrite const_dst_bit7 by exact Hdst. rewrite Hbit7. reflexivity.
      * eapply exec_seq.
        -- eapply exec_seq; [| exact Hst_reg].
           destruct (Z.eqb ((dst / 64) mod 2) 1) eqn:Hbit6.
           ++ eapply exec_ifthenelse_true.
              ** eapply eval_Ebinop; [apply eval_Etempvar; exact Hle3_dst | apply eval_Econst_int | c_eval; reflexivity].
              ** c_eval. rewrite const_dst_bit6 by exact Hdst. rewrite Hbit6. reflexivity.
              ** eapply exec_seq.
                 --- apply exec_set.
                     destruct Hinv as (_&_&_&Hregs&_&_).
                     eapply eval_regs_load; [right; reflexivity | exact Hregs | exact Hle3_reg | exact Hreg_r].
                 --- unfold le_t6. apply exec_set.
                     eapply eval_Ecast with (v1 := Vlong new_val); [| c_eval; reflexivity].
                     eapply eval_Ebinop.
                     +++ eapply eval_Ebinop.
                         *** apply eval_Etempvar. rewrite PTree.gss. reflexivity.
                         *** eapply eval_Eunop.
                             ---- eapply eval_Ebinop.
                                  ++++ eapply eval_Ecast; [apply eval_Econst_int | c_eval; reflexivity].
                                  ++++ apply eval_Etempvar. rewrite PTree.gso by discriminate. exact Hle3_sh.
                                  ++++ c_eval. rewrite Hsh_lt64, int64_shl_shl'. reflexivity.
                             ---- c_eval. reflexivity.
                         *** c_eval. reflexivity.
                     +++ apply eval_Etempvar. rewrite PTree.gso by discriminate. exact Hle3_v.
                     +++ c_eval. unfold new_val. reflexivity.
           ++ eapply exec_ifthenelse_false.
              ** eapply eval_Ebinop; [apply eval_Etempvar; exact Hle3_dst | apply eval_Econst_int | c_eval; reflexivity].
              ** c_eval. rewrite const_dst_bit6 by exact Hdst. rewrite Hbit6. reflexivity.
              ** unfold le_t6. apply exec_set.
                 eapply eval_Ecast; [apply eval_Etempvar; exact Hle3_v | c_eval; unfold new_val; reflexivity].
        -- subst le_end. apply exec_set.
           eapply eval_Ebinop.
           ++ apply eval_Etempvar. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hle_t6_loop)))))))).
           ++ apply eval_Econst_int.
           ++ c_eval. rewrite int_add_repr. reflexivity.
    + unfold vm_loop_inv. simpl.
      refine (conj _ (conj Hfl1 (conj Hused1 (conj Hsum (conj _ _))))).
      * unfold MAX_CHK_INSTRS in *. lia.
      * apply le_loop_inv_set_pc with (pc := st.(vs_pc)). exact Hle_t6_loop.
      * destruct Hinv' as (R1&R2&R3&R4&R5&R6). exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 R6))))).
Qed.

(* -------------------------------------------------------------------------- *)
(* 4b. Short-circuit boolean combinators for normalized Clight                *)
(* -------------------------------------------------------------------------- *)

Lemma eval_u8_ge : forall e le m id x y,
  le!id = Some (Vint (Int.repr x)) ->
  0 <= x < 256 -> 0 <= y <= Int.max_unsigned ->
  eval_expr ge e le m
    (Ebinop Oge (Etempvar id tuchar) (Econst_int (Int.repr y) tuint) tint)
    (Val.of_bool (Z.geb x y)).
Proof.
  intros e le m id x y Hle Hx Hy.
  eapply eval_Ebinop; [apply eval_Etempvar; exact Hle | apply eval_Econst_int |].
  c_eval. rewrite int_ltu_repr by (change Int.max_unsigned with 4294967295 in *; lia).
  destruct (Z.ltb_spec x y); destruct (Z.geb_spec x y); try lia; reflexivity.
Qed.

Lemma eval_u8_gt : forall e le m id x y,
  le!id = Some (Vint (Int.repr x)) ->
  0 <= x < 256 -> 0 <= y <= Int.max_unsigned ->
  eval_expr ge e le m
    (Ebinop Ogt (Etempvar id tuchar) (Econst_int (Int.repr y) tuint) tint)
    (Val.of_bool (Z.gtb x y)).
Proof.
  intros e le m id x y Hle Hx Hy.
  eapply eval_Ebinop; [apply eval_Etempvar; exact Hle | apply eval_Econst_int |].
  c_eval. rewrite int_ltu_repr by (change Int.max_unsigned with 4294967295 in *; lia).
  destruct (Z.ltb_spec y x); destruct (Z.gtb_spec x y); try lia; reflexivity.
Qed.

Lemma eval_u8_le : forall e le m id x y,
  le!id = Some (Vint (Int.repr x)) ->
  0 <= x < 256 -> 0 <= y <= Int.max_unsigned ->
  eval_expr ge e le m
    (Ebinop Ole (Etempvar id tuchar) (Econst_int (Int.repr y) tuint) tint)
    (Val.of_bool (Z.leb x y)).
Proof.
  intros e le m id x y Hle Hx Hy.
  eapply eval_Ebinop; [apply eval_Etempvar; exact Hle | apply eval_Econst_int |].
  c_eval. rewrite int_ltu_repr by (change Int.max_unsigned with 4294967295 in *; lia).
  destruct (Z.ltb_spec y x); destruct (Z.leb_spec x y); try lia; reflexivity.
Qed.

Lemma eval_u8_eq : forall e le m id x y,
  le!id = Some (Vint (Int.repr x)) ->
  0 <= x < 256 -> 0 <= y <= Int.max_unsigned ->
  eval_expr ge e le m
    (Ebinop Oeq (Etempvar id tuchar) (Econst_int (Int.repr y) tuint) tint)
    (Val.of_bool (Z.eqb x y)).
Proof.
  intros e le m id x y Hle Hx Hy.
  eapply eval_Ebinop; [apply eval_Etempvar; exact Hle | apply eval_Econst_int |].
  c_eval. rewrite int_eq_repr by (change Int.max_unsigned with 4294967295 in *; lia).
  reflexivity.
Qed.

Lemma eval_u8_ne : forall e le m id x y,
  le!id = Some (Vint (Int.repr x)) ->
  0 <= x < 256 -> 0 <= y <= Int.max_unsigned ->
  eval_expr ge e le m
    (Ebinop One (Etempvar id tuchar) (Econst_int (Int.repr y) tuint) tint)
    (Val.of_bool (negb (Z.eqb x y))).
Proof.
  intros e le m id x y Hle Hx Hy.
  eapply eval_Ebinop; [apply eval_Etempvar; exact Hle | apply eval_Econst_int |].
  c_eval. rewrite int_eq_repr by (change Int.max_unsigned with 4294967295 in *; lia).
  reflexivity.
Qed.

Lemma bool_val_of_bool : forall b m,
  bool_val (Val.of_bool b) tint m = Some b.
Proof. intros [] m; reflexivity. Qed.

Lemma cast_of_bool_tbool : forall b m,
  sem_cast (Val.of_bool b) tint tbool m = Some (Val.of_bool b).
Proof. intros [] m; reflexivity. Qed.

Lemma exec_short_or2 : forall f e le m e1 e2 t (b1 b2 : bool),
  typeof e1 = tint ->
  typeof e2 = tint ->
  eval_expr ge e le m e1 (Val.of_bool b1) ->
  eval_expr ge e le m e2 (Val.of_bool b2) ->
  exec_stmt ge f e
    (Sifthenelse e1 (Sset t (Econst_int (Int.repr 1) tint)) (Sset t (Ecast e2 tbool)))
    le m (PTree.set t (Val.of_bool (orb b1 b2)) le) m.
Proof.
  intros f e le m e1 e2 t b1 b2 Ht1 Ht2 He1 He2.
  destruct b1.
  - eapply exec_ifthenelse_true; [exact He1 | rewrite Ht1; apply bool_val_of_bool |].
    simpl. apply exec_set. apply eval_Econst_int.
  - eapply exec_ifthenelse_false; [exact He1 | rewrite Ht1; apply bool_val_of_bool |].
    simpl. apply exec_set. eapply eval_Ecast; [exact He2 | rewrite Ht2; apply cast_of_bool_tbool].
Qed.

Lemma exec_short_and2 : forall f e le m e1 e2 t (b1 b2 : bool),
  typeof e1 = tint ->
  typeof e2 = tint ->
  eval_expr ge e le m e1 (Val.of_bool b1) ->
  eval_expr ge e le m e2 (Val.of_bool b2) ->
  exec_stmt ge f e
    (Sifthenelse e1 (Sset t (Ecast e2 tbool)) (Sset t (Econst_int (Int.repr 0) tint)))
    le m (PTree.set t (Val.of_bool (andb b1 b2)) le) m.
Proof.
  intros f e le m e1 e2 t b1 b2 Ht1 Ht2 He1 He2.
  destruct b1.
  - eapply exec_ifthenelse_true; [exact He1 | rewrite Ht1; apply bool_val_of_bool |].
    simpl. apply exec_set. eapply eval_Ecast; [exact He2 | rewrite Ht2; apply cast_of_bool_tbool].
  - eapply exec_ifthenelse_false; [exact He1 | rewrite Ht1; apply bool_val_of_bool |].
    simpl. apply exec_set. apply eval_Econst_int.
Qed.

(* -------------------------------------------------------------------------- *)
(* 4c. Opcode 1: MOV                                                          *)
(* -------------------------------------------------------------------------- *)

Lemma step_op_mov_correct : forall L st fl1 used1 dst a b le m,
  VmLayoutValid L ->
  vm_mem_inv L st m ->
  0 <= st.(vs_pc) < L.(vl_ni) ->
  0 <= fl1 -> 0 <= used1 -> fl1 + used1 <= Int64.max_unsigned ->
  0 <= dst < 256 -> 0 <= a < 256 -> 0 <= b < 256 ->
  le_fetched_inv L st.(vs_pc) fl1 used1 1 dst a b le ->
  if orb (orb (Z.geb dst 16) (Z.geb a 16)) (negb (Z.eqb b 0)) then
    exists m_end,
      exec_stmt_ret ge f_vm_run (vm_run_env L.(vl_regs)) s_op_mov le m
        (Vint (Int.repr (vm_status_to_Z VM_TRAP))) m_end /\
      vm_halt_post L
        {| vr_status := VM_TRAP; vr_trap := TRAP_BAD_FIELD;
           vr_pc := st.(vs_pc); vr_fuel_used := used1;
           vr_mem := st.(vs_mem); vr_mem_hi := st.(vs_mem_hi) |} m m_end
  else
    let st' := {| vs_regs := reg_upd st.(vs_regs) dst (st.(vs_regs) a);
                  vs_mem := st.(vs_mem); vs_pc := st.(vs_pc) + 1;
                  vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} in
    exists le' m',
      exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) s_op_mov le m le' m' /\
      vm_loop_inv L st' fl1 used1 le' m' /\
      Mem.unchanged_on (outside_vm_writes L) m m'.
Proof.
  intros L st fl1 used1 dst a b le m Hval Hinv Hpc Hfl1 Hused1 Hsum Hdst Ha Hb Hle.
  assert (Hni_max : L.(vl_ni) <= MAX_CHK_INSTRS) by (destruct Hval; lia).
  pose proof Hle as (Hloop & Lop & Ldst & La & Lb & Limm).
  set (cond1 := orb (Z.geb dst 16) (Z.geb a 16)).
  set (cond2 := orb cond1 (negb (Z.eqb b 0))).
  set (le1 := PTree.set _t'8 (Val.of_bool cond1) le).
  set (le2 := PTree.set _t'9 (Val.of_bool cond2) le1).
  assert (Hle2 : le_fetched_inv L st.(vs_pc) fl1 used1 1 dst a b le2).
  { repeat (apply le_fetched_inv_set_scratch; try discriminate). exact Hle. }
  assert (Hchk : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs))
                   (seq_l (seq_l s_op_mov)) le m le2 m).
  { unfold s_op_mov, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
    eapply exec_seq.
    - apply exec_short_or2; try reflexivity.
      + apply eval_u8_ge; [exact Ldst | exact Hdst | change Int.max_unsigned with 4294967295; lia].
      + apply eval_u8_ge; [exact La | exact Ha | change Int.max_unsigned with 4294967295; lia].
    - apply exec_short_or2; try reflexivity.
      + apply eval_Etempvar. subst le1. rewrite PTree.gss. reflexivity.
      + apply eval_u8_ne; [subst le1; rewrite PTree.gso by discriminate; exact Lb | exact Hb | change Int.max_unsigned with 4294967295; lia]. }
  assert (Hle2_t9 : le2!_t'9 = Some (Val.of_bool cond2))
    by (subst le2; rewrite PTree.gss; reflexivity).
  change (orb (orb (dst >=? 16) (a >=? 16)) (negb (b =? 0))) with cond2.
  destruct cond2 eqn:Hcond.
  - (* TRAP_BAD_FIELD *)
    destruct Hle2 as (Hloop2 & _).
    destruct (exec_vm_ret_return L st m le2 _t'7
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
    change s_op_mov with (Ssequence (Ssequence (seq_l (seq_l s_op_mov)) (seq_r (seq_l s_op_mov))) (seq_r s_op_mov)).
    eapply exec_seq_ret1.
    eapply exec_seq_ret2; [exact Hchk |].
    unfold s_op_mov, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
    eapply exec_ifthenelse_ret_true; [apply eval_Etempvar; exact Hle2_t9 | apply bool_val_of_bool | exact Hret].
  - (* Valid MOV *)
    assert (Hdst16 : 0 <= dst < 16)
      by (unfold cond2, cond1 in Hcond; rewrite !orb_false_iff in Hcond;
          destruct Hcond as [[Hd _] _]; destruct (Z.geb_spec dst 16); [discriminate | lia]).
    assert (Ha16 : 0 <= a < 16)
      by (unfold cond2, cond1 in Hcond; rewrite !orb_false_iff in Hcond;
          destruct Hcond as [[_ Ha'] _]; destruct (Z.geb_spec a 16); [discriminate | lia]).
    set (le3 := PTree.set _t'42 (Vlong (st.(vs_regs) a)) le2).
    assert (Hle3 : le_fetched_inv L st.(vs_pc) fl1 used1 1 dst a b le3).
    { apply le_fetched_inv_set_scratch; try discriminate. exact Hle2. }
    destruct Hle3 as (Hloop3 & _ & Ldst3 & _ & _ & _).
    destruct (exec_regs_store L st m le3 _dst tuchar dst (Etempvar _t'42 tulong)
                (Vlong (st.(vs_regs) a)) (st.(vs_regs) a)
                Hval Hinv (or_introl eq_refl) Ldst3 Hdst16
                (eval_Etempvar _ _ _ _ _ _ _ (PTree.gss _ _ _)) ltac:(c_eval; reflexivity))
      as [m' [Hst_reg [Hinv' Hunc']]].
    set (le_end := PTree.set _pc (Vint (Int.repr (st.(vs_pc) + 1))) le3).
    exists le_end, m'.
    refine (conj _ (conj _ Hunc')).
    + change s_op_mov with (Ssequence (Ssequence (seq_l (seq_l s_op_mov)) (seq_r (seq_l s_op_mov))) (seq_r s_op_mov)).
      eapply exec_seq.
      * eapply exec_seq; [exact Hchk |].
        unfold s_op_mov, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
        eapply exec_ifthenelse_false; [apply eval_Etempvar; exact Hle2_t9 | apply bool_val_of_bool | apply exec_skip].
      * unfold s_op_mov, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
        eapply exec_seq.
        -- eapply exec_seq; [| exact Hst_reg].
           apply exec_set.
           destruct Hinv as (_&_&_&Hregs&_&_).
           destruct Hle2 as (_&_&_&La2&_&_).
           eapply eval_regs_load; [left; reflexivity | exact Hregs | exact La2 | exact Ha16].
        -- subst le_end. apply exec_set.
           eapply eval_Ebinop;
             [apply eval_Etempvar; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop3))))))))
             | apply eval_Econst_int | c_eval; rewrite int_add_repr; reflexivity].
    + unfold vm_loop_inv. simpl.
      refine (conj _ (conj Hfl1 (conj Hused1 (conj Hsum (conj _ _))))).
      * unfold MAX_CHK_INSTRS in *. lia.
      * apply le_loop_inv_set_pc with (pc := st.(vs_pc)). exact Hloop3.
      * destruct Hinv' as (R1&R2&R3&R4&R5&R6). exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 R6))))).
Qed.

(* -------------------------------------------------------------------------- *)
(* 4d. Opcodes 2..13: ALU (ADD, SUB, MUL, DIVU, MODU, AND, OR, XOR,           *)
(*                         SHL, SHRU, EQ, LTU + div-by-zero traps)            *)
(* -------------------------------------------------------------------------- *)

Lemma step_op_alu_correct : forall L st fl1 used1 op dst a b le m,
  VmLayoutValid L ->
  vm_mem_inv L st m ->
  0 <= st.(vs_pc) < L.(vl_ni) ->
  0 <= fl1 -> 0 <= used1 -> fl1 + used1 <= Int64.max_unsigned ->
  2 <= op <= 13 -> 0 <= dst < 256 -> 0 <= a < 256 -> 0 <= b < 256 ->
  le_fetched_inv L st.(vs_pc) fl1 used1 op dst a b le ->
  if orb (orb (Z.geb dst 16) (Z.geb a 16)) (Z.geb b 16) then
    exists m_end,
      exec_stmt_ret ge f_vm_run (vm_run_env L.(vl_regs)) s_op_alu le m
        (Vint (Int.repr (vm_status_to_Z VM_TRAP))) m_end /\
      vm_halt_post L
        {| vr_status := VM_TRAP; vr_trap := TRAP_BAD_FIELD;
           vr_pc := st.(vs_pc); vr_fuel_used := used1;
           vr_mem := st.(vs_mem); vr_mem_hi := st.(vs_mem_hi) |} m m_end
  else
    let x := st.(vs_regs) a in
    let y := st.(vs_regs) b in
    if andb (orb (Z.eqb op 5) (Z.eqb op 6)) (Int64.eq y Int64.zero) then
      exists m_end,
        exec_stmt_ret ge f_vm_run (vm_run_env L.(vl_regs)) s_op_alu le m
          (Vint (Int.repr (vm_status_to_Z VM_TRAP))) m_end /\
        vm_halt_post L
          {| vr_status := VM_TRAP; vr_trap := TRAP_DIV_ZERO;
             vr_pc := st.(vs_pc); vr_fuel_used := used1;
             vr_mem := st.(vs_mem); vr_mem_hi := st.(vs_mem_hi) |} m m_end
    else
      let res :=
        if Z.eqb op 2 then Int64.add x y
        else if Z.eqb op 3 then Int64.sub x y
        else if Z.eqb op 4 then Int64.mul x y
        else if Z.eqb op 5 then Int64.divu x y
        else if Z.eqb op 6 then Int64.modu x y
        else if Z.eqb op 7 then Int64.and x y
        else if Z.eqb op 8 then Int64.or x y
        else if Z.eqb op 9 then Int64.xor x y
        else if Z.eqb op 10 then Int64.shl x (Int64.and y (Int64.repr 63))
        else if Z.eqb op 11 then Int64.shru x (Int64.and y (Int64.repr 63))
        else if Z.eqb op 12 then (if Int64.eq x y then Int64.one else Int64.zero)
        else (if Int64.ltu x y then Int64.one else Int64.zero) in
      let st' := {| vs_regs := reg_upd st.(vs_regs) dst res;
                    vs_mem := st.(vs_mem); vs_pc := st.(vs_pc) + 1;
                    vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} in
      exists le' m',
        exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) s_op_alu le m le' m' /\
        vm_loop_inv L st' fl1 used1 le' m' /\
        Mem.unchanged_on (outside_vm_writes L) m m'.
Proof.
  intros L st fl1 used1 op dst a b le m Hval Hinv Hpc Hfl1 Hused1 Hsum Hop Hdst Ha Hb Hle.
  assert (Hni_max : L.(vl_ni) <= MAX_CHK_INSTRS) by (destruct Hval; lia).
  pose proof Hle as (Hloop & Lop & Ldst & La & Lb & Limm).
  set (cond1 := orb (Z.geb dst 16) (Z.geb a 16)).
  set (cond2 := orb cond1 (Z.geb b 16)).
  set (le1 := PTree.set _t'11 (Val.of_bool cond1) le).
  set (le2 := PTree.set _t'12 (Val.of_bool cond2) le1).
  assert (Hle2 : le_fetched_inv L st.(vs_pc) fl1 used1 op dst a b le2).
  { repeat (apply le_fetched_inv_set_scratch; try discriminate). exact Hle. }
  assert (Hchk : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs))
                   (seq_l (seq_l s_op_alu)) le m le2 m).
  { unfold s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
    eapply exec_seq.
    - apply exec_short_or2; try reflexivity.
      + apply eval_u8_ge; [exact Ldst | exact Hdst | change Int.max_unsigned with 4294967295; lia].
      + apply eval_u8_ge; [exact La | exact Ha | change Int.max_unsigned with 4294967295; lia].
    - apply exec_short_or2; try reflexivity.
      + apply eval_Etempvar. subst le1. rewrite PTree.gss. reflexivity.
      + apply eval_u8_ge; [subst le1; rewrite PTree.gso by discriminate; exact Lb | exact Hb | change Int.max_unsigned with 4294967295; lia]. }
  assert (Hle2_t12 : le2!_t'12 = Some (Val.of_bool cond2))
    by (subst le2; rewrite PTree.gss; reflexivity).
  change (orb (orb (dst >=? 16) (a >=? 16)) (b >=? 16)) with cond2.
  destruct cond2 eqn:Hcond.
  - (* TRAP_BAD_FIELD *)
    destruct Hle2 as (Hloop2 & _).
    destruct (exec_vm_ret_return L st m le2 _t'10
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
    change s_op_alu with (Ssequence (Ssequence (seq_l (seq_l s_op_alu)) (seq_r (seq_l s_op_alu))) (seq_r s_op_alu)).
    eapply exec_seq_ret1.
    eapply exec_seq_ret2; [exact Hchk |].
    unfold s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
    eapply exec_ifthenelse_ret_true; [apply eval_Etempvar; exact Hle2_t12 | apply bool_val_of_bool | exact Hret].
  - (* Valid register fields: load x = regs[a], y = regs[b] *)
    assert (Hregs_b : 0 <= dst < 16 /\ 0 <= a < 16 /\ 0 <= b < 16).
    { unfold cond2, cond1 in Hcond. rewrite !orb_false_iff in Hcond.
      destruct Hcond as [[Hd Ha'] Hb'].
      destruct (Z.geb_spec dst 16); [discriminate |].
      destruct (Z.geb_spec a 16); [discriminate |].
      destruct (Z.geb_spec b 16); [discriminate | lia]. }
    destruct Hregs_b as (Hdst16 & Ha16 & Hb16).
    set (x := st.(vs_regs) a).
    set (y := st.(vs_regs) b).
    set (le_x := PTree.set _x (Vlong x) le2).
    set (le_xy := PTree.set _y (Vlong y) le_x).
    assert (Hle_xy : le_fetched_inv L st.(vs_pc) fl1 used1 op dst a b le_xy).
    { repeat (apply le_fetched_inv_set_scratch; try discriminate). exact Hle. }
    pose proof Hle_xy as (Hloop_xy & Lop_xy & Ldst_xy & _ & _ & _).
    assert (Hx_le : le_xy!_x = Some (Vlong x))
      by (subst le_xy le_x; rewrite PTree.gso by discriminate; rewrite PTree.gss; reflexivity).
    assert (Hy_le : le_xy!_y = Some (Vlong y))
      by (subst le_xy; rewrite PTree.gss; reflexivity).
    assert (Hpre_xy : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs))
                        (Ssequence (seq_l s_op_alu)
                          (Ssequence (seq_l (seq_r s_op_alu))
                                     (seq_l (seq_r (seq_r s_op_alu)))))
                        le m le_xy m).
    { pose proof Hinv as (_&_&_&Hregs&_&_).
      pose proof Hle2 as (_&_&_&La2&Lb2&_).
      eapply exec_seq.
      - change (seq_l s_op_alu) with (Ssequence (seq_l (seq_l s_op_alu)) (seq_r (seq_l s_op_alu))).
        eapply exec_seq; [exact Hchk |].
        unfold s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
        eapply exec_ifthenelse_false; [apply eval_Etempvar; exact Hle2_t12 | apply bool_val_of_bool | apply exec_skip].
      - eapply exec_seq.
        + unfold s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
          apply exec_set. eapply eval_regs_load; [left; reflexivity | exact Hregs | exact La2 | exact Ha16].
        + unfold s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
          apply exec_set. eapply eval_regs_load;
            [left; reflexivity | exact Hregs | subst le_x; rewrite PTree.gso by discriminate; exact Lb2 | exact Hb16]. }
    (* Split prefix steps individually so we can attach either exec_seq or exec_seq_ret2 *)
    assert (Hp1 : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) (seq_l s_op_alu) le m le2 m).
    { change (seq_l s_op_alu) with (Ssequence (seq_l (seq_l s_op_alu)) (seq_r (seq_l s_op_alu))).
      eapply exec_seq; [exact Hchk |].
      unfold s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      eapply exec_ifthenelse_false; [apply eval_Etempvar; exact Hle2_t12 | apply bool_val_of_bool | apply exec_skip]. }
    assert (Hp2 : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) (seq_l (seq_r s_op_alu)) le2 m le_x m).
    { pose proof Hinv as (_&_&_&Hregs&_&_). pose proof Hle2 as (_&_&_&La2&_&_).
      unfold s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      apply exec_set. eapply eval_regs_load; [left; reflexivity | exact Hregs | exact La2 | exact Ha16]. }
    assert (Hp3 : exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) (seq_l (seq_r (seq_r s_op_alu))) le_x m le_xy m).
    { pose proof Hinv as (_&_&_&Hregs&_&_). pose proof Hle2 as (_&_&_&_&Lb2&_).
      unfold s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      apply exec_set. eapply eval_regs_load;
        [left; reflexivity | exact Hregs | subst le_x; rewrite PTree.gso by discriminate; exact Lb2 | exact Hb16]. }
    clear Hpre_xy.
    set (s_alu_disp := seq_l (seq_r (seq_r (seq_r s_op_alu)))).
    set (s_alu_pc   := seq_r (seq_r (seq_r (seq_r s_op_alu)))).
    assert (Halu_eq : s_op_alu =
      Ssequence (seq_l s_op_alu)
        (Ssequence (seq_l (seq_r s_op_alu))
          (Ssequence (seq_l (seq_r (seq_r s_op_alu)))
            (Ssequence s_alu_disp s_alu_pc)))).
    { reflexivity. }
    (* Helper to step past false op == k guards *)
    assert (Hskip_op : forall k, 0 <= k <= 13 -> op <> k ->
      eval_expr ge (vm_run_env L.(vl_regs)) le_xy m
        (Ebinop Oeq (Etempvar _op tuchar) (Econst_int (Int.repr k) tuint) tint)
        (Val.of_bool false)).
    { intros k Hk Hne.
      replace false with (Z.eqb op k) by (exact (proj2 (Z.eqb_neq op k) Hne)).
      apply eval_u8_eq; [exact Lop_xy | lia | change Int.max_unsigned with 4294967295; lia]. }
    assert (Hhit_op : forall k, 0 <= k <= 13 -> op = k ->
      eval_expr ge (vm_run_env L.(vl_regs)) le_xy m
        (Ebinop Oeq (Etempvar _op tuchar) (Econst_int (Int.repr k) tuint) tint)
        (Val.of_bool true)).
    { intros k Hk Heq.
      replace true with (Z.eqb op k) by (exact (proj2 (Z.eqb_eq op k) Heq)).
      apply eval_u8_eq; [exact Lop_xy | lia | change Int.max_unsigned with 4294967295; lia]. }
    assert (Hfinish : forall res le_after m',
      exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) s_alu_disp le_xy m le_after m' ->
      le_loop_inv L st.(vs_pc) fl1 used1 le_after ->
      vm_mem_inv L {| vs_regs := reg_upd st.(vs_regs) dst res;
                      vs_mem := st.(vs_mem); vs_pc := st.(vs_pc);
                      vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} m' ->
      Mem.unchanged_on (outside_vm_writes L) m m' ->
      exists le' m'',
        exec_stmt ge f_vm_run (vm_run_env L.(vl_regs)) s_op_alu le m le' m'' /\
        vm_loop_inv L {| vs_regs := reg_upd st.(vs_regs) dst res;
                         vs_mem := st.(vs_mem); vs_pc := st.(vs_pc) + 1;
                         vs_ro_end := st.(vs_ro_end); vs_mem_hi := st.(vs_mem_hi) |} fl1 used1 le' m'' /\
        Mem.unchanged_on (outside_vm_writes L) m m'').
    { intros res le_after m' Hdisp Hloop_a Hinv_a Hunc_a.
      exists (PTree.set _pc (Vint (Int.repr (st.(vs_pc) + 1))) le_after), m'.
      refine (conj _ (conj _ Hunc_a)).
      - rewrite Halu_eq.
        eapply exec_seq; [exact Hp1 |].
        eapply exec_seq; [exact Hp2 |].
        eapply exec_seq; [exact Hp3 |].
        eapply exec_seq; [exact Hdisp |].
        unfold s_alu_pc, s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
        apply exec_set. eapply eval_Ebinop;
          [apply eval_Etempvar; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop_a))))))))
          | apply eval_Econst_int | c_eval; rewrite int_add_repr; reflexivity].
      - unfold vm_loop_inv; simpl.
        refine (conj _ (conj Hfl1 (conj Hused1 (conj Hsum (conj _ _))))).
        + unfold MAX_CHK_INSTRS in *. lia.
        + apply le_loop_inv_set_pc with (pc := st.(vs_pc)). exact Hloop_a.
        + destruct Hinv_a as (R1&R2&R3&R4&R5&R6). exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 R6))))). }
    (* Now case split op in 2..13 *)
    assert (Hy_zero_eval :
      eval_expr ge (vm_run_env L.(vl_regs)) le_xy m
        (Ebinop Oeq (Etempvar _y tulong) (Econst_int (Int.repr 0) tuint) tint)
        (Val.of_bool (Int64.eq y Int64.zero))).
    { eapply eval_Ebinop; [apply eval_Etempvar; exact Hy_le | apply eval_Econst_int | c_eval; reflexivity]. }
    destruct (Z.eqb_spec op 2) as [-> | Hne2];
    [| destruct (Z.eqb_spec op 3) as [-> | Hne3];
    [| destruct (Z.eqb_spec op 4) as [-> | Hne4];
    [| destruct (Z.eqb_spec op 5) as [-> | Hne5];
    [| destruct (Z.eqb_spec op 6) as [-> | Hne6];
    [| destruct (Z.eqb_spec op 7) as [-> | Hne7];
    [| destruct (Z.eqb_spec op 8) as [-> | Hne8];
    [| destruct (Z.eqb_spec op 9) as [-> | Hne9];
    [| destruct (Z.eqb_spec op 10) as [-> | Hne10];
    [| destruct (Z.eqb_spec op 11) as [-> | Hne11];
    [| destruct (Z.eqb_spec op 12) as [-> | Hne12]]]]]]]]]]].
    + (* op = 2: ADD *)
      simpl.
      destruct (exec_regs_store L st m le_xy _dst tuchar dst
                  (Ebinop Oadd (Etempvar _x tulong) (Etempvar _y tulong) tulong)
                  (Vlong (Int64.add x y)) (Int64.add x y)
                  Hval Hinv (or_introl eq_refl) Ldst_xy Hdst16
                  ltac:(eapply eval_Ebinop; [apply eval_Etempvar; exact Hx_le | apply eval_Etempvar; exact Hy_le | c_eval; reflexivity])
                  ltac:(c_eval; reflexivity))
        as [m' [Hst_r [Hinv' Hunc']]].
      eapply Hfinish; [| exact Hloop_xy | exact Hinv' | exact Hunc'].
      unfold s_alu_disp, s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      eapply exec_ifthenelse_true; [apply Hhit_op; lia | apply bool_val_of_bool | exact Hst_r].
    + (* op = 3: SUB *)
      simpl.
      destruct (exec_regs_store L st m le_xy _dst tuchar dst
                  (Ebinop Osub (Etempvar _x tulong) (Etempvar _y tulong) tulong)
                  (Vlong (Int64.sub x y)) (Int64.sub x y)
                  Hval Hinv (or_introl eq_refl) Ldst_xy Hdst16
                  ltac:(eapply eval_Ebinop; [apply eval_Etempvar; exact Hx_le | apply eval_Etempvar; exact Hy_le | c_eval; reflexivity])
                  ltac:(c_eval; reflexivity))
        as [m' [Hst_r [Hinv' Hunc']]].
      eapply Hfinish; [| exact Hloop_xy | exact Hinv' | exact Hunc'].
      unfold s_alu_disp, s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
      eapply exec_ifthenelse_true; [apply Hhit_op; lia | apply bool_val_of_bool | exact Hst_r].
    + (* op = 4: MUL *)
      simpl.
      destruct (exec_regs_store L st m le_xy _dst tuchar dst
                  (Ebinop Omul (Etempvar _x tulong) (Etempvar _y tulong) tulong)
                  (Vlong (Int64.mul x y)) (Int64.mul x y)
                  Hval Hinv (or_introl eq_refl) Ldst_xy Hdst16
                  ltac:(eapply eval_Ebinop; [apply eval_Etempvar; exact Hx_le | apply eval_Etempvar; exact Hy_le | c_eval; reflexivity])
                  ltac:(c_eval; reflexivity))
        as [m' [Hst_r [Hinv' Hunc']]].
      eapply Hfinish; [| exact Hloop_xy | exact Hinv' | exact Hunc'].
      unfold s_alu_disp, s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
      eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
      eapply exec_ifthenelse_true; [apply Hhit_op; lia | apply bool_val_of_bool | exact Hst_r].
    + (* op = 5: DIVU *)
      simpl. destruct (Int64.eq y Int64.zero) eqn:Hyz.
      * destruct (exec_vm_ret_return L st m le_xy _t'13
                    (Econst_int (Int.repr 3) tint) (Econst_int (Int.repr 6) tint)
                    (Etempvar _pc tuint) (Etempvar _used tulong)
                    VM_TRAP TRAP_DIV_ZERO st.(vs_pc) used1
                    Hval Hinv (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop_xy))))))
                    ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                    ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                    ltac:(unfold MAX_CHK_INSTRS in *; change Int.max_unsigned with 4294967295; lia)
                    ltac:(lia)
                    (eval_vm_ret_args_std L _ _ _ _ _ 3 6 Hloop_xy))
          as [m_end [Hret Hpost]].
        exists m_end. split; [| exact Hpost].
        rewrite Halu_eq.
        eapply exec_seq_ret2; [exact Hp1 |].
        eapply exec_seq_ret2; [exact Hp2 |].
        eapply exec_seq_ret2; [exact Hp3 |].
        eapply exec_seq_ret1.
        unfold s_alu_disp, s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
        eapply exec_ifthenelse_ret_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
        eapply exec_ifthenelse_ret_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
        eapply exec_ifthenelse_ret_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
        eapply exec_ifthenelse_ret_true; [apply Hhit_op; lia | apply bool_val_of_bool |].
        eapply exec_seq_ret1.
        eapply exec_ifthenelse_ret_true; [exact Hy_zero_eval | apply bool_val_of_bool | exact Hret].
      * destruct (exec_regs_store L st m le_xy _dst tuchar dst
                    (Ebinop Odiv (Etempvar _x tulong) (Etempvar _y tulong) tulong)
                    (Vlong (Int64.divu x y)) (Int64.divu x y)
                    Hval Hinv (or_introl eq_refl) Ldst_xy Hdst16
                    ltac:(eapply eval_Ebinop; [apply eval_Etempvar; exact Hx_le | apply eval_Etempvar; exact Hy_le | c_eval; rewrite Hyz; reflexivity])
                    ltac:(c_eval; reflexivity))
          as [m' [Hst_r [Hinv' Hunc']]].
        eapply Hfinish; [| exact Hloop_xy | exact Hinv' | exact Hunc'].
        unfold s_alu_disp, s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
        eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
        eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
        eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
        eapply exec_ifthenelse_true; [apply Hhit_op; lia | apply bool_val_of_bool |].
        eapply exec_seq; [| exact Hst_r].
        eapply exec_ifthenelse_false; [exact Hy_zero_eval | apply bool_val_of_bool | apply exec_skip].
    + (* op = 6: MODU *)
      simpl. destruct (Int64.eq y Int64.zero) eqn:Hyz.
      * destruct (exec_vm_ret_return L st m le_xy _t'14
                    (Econst_int (Int.repr 3) tint) (Econst_int (Int.repr 6) tint)
                    (Etempvar _pc tuint) (Etempvar _used tulong)
                    VM_TRAP TRAP_DIV_ZERO st.(vs_pc) used1
                    Hval Hinv (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hloop_xy))))))
                    ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                    ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                    ltac:(unfold MAX_CHK_INSTRS in *; change Int.max_unsigned with 4294967295; lia)
                    ltac:(lia)
                    (eval_vm_ret_args_std L _ _ _ _ _ 3 6 Hloop_xy))
          as [m_end [Hret Hpost]].
        exists m_end. split; [| exact Hpost].
        rewrite Halu_eq.
        eapply exec_seq_ret2; [exact Hp1 |].
        eapply exec_seq_ret2; [exact Hp2 |].
        eapply exec_seq_ret2; [exact Hp3 |].
        eapply exec_seq_ret1.
        unfold s_alu_disp, s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
        eapply exec_ifthenelse_ret_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
        eapply exec_ifthenelse_ret_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
        eapply exec_ifthenelse_ret_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
        eapply exec_ifthenelse_ret_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
        eapply exec_ifthenelse_ret_true; [apply Hhit_op; lia | apply bool_val_of_bool |].
        eapply exec_seq_ret1.
        eapply exec_ifthenelse_ret_true; [exact Hy_zero_eval | apply bool_val_of_bool | exact Hret].
      * destruct (exec_regs_store L st m le_xy _dst tuchar dst
                    (Ebinop Omod (Etempvar _x tulong) (Etempvar _y tulong) tulong)
                    (Vlong (Int64.modu x y)) (Int64.modu x y)
                    Hval Hinv (or_introl eq_refl) Ldst_xy Hdst16
                    ltac:(eapply eval_Ebinop; [apply eval_Etempvar; exact Hx_le | apply eval_Etempvar; exact Hy_le | c_eval; rewrite Hyz; reflexivity])
                    ltac:(c_eval; reflexivity))
          as [m' [Hst_r [Hinv' Hunc']]].
        eapply Hfinish; [| exact Hloop_xy | exact Hinv' | exact Hunc'].
        unfold s_alu_disp, s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
        eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
        eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
        eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
        eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |].
        eapply exec_ifthenelse_true; [apply Hhit_op; lia | apply bool_val_of_bool |].
        eapply exec_seq; [| exact Hst_r].
        eapply exec_ifthenelse_false; [exact Hy_zero_eval | apply bool_val_of_bool | apply exec_skip].
    + (* op = 7: AND *)
      simpl.
      destruct (exec_regs_store L st m le_xy _dst tuchar dst
                  (Ebinop Oand (Etempvar _x tulong) (Etempvar _y tulong) tulong)
                  (Vlong (Int64.and x y)) (Int64.and x y)
                  Hval Hinv (or_introl eq_refl) Ldst_xy Hdst16
                  ltac:(eapply eval_Ebinop; [apply eval_Etempvar; exact Hx_le | apply eval_Etempvar; exact Hy_le | c_eval; reflexivity])
                  ltac:(c_eval; reflexivity))
        as [m' [Hst_r [Hinv' Hunc']]].
      eapply Hfinish; [| exact Hloop_xy | exact Hinv' | exact Hunc'].
      unfold s_alu_disp, s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      do 5 (eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |]).
      eapply exec_ifthenelse_true; [apply Hhit_op; lia | apply bool_val_of_bool | exact Hst_r].
    + (* op = 8: OR *)
      simpl.
      destruct (exec_regs_store L st m le_xy _dst tuchar dst
                  (Ebinop Oor (Etempvar _x tulong) (Etempvar _y tulong) tulong)
                  (Vlong (Int64.or x y)) (Int64.or x y)
                  Hval Hinv (or_introl eq_refl) Ldst_xy Hdst16
                  ltac:(eapply eval_Ebinop; [apply eval_Etempvar; exact Hx_le | apply eval_Etempvar; exact Hy_le | c_eval; reflexivity])
                  ltac:(c_eval; reflexivity))
        as [m' [Hst_r [Hinv' Hunc']]].
      eapply Hfinish; [| exact Hloop_xy | exact Hinv' | exact Hunc'].
      unfold s_alu_disp, s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      do 6 (eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |]).
      eapply exec_ifthenelse_true; [apply Hhit_op; lia | apply bool_val_of_bool | exact Hst_r].
    + (* op = 9: XOR *)
      simpl.
      destruct (exec_regs_store L st m le_xy _dst tuchar dst
                  (Ebinop Oxor (Etempvar _x tulong) (Etempvar _y tulong) tulong)
                  (Vlong (Int64.xor x y)) (Int64.xor x y)
                  Hval Hinv (or_introl eq_refl) Ldst_xy Hdst16
                  ltac:(eapply eval_Ebinop; [apply eval_Etempvar; exact Hx_le | apply eval_Etempvar; exact Hy_le | c_eval; reflexivity])
                  ltac:(c_eval; reflexivity))
        as [m' [Hst_r [Hinv' Hunc']]].
      eapply Hfinish; [| exact Hloop_xy | exact Hinv' | exact Hunc'].
      unfold s_alu_disp, s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      do 7 (eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |]).
      eapply exec_ifthenelse_true; [apply Hhit_op; lia | apply bool_val_of_bool | exact Hst_r].
    + (* op = 10: SHL with & 63u *)
      simpl.
      destruct (exec_regs_store L st m le_xy _dst tuchar dst
                  (Ebinop Oshl (Etempvar _x tulong)
                    (Ebinop Oand (Etempvar _y tulong) (Econst_int (Int.repr 63) tuint) tulong) tulong)
                  (Vlong (Int64.shl x (Int64.and y (Int64.repr 63))))
                  (Int64.shl x (Int64.and y (Int64.repr 63)))
                  Hval Hinv (or_introl eq_refl) Ldst_xy Hdst16
                  ltac:(eapply eval_Ebinop;
                        [apply eval_Etempvar; exact Hx_le
                        | eapply eval_Ebinop; [apply eval_Etempvar; exact Hy_le | apply eval_Econst_int | c_eval; reflexivity]
                        | c_eval; rewrite shift_mask63_lt64; reflexivity])
                  ltac:(c_eval; reflexivity))
        as [m' [Hst_r [Hinv' Hunc']]].
      eapply Hfinish; [| exact Hloop_xy | exact Hinv' | exact Hunc'].
      unfold s_alu_disp, s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      do 8 (eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |]).
      eapply exec_ifthenelse_true; [apply Hhit_op; lia | apply bool_val_of_bool | exact Hst_r].
    + (* op = 11: SHRU with & 63u *)
      simpl.
      destruct (exec_regs_store L st m le_xy _dst tuchar dst
                  (Ebinop Oshr (Etempvar _x tulong)
                    (Ebinop Oand (Etempvar _y tulong) (Econst_int (Int.repr 63) tuint) tulong) tulong)
                  (Vlong (Int64.shru x (Int64.and y (Int64.repr 63))))
                  (Int64.shru x (Int64.and y (Int64.repr 63)))
                  Hval Hinv (or_introl eq_refl) Ldst_xy Hdst16
                  ltac:(eapply eval_Ebinop;
                        [apply eval_Etempvar; exact Hx_le
                        | eapply eval_Ebinop; [apply eval_Etempvar; exact Hy_le | apply eval_Econst_int | c_eval; reflexivity]
                        | c_eval; rewrite shift_mask63_lt64; reflexivity])
                  ltac:(c_eval; reflexivity))
        as [m' [Hst_r [Hinv' Hunc']]].
      eapply Hfinish; [| exact Hloop_xy | exact Hinv' | exact Hunc'].
      unfold s_alu_disp, s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      do 9 (eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |]).
      eapply exec_ifthenelse_true; [apply Hhit_op; lia | apply bool_val_of_bool | exact Hst_r].
    + (* op = 12: EQ *)
      simpl.
      set (eq_b := Int64.eq x y).
      set (res_i := if eq_b then Int.one else Int.zero).
      set (res_l := if eq_b then Int64.one else Int64.zero).
      set (le_t15 := PTree.set _t'15 (Vint res_i) le_xy).
      assert (Hle_t15_loop : le_loop_inv L st.(vs_pc) fl1 used1 le_t15)
        by (apply le_loop_inv_set_scratch; try discriminate; exact Hloop_xy).
      assert (Hle_t15_dst : le_t15!_dst = Some (Vint (Int.repr dst)))
        by (subst le_t15; rewrite PTree.gso by discriminate; exact Ldst_xy).
      assert (Hcast_eq : sem_cast (Vint res_i) tuint tulong m = Some (Vlong res_l)).
      { unfold res_i, res_l. destruct eq_b; c_eval; reflexivity. }
      destruct (exec_regs_store L st m le_t15 _dst tuchar dst
                  (Etempvar _t'15 tuint) (Vint res_i) res_l
                  Hval Hinv (or_introl eq_refl) Hle_t15_dst Hdst16
                  (eval_Etempvar _ _ _ _ _ _ _ (PTree.gss _ _ _)) Hcast_eq)
        as [m' [Hst_r [Hinv' Hunc']]].
      eapply Hfinish; [| exact Hle_t15_loop | exact Hinv' | exact Hunc'].
      unfold s_alu_disp, s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      do 10 (eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |]).
      eapply exec_ifthenelse_true; [apply Hhit_op; lia | apply bool_val_of_bool |].
      eapply exec_seq; [| exact Hst_r].
      assert (Hev_eq : eval_expr ge (vm_run_env L.(vl_regs)) le_xy m
                         (Ebinop Oeq (Etempvar _x tulong) (Etempvar _y tulong) tint)
                         (Val.of_bool eq_b)).
      { eapply eval_Ebinop; [apply eval_Etempvar; exact Hx_le | apply eval_Etempvar; exact Hy_le | c_eval; reflexivity]. }
      unfold le_t15, res_i. destruct eq_b.
      * eapply exec_ifthenelse_true; [exact Hev_eq | apply bool_val_of_bool |].
        apply exec_set. eapply eval_Ecast; [apply eval_Econst_int | c_eval; reflexivity].
      * eapply exec_ifthenelse_false; [exact Hev_eq | apply bool_val_of_bool |].
        apply exec_set. eapply eval_Ecast; [apply eval_Econst_int | c_eval; reflexivity].
    + (* op = 13: LTU *)
      assert (Hop13 : op = 13) by lia. subst op.
      simpl.
      set (lt_b := Int64.ltu x y).
      set (res_i := if lt_b then Int.one else Int.zero).
      set (res_l := if lt_b then Int64.one else Int64.zero).
      set (le_t16 := PTree.set _t'16 (Vint res_i) le_xy).
      assert (Hle_t16_loop : le_loop_inv L st.(vs_pc) fl1 used1 le_t16)
        by (apply le_loop_inv_set_scratch; try discriminate; exact Hloop_xy).
      assert (Hle_t16_dst : le_t16!_dst = Some (Vint (Int.repr dst)))
        by (subst le_t16; rewrite PTree.gso by discriminate; exact Ldst_xy).
      assert (Hcast_lt : sem_cast (Vint res_i) tuint tulong m = Some (Vlong res_l)).
      { unfold res_i, res_l. destruct lt_b; c_eval; reflexivity. }
      destruct (exec_regs_store L st m le_t16 _dst tuchar dst
                  (Etempvar _t'16 tuint) (Vint res_i) res_l
                  Hval Hinv (or_introl eq_refl) Hle_t16_dst Hdst16
                  (eval_Etempvar _ _ _ _ _ _ _ (PTree.gss _ _ _)) Hcast_lt)
        as [m' [Hst_r [Hinv' Hunc']]].
      eapply Hfinish; [| exact Hle_t16_loop | exact Hinv' | exact Hunc'].
      unfold s_alu_disp, s_op_alu, s_dispatch, s_vm_loop_body, s_vm_loop; simpl.
      do 11 (eapply exec_ifthenelse_false; [apply Hskip_op; lia | apply bool_val_of_bool |]).
      eapply exec_seq; [| exact Hst_r].
      assert (Hev_lt : eval_expr ge (vm_run_env L.(vl_regs)) le_xy m
                         (Ebinop Olt (Etempvar _x tulong) (Etempvar _y tulong) tint)
                         (Val.of_bool lt_b)).
      { eapply eval_Ebinop; [apply eval_Etempvar; exact Hx_le | apply eval_Etempvar; exact Hy_le | c_eval; reflexivity]. }
      unfold le_t16, res_i. destruct lt_b.
      * eapply exec_ifthenelse_true; [exact Hev_lt | apply bool_val_of_bool |].
        apply exec_set. eapply eval_Ecast; [apply eval_Econst_int | c_eval; reflexivity].
      * eapply exec_ifthenelse_false; [exact Hev_lt | apply bool_val_of_bool |].
        apply exec_set. eapply eval_Ecast; [apply eval_Econst_int | c_eval; reflexivity].
Qed.

