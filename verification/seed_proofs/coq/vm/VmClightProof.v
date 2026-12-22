(* ========================================================================== *)
(* Wrela Stage 4 PR-51 Shard 3: End-to-End CompCert Clight Proof of f_vm_run  *)
(*                                                                            *)
(* Proves that `vm_clight.f_vm_run` (generated from `core/seed/vm.c` via      *)
(* `clightgen -normalize -std=c99`) refines `vm_run_detailed` and the exact   *)
(* Lock 1 §5.2 specification `vm_run_spec`:                                   *)
(*   - Executes cleanly with `E0` trace (no undefined behavior, no I/O)       *)
(*   - Preserves read-only prefix `[0..ro_end)` and all caller memory outside *)
(*     the VM writable regions (`mem[ro_end..8MiB)`, `*mem_hi`, `*out`)       *)
(*   - Maintains Rule 2.4 high-water zeroing invariant `[mem_hi..8MiB) = 0`   *)
(*   - Populates `out->{status, trap, pc, pad=0, fuel_used}` exactly          *)
(*   - Returns the exact `VmStatus` of `vm_run_spec`                          *)
(* ========================================================================== *)

From Coq Require Import Bool List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory
                             Globalenvs Events Smallstep Ctypes Cop Clight Clightdefs.
Require Import VmSpec vm_clight VmClightMem VmClightHelpers VmClightStep VmClightStep2.

Open Scope Z_scope.

(* -------------------------------------------------------------------------- *)
(* 1. Fast decidable well-formedness lemmas for f_vm_run.(fn_vars/params/temps) *)
(* -------------------------------------------------------------------------- *)

Local Fixpoint in_ident_bool (x : ident) (l : list ident) : bool :=
  match l with
  | nil => false
  | y :: tl => Pos.eqb x y || in_ident_bool x tl
  end.

Local Lemma in_ident_bool_false : forall x l,
  in_ident_bool x l = false -> ~ In x l.
Proof.
  induction l as [|y tl IH]; simpl; [auto |].
  rewrite orb_false_iff. intros [Hne Htl] [<- | Hin].
  - rewrite Pos.eqb_refl in Hne. discriminate.
  - exact (IH Htl Hin).
Qed.

Local Fixpoint norepet_ident_bool (l : list ident) : bool :=
  match l with
  | nil => true
  | x :: tl => negb (in_ident_bool x tl) && norepet_ident_bool tl
  end.

Local Lemma norepet_ident_bool_true : forall l,
  norepet_ident_bool l = true -> list_norepet l.
Proof.
  induction l as [|x tl IH]; simpl; [intros _; constructor |].
  rewrite andb_true_iff, negb_true_iff. intros [Hni Hnr].
  constructor; [apply in_ident_bool_false; exact Hni | apply IH; exact Hnr].
Qed.

Local Fixpoint disjoint_ident_bool (l1 l2 : list ident) : bool :=
  match l1 with
  | nil => true
  | x :: tl => negb (in_ident_bool x l2) && disjoint_ident_bool tl l2
  end.

Local Lemma disjoint_ident_bool_true : forall l1 l2,
  disjoint_ident_bool l1 l2 = true -> list_disjoint l1 l2.
Proof.
  induction l1 as [|x tl IH]; intros l2; simpl.
  - intros _ a b Ha. contradiction.
  - rewrite andb_true_iff, negb_true_iff. intros [Hni Hdisj] a b [<- | Ha] Hb.
    + intro Heq. subst b. exact (in_ident_bool_false x l2 Hni Hb).
    + exact (IH l2 Hdisj a b Ha Hb).
Qed.

Local Lemma f_vm_run_vars_norepet :
  list_norepet (var_names (fn_vars f_vm_run)).
Proof. apply norepet_ident_bool_true. vm_compute. reflexivity. Qed.

Local Lemma f_vm_run_params_norepet :
  list_norepet (var_names (fn_params f_vm_run)).
Proof. apply norepet_ident_bool_true. vm_compute. reflexivity. Qed.

Local Lemma f_vm_run_params_temps_disjoint :
  list_disjoint (var_names (fn_params f_vm_run)) (var_names (fn_temps f_vm_run)).
Proof. apply disjoint_ident_bool_true. vm_compute. reflexivity. Qed.

(* -------------------------------------------------------------------------- *)
(* 2. Loop induction theorem: s_vm_loop refines vm_exec_n_detailed            *)
(* -------------------------------------------------------------------------- *)

Theorem vm_loop_correct : forall L n st used le m,
  VmLayoutValid L ->
  vm_loop_inv L st (Z.of_nat n) used le m ->
  let res := vm_exec_n_detailed L.(vl_code_fn) L.(vl_ni) n st used in
  exists m_end,
    exec_stmt_ret ge f_vm_run (vm_run_env L.(vl_regs)) s_vm_loop le m
      (Vint (Int.repr (vm_status_to_Z res.(vr_status)))) m_end /\
    vm_halt_post L res m m_end.
Proof.
  intros L n.
  induction n as [| n' IH]; intros st used le m Hval Hinv.
  - (* n = 0: out of fuel *)
    simpl vm_exec_n_detailed.
    change (Z.of_nat 0) with 0 in Hinv.
    destruct (step_loop_body_oof L st used le m Hval Hinv) as [m_end [Hret Hpost]].
    exists m_end. split; [| exact Hpost].
    change s_vm_loop with (Sloop s_vm_loop_body Sskip).
    apply exec_loop_ret. exact Hret.
  - (* n = S n': execute one iteration of s_vm_loop_body *)
    change (vm_exec_n_detailed L.(vl_code_fn) L.(vl_ni) (S n') st used) with
      (match vm_step_detailed L.(vl_code_fn) L.(vl_ni) st used with
       | StepHalt res => res
       | StepCont st' used' => vm_exec_n_detailed L.(vl_code_fn) L.(vl_ni) n' st' used'
       end).
    pose proof (step_loop_body_pos L st (Z.of_nat (S n')) used le m Hval Hinv ltac:(lia)) as Hstep.
    destruct (vm_step_detailed L.(vl_code_fn) L.(vl_ni) st used) as [res | st' used'].
    + destruct Hstep as [m_end [Hret Hpost]].
      exists m_end. split; [| exact Hpost].
      change s_vm_loop with (Sloop s_vm_loop_body Sskip).
      apply exec_loop_ret. exact Hret.
    + destruct Hstep as [le' [m' [Hex [Hinv' Hunc']]]].
      replace (Z.of_nat (S n') - 1) with (Z.of_nat n') in Hinv' by lia.
      destruct (IH st' used' le' m' Hval Hinv') as [m_end [Hloop_ret Hpost']].
      exists m_end. split.
      * change s_vm_loop with (Sloop s_vm_loop_body Sskip).
        eapply exec_loop_step; [exact Hex | apply exec_skip | exact Hloop_ret].
      * destruct Hpost' as (Hmem_e & Hhi_e & Hout_e & Hunc2).
        exact (conj Hmem_e (conj Hhi_e (conj Hout_e (Mem.unchanged_on_trans _ _ _ _ Hunc' Hunc2)))).
Qed.

(* -------------------------------------------------------------------------- *)
(* 3. Caller-level write-zone frame predicate (hides stack-local regs[])      *)
(* -------------------------------------------------------------------------- *)

Definition outside_caller_writes
    (b_mem : block) (o_mem ro_end : Z)
    (b_hi  : block) (o_hi  : Z)
    (b_out : block) (o_out : Z)
    (b : block) (p : Z) : Prop :=
  not_in_range b_mem (o_mem + Z.min ro_end VM_MEM_BYTES) (o_mem + VM_MEM_BYTES) b p /\
  not_in_range b_hi  o_hi  (o_hi + 4) b p /\
  not_in_range b_out o_out (o_out + 24) b p.

(* -------------------------------------------------------------------------- *)
(* 4. Main Clight refinement theorem: f_vm_run refines vm_run_detailed        *)
(* -------------------------------------------------------------------------- *)

Theorem f_vm_run_detailed_correct :
  forall (Hmemset : memset_spec ge)
         (m0 : mem)
         (b_code : block) (o_code n_instrs : Z) (code : Z -> byte)
         (b_mem  : block) (o_mem  : Z) (mem0 : Z -> byte) (ro_end : Z)
         (fuel   : Z)
         (b_hi   : block) (o_hi   mem_hi0 : Z)
         (b_out  : block) (o_out  : Z),
  0 <= n_instrs <= MAX_CHK_INSTRS ->
  0 <= ro_end <= Int.max_unsigned ->
  0 <= fuel <= Int64.max_unsigned ->
  byte_array_ro m0 b_code o_code (4 * n_instrs) code ->
  byte_array_rw m0 b_mem o_mem VM_MEM_BYTES mem0 ->
  u32_cell_rw m0 b_hi o_hi mem_hi0 ->
  vm_out_writable m0 b_out o_out ->
  range_disjoint b_code o_code (o_code + 4 * n_instrs) b_mem o_mem (o_mem + VM_MEM_BYTES) ->
  range_disjoint b_code o_code (o_code + 4 * n_instrs) b_hi  o_hi  (o_hi + 4) ->
  range_disjoint b_code o_code (o_code + 4 * n_instrs) b_out o_out (o_out + 24) ->
  range_disjoint b_mem  o_mem  (o_mem + VM_MEM_BYTES)  b_hi  o_hi  (o_hi + 4) ->
  range_disjoint b_mem  o_mem  (o_mem + VM_MEM_BYTES)  b_out o_out (o_out + 24) ->
  range_disjoint b_hi   o_hi   (o_hi + 4)              b_out o_out (o_out + 24) ->
  let res := vm_run_detailed code n_instrs mem0 ro_end fuel mem_hi0 in
  exists m_end,
    exec_call ge (Internal f_vm_run)
      (Vptr b_code (Ptrofs.repr o_code) ::
       Vint (Int.repr n_instrs) ::
       Vptr b_mem (Ptrofs.repr o_mem) ::
       Vint (Int.repr ro_end) ::
       Vlong (Int64.repr fuel) ::
       Vptr b_hi (Ptrofs.repr o_hi) ::
       Vptr b_out (Ptrofs.repr o_out) :: nil)
      m0 (Vint (Int.repr (vm_status_to_Z res.(vr_status)))) m_end /\
    byte_array_rw m_end b_mem o_mem VM_MEM_BYTES res.(vr_mem) /\
    u32_cell_rw m_end b_hi o_hi res.(vr_mem_hi) /\
    vm_out_at m_end b_out o_out
      (vm_status_to_Z res.(vr_status)) (vm_trap_to_Z res.(vr_trap))
      res.(vr_pc) res.(vr_fuel_used) /\
    0 <= res.(vr_fuel_used) <= fuel /\
    (forall i, 0 <= i < Z.min ro_end VM_MEM_BYTES ->
      Mem.load Mint8unsigned m_end b_mem (o_mem + i) =
      Mem.load Mint8unsigned m0 b_mem (o_mem + i)) /\
    Mem.unchanged_on (outside_caller_writes b_mem o_mem ro_end b_hi o_hi b_out o_out) m0 m_end.
Proof.
  intros Hmemset m0 b_code o_code n_instrs code b_mem o_mem mem0 ro_end fuel
         b_hi o_hi mem_hi0 b_out o_out
         Hni Hro_rng Hfuel_rng Hcode0 Hmem0 Hhi0 Hout0
         Hd_cm Hd_ch Hd_co Hd_mh Hd_mo Hd_ho.
  (* 1. Allocate local `uint64_t regs[16]` on entry to f_vm_run *)
  destruct (Mem.alloc m0 0 128) as [m1 b_regs] eqn:Halloc.
  assert (Hfresh : ~ Mem.valid_block m0 b_regs)
    by (eapply Mem.fresh_block_alloc; exact Halloc).
  assert (Hvb_regs1 : Mem.valid_block m1 b_regs)
    by (eapply Mem.valid_new_block; exact Halloc).
  assert (Hrp_regs1 : Mem.range_perm m1 b_regs 0 128 Cur Freeable).
  { intros p Hp. eapply Mem.perm_alloc_2; [exact Halloc | exact Hp]. }
  assert (Hne_rc : b_regs <> b_code)
    by (intro Heq; subst; apply Hfresh; exact (proj1 (proj2 (proj2 Hcode0)))).
  assert (Hne_rm : b_regs <> b_mem)
    by (intro Heq; subst; apply Hfresh; exact (proj1 (proj2 (proj2 Hmem0)))).
  assert (Hne_rh : b_regs <> b_hi)
    by (intro Heq; subst; apply Hfresh; exact (proj1 (proj2 (proj2 (proj2 (proj2 Hhi0)))))).
  assert (Hne_ro : b_regs <> b_out)
    by (intro Heq; subst; apply Hfresh; exact (proj1 (proj2 (proj2 (proj2 Hout0))))).
  assert (Halloc_v : alloc_variables ge empty_env m0 (fn_vars f_vm_run) (vm_run_env b_regs) m1).
  { unfold f_vm_run; simpl fn_vars.
    eapply alloc_variables_cons; [rewrite sizeof_regs_array; exact Halloc | apply alloc_variables_nil]. }
  assert (Hunc_alloc : Mem.unchanged_on (fun b _ => b <> b_regs) m0 m1)
    by (eapply Mem.alloc_unchanged_on; exact Halloc).

  (* 2. Zero-initialize regs[16] via memset(regs, 0, sizeof(regs)) *)
  destruct (regs_memset_zero m1 b_regs Hvb_regs1 Hrp_regs1)
    as [m2 [Hsb_zero [Hregs2 Hunc_zero]]].
  assert (Hunc_02 : Mem.unchanged_on (fun b _ => b <> b_regs) m0 m2)
    by (eapply Mem.unchanged_on_trans; [exact Hunc_alloc | exact Hunc_zero]).
  assert (Hcode2 : byte_array_ro m2 b_code o_code (4 * n_instrs) code)
    by (eapply byte_array_ro_unchanged; [exact Hunc_02 | intros; congruence | exact Hcode0]).
  assert (Hmem2 : byte_array_rw m2 b_mem o_mem VM_MEM_BYTES mem0)
    by (eapply byte_array_rw_unchanged; [exact Hunc_02 | intros; congruence | exact Hmem0]).
  assert (Hhi2 : u32_cell_rw m2 b_hi o_hi mem_hi0)
    by (eapply u32_cell_rw_unchanged; [exact Hunc_02 | intros; congruence | exact Hhi0]).
  assert (Hout2 : vm_out_writable m2 b_out o_out)
    by (eapply vm_out_writable_unchanged; [exact Hunc_02 | intros; congruence | exact Hout0]).

  (* 3. Initial temp_env after parameter binding + fl/used/pc initialization *)
  set (le0 := PTree.set _out (Vptr b_out (Ptrofs.repr o_out))
             (PTree.set _mem_hi (Vptr b_hi (Ptrofs.repr o_hi))
             (PTree.set _fuel (Vlong (Int64.repr fuel))
             (PTree.set _ro_end (Vint (Int.repr ro_end))
             (PTree.set _mem (Vptr b_mem (Ptrofs.repr o_mem))
             (PTree.set _n_instrs (Vint (Int.repr n_instrs))
             (PTree.set _code (Vptr b_code (Ptrofs.repr o_code))
               (create_undef_temps (fn_temps f_vm_run))))))))).
  set (le1 := PTree.set _fl (Vlong (Int64.repr fuel)) le0).
  set (le2 := PTree.set _used (Vlong (Int64.repr 0)) le1).
  set (le3 := PTree.set _pc (Vint (Int.repr 0)) le2).

  (* Execute the 4 prologue statements: fl=fuel; used=0; pc=0; memset(regs,0,128); *)
  destruct find_funct_memset as [b_memset [Hsym_ms Hfun_ms]].
  assert (Hprol4 :
    exec_stmt ge f_vm_run (vm_run_env b_regs)
      (seq_l f_vm_run.(fn_body)) le0 m1 le1 m1 /\
    exec_stmt ge f_vm_run (vm_run_env b_regs)
      (seq_l (seq_r f_vm_run.(fn_body))) le1 m1 le2 m1 /\
    exec_stmt ge f_vm_run (vm_run_env b_regs)
      (seq_l (seq_r (seq_r f_vm_run.(fn_body)))) le2 m1 le3 m1 /\
    exec_stmt ge f_vm_run (vm_run_env b_regs)
      (seq_l (seq_r (seq_r (seq_r f_vm_run.(fn_body))))) le3 m1 le3 m2).
  { repeat split.
    - (* _fl = _fuel *)
      apply exec_set. apply eval_Etempvar. subst le0.
      rewrite !PTree.gso by discriminate. rewrite PTree.gss. reflexivity.
    - (* _used = (tulong) 0u *)
      apply exec_set. eapply eval_Ecast; [apply eval_Econst_int | c_eval; reflexivity].
    - (* _pc = 0u *)
      apply exec_set. apply eval_Econst_int.
    - (* memset(regs, 0, sizeof(regs)) *)
      eapply exec_call_stmt with (fd := fd_memset)
        (vargs := Vptr b_regs Ptrofs.zero :: Vint (Int.repr 0) :: Vlong (Int64.repr 128) :: nil)
        (vres := Vptr b_regs Ptrofs.zero).
      + reflexivity.
      + apply eval_vm_global_fun; [discriminate | exact Hsym_ms | reflexivity].
      + econstructor.
        * eapply eval_Elvalue.
          -- apply eval_Evar_local. unfold vm_run_env. rewrite PTree.gss. reflexivity.
          -- apply deref_loc_reference. reflexivity.
        * c_eval. reflexivity.
        * econstructor; [apply eval_Econst_int | c_eval; reflexivity |].
          econstructor; [apply eval_Esizeof | | constructor].
          rewrite sizeof_regs_array.
          cbv beta iota zeta delta [Vptrofs Archi.ptr64 sem_cast classify_cast typeof tulong Ptrofs.to_int64].
          rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 18446744073709551615; lia).
          reflexivity.
      + exact Hfun_ms.
      + reflexivity.
      + intros k Hcc. apply star_one. eapply step_external_function.
        apply Hmemset; [change Int64.max_unsigned with 18446744073709551615; lia |].
        rewrite Ptrofs.unsigned_zero.
        change (Int.unsigned (Int.repr 0)) with 0.
        change (Byte.repr 0) with Byte.zero.
        change (Z.to_nat 128) with 128%nat.
        exact Hsb_zero. }

  (* Helper: turn body execution from (le3, m2) into full exec_call of f_vm_run from m0 *)
  assert (Hwrap_call : forall vret m_end,
    exec_stmt_ret ge f_vm_run (vm_run_env b_regs)
      (seq_r (seq_r (seq_r (seq_r f_vm_run.(fn_body))))) le3 m2 vret m_end ->
    exec_call ge (Internal f_vm_run)
      (Vptr b_code (Ptrofs.repr o_code) :: Vint (Int.repr n_instrs) ::
       Vptr b_mem (Ptrofs.repr o_mem) :: Vint (Int.repr ro_end) ::
       Vlong (Int64.repr fuel) :: Vptr b_hi (Ptrofs.repr o_hi) ::
       Vptr b_out (Ptrofs.repr o_out) :: nil)
      m0 vret m_end).
  { intros vret m_end Hrest k Hcc.
    destruct Hprol4 as (S1 & S2 & S3 & S4).
    eapply star_left.
    - eapply step_internal_function.
      eapply function_entry2_intro with (e := vm_run_env b_regs) (m' := m1) (le := le0).
      + exact f_vm_run_vars_norepet.
      + exact f_vm_run_params_norepet.
      + exact f_vm_run_params_temps_disjoint.
      + exact Halloc_v.
      + reflexivity.
    - assert (Hbody_split :
        f_vm_run.(fn_body) =
        Ssequence (seq_l f_vm_run.(fn_body))
          (Ssequence (seq_l (seq_r f_vm_run.(fn_body)))
            (Ssequence (seq_l (seq_r (seq_r f_vm_run.(fn_body))))
              (Ssequence (seq_l (seq_r (seq_r (seq_r f_vm_run.(fn_body)))))
                (seq_r (seq_r (seq_r (seq_r f_vm_run.(fn_body))))))))).
      { reflexivity. }
      assert (Hfull_body : exec_stmt_ret ge f_vm_run (vm_run_env b_regs) f_vm_run.(fn_body) le0 m1 vret m_end).
      { rewrite Hbody_split.
        eapply exec_seq_ret2; [exact S1 |].
        eapply exec_seq_ret2; [exact S2 |].
        eapply exec_seq_ret2; [exact S3 |].
        eapply exec_seq_ret2; [exact S4 | exact Hrest]. }
      assert (Hk_eq : call_cont k = k) by (destruct k; simpl in Hcc; try contradiction; reflexivity).
      rewrite <- Hk_eq at 2.
      apply Hfull_body.
    - reflexivity. }

  (* 4. Evaluate `ro_end > MAX_CHK_ENV` (4194304) *)
  assert (Hro_le3 : le3!_ro_end = Some (Vint (Int.repr ro_end))).
  { subst le3 le2 le1 le0. rewrite !PTree.gso by discriminate. rewrite PTree.gss. reflexivity. }
  assert (Hout_le3 : le3!_out = Some (Vptr b_out (Ptrofs.repr o_out))).
  { subst le3 le2 le1 le0. rewrite !PTree.gso by discriminate. rewrite PTree.gss. reflexivity. }
  assert (Hro_cmp :
    eval_expr ge (vm_run_env b_regs) le3 m2
      (Ebinop Ogt (Etempvar _ro_end tuint) (Econst_int (Int.repr 4194304) tint) tint)
      (Val.of_bool (Z.gtb ro_end MAX_CHK_ENV))).
  { eapply eval_Ebinop; [apply eval_Etempvar; exact Hro_le3 | apply eval_Econst_int |].
    c_eval. rewrite int_ltu_repr by (change Int.max_unsigned with 4294967295 in *; lia).
    unfold MAX_CHK_ENV.
    replace (4194304 <? ro_end) with (ro_end >? 4194304)
      by (destruct (Z.ltb_spec 4194304 ro_end), (Z.gtb_spec ro_end 4194304); lia || reflexivity).
    reflexivity. }

  (* Helper: convert Mem.unchanged_on (b <> b_regs /\ outside_caller_writes) to caller-only *)
  assert (Hdrop_regs : forall m_end,
    Mem.unchanged_on (fun b p => b <> b_regs /\ outside_caller_writes b_mem o_mem ro_end b_hi o_hi b_out o_out b p) m0 m_end ->
    Mem.unchanged_on (outside_caller_writes b_mem o_mem ro_end b_hi o_hi b_out o_out) m0 m_end).
  { intros m_end Hunc. eapply Mem.unchanged_on_implies; [exact Hunc |].
    intros b p Hp Hvb. split; [intro Heq; subst; contradiction | exact Hp]. }

  (* Helper: derive RO-prefix byte preservation in m_end from outside_caller_writes *)
  assert (Hro_preserve : forall m_end,
    Mem.unchanged_on (outside_caller_writes b_mem o_mem ro_end b_hi o_hi b_out o_out) m0 m_end ->
    forall i, 0 <= i < Z.min ro_end VM_MEM_BYTES ->
      Mem.load Mint8unsigned m_end b_mem (o_mem + i) =
      Mem.load Mint8unsigned m0 b_mem (o_mem + i)).
  { intros m_end Hunc i Hi.
    pose proof (proj2 (proj2 (proj2 (proj2 Hmem0))) i ltac:(lia)) as Hld0.
    rewrite Hld0.
    eapply Mem.load_unchanged_on; [exact Hunc | | exact Hld0].
    intros j Hj. change (size_chunk Mint8unsigned) with 1 in Hj.
    refine (conj _ (conj _ _)).
    - right; left; lia.
    - destruct Hd_mh as [Hne|[Hlt|Hge]]; unfold not_in_range; [left; exact Hne | right; left; lia | right; right; lia].
    - destruct Hd_mo as [Hne|[Hlt|Hge]]; unfold not_in_range; [left; exact Hne | right; left; lia | right; right; lia]. }

  (* 5. Branch on `ro_end > MAX_CHK_ENV` *)
  cbv zeta. unfold vm_run_detailed.
  destruct (Z.gtb ro_end MAX_CHK_ENV) eqn:Hro_gt.
  - (* Case A: ro_end > MAX_CHK_ENV -> immediate TRAP_MEM_OOB, mem and mem_hi untouched *)
    cbn [vr_status vr_trap vr_pc vr_fuel_used vr_mem vr_mem_hi].
    destruct find_funct_vm_ret as [b_ret [Hsym_ret Hfun_ret]].
    destruct (f_vm_ret_correct m2 b_out o_out
                (vm_status_to_Z VM_TRAP) (vm_trap_to_Z TRAP_MEM_OOB) 0 0
                Hout2
                ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                ltac:(simpl; change Int.max_unsigned with 4294967295; lia)
                ltac:(change Int.max_unsigned with 4294967295; lia)
                ltac:(change Int64.max_unsigned with 18446744073709551615; lia))
      as [m3 [Hcall_ret [Hout3 Hunc_ret]]].
    assert (Hregs3 : regs_at m3 b_regs (fun _ => Int64.zero))
      by (eapply regs_at_unchanged; [exact Hunc_ret | intros p _; left; exact Hne_ro | exact Hregs2]).
    destruct (regs_free m3 b_regs (fun _ => Int64.zero) Hregs3) as [m_end [Hfr Hunc_fr]].
    assert (Hunc_caller : Mem.unchanged_on (outside_caller_writes b_mem o_mem ro_end b_hi o_hi b_out o_out) m0 m_end).
    { apply Hdrop_regs.
      eapply Mem.unchanged_on_trans.
      - eapply Mem.unchanged_on_implies; [exact Hunc_02 | intros b p [Hne _] _; exact Hne].
      - eapply Mem.unchanged_on_trans.
        + eapply Mem.unchanged_on_implies; [exact Hunc_ret | intros b p (_&_&_&Ho) _; exact Ho].
        + eapply Mem.unchanged_on_implies; [exact Hunc_fr | intros b p [Hne _] _; exact Hne]. }
    assert (Hmem_end : byte_array_rw m_end b_mem o_mem VM_MEM_BYTES mem0).
    { eapply byte_array_rw_unchanged; [exact Hunc_fr | intros; congruence |].
      eapply byte_array_rw_unchanged; [exact Hunc_ret | | exact Hmem2].
      intros i Hi. destruct Hd_mo as [Hne|[Hlt|Hge]]; unfold not_in_range;
      [left; exact Hne | right; left; lia | right; right; lia]. }
    assert (Hhi_end : u32_cell_rw m_end b_hi o_hi mem_hi0).
    { eapply u32_cell_rw_unchanged; [exact Hunc_fr | intros; congruence |].
      eapply u32_cell_rw_unchanged; [exact Hunc_ret | | exact Hhi2].
      intros p Hp. destruct Hd_ho as [Hne|[Hlt|Hge]]; unfold not_in_range;
      [left; exact Hne | right; left; lia | right; right; lia]. }
    assert (Hout_end : vm_out_at m_end b_out o_out
                         (vm_status_to_Z VM_TRAP) (vm_trap_to_Z TRAP_MEM_OOB) 0 0).
    { destruct Hout3 as (Hw3 & L0 & L4 & L8 & L12 & L16).
      refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      - eapply vm_out_writable_unchanged; [exact Hunc_fr | intros; congruence | exact Hw3].
      - eapply Mem.load_unchanged_on; [exact Hunc_fr | intros; congruence | exact L0].
      - eapply Mem.load_unchanged_on; [exact Hunc_fr | intros; congruence | exact L4].
      - eapply Mem.load_unchanged_on; [exact Hunc_fr | intros; congruence | exact L8].
      - eapply Mem.load_unchanged_on; [exact Hunc_fr | intros; congruence | exact L12].
      - eapply Mem.load_unchanged_on; [exact Hunc_fr | intros; congruence | exact L16]. }
    exists m_end.
    assert (Hfb0 : 0 <= 0 <= fuel) by lia.
    refine (conj _ (conj Hmem_end (conj Hhi_end (conj Hout_end (conj Hfb0 (conj (Hro_preserve m_end Hunc_caller) Hunc_caller)))))).
    apply Hwrap_call.
    change (seq_r (seq_r (seq_r (seq_r f_vm_run.(fn_body))))) with
      (Ssequence (seq_l (seq_r (seq_r (seq_r (seq_r f_vm_run.(fn_body)))))) s_vm_loop).
    eapply exec_seq_ret1.
    eapply exec_ifthenelse_ret_true; [exact Hro_cmp | apply bool_val_of_bool |].
    eapply exec_seq_ret2.
    + eapply exec_call_stmt with (fd := Internal f_vm_ret);
        [reflexivity
        | apply eval_vm_global_fun; [discriminate | exact Hsym_ret | reflexivity]
        | | exact Hfun_ret | reflexivity | exact Hcall_ret].
      econstructor; [apply eval_Etempvar; exact Hout_le3 | reflexivity |].
      econstructor; [apply eval_Econst_int | c_eval; reflexivity |].
      econstructor; [apply eval_Econst_int | c_eval; reflexivity |].
      econstructor; [apply eval_Econst_int | c_eval; reflexivity |].
      econstructor; [apply eval_Econst_int | c_eval; reflexivity |].
      constructor.
    + eapply exec_return_some with (v := Vint (Int.repr (vm_status_to_Z VM_TRAP))).
      * apply eval_Etempvar. simpl. rewrite PTree.gss. reflexivity.
      * c_eval. reflexivity.
      * rewrite blocks_of_vm_run_env. simpl. rewrite Hfr. reflexivity.

  - (* Case B: ro_end <= MAX_CHK_ENV -> execute s_vm_loop via vm_loop_correct *)
    assert (Hro_le : 0 <= ro_end <= MAX_CHK_ENV)
      by (destruct (Z.gtb_spec ro_end MAX_CHK_ENV); [discriminate | lia]).
    set (L := {| vl_code := b_code; vl_ocode := o_code; vl_ni := n_instrs;
                 vl_mem := b_mem; vl_omem := o_mem; vl_ro_end := ro_end;
                 vl_hi := b_hi; vl_ohi := o_hi;
                 vl_out := b_out; vl_oout := o_out;
                 vl_regs := b_regs; vl_code_fn := code |}).
    assert (Hval : VmLayoutValid L).
    { unfold VmLayoutValid; simpl.
      exact (conj Hni (conj Hro_le (conj Hd_cm (conj Hd_ch (conj Hd_co
        (conj Hd_mh (conj Hd_mo (conj Hd_ho (conj Hne_rc (conj Hne_rm (conj Hne_rh Hne_ro))))))))))). }
    assert (Hle3_inv : le_loop_inv L 0 (Z.of_nat (Z.to_nat fuel)) 0 le3).
    { rewrite Z2Nat.id by lia.
      unfold le_loop_inv; simpl.
      subst le3 le2 le1 le0.
      repeat split; repeat (rewrite PTree.gso by discriminate); try rewrite PTree.gss; reflexivity. }
    assert (Hloop_inv0 : vm_loop_inv L (init_vm_state mem0 ro_end mem_hi0) (Z.of_nat (Z.to_nat fuel)) 0 le3 m2).
    { unfold vm_loop_inv, vm_mem_inv, init_vm_state; simpl.
      rewrite Z2Nat.id by lia.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); try lia.
      - rewrite Z2Nat.id in Hle3_inv by lia. exact Hle3_inv.
      - exact (conj eq_refl (conj Hcode2 (conj Hmem2 (conj Hregs2 (conj Hhi2 Hout2))))). }
    destruct (vm_loop_correct L (Z.to_nat fuel) (init_vm_state mem0 ro_end mem_hi0) 0 le3 m2 Hval Hloop_inv0)
      as [m_end [Hloop_ret (Hmem_e & Hhi_e & Hout_e & Hunc_loop)]].
    assert (Hmin_ro : Z.min ro_end VM_MEM_BYTES = ro_end)
      by (unfold MAX_CHK_ENV, VM_MEM_BYTES in *; lia).
    assert (Hunc_caller : Mem.unchanged_on (outside_caller_writes b_mem o_mem ro_end b_hi o_hi b_out o_out) m0 m_end).
    { apply Hdrop_regs.
      eapply Mem.unchanged_on_trans.
      - eapply Mem.unchanged_on_implies; [exact Hunc_02 | intros b p [Hne _] _; exact Hne].
      - eapply Mem.unchanged_on_implies; [exact Hunc_loop |].
        intros b p (Hne & Hm & Hh & Ho) _.
        unfold outside_vm_writes; simpl.
        rewrite Hmin_ro in Hm.
        exact (conj Hne (conj Hm (conj Hh Ho))). }
    assert (Hfb : 0 <= (vm_exec_n_detailed code n_instrs (Z.to_nat fuel) (init_vm_state mem0 ro_end mem_hi0) 0).(vr_fuel_used) <= fuel).
    { pose proof (vm_exec_n_fuel_bound code n_instrs (Z.to_nat fuel) (init_vm_state mem0 ro_end mem_hi0) 0) as H.
      rewrite Z2Nat.id in H by lia. lia. }
    exists m_end.
    refine (conj _ (conj Hmem_e (conj Hhi_e (conj Hout_e (conj Hfb (conj (Hro_preserve m_end Hunc_caller) Hunc_caller)))))).
    apply Hwrap_call.
    change (seq_r (seq_r (seq_r (seq_r f_vm_run.(fn_body))))) with
      (Ssequence (seq_l (seq_r (seq_r (seq_r (seq_r f_vm_run.(fn_body)))))) s_vm_loop).
    eapply exec_seq_ret2.
    + eapply exec_ifthenelse_false; [exact Hro_cmp | apply bool_val_of_bool | apply exec_skip].
    + exact Hloop_ret.
Qed.

(* -------------------------------------------------------------------------- *)
(* 5. Top-level Lock 1 §5.2 refinement theorem: f_vm_run refines vm_run_spec  *)
(* -------------------------------------------------------------------------- *)

Theorem f_vm_run_refines_vm_run_spec :
  forall (Hmemset : memset_spec ge)
         (m0 : mem)
         (prog env : list byte) (n_instrs : Z) (fuel : int64)
         (b_code : block) (o_code : Z)
         (b_mem  : block) (o_mem  : Z)
         (b_hi   : block) (o_hi   : Z)
         (b_out  : block) (o_out  : Z),
  Z.of_nat (length prog) = 4 * n_instrs ->
  0 <= n_instrs <= MAX_CHK_INSTRS ->
  Z.of_nat (length env) <= Int.max_unsigned ->
  byte_array_ro m0 b_code o_code (4 * n_instrs) (nth_byte prog) ->
  byte_array_rw m0 b_mem o_mem VM_MEM_BYTES (env_to_mem env) ->
  u32_cell_rw m0 b_hi o_hi (Z.of_nat (length env)) ->
  vm_out_writable m0 b_out o_out ->
  range_disjoint b_code o_code (o_code + 4 * n_instrs) b_mem o_mem (o_mem + VM_MEM_BYTES) ->
  range_disjoint b_code o_code (o_code + 4 * n_instrs) b_hi  o_hi  (o_hi + 4) ->
  range_disjoint b_code o_code (o_code + 4 * n_instrs) b_out o_out (o_out + 24) ->
  range_disjoint b_mem  o_mem  (o_mem + VM_MEM_BYTES)  b_hi  o_hi  (o_hi + 4) ->
  range_disjoint b_mem  o_mem  (o_mem + VM_MEM_BYTES)  b_out o_out (o_out + 24) ->
  range_disjoint b_hi   o_hi   (o_hi + 4)              b_out o_out (o_out + 24) ->
  let ro_end := Z.of_nat (length env) in
  let res := vm_run_detailed (nth_byte prog) n_instrs (env_to_mem env) ro_end (Int64.unsigned fuel) ro_end in
  exists m_end,
    (* 1. Exact Clight execution with E0 trace (no UB) returning vm_run_spec *)
    exec_call ge (Internal f_vm_run)
      (Vptr b_code (Ptrofs.repr o_code) ::
       Vint (Int.repr n_instrs) ::
       Vptr b_mem (Ptrofs.repr o_mem) ::
       Vint (Int.repr ro_end) ::
       Vlong fuel ::
       Vptr b_hi (Ptrofs.repr o_hi) ::
       Vptr b_out (Ptrofs.repr o_out) :: nil)
      m0 (Vint (Int.repr (vm_status_to_Z (vm_run_spec prog env fuel)))) m_end /\
    (* 2. Exact final VM memory, mem_hi, and VmOut struct *)
    res.(vr_status) = vm_run_spec prog env fuel /\
    byte_array_rw m_end b_mem o_mem VM_MEM_BYTES res.(vr_mem) /\
    u32_cell_rw m_end b_hi o_hi res.(vr_mem_hi) /\
    vm_out_at m_end b_out o_out
      (vm_status_to_Z (vm_run_spec prog env fuel)) (vm_trap_to_Z res.(vr_trap))
      res.(vr_pc) res.(vr_fuel_used) /\
    0 <= res.(vr_fuel_used) <= Int64.unsigned fuel /\
    (* 3. Read-only prefix [0..min(len(env), 8MiB)) preserved byte-for-byte in memory *)
    (forall i, 0 <= i < Z.min ro_end VM_MEM_BYTES ->
      Mem.load Mint8unsigned m_end b_mem (o_mem + i) =
      Mem.load Mint8unsigned m0 b_mem (o_mem + i)) /\
    (* 4. Rule 2.4 high-water zeroing invariant in CompCert memory *)
    (ro_end <= MAX_CHK_ENV ->
      ro_end <= res.(vr_mem_hi) <= VM_MEM_BYTES /\
      forall i, res.(vr_mem_hi) <= i < VM_MEM_BYTES ->
        Mem.load Mint8unsigned m_end b_mem (o_mem + i) = Some (Vint Int.zero)) /\
    (* 5. All caller memory outside VM write regions is untouched *)
    Mem.unchanged_on (outside_caller_writes b_mem o_mem ro_end b_hi o_hi b_out o_out) m0 m_end.
Proof.
  intros Hmemset m0 prog env n_instrs fuel b_code o_code b_mem o_mem b_hi o_hi b_out o_out
         Hplen Hni Henv_max Hcode0 Hmem0 Hhi0 Hout0 Hd_cm Hd_ch Hd_co Hd_mh Hd_mo Hd_ho.
  cbv zeta.
  set (ro_end := Z.of_nat (length env)).
  assert (Hni_div : Z.of_nat (length prog) / 4 = n_instrs).
  { rewrite Hplen, Z.mul_comm, Z.div_mul by lia. reflexivity. }
  assert (Hfuel_rng : 0 <= Int64.unsigned fuel <= Int64.max_unsigned)
    by (pose proof (Int64.unsigned_range_2 fuel); lia).
  pose proof (vm_run_detailed_status_eq prog env fuel) as Hst_eq.
  rewrite Hni_div in Hst_eq.
  destruct (f_vm_run_detailed_correct Hmemset m0 b_code o_code n_instrs (nth_byte prog)
              b_mem o_mem (env_to_mem env) ro_end (Int64.unsigned fuel)
              b_hi o_hi ro_end b_out o_out
              Hni ltac:(lia) Hfuel_rng Hcode0 Hmem0 Hhi0 Hout0
              Hd_cm Hd_ch Hd_co Hd_mh Hd_mo Hd_ho)
    as [m_end (Hcall & Hmem_e & Hhi_e & Hout_e & Hfb & Hro_e & Hunc_e)].
  cbv zeta in Hcall, Hmem_e, Hhi_e, Hout_e, Hfb.
  fold ro_end in Hst_eq.
  rewrite Int64.repr_unsigned in Hcall.
  rewrite Hst_eq in Hcall, Hout_e.
  exists m_end.
  refine (conj Hcall (conj Hst_eq (conj Hmem_e (conj Hhi_e (conj Hout_e (conj Hfb (conj Hro_e (conj _ Hunc_e)))))))).
  intros Hro_le.
  assert (Henv_zero : forall i, ro_end <= i < VM_MEM_BYTES -> env_to_mem env i = Byte.zero).
  { intros i Hi. unfold env_to_mem. destruct (Z_lt_dec i (Z.of_nat (length env))); [lia | reflexivity]. }
  pose proof (vm_run_mem_hi_zero_invariant (nth_byte prog) n_instrs (env_to_mem env) ro_end
                (Int64.unsigned fuel) ro_end
                ltac:(unfold MAX_CHK_ENV, VM_MEM_BYTES in *; lia) Henv_zero)
    as [Hhi_rng Hzero_e].
  split; [exact Hhi_rng |].
  intros i Hi.
  pose proof (proj2 (proj2 (proj2 (proj2 Hmem_e))) i ltac:(lia)) as Hld.
  rewrite Hzero_e in Hld by exact Hi.
  exact Hld.
Qed.

Corollary f_vm_run_max_chk_fuel_safe :
  forall (Hmemset : memset_spec ge)
         (m0 : mem)
         (prog env : list byte) (n_instrs : Z) (fuel : int64)
         (b_code : block) (o_code : Z)
         (b_mem  : block) (o_mem  : Z)
         (b_hi   : block) (o_hi   : Z)
         (b_out  : block) (o_out  : Z),
  Z.of_nat (length prog) = 4 * n_instrs ->
  0 <= n_instrs <= MAX_CHK_INSTRS ->
  Z.of_nat (length env) <= MAX_CHK_ENV ->
  Int64.unsigned fuel <= MAX_CHK_FUEL ->
  byte_array_ro m0 b_code o_code (4 * n_instrs) (nth_byte prog) ->
  byte_array_rw m0 b_mem o_mem VM_MEM_BYTES (env_to_mem env) ->
  u32_cell_rw m0 b_hi o_hi (Z.of_nat (length env)) ->
  vm_out_writable m0 b_out o_out ->
  range_disjoint b_code o_code (o_code + 4 * n_instrs) b_mem o_mem (o_mem + VM_MEM_BYTES) ->
  range_disjoint b_code o_code (o_code + 4 * n_instrs) b_hi  o_hi  (o_hi + 4) ->
  range_disjoint b_code o_code (o_code + 4 * n_instrs) b_out o_out (o_out + 24) ->
  range_disjoint b_mem  o_mem  (o_mem + VM_MEM_BYTES)  b_hi  o_hi  (o_hi + 4) ->
  range_disjoint b_mem  o_mem  (o_mem + VM_MEM_BYTES)  b_out o_out (o_out + 24) ->
  range_disjoint b_hi   o_hi   (o_hi + 4)              b_out o_out (o_out + 24) ->
  let ro_end := Z.of_nat (length env) in
  let res := vm_run_detailed (nth_byte prog) n_instrs (env_to_mem env) ro_end (Int64.unsigned fuel) ro_end in
  exists m_end,
    exec_call ge (Internal f_vm_run)
      (Vptr b_code (Ptrofs.repr o_code) ::
       Vint (Int.repr n_instrs) ::
       Vptr b_mem (Ptrofs.repr o_mem) ::
       Vint (Int.repr ro_end) ::
       Vlong fuel ::
       Vptr b_hi (Ptrofs.repr o_hi) ::
       Vptr b_out (Ptrofs.repr o_out) :: nil)
      m0 (Vint (Int.repr (vm_status_to_Z (vm_run_spec prog env fuel)))) m_end /\
    0 <= res.(vr_fuel_used) <= MAX_CHK_FUEL /\
    ro_end <= res.(vr_mem_hi) <= VM_MEM_BYTES /\
    (forall i, res.(vr_mem_hi) <= i < VM_MEM_BYTES ->
      Mem.load Mint8unsigned m_end b_mem (o_mem + i) = Some (Vint Int.zero)) /\
    (forall i, 0 <= i < ro_end ->
      Mem.load Mint8unsigned m_end b_mem (o_mem + i) =
      Mem.load Mint8unsigned m0 b_mem (o_mem + i)).
Proof.
  intros Hmemset m0 prog env n_instrs fuel b_code o_code b_mem o_mem b_hi o_hi b_out o_out
         Hplen Hni Henv_max Hfuel_max Hcode0 Hmem0 Hhi0 Hout0
         Hd_cm Hd_ch Hd_co Hd_mh Hd_mo Hd_ho.
  cbv zeta.
  destruct (f_vm_run_refines_vm_run_spec Hmemset m0 prog env n_instrs fuel
              b_code o_code b_mem o_mem b_hi o_hi b_out o_out
              Hplen Hni ltac:(unfold MAX_CHK_ENV in *; change Int.max_unsigned with 4294967295; lia)
              Hcode0 Hmem0 Hhi0 Hout0 Hd_cm Hd_ch Hd_co Hd_mh Hd_mo Hd_ho)
    as [m_end (Hcall & _ & _ & _ & _ & Hfb & Hro & Hhi_z & _)].
  destruct (Hhi_z Henv_max) as [Hhi_rng Hzero].
  exists m_end.
  refine (conj Hcall (conj _ (conj Hhi_rng (conj Hzero _)))).
  - lia.
  - intros i Hi. apply Hro. unfold MAX_CHK_ENV, VM_MEM_BYTES in *. lia.
Qed.
