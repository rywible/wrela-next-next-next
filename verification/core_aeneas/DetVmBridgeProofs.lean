import Decisions

open Aeneas Aeneas.Std Result holw Aeneas.Std.WP
open holw.wasm holw.wasm_axioms
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace CoreAudit

theorem stepCharge (u f : U64) :
    wasm.charge_step u f ⦃ r => match r with
      | .Err e => e = .OutOfFuel ∧ f.val ≤ u.val
      | .Ok v => v.val = u.val + 1 ∧ v.val ≤ f.val ⦄ := by
  unfold wasm.charge_step
  split
  · step
    scalar_tac
  · simp_all

def PageDebit (used fuel pages rate : Nat) (r : core.result.Result U64 Trap) : Prop :=
  match r with
  | .Err e => e = .OutOfFuel ∧ fuel < used + pages * rate
  | .Ok v => v.val = used + pages * rate ∧ v.val ≤ fuel

theorem pageCharge (u f : U64) (p : U32) (rate : U64) :
    wasm.charge_pages u f p rate ⦃ r => PageDebit u.val f.val p.val rate.val r ⦄ := by
  unfold wasm.charge_pages
  apply spec_bind (UScalar.cast_inBounds_spec .U64 p (by scalar_tac))
  intro x hx
  have hm := U64.checked_mul_bv_spec x rate
  simp only [lift, bind_ok]
  cases e : U64.checked_mul x rate with
  | none =>
    rw [e] at hm
    simp only [hx] at hm
    simp only [spec_ok, PageDebit, true_and]
    scalar_tac
  | some cost =>
    rw [e] at hm
    have hc : cost.val = p.val * rate.val := by rw [← hx]; exact hm.2.1
    apply spec_bind (charge _ _ _)
    intro v hv
    cases v <;> simp_all [PageDebit, core.option.Option.ok_or]
    omega

theorem initialMemoryCharge (p : U32) (cfg : VmMemoryConfig) (f : U64) :
    wasm.initial_memory p cfg f ⦃ r =>
      if p.val ≤ cfg.max_mem_pages.val ∧ p.val ≤ 4096 then
        PageDebit 0 f.val p.val cfg.page_alloc_fuel.val r
      else r = .Err .OutOfBounds ⦄ := by
  unfold wasm.initial_memory
  simp only [wasm.MAX_MEM_PAGES]
  split
  · simp only [spec_ok]; split <;> scalar_tac
  split
  · simp only [spec_ok]; split <;> scalar_tac
  apply spec_mono (pageCharge _ _ _ _)
  intro r hr
  rw [ite_eq_left (by scalar_tac)]
  exact hr

theorem aluBitsTotal (op : isa.AluOp) (a b : U64) :
    isa.eval_bits op a b ⦃ _ => True ⦄ := by
  cases op <;> simp [isa.eval_bits, isa.popcount, isa.div_s32, isa.rem_s32,
    isa.div_s64, isa.rem_s64, lift, core.option.Option.ok_or]
  all_goals
    repeat' first
      | simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | split

theorem signedBoundary (a : U32) (b : U64) :
    isa.div_s32 a 0#u32 = ok (.Err .DivByZero) ∧
    isa.rem_s32 a 0#u32 = ok (.Err .DivByZero) ∧
    isa.div_s64 b 0#u64 = ok (.Err .DivByZero) ∧
    isa.rem_s64 b 0#u64 = ok (.Err .DivByZero) ∧
    isa.div_s32 2147483648#u32 4294967295#u32 = ok (.Err .IntOverflow) ∧
    isa.rem_s32 2147483648#u32 4294967295#u32 = ok (.Ok 0#u32) ∧
    isa.div_s64 9223372036854775808#u64 18446744073709551615#u64 = ok (.Err .IntOverflow) ∧
    isa.rem_s64 9223372036854775808#u64 18446744073709551615#u64 = ok (.Ok 0#u64) := by
  have m : IScalar.hcast .U32 core.num.I32.MIN = 2147483648#u32 := by decide
  have n : IScalar.hcast .U64 core.num.I64.MIN = 9223372036854775808#u64 := by decide
  have p : core.num.U32.MAX = 4294967295#u32 := by decide
  have q : core.num.U64.MAX = 18446744073709551615#u64 := by decide
  simp [isa.div_s32, isa.rem_s32, isa.div_s64, isa.rem_s64, lift, m, n, p, q]

private theorem boolCast (b : Bool) : core.convert.num.FromU32Bool.from b = UScalar.cast_fromBool .U32 b := by
  cases b <;> rfl

-- The witness is checked in both directions against the Rust tables.
def concrete : BlockAluOp → isa.AluOp
  | .I32Eqz => .I32Eqz | .I32Eq => .I32Eq | .I32Ne => .I32Ne
  | .I32LtS => .I32LtS | .I32LtU => .I32LtU | .I32GtU => .I32GtU
  | .I32LeS => .I32LeS | .I32LeU => .I32LeU | .I32GeU => .I32GeU
  | .I32Add => .I32Add | .I32Sub => .I32Sub | .I32Mul => .I32Mul
  | .I32And => .I32And | .I32Or => .I32Or | .I32Xor => .I32Xor
  | .I32Shl => .I32Shl | .I32ShrU => .I32ShrU

theorem blockAluCorrespondence (op : BlockAluOp) (x y : U64) :
    BlockAluOp.from_alu_op (concrete op) = ok (some op) ∧
    (∀ b, op.opcode_byte = ok b → isa.decode_alu b = ok (some (concrete op))) ∧
    isa.eval_bits (concrete op) x y = (do
      let z ← op.eval (UScalar.cast .U32 x) (UScalar.cast .U32 y)
      ok (core.result.Result.Ok (Val.I32 z))) := by
  refine ⟨by cases op <;> rfl, ?_, ?_⟩
  · cases op <;> simp only [BlockAluOp.opcode_byte, ok.injEq] <;> rintro _ rfl <;> rfl
  · cases op <;> simp [concrete, isa.eval_bits, BlockAluOp.eval, boolCast, lift]

theorem symbolicAluCorrespondence (op : SymbolicAluOp) (x y : U64) :
    SymbolicAluOp.from_alu_op (concrete (blockFor op)) = ok (some op) ∧
    (∀ b, op.opcode_byte = ok b → isa.decode_alu b = ok (some (concrete (blockFor op)))) ∧
    isa.eval_bits (concrete (blockFor op)) x y = (do
      let z ← op.eval (UScalar.cast .U32 x) (UScalar.cast .U32 y)
      ok (core.result.Result.Ok (Val.I32 z))) := by
  obtain ⟨_, hd, he⟩ := blockAluCorrespondence (blockFor op) x y
  have hb : op.opcode_byte = (blockFor op).opcode_byte := by cases op <;> rfl
  rw [hb, he]
  exact ⟨by cases op <;> rfl, hd, by cases op <;> rfl⟩

theorem popTotal (stack : alloc.vec.Vec Val) (floor : Usize) :
    wasm.pop_val stack floor ⦃ (r, stack') => match r with
      | .Err _ => stack' = stack
      | .Ok _ => stack'.length + 1 = stack.length ⦄ := by
  simp only [wasm.pop_val]
  split
  · simp
  step
  step
  apply spec_bind (alloc.vec.Vec.resize_spec _ _ _ _ rfl)
  intro v hv
  simp only [spec_ok_pair]
  have hlen : v.length = i.val := by
    simp [alloc.vec.Vec.length, hv, List.resize_length]
  scalar_tac

theorem pop32Total (s : alloc.vec.Vec Val) (f : Usize) :
    wasm.pop_i32 s f ⦃ (r, s') => match r with
      | .Err _ => True
      | .Ok _ => s'.length + 1 = s.length ⦄ := by
  unfold wasm.pop_i32
  apply spec_bind (popTotal _ _)
  rintro ⟨r, stack⟩ hr
  cases r with
  | Ok v =>
    cases v <;> simp [core.result.Result.Insts.CoreOpsTry.branch]
    simpa [alloc.vec.Vec.length] using hr
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem pop64Total (s : alloc.vec.Vec Val) (f : Usize) :
    wasm.pop_i64 s f ⦃ (r, s') => match r with
      | .Err _ => True
      | .Ok _ => s'.length + 1 = s.length ⦄ := by
  unfold wasm.pop_i64
  apply spec_bind (popTotal _ _)
  rintro ⟨r, stack⟩ hr
  cases r with
  | Ok v =>
    cases v <;> simp [core.result.Result.Insts.CoreOpsTry.branch]
    simpa [alloc.vec.Vec.length] using hr
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem popV128Total (s : alloc.vec.Vec Val) (f : Usize) :
    wasm.pop_v128 s f ⦃ (r, s') => match r with
      | .Err _ => True
      | .Ok _ => s'.length + 1 = s.length ⦄ := by
  unfold wasm.pop_v128
  apply spec_bind (popTotal _ _)
  rintro ⟨r, stack⟩ hr
  cases r with
  | Ok v =>
    cases v <;> simp [core.result.Result.Insts.CoreOpsTry.branch]
    simpa [alloc.vec.Vec.length] using hr
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem aluFloorTotal (op : isa.AluOp) (s : alloc.vec.Vec Val) (f : Usize) :
    isa.eval_alu_floor op s f ⦃ _ => True ⦄ := by
  have operands : isa.operands op ⦃ _ => True ⦄ := by cases op <;> simp [isa.operands]
  unfold isa.eval_alu_floor
  apply spec_bind operands
  rintro ⟨wide, binary⟩ _
  cases wide <;> cases binary <;> simp only
  case' false.true =>
    apply spec_bind (pop32Total s f)
    rintro ⟨r, stack⟩ _
    cases r
  case' true.true =>
    apply spec_bind (pop64Total s f)
    rintro ⟨r, stack⟩ _
    cases r
  all_goals
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, lift,
      -alloc.vec.Vec.len_val]
  all_goals
    split
    · simp
    step
    step
    split <;> try simp only [spec_ok]
    apply spec_bind (aluBitsTotal _ _ _)
    intro r _
    cases r <;> simp only [bind_ok, spec_ok]
    step

theorem markLoopTotal (d : Std.Array U64 64#usize) (last p : Usize)
    (hl : last.val < Usize.max) :
    wasm.mark_range_dirty_loop d last p ⦃ _ => True ⦄ := by
  rw [wasm.mark_range_dirty_loop]
  split
  · apply spec_bind (dirtyTotal _ _)
    intro d' _
    step
    exact markLoopTotal d' last p1 hl
  · simp
termination_by last.val + 1 - p.val
decreasing_by scalar_tac

theorem markRangeTotal (d : Std.Array U64 64#usize) (s n : Usize) :
    wasm.mark_range_dirty d s n ⦃ _ => True ⦄ := by
  unfold wasm.mark_range_dirty
  split
  · simp
  simp only [wasm.PAGE_SIZE]
  step
  step
  simp only [lift, bind_ok]
  step
  split
  · exact spec_mono (dirtyTotal _ _) (by simp)
  · apply markLoopTotal
    scalar_tac

theorem slotTotal (s : Slice Val) (i : Usize) (v : Val) (e : Trap) :
    wasm.write_slot s i v e ⦃ _ => True ⦄ := by
  simp only [wasm.write_slot, core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, bind_ok]
  cases s[i]? with
  | none => simp
  | some w =>
    cases v <;> cases w <;> simp [Val.val_type, ValType.Insts.CoreCmpPartialEqValType.eq, ValType.read_discriminant,
      wasm.ensure_trap, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem blockEndTotal (s : Slice Val) (l : Label) (h : l.stack_height.val ≤ 65536) :
    wasm.check_block_end s l ⦃ _ => True ⦄ := by
  unfold wasm.check_block_end
  apply spec_bind (UScalar.cast_inBounds_spec .Usize _ (by scalar_tac))
  intro base hb
  split
  · simp only; split <;> simp
  · rename_i t _
    simp only
    step
    split
    · simp
    split
    · simp
    step
    cases v <;> cases t <;> simp [Val.val_type, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, ValType.Insts.CoreCmpPartialEqValType.eq, ValType.read_discriminant]

private theorem lenFits (mem : Slice U8) : (Slice.len mem).val ≤ UScalar.max .U64 := by
  cases Usize.bounds_eq <;> scalar_tac

theorem readBytesTotal (n : Usize) (mem : Slice U8) (base off : U32) :
    wasm.read_bytes n mem base off ⦃ _ => True ⦄ := by
  unfold wasm.read_bytes
  apply spec_bind (UScalar.cast_inBounds_spec .U64 base (by scalar_tac))
  intro a ha
  apply spec_bind (UScalar.cast_inBounds_spec .U64 off (by scalar_tac))
  intro b hb
  step
  rw [show core.num.U32.MAX = 4294967295#u32 by decide]
  apply spec_bind (UScalar.cast_inBounds_spec .Usize _ (by scalar_tac))
  intro limit hl
  split
  · simp
  apply spec_bind (UScalar.cast_inBounds_spec .U32 n (by scalar_tac))
  intro width hw
  apply spec_bind (UScalar.cast_inBounds_spec .U64 (Slice.len mem) (lenFits mem))
  intro size hs
  apply spec_bind (memoryBounds _ _ _ _)
  intro good hg
  cases good <;> simp [wasm.ensure_trap, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  have bound := hg.mp rfl
  have he : (UScalar.cast .Usize ea).val = ea.val := by
    simpa only [lift, spec_ok] using UScalar.cast_inBounds_spec .Usize ea (by scalar_tac)
  repeat' step
  simp [Slice.length, s_post]; scalar_tac

theorem writeBytesTotal {n : Usize} (mem : Slice U8) (d : Std.Array U64 64#usize) (base off : U32)
    (bytes : Std.Array U8 n) : wasm.write_bytes mem d base off bytes ⦃ _ => True ⦄ := by
  unfold wasm.write_bytes
  apply spec_bind (UScalar.cast_inBounds_spec .U64 base (by scalar_tac))
  intro a ha
  apply spec_bind (UScalar.cast_inBounds_spec .U64 off (by scalar_tac))
  intro b hb
  step
  rw [show core.num.U32.MAX = 4294967295#u32 by decide]
  apply spec_bind (UScalar.cast_inBounds_spec .Usize _ (by scalar_tac))
  intro limit hl
  split
  · simp
  apply spec_bind (UScalar.cast_inBounds_spec .U32 n (by scalar_tac))
  intro width hw
  apply spec_bind (UScalar.cast_inBounds_spec .U64 (Slice.len mem) (lenFits mem))
  intro size hs
  apply spec_bind (memoryBounds _ _ _ _)
  intro good hg
  cases good <;> simp [wasm.ensure_trap, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  have bound := hg.mp rfl
  have he : (UScalar.cast .Usize ea).val = ea.val := by
    simpa only [lift, spec_ok] using UScalar.cast_inBounds_spec .Usize ea (by scalar_tac)
  repeat' step
  case a =>
    apply spec_bind (markRangeTotal _ _ _)
    simp
  simp [s1_post]; scalar_tac

/-- Production `wasm::exec_load` is total and panic-free across all 13 `LoadKind` variants. -/
theorem execLoadTotal (kind : LoadKind) (offset : U32) (stack : alloc.vec.Vec Val)
    (floor : Usize) (mem : Slice U8) :
    wasm.exec_load kind offset stack floor mem ⦃ _ => True ⦄ := by
  unfold wasm.exec_load
  apply spec_bind (pop32Total stack floor)
  rintro ⟨r, stack1⟩ hr
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok base =>
    have hroom : stack1.length < Usize.max := by
      have hmax : stack.length ≤ Usize.max := stack.property
      have h1 : stack1.length + 1 = stack.length := hr
      omega
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    cases kind <;>
      (apply spec_bind (readBytesTotal _ mem base offset);
       intro r1 _;
       cases r1 with
       | Err e =>
         simp [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
       | Ok val1 =>
         simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok]
         repeat' step)

/-- Production `wasm::exec_store` is total and panic-free across all 8 `StoreKind` variants. -/
theorem execStoreTotal (kind : StoreKind) (offset : U32) (stack : alloc.vec.Vec Val)
    (floor : Usize) (mem : Slice U8) (dirty : Std.Array U64 64#usize) :
    wasm.exec_store kind offset stack floor mem dirty ⦃ _ => True ⦄ := by
  unfold wasm.exec_store
  cases kind with
  | I32 | I32_8 | I32_16 =>
    apply spec_bind (pop32Total stack floor)
    rintro ⟨r, s1⟩ _
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok v =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
      apply spec_bind (pop32Total s1 floor)
      rintro ⟨r1, s2⟩ _
      cases r1 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok base =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
        apply spec_bind (writeBytesTotal mem dirty base offset _)
        rintro ⟨r2, mem1, dirty1⟩ _
        simp
  | I64 | I64_8 | I64_16 | I64_32 =>
    apply spec_bind (pop64Total stack floor)
    rintro ⟨r, s1⟩ _
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok v =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
      apply spec_bind (pop32Total s1 floor)
      rintro ⟨r1, s2⟩ _
      cases r1 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok base =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
        apply spec_bind (writeBytesTotal mem dirty base offset _)
        rintro ⟨r2, mem1, dirty1⟩ _
        simp
  | V128 =>
    apply spec_bind (popV128Total stack floor)
    rintro ⟨r, s1⟩ _
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok v =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
      apply spec_bind (pop32Total s1 floor)
      rintro ⟨r1, s2⟩ _
      cases r1 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok base =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, lift]
        apply spec_bind (writeBytesTotal mem dirty base offset _)
        rintro ⟨r2, mem1, dirty1⟩ _
        simp

-- Dirty-page bitmap zero-isolation (`mark_page_dirty`, `mark_range_dirty`, `write_bytes`, `reset_dirty_pages_raw`, `VmScratch::prepare_memory`)
def dirtyBitSet (d : Std.Array U64 64#usize) (p : Nat) : Prop :=
  p < 4096 ∧ (d.val.getD (p / 64) 0#u64).bv.getLsbD (p % 64) = true

def DirtyInvariant (mem : List U8) (d : Std.Array U64 64#usize) : Prop :=
  ∀ k < mem.length, mem.getD k 0#u8 ≠ 0#u8 → dirtyBitSet d (k / 65536)

private theorem getD_set_opt_eq {α} (l : List α) (i : Nat) (x d0 : α) (hi : i < l.length) :
    (l.set_opt i (some x)).getD i d0 = x := by
  induction l generalizing i with
  | nil => cases hi
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hi)

private theorem getD_set_opt_ne {α} (l : List α) (i j : Nat) (ox : Option α) (d0 : α) (hne : i ≠ j) :
    (l.set_opt i ox).getD j d0 = l.getD j d0 := by
  induction l generalizing i j with
  | nil => rfl
  | cons hd tl ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ i' =>
      cases j with
      | zero => rfl
      | succ j' => exact ih i' j' (fun h => hne (congrArg Nat.succ h))

private theorem getLsbD_one_shl (m b : Nat) (hm : m < 64) (hb : b < 64) :
    ((1#64 : BitVec 64) <<< m).getLsbD b = decide (b = m) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hbm : b = m
  · subst hbm; simp [hb, BitVec.getLsbD_one]
  · by_cases hle : m ≤ b
    · have hpos : b - m ≠ 0 := by omega
      simp [hb, hle, hbm, BitVec.getLsbD_one, hpos]
    · simp [hb, hle, hbm]

private theorem dirtyBitSet_markPage (d : Std.Array U64 64#usize) (page : Usize) :
    wasm.mark_page_dirty d page ⦃ d' =>
      ∀ q, dirtyBitSet d' q ↔ dirtyBitSet d q ∨ (q < 4096 ∧ q = page.val) ⦄ := by
  apply spec_mono (dirtyTotal d page)
  intro d' hd' q
  have hlen : d.val.length = 64 := d.property
  have hshr : page.val >>> 6 = page.val / 64 := Nat.shiftRight_eq_div_pow page.val 6
  have hand : page.val &&& 63 = page.val % 64 := by
    have := Nat.and_two_pow_sub_one_eq_mod page.val 6
    simpa using this
  have hmod_p : page.val % 64 < 64 := Nat.mod_lt _ (by decide)
  have hmod_q : q % 64 < 64 := Nat.mod_lt _ (by decide)
  by_cases hq : q < 4096
  · by_cases hw : q / 64 = page.val / 64
    · have hwi : page.val / 64 < d.val.length := by omega
      have hopt : d.val[page.val / 64]? = some (d.val.getD (page.val / 64) 0#u64) := by
        simp [List.getD, List.getElem?_eq_getElem hwi]
      have hget : d'.val.getD (q / 64) 0#u64 =
          (d.val.getD (q / 64) 0#u64) ||| ⟨(1#u64).bv <<< (page.val % 64)⟩ := by
        rw [hd', hshr, hand, hopt, Option.map_some, hw]
        exact getD_set_opt_eq d.val (page.val / 64) _ 0#u64 hwi
      simp only [dirtyBitSet, hq, true_and]
      rw [hget]
      change ((d.val.getD (q / 64) 0#u64).bv ||| ((1#64 : BitVec 64) <<< (page.val % 64))).getLsbD (q % 64) = true ↔ _
      simp only [BitVec.getLsbD_or, getLsbD_one_shl (page.val % 64) (q % 64) hmod_p hmod_q, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (h | hmod)
        · exact Or.inl h
        · exact Or.inr (by omega)
      · rintro (h | heq)
        · exact Or.inl h
        · exact Or.inr (by omega)
    · have hget : d'.val.getD (q / 64) 0#u64 = d.val.getD (q / 64) 0#u64 := by
        rw [hd', hshr]
        exact getD_set_opt_ne d.val (page.val / 64) (q / 64) _ 0#u64 (Ne.symm hw)
      have hne : q ≠ page.val := by omega
      simp only [dirtyBitSet, hq, hne, and_false, or_false]
      rw [hget]
  · simp [dirtyBitSet, hq]

private theorem markRangeLoopSpec (d : Std.Array U64 64#usize) (last p : Usize)
    (hl : last.val < Usize.max) :
    wasm.mark_range_dirty_loop d last p ⦃ d' =>
      ∀ q, dirtyBitSet d' q ↔ dirtyBitSet d q ∨ (q < 4096 ∧ p.val ≤ q ∧ q ≤ last.val) ⦄ := by
  rw [wasm.mark_range_dirty_loop]
  split
  · apply spec_bind (dirtyBitSet_markPage d p)
    intro d1 hd1
    step
    apply spec_mono (markRangeLoopSpec d1 last p1 hl)
    intro d' hd' q
    rw [hd' q, hd1 q]
    constructor
    · rintro ((h | ⟨hq, rfl⟩) | ⟨hq, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hq, le_rfl, by scalar_tac⟩
      · exact Or.inr ⟨hq, by scalar_tac, h2⟩
    · rintro (h | ⟨hq, h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · by_cases heq : q = p.val
        · exact Or.inl (Or.inr ⟨hq, heq⟩)
        · exact Or.inr ⟨hq, by scalar_tac, h2⟩
  · simp only [spec_ok]
    intro q
    constructor
    · exact Or.inl
    · rintro (h | ⟨_, h1, h2⟩)
      · exact h
      · exfalso; scalar_tac
termination_by last.val + 1 - p.val
decreasing_by scalar_tac

theorem markRangeDirtySpec (d : Std.Array U64 64#usize) (start len : Usize)
    (hfit : start.val + len.val ≤ Usize.max) :
    wasm.mark_range_dirty d start len ⦃ d' =>
      ∀ q, dirtyBitSet d' q ↔
        dirtyBitSet d q ∨ (q < 4096 ∧ len.val > 0 ∧ start.val / 65536 ≤ q ∧ q ≤ (start.val + len.val - 1) / 65536) ⦄ := by
  unfold wasm.mark_range_dirty
  split
  · simp only [spec_ok]
    intro q
    have h0 : len.val = 0 := by scalar_tac
    simp [h0]
  · have hpos : len.val > 0 := by scalar_tac
    simp only [wasm.PAGE_SIZE]
    step
    step
    simp only [lift, bind_ok]
    step
    have hsat : (core.num.Usize.saturating_add start i).val = start.val + len.val - 1 := by
      have hle : start.val + i.val ≤ Usize.max := by scalar_tac
      have hlt2 : start.val + i.val < 2 ^ System.Platform.numBits := by
        have hmax : Usize.max < 2 ^ System.Platform.numBits := by
          cases System.Platform.numBits_eq <;> simp [Usize.max, UScalar.max, Usize.numBits, UScalarTy.numBits, *]
        omega
      unfold core.num.Usize.saturating_add UScalar.saturating_add
      simp only [UScalar.val, BitVec.toNat_ofNat]
      have hmin_eq : min (UScalar.max UScalarTy.Usize) (start.bv.toNat + i.bv.toNat) = start.val + i.val := by
        have h1 : start.bv.toNat = start.val := rfl
        have h2 : i.bv.toNat = i.val := rfl
        have h3 : UScalar.max UScalarTy.Usize = Usize.max := by
          cases System.Platform.numBits_eq <;> simp [Usize.max, UScalar.max, Usize.numBits, UScalarTy.numBits, *]
        rw [h1, h2, h3]
        exact Nat.min_eq_right hle
      rw [hmin_eq]
      have hmod : (start.val + i.val) % 2 ^ UScalarTy.Usize.numBits = start.val + i.val := by
        exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hlt2)
      rw [hmod]; scalar_tac
    have hlast_val : last.val = (start.val + len.val - 1) / 65536 := by
      rw [last_post, hsat]
    have hlast_lt : last.val < Usize.max := by
      have : (start.val + len.val - 1) / 65536 < Usize.max := by
        have hpos_max : 0 < Usize.max := by
          cases System.Platform.numBits_eq <;> simp [Usize.max, UScalar.max, Usize.numBits, UScalarTy.numBits, *]
        omega
      omega
    split
    · rename_i hsame_eq
      apply spec_mono (dirtyBitSet_markPage d first)
      intro d' hd' q
      rw [hd' q]
      have hsame : last.val = first.val := congrArg UScalar.val hsame_eq.symm
      constructor
      · rintro (h | ⟨hq, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hq, hpos, by rw [first_post], by rw [← hsame, hlast_val]⟩
      · rintro (h | ⟨hq, _, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hq, by rw [first_post] at hsame ⊢; rw [hlast_val] at hsame; omega⟩
    · apply spec_mono (markRangeLoopSpec d last first hlast_lt)
      intro d' hd' q
      rw [hd' q, first_post, hlast_val]
      simp only [hpos, true_and]

/-- Production `wasm::write_bytes` preserves `DirtyInvariant` on any memory up to 256 MiB. -/
theorem writeBytesPreservesDirty {n : Usize} (mem : Slice U8) (d : Std.Array U64 64#usize)
    (base off : U32) (bytes : Std.Array U8 n)
    (hcap : mem.length ≤ 4096 * 65536) (hinv : DirtyInvariant mem.val d) :
    wasm.write_bytes mem d base off bytes ⦃ (_, mem', d') =>
      mem'.length = mem.length ∧ DirtyInvariant mem'.val d' ⦄ := by
  unfold wasm.write_bytes
  apply spec_bind (UScalar.cast_inBounds_spec .U64 base (by scalar_tac))
  intro a ha
  apply spec_bind (UScalar.cast_inBounds_spec .U64 off (by scalar_tac))
  intro b hb
  step
  rw [show core.num.U32.MAX = 4294967295#u32 by decide]
  apply spec_bind (UScalar.cast_inBounds_spec .Usize _ (by scalar_tac))
  intro limit hl
  split
  · simp [hinv]
  apply spec_bind (UScalar.cast_inBounds_spec .U32 n (by scalar_tac))
  intro width hw
  apply spec_bind (UScalar.cast_inBounds_spec .U64 (Slice.len mem) (lenFits mem))
  intro size hs
  apply spec_bind (memoryBounds _ _ _ _)
  intro good hg
  cases good <;> simp [wasm.ensure_trap, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hinv]
  have bound := hg.mp rfl
  have he : (UScalar.cast .Usize ea).val = ea.val := by
    simpa only [lift, spec_ok] using UScalar.cast_inBounds_spec .Usize ea (by scalar_tac)
  repeat' step
  case a =>
    apply spec_bind (markRangeDirtySpec d start n (by scalar_tac))
    intro d' hd'
    simp only [spec_ok]
    have hback : (index_mut_back s2).val = mem.val.setSlice! start.val s2.val := by
      simpa using congrArg Slice.val (s_post2 s2)
    have hmem_len : (index_mut_back s2).length = mem.length := by
      simp [Slice.length, hback, List.length_setSlice!]
    have hstart_eq : start.val = ea.val := by rw [start_post, he]
    refine ⟨hmem_len, ?_⟩
    intro k hk hnz
    have hk_m : k < mem.length := by simpa [Slice.length, hmem_len] using hk
    rw [hd' (k / 65536)]
    by_cases hin : start.val ≤ k ∧ k < start.val + n.val
    · right
      have hk_bound : k < 4096 * 65536 := by omega
      refine ⟨by omega, by omega, Nat.div_le_div_right hin.1, Nat.div_le_div_right (by omega)⟩
    · left
      have hlen_s2 : s2.val.length = n.val := by
        have : s2 = bytes.to_slice := s2_post.trans s1_post
        simp [this, Array.to_slice, bytes.property]
      have hsame : (index_mut_back s2).val.getD k 0#u8 = mem.val.getD k 0#u8 := by
        simp only [List.getD, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk_m, Option.getD_some]
        have hback_s := s_post2 s2
        have hidx : (index_mut_back s2).val[k]'hk = (mem.setSlice! start.val s2.val).val[k]'(by simpa [hback_s] using hk) := by
          congr 1; exact congrArg Slice.val hback_s
        rw [hidx]
        by_cases hlt : k < start.val
        · exact Slice.setSlice!_getElem_prefix mem s2.val start.val k ⟨hlt, hk_m⟩
        · exact Slice.setSlice!_getElem_suffix mem s2.val start.val k ⟨by omega, hk_m⟩
      rw [hsame] at hnz
      exact hinv k hk_m hnz
  simp [s1_post]; scalar_tac

private theorem bit63SubLeadingZeros (bits : U64) (hne : bits ≠ 0#u64) :
    let lz := core.num.U64.leading_zeros bits
    lz.val < 64 ∧
    bits.bv.getLsbD (63 - lz.val) = true ∧
    (bits.bv ^^^ ((1#64 : BitVec 64) <<< (63 - lz.val))).toNat < bits.val ∧
    ∀ b < 64, (bits.bv ^^^ ((1#64 : BitVec 64) <<< (63 - lz.val))).getLsbD b =
      if b = 63 - lz.val then false else bits.bv.getLsbD b := by
  intro lz
  have hne_bv : bits.bv ≠ 0 := fun h => hne (UScalar.eq_of_val_eq (by
    change bits.bv.toNat = 0; rw [h]; rfl))
  have hpos : 0 < bits.bv.toNat := by
    have : bits.val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq h)
    exact Nat.pos_of_ne_zero this
  have hlt264 : bits.bv.toNat < 2 ^ 64 := bits.bv.isLt
  have hlog_lt : Nat.log 2 bits.bv.toNat < 64 := Nat.log_lt_of_lt_pow (Nat.ne_of_gt hpos) hlt264
  have hlz_eq : lz.val = 64 - Nat.log 2 bits.bv.toNat - 1 := by
    have hdef : lz = ⟨BitVec.leadingZeros bits.bv⟩ := rfl
    have : lz.val = (BitVec.ofNat 32 (BitVec.leadingZeros bits.bv)).toNat := by rw [hdef]; rfl
    rw [this, BitVec.leadingZeros, ite_eq_right_iff.mpr (fun h => absurd h hne_bv), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  let k := Nat.log 2 bits.bv.toNat
  have hk_eq : 63 - lz.val = k := by omega
  have hpow_le : 2 ^ k ≤ bits.bv.toNat := Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos)
  have hlt_pow : bits.bv.toNat < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) bits.bv.toNat
  have hdiv : bits.bv.toNat / 2 ^ k = 1 := by
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hmsb : bits.bv.getLsbD k = true := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rfl
  have hxor_bit : ∀ b < 64, (bits.bv ^^^ ((1#64 : BitVec 64) <<< k)).getLsbD b =
      if b = k then false else bits.bv.getLsbD b := by
    intro b hb
    rw [BitVec.getLsbD_xor, getLsbD_one_shl k b hlog_lt hb]
    by_cases hbk : b = k
    · subst hbk; simp [hmsb]
    · simp [hbk]
  have hdec : (bits.bv ^^^ ((1#64 : BitVec 64) <<< k)).toNat < bits.val := by
    have hpow : ((1#64 : BitVec 64) <<< k).toNat = 2 ^ k := by
      rw [BitVec.toNat_shiftLeft]
      simp only [BitVec.toNat_ofNat, Nat.one_mod, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlog_lt)
    have hdisj : ((bits.bv ^^^ ((1#64 : BitVec 64) <<< k)) &&& ((1#64 : BitVec 64) <<< k)) = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, hxor_bit i hi, getLsbD_one_shl k i hlog_lt hi, BitVec.getLsbD_zero]
      by_cases hik : i = k <;> simp [hik]
    have hor : ((bits.bv ^^^ ((1#64 : BitVec 64) <<< k)) ||| ((1#64 : BitVec 64) <<< k)) = bits.bv := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_or, hxor_bit i hi, getLsbD_one_shl k i hlog_lt hi]
      by_cases hik : i = k
      · subst hik; simp [hmsb]
      · simp [hik]
    have hadd : ((bits.bv ^^^ ((1#64 : BitVec 64) <<< k)) ||| ((1#64 : BitVec 64) <<< k)).toNat =
        (bits.bv ^^^ ((1#64 : BitVec 64) <<< k)).toNat + ((1#64 : BitVec 64) <<< k).toNat := by
      have hx := BitVec.toNat_add_of_and_eq_zero hdisj
      rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hdisj]
      exact hx
    rw [hor, hpow] at hadd
    have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    change (bits.bv ^^^ ((1#64 : BitVec 64) <<< k)).toNat < bits.bv.toNat
    omega
  refine ⟨by omega, by rw [hk_eq]; exact hmsb, by rw [hk_eq]; exact hdec, ?_⟩
  intro b hb
  rw [hk_eq]; exact hxor_bit b hb

private theorem resetDirtyInnerSpec (mem : Slice U8) (word_idx : Usize) (bits : U64)
    (hw : word_idx.val < 64) (hmult : mem.length % 65536 = 0) :
    wasm.reset_dirty_pages_raw_loop0_loop0 mem word_idx bits ⦃ mem' =>
      mem'.length = mem.length ∧
      ∀ k < mem.length,
        if k / 65536 / 64 = word_idx.val ∧ bits.bv.getLsbD (k / 65536 % 64) = true then
          mem'.val.getD k 0#u8 = 0#u8
        else
          mem'.val.getD k 0#u8 = mem.val.getD k 0#u8 ⦄ := by
  rw [wasm.reset_dirty_pages_raw_loop0_loop0]
  split
  · rename_i hne
    have hne' : bits ≠ 0#u64 := by intro h; simp [h] at hne
    rcases bit63SubLeadingZeros bits hne' with ⟨hlz, hmsb, hdec, hxor_bit⟩
    simp only [lift, bind_ok]
    step
    apply spec_bind (Usize.ShiftLeft_IScalar_spec word_idx 6#i32 (by decide)
      (by cases System.Platform.numBits_eq <;> simp [*]))
    intro i1 hi1
    have hi1_val : i1.val = word_idx.val * 64 := by
      have hsz : word_idx.val * 64 < Usize.size := by
        cases System.Platform.numBits_eq <;>
          simp [Usize.size, UScalar.size, Usize.numBits, UScalarTy.numBits, *] <;> omega
      have h6 : (6#i32).toNat = 6 := by decide
      rw [hi1.1, h6, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt hsz
    have hi2 : (UScalar.cast .Usize bit).val = bit.val := by
      simpa only [lift, spec_ok] using UScalar.cast_inBounds_spec .Usize bit (by scalar_tac)
    have hmax_big : 4096 * 65536 ≤ Usize.max := by
      cases System.Platform.numBits_eq with
      | inl h32 => simp [Usize.max, UScalar.max, Usize.numBits, UScalarTy.numBits, h32]
      | inr h64 => simp [Usize.max, UScalar.max, Usize.numBits, UScalarTy.numBits, h64]
    have hpage_bound : i1.val + (UScalar.cast .Usize bit).val ≤ Usize.max := by omega
    apply spec_bind (@Usize.add_spec i1 (UScalar.cast .Usize bit) hpage_bound)
    intro page hpage_add
    have hpage : page.val = word_idx.val * 64 + (63 - (core.num.U64.leading_zeros bits).val) := by
      omega
    have hpage_lt : page.val < 4096 := by omega
    have hps : wasm.PAGE_SIZE.val = 65536 := by simp [wasm.PAGE_SIZE]
    have hpage_mul : page.val * wasm.PAGE_SIZE.val ≤ Usize.max := by
      rw [hps]
      exact Nat.le_trans (Nat.mul_le_mul_right 65536 (Nat.le_of_lt hpage_lt)) hmax_big
    apply spec_bind (@Usize.mul_spec page wasm.PAGE_SIZE hpage_mul)
    intro start hstart_mul
    have hstart : start.val = page.val * 65536 := by
      rw [hps] at hstart_mul; exact hstart_mul
    have hstart_bound : start.val + wasm.PAGE_SIZE.val ≤ Usize.max := by
      rw [hps, hstart]
      have hle : page.val + 1 ≤ 4096 := hpage_lt
      have hmul : (page.val + 1) * 65536 ≤ 4096 * 65536 := Nat.mul_le_mul_right 65536 hle
      have hdist : page.val * 65536 + 65536 = (page.val + 1) * 65536 := by ring
      rw [hdist]
      exact Nat.le_trans hmul hmax_big
    apply spec_bind (@Usize.add_spec start wasm.PAGE_SIZE hstart_bound)
    intro «end» hend_add
    have hend : «end».val = page.val * 65536 + 65536 := by
      rw [hps, hstart] at hend_add; exact hend_add
    have hstep_tail : ∀ (mem1 : Slice U8),
        mem1.length = mem.length ∧
        (∀ k < mem.length,
          if k / 65536 = page.val then mem1.val.getD k 0#u8 = 0#u8
          else mem1.val.getD k 0#u8 = mem.val.getD k 0#u8) →
        (do
          let i3 ← 1#u64 <<< bit
          wasm.reset_dirty_pages_raw_loop0_loop0 mem1 word_idx (bits ^^^ i3)) ⦃ mem' =>
          mem'.length = mem.length ∧
          ∀ k < mem.length,
            if k / 65536 / 64 = word_idx.val ∧ bits.bv.getLsbD (k / 65536 % 64) = true then
              mem'.val.getD k 0#u8 = 0#u8
            else
              mem'.val.getD k 0#u8 = mem.val.getD k 0#u8 ⦄ := by
      intro mem1 ⟨hlen1, hmem1⟩
      have hbit_lt : bit.val < 64 := by omega
      apply spec_bind (U64.ShiftLeft_spec 1#u64 bit hbit_lt)
      intro i3 hi3
      let ibv : BitVec 64 := i3.bv
      have hsh : ibv = (1#64 : BitVec 64) <<< (63 - (core.num.U64.leading_zeros bits).val) := by
        simpa [ibv, bit_post] using hi3.2
      have hbits1_lt : (bits ^^^ i3).val < bits.val := by
        change (bits.bv ^^^ ibv).toNat < bits.val
        rw [hsh]; exact hdec
      have hbits1_spec : ∀ b < 64, (bits ^^^ i3).bv.getLsbD b =
          if b = 63 - (core.num.U64.leading_zeros bits).val then false else bits.bv.getLsbD b := by
        intro b hb
        change (bits.bv ^^^ ibv).getLsbD b = _
        rw [hsh]; exact hxor_bit b hb
      apply spec_mono (resetDirtyInnerSpec mem1 word_idx (bits ^^^ i3) hw (by omega))
      intro mem' ⟨hlen', hmem'⟩
      refine ⟨hlen'.trans hlen1, ?_⟩
      intro k hk
      have hrec := hmem' k (by omega)
      have hm1 := hmem1 k hk
      have hmod_lt : k / 65536 % 64 < 64 := Nat.mod_lt _ (by decide)
      rw [hbits1_spec (k / 65536 % 64) hmod_lt] at hrec
      by_cases hmatch : k / 65536 = page.val
      · have hw_eq : k / 65536 / 64 = word_idx.val := by omega
        have hb_eq : k / 65536 % 64 = 63 - (core.num.U64.leading_zeros bits).val := by omega
        simp only [hw_eq, hb_eq, hmsb, and_self, ↓reduceIte]
        simp only [hw_eq, hb_eq, ↓reduceIte, Bool.false_eq_true, and_false] at hrec
        simp only [hmatch, ↓reduceIte] at hm1
        exact hrec.trans hm1
      · simp only [hmatch, ↓reduceIte] at hm1
        by_cases hcond : k / 65536 / 64 = word_idx.val ∧ bits.bv.getLsbD (k / 65536 % 64) = true
        · have hbmod_ne : k / 65536 % 64 ≠ 63 - (core.num.U64.leading_zeros bits).val := by omega
          simp only [hcond, ↓reduceIte]
          simp only [hcond.1, hbmod_ne, ↓reduceIte, hcond.2, and_self] at hrec
          exact hrec
        · simp only [hcond, ↓reduceIte]
          have hcond1 : ¬(k / 65536 / 64 = word_idx.val ∧
              (if k / 65536 % 64 = 63 - (core.num.U64.leading_zeros bits).val then false
               else bits.bv.getLsbD (k / 65536 % 64)) = true) := by
            rintro ⟨hw', hb'⟩
            split at hb'
            · cases hb'
            · exact hcond ⟨hw', hb'⟩
          simp only [hcond1, ↓reduceIte] at hrec
          exact hrec.trans hm1
    unfold core.slice.Slice.get_mut core.slice.index.SliceIndexRangeUsizeSlice
      core.slice.index.SliceIndexRangeUsizeSlice.get_mut
    dsimp only
    by_cases hin : «end».val ≤ mem.length
    · have hcond : start.val ≤ «end».val ∧ «end».val ≤ mem.length := ⟨by omega, hin⟩
      simp [hcond, bind_assoc]
      apply spec_bind (clearPage _)
      intro slice1 ⟨hslen, hsval⟩
      have hsub_len : (mem.val.slice start.val «end».val).length = 65536 := by
        rw [List.slice_length]
        have hml : mem.val.length = mem.length := rfl
        omega
      have hfl : ∀ h_le, (Slice.from (mem.val.slice start.val «end».val) h_le).length = 65536 := by
        intro _; simpa [Slice.length] using hsub_len
      have hslen' : slice1.length = «end».val - start.val := by
        rw [hfl] at hslen
        omega
      have hs1_len : slice1.val.length = 65536 := by
        simpa [Slice.length, hstart, hend] using hslen'
      simp only [hslen', ↓reduceIte, bind_ok]
      have htail_in :
          (Slice.from (List.setSlice! mem.val start.val slice1.val) (by simp)).length = mem.length ∧
          ∀ k < mem.length,
            if k / 65536 = page.val then
              (Slice.from (List.setSlice! mem.val start.val slice1.val) (by simp)).val.getD k 0#u8 = 0#u8
            else
              (Slice.from (List.setSlice! mem.val start.val slice1.val) (by simp)).val.getD k 0#u8 = mem.val.getD k 0#u8 := by
        have hmem1_eq : (Slice.from (List.setSlice! mem.val start.val slice1.val) (by simp)).val =
            (mem.setSlice! start.val slice1.val).val := by
          simp [Slice.setSlice!_val]
        have hmem1_len : (Slice.from (List.setSlice! mem.val start.val slice1.val) (by simp)).length =
            mem.length := by
          simp [Slice.length, hmem1_eq, Slice.setSlice!_length]
        refine ⟨hmem1_len, ?_⟩
        intro k hk
        have hk1 : k < (mem.setSlice! start.val slice1.val).val.length := by
          simpa [Slice.setSlice!_length] using hk
        have hget1 : (Slice.from (List.setSlice! mem.val start.val slice1.val) (by simp)).val.getD k 0#u8 =
            (mem.setSlice! start.val slice1.val).val[k]'hk1 := by
          simp only [List.getD, hmem1_eq, List.getElem?_eq_getElem hk1, Option.getD_some]
        by_cases hkp : k / 65536 = page.val
        · simp only [hkp, ↓reduceIte]
          rw [hget1]
          have hmid := Slice.setSlice!_getElem_middle mem slice1.val start.val k
            ⟨by omega, by omega, hk⟩
          have hmid' : (mem.setSlice! start.val slice1.val).val[k]'hk1 = slice1.val[k - start.val]'(by omega) := hmid
          rw [hmid']
          have hsub : k - start.val < 65536 := by omega
          have hrep : slice1.val = List.replicate 65536 0#u8 := by
            rw [hsval]; congr 1; simpa [Slice.length] using hsub_len
          have hget_opt : slice1.val[k - start.val]? = some 0#u8 := by
            rw [hrep, List.getElem?_replicate]; simp [hsub]
          rw [List.getElem?_eq_getElem (by omega)] at hget_opt
          exact Option.some.inj hget_opt
        · simp only [hkp, ↓reduceIte]
          rw [hget1]
          have hget_m : mem.val.getD k 0#u8 = mem.val[k]'hk := by
            simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
          rw [hget_m]
          by_cases hlt : k < start.val
          · exact Slice.setSlice!_getElem_prefix mem slice1.val start.val k ⟨hlt, hk⟩
          · exact Slice.setSlice!_getElem_suffix mem slice1.val start.val k ⟨by omega, hk⟩
      simpa only [List.getD, Slice.length] using hstep_tail _ htail_in
    · have hcond : ¬(start.val ≤ «end».val ∧ «end».val ≤ mem.length) := by omega
      simp [hcond, bind_assoc]
      have htail_out : mem.length = mem.length ∧
          ∀ k < mem.length, if k / 65536 = page.val then mem.val.getD k 0#u8 = 0#u8 else mem.val.getD k 0#u8 = mem.val.getD k 0#u8 := by
        refine ⟨rfl, ?_⟩
        intro k hk
        have hne_p : k / 65536 ≠ page.val := by omega
        simp [hne_p]
      simpa only [List.getD, Slice.length] using hstep_tail mem htail_out
  · simp only [spec_ok]
    have hb0 : bits = 0#u64 := by
      by_contra hne
      have : (bits != 0#u64) = true := by simp [hne]
      exact ‹¬(bits != 0#u64) = true› this
    refine ⟨trivial, ?_⟩
    intro k _
    have hfalse : bits.bv.getLsbD (k / 65536 % 64) = false := by simp [hb0]
    simp [hfalse]
termination_by bits.val
decreasing_by exact hbits1_lt

private theorem resetDirtyOuterSpec (mem : Slice U8) (dirty : Std.Array U64 64#usize) (w : Usize)
    (hw : w.val ≤ 64) (hmult : mem.length % 65536 = 0) :
    wasm.reset_dirty_pages_raw_loop0 mem dirty w ⦃ (mem', dirty') =>
      mem'.length = mem.length ∧
      (∀ idx < 64, dirty'.val.getD idx 0#u64 =
        if w.val ≤ idx then 0#u64 else dirty.val.getD idx 0#u64) ∧
      ∀ k < mem.length,
        if w.val ≤ k / 65536 / 64 ∧ k / 65536 / 64 < 64 ∧
           (dirty.val.getD (k / 65536 / 64) 0#u64).bv.getLsbD (k / 65536 % 64) = true then
          mem'.val.getD k 0#u8 = 0#u8
        else
          mem'.val.getD k 0#u8 = mem.val.getD k 0#u8 ⦄ := by
  rw [wasm.reset_dirty_pages_raw_loop0]
  simp only [wasm.DIRTY_WORDS, wasm.MAX_MEM_PAGES, lift, bind_ok]
  step
  have hi64 : i.val = 64 := by scalar_tac
  split
  · have hw_lt : w.val < 64 := by scalar_tac
    step
    step
    apply spec_bind (resetDirtyInnerSpec mem w bits hw_lt hmult)
    intro mem1 ⟨hlen1, hmem1⟩
    step
    have ha_val : a.val = dirty.val.set w.val 0#u64 := by
      rw [a_post]; simp [Array.set]
    apply spec_mono (resetDirtyOuterSpec mem1 a word_idx1 (by scalar_tac) (by omega))
    rintro ⟨mem', dirty'⟩ ⟨hlen', hdirty', hmem'⟩
    refine ⟨hlen'.trans hlen1, ?_, ?_⟩
    · intro idx hidx
      rw [hdirty' idx hidx]
      by_cases heq : idx = w.val
      · subst heq
        have hnot : ¬(word_idx1.val ≤ w.val) := by scalar_tac
        simp only [hnot, le_rfl, ↓reduceIte, ha_val, List.getD]
        rw [List.getElem?_set_self (by simp [dirty.property]; exact hw_lt)]
        rfl
      · by_cases hge : w.val ≤ idx
        · have hge1 : word_idx1.val ≤ idx := by scalar_tac
          simp only [hge, hge1, ↓reduceIte]
        · have hge1 : ¬(word_idx1.val ≤ idx) := by scalar_tac
          simp only [hge, hge1, ↓reduceIte, ha_val, List.getD, List.getElem?_set_ne (Ne.symm heq)]
    · intro k hk
      have hrec := hmem' k (by omega)
      have hm1 := hmem1 k hk
      have hbits_eq : bits = dirty.val.getD w.val 0#u64 := by
        have hlen_d : w.val < dirty.val.length := by simp [dirty.property]; exact hw_lt
        simp only [List.getD, List.getElem?_eq_getElem hlen_d, Option.getD_some]
        exact bits_post
      by_cases hkw : k / 65536 / 64 = w.val
      · have hnot1 : ¬(word_idx1.val ≤ k / 65536 / 64) := by scalar_tac
        simp only [hnot1, false_and, ↓reduceIte] at hrec
        rw [hrec]
        simpa [hkw, hw_lt, hbits_eq] using hm1
      · have ha_eq : a.val.getD (k / 65536 / 64) 0#u64 = dirty.val.getD (k / 65536 / 64) 0#u64 := by
          simp [List.getD, ha_val, List.getElem?_set_ne (Ne.symm hkw)]
        simp only [hkw, false_and, ↓reduceIte] at hm1
        rw [ha_eq, hm1] at hrec
        have hiff : (word_idx1.val ≤ k / 65536 / 64) ↔ (w.val ≤ k / 65536 / 64) := by scalar_tac
        simpa [hiff] using hrec
  · simp only [spec_ok_pair]
    have hw64 : w.val = 64 := by scalar_tac
    refine ⟨trivial, ?_, ?_⟩
    · intro idx hidx
      have hnot : ¬(w.val ≤ idx) := by omega
      simp only [hnot, ↓reduceIte]
    · intro k _
      have hnot : ¬(w.val ≤ k / 65536 / 64 ∧ k / 65536 / 64 < 64 ∧
          (dirty.val.getD (k / 65536 / 64) 0#u64).bv.getLsbD (k / 65536 % 64) = true) := by omega
      simp only [hnot, ↓reduceIte]
termination_by 64 - w.val
decreasing_by scalar_tac

/-- Production `wasm::VmScratch::prepare_memory` guarantees complete zero-isolation across runs. -/
theorem prepareMemoryZeroIsolation (self : VmScratch) (min_pages : U32)
    (hmin : min_pages.val ≤ 4096)
    (hcap : self.mem.length ≤ 4096 * 65536)
    (hmult : self.mem.length % 65536 = 0)
    (hinv : DirtyInvariant self.mem.val self.dirty) :
    wasm.VmScratch.prepare_memory self min_pages ⦃ next =>
      next.active_pages = min_pages ∧
      min_pages.val * 65536 ≤ next.mem.length ∧
      (∀ idx < 64, next.dirty.val.getD idx 0#u64 = 0#u64) ∧
      (∀ k < next.mem.length, next.mem.val.getD k 0#u8 = 0#u8) ⦄ := by
  unfold wasm.VmScratch.prepare_memory wasm.reset_dirty_pages_raw
  simp only [lift, bind_ok, wasm.PAGE_SIZE]
  have hderef_val : (alloc.vec.Vec.deref_mut self.mem).1.val = self.mem.val := rfl
  have hderef_len : (alloc.vec.Vec.deref_mut self.mem).1.length = self.mem.length := rfl
  apply spec_bind (resetDirtyOuterSpec (alloc.vec.Vec.deref_mut self.mem).1 self.dirty 0#usize
    (by scalar_tac) (by simpa [hderef_len] using hmult))
  rintro ⟨s1, d1⟩ ⟨hlen1, hd1, hmem1⟩
  have hd1_zero : ∀ idx < 64, d1.val.getD idx 0#u64 = 0#u64 := by
    intro idx hidx; simpa using hd1 idx hidx
  have hs1_len : s1.length = self.mem.length := hlen1.trans hderef_len
  have hs1_zero : ∀ k < s1.length, s1.val.getD k 0#u8 = 0#u8 := by
    intro k hk
    have hk0 : k < self.mem.length := by omega
    have h0 := hmem1 k (by omega)
    rw [hderef_val] at h0
    by_cases hnz : self.mem.val.getD k 0#u8 = 0#u8
    · split at h0
      · exact h0
      · exact h0.trans hnz
    · obtain ⟨hp, hbit⟩ := hinv k hk0 hnz
      have hw : k / 65536 / 64 < 64 := by omega
      have hcond : (0#usize : Usize).val ≤ k / 65536 / 64 ∧ k / 65536 / 64 < 64 ∧
          (self.dirty.val.getD (k / 65536 / 64) 0#u64).bv.getLsbD (k / 65536 % 64) = true :=
        ⟨Nat.zero_le _, hw, hbit⟩
      simp only [hcond, ↓reduceIte] at h0
      exact h0
  have hcast : (UScalar.cast .Usize min_pages).val = min_pages.val := by
    simpa only [lift, spec_ok] using UScalar.cast_inBounds_spec .Usize min_pages (by scalar_tac)
  step as ⟨needed, needed_post⟩
  have hneeded : needed.val = min_pages.val * 65536 := by scalar_tac
  have hv_val' : ({ slice := s1 } : alloc.vec.Vec U8).val = s1.val := rfl
  have hv_len' : ({ slice := s1 } : alloc.vec.Vec U8).length = s1.length := rfl
  split
  · apply spec_bind (alloc.vec.Vec.resize_spec _ _ needed 0#u8 rfl)
    intro v1 hv1
    simp only [spec_ok]
    have hv1_len : v1.length = needed.val := by
      simp [alloc.vec.Vec.length, hv1, List.resize_length]
    refine ⟨trivial, by omega, hd1_zero, ?_⟩
    intro k hk
    have hkv : k < needed.val := by omega
    simp only [List.getD, hv1, List.resize, Nat.zero_le, ↓reduceIte, hv_val', hv_len']
    by_cases hk1 : k < s1.val.length
    · have htake : (s1.val.take needed.val ++ List.replicate (needed.val - s1.val.length) 0#u8)[k]? =
          some (s1.val[k]'hk1) := by
        have hlt_take : k < (s1.val.take needed.val).length := by simp; omega
        rw [List.getElem?_append_left hlt_take, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hk1]
      rw [htake, Option.getD_some]
      have hz := hs1_zero k hk1
      simpa [List.getD, List.getElem?_eq_getElem hk1] using hz
    · have hge_take : (s1.val.take needed.val).length ≤ k := by simp; omega
      have hidx_rep : k - (s1.val.take needed.val).length < needed.val - s1.val.length := by simp; omega
      rw [List.getElem?_append_right hge_take, List.getElem?_replicate]
      split <;> rfl
  · simp only [spec_ok]
    refine ⟨trivial, by scalar_tac, hd1_zero, ?_⟩
    intro k hk
    have hk_s1 : k < s1.length := by simpa [hv_len'] using hk
    simpa [hv_val'] using hs1_zero k hk_s1

/-- Master Pillar-2 DetVm, 60-op ISA, dirty-page isolation, and bridge audit bundle. -/
theorem detVmBridgeAudit :
    (∀ u f, wasm.charge_step u f ⦃ r => match r with
      | .Err e => e = .OutOfFuel ∧ f.val ≤ u.val
      | .Ok v => v.val = u.val + 1 ∧ v.val ≤ f.val ⦄) ∧
    (∀ p cfg f, wasm.initial_memory p cfg f ⦃ r =>
      if p.val ≤ cfg.max_mem_pages.val ∧ p.val ≤ 4096 then
        PageDebit 0 f.val p.val cfg.page_alloc_fuel.val r
      else r = .Err .OutOfBounds ⦄) ∧
    (∀ op s f, isa.eval_alu_floor op s f ⦃ _ => True ⦄) ∧
    (∀ op x y, BlockAluOp.from_alu_op (concrete op) = ok (some op) ∧
      (∀ b, op.opcode_byte = ok b → isa.decode_alu b = ok (some (concrete op))) ∧
      isa.eval_bits (concrete op) x y = (do
        let z ← op.eval (UScalar.cast .U32 x) (UScalar.cast .U32 y)
        ok (core.result.Result.Ok (Val.I32 z)))) ∧
    (∀ k off s fl m, wasm.exec_load k off s fl m ⦃ _ => True ⦄) ∧
    (∀ k off s fl m d, wasm.exec_store k off s fl m d ⦃ _ => True ⦄) ∧
    (∀ self min_pages, min_pages.val ≤ 4096 → self.mem.length ≤ 4096 * 65536 →
      self.mem.length % 65536 = 0 → DirtyInvariant self.mem.val self.dirty →
      wasm.VmScratch.prepare_memory self min_pages ⦃ next =>
        next.active_pages = min_pages ∧ min_pages.val * 65536 ≤ next.mem.length ∧
        (∀ idx < 64, next.dirty.val.getD idx 0#u64 = 0#u64) ∧
        (∀ k < next.mem.length, next.mem.val.getD k 0#u8 = 0#u8) ⦄) :=
  ⟨stepCharge, initialMemoryCharge, aluFloorTotal, blockAluCorrespondence,
   execLoadTotal, execStoreTotal, prepareMemoryZeroIsolation⟩

end CoreAudit
