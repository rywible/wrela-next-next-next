import Decisions

open Aeneas Aeneas.Std Result holw Aeneas.Std.WP
open holw.wasm holw.wasm_axioms
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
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
    wasm.pop_val stack floor ⦃ _ => True ⦄ := by
  simp only [wasm.pop_val]
  split
  · simp
  step
  step
  apply spec_bind (alloc.vec.Vec.resize_spec _ _ _ _ rfl)
  simp

theorem pop32Total (s : alloc.vec.Vec Val) (f : Usize) :
    wasm.pop_i32 s f ⦃ _ => True ⦄ := by
  unfold wasm.pop_i32
  apply spec_bind (popTotal _ _)
  rintro ⟨r, stack⟩ _
  cases r with
  | Ok v => cases v <;> simp [core.result.Result.Insts.CoreOpsTry.branch]
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem pop64Total (s : alloc.vec.Vec Val) (f : Usize) :
    wasm.pop_i64 s f ⦃ _ => True ⦄ := by
  unfold wasm.pop_i64
  apply spec_bind (popTotal _ _)
  rintro ⟨r, stack⟩ _
  cases r with
  | Ok v => cases v <;> simp [core.result.Result.Insts.CoreOpsTry.branch]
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
  all_goals simp [Slice.length, s_post] <;> scalar_tac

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
  all_goals simp [s1_post] <;> scalar_tac

end CoreAudit
