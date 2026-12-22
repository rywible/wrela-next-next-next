/-!
# Independent Lean 4 Verification of `core/seed/vm.c` (Stage 4 PR-51, Obligation (a))

This standalone Lean 4.37.1 module (zero external dependencies) formalizes and verifies
the Layer-0 `ChkISA` deterministic 23-opcode virtual machine specified in Lock 1
`.audit/m2_locked_abi_spec.md` (§2.1–§2.4, §3.7, §5.2, §5.7) and implemented in
`core/seed/vm.c` and `core/seed/core.h`.

Contents:
1. Architectural constants, `VmStatus`, `TrapCode`, `VmOut`, `RawInstr`, `DecodedInstr`, `Prog`, `ProgTree`.
2. Pure mathematical little-endian encoding/decoding (`readLeNat`, `writeLeNat`) and the
   pure mathematical `ChkISA` specification (`decodeInstr`, `vm_step_spec`, `vm_exec_k`,
   `vm_exec_n`, `vm_exec_n_state`, `vm_run_spec`).
3. Exact operational mirror of `core/seed/vm.c` (`le_rd16`, `le_rd32`, `le_rd64`,
   `le_wr16`, `le_wr32`, `le_wr64`, `vm_ret`, `vm_body_c`, `vm_loop_c`, `vm_run_c`).
4. Bit-level & arithmetic bridge lemmas:
   - Equivalence and round-trip proofs for `le_rd{16,32,64}` / `le_wr{16,32,64}`.
   - Equivalence of `CONST` MOVZ/MOVK lane-update bit arithmetic (lanes 0..3).
   - Equivalence of C's overflow-free memory bounds check `regs[a] > VM_MEM_BYTES - w - b`
     against `ea + w > VM_MEM_BYTES`.
5. Main machine-checked theorems:
   - `vm_run_c_refines_spec` & `vm_run_c_raw_refines_spec`: exact `VmStatus` equality across
     all programs, envelopes, memory buffers, and fuel limits (collapsing `TRAP_PC..TRAP_DIV_ZERO`
     to `VM_TRAP`).
   - `vm_run_c_ro_frame` & `vm_run_spec_ro_frame`: read-only input prefix `[0..ro_end)` frame
     invariance for all executions.
   - `vm_run_c_mem_hi_invariant` & `vm_reset_exact`: Rule 2.4 high-water mark invariant proving
     `memset(mem, 0, mem_hi)` is observationally identical to zeroing all 8 MiB.
   - `vm_run_c_fuel_bound` & `vm_run_c_trap_iff`: exact `VmOut` invariants (`fuel_used <= fuel`,
     `pad = 0`, `status = VM_TRAP ↔ trap ≠ TRAP_NONE`).
   - `vm_run_compose`, `vm_run_compose_cont`, `vm_run_compose_halt`, `vm_run_loop_ind`,
     `vm_run_while_accept`: compositional sequential and fuel-induction lemmas (Lock 1 §5.2).
   - `progTree_fetch_eq` & `progTree_len_eq`: `ProgTree` bridge (Lock 1 §3.7).
6. Concrete kernel-checked (`rfl`) trace sanity theorems covering all 23 opcodes, `CONST`
   MOVZ/MOVK lanes 0..3, wraparound arithmetic, `& 63` shifts, LE byte order, all 6 trap
   conditions, and `VM_OOF`.
7. `#print axioms` audit on every top-level theorem.
-/

namespace SeedProofs.Vm

/-! ## 1. Constants and Core Data Types (`core/seed/core.h`, Lock 1 §2.1–§2.4) -/

def VM_MEM_BYTES : Nat := 8388608       -- 8 MiB = 2^23
def MAX_CHK_ENV : Nat := 4194304        -- 4 MiB = 2^22
def MAX_CHK_INSTRS : Nat := 65536       -- 2^16
def MAX_CHK_FUEL : Nat := 0x100000000   -- 2^32

def VM_MEM_BYTES_U32 : UInt32 := 8388608
def MAX_CHK_ENV_U32 : UInt32 := 4194304
def MAX_CHK_FUEL_U64 : UInt64 := 0x100000000

def VM_REJECT_U32 : UInt32 := 0
def VM_ACCEPT_U32 : UInt32 := 1
def VM_FALLBACK_U32 : UInt32 := 2
def VM_TRAP_U32 : UInt32 := 3
def VM_OOF_U32 : UInt32 := 4

def TRAP_NONE_U32 : UInt32 := 0
def TRAP_PC_U32 : UInt32 := 1
def TRAP_BAD_OP_U32 : UInt32 := 2
def TRAP_BAD_FIELD_U32 : UInt32 := 3
def TRAP_MEM_OOB_U32 : UInt32 := 4
def TRAP_RO_WRITE_U32 : UInt32 := 5
def TRAP_DIV_ZERO_U32 : UInt32 := 6

/-- Abstract VM exit status (`vm_run_spec`, Lock 1 §2.3 & §5.2). -/
inductive VmStatus where
  | reject   -- 0 = VM_REJECT
  | accept   -- 1 = VM_ACCEPT
  | fallback -- 2 = VM_FALLBACK
  | trap     -- 3 = VM_TRAP (all 6 diagnostic trap sub-codes collapse here)
  | oof      -- 4 = VM_OOF
  deriving DecidableEq, Repr, BEq

def VmStatus.toUInt32 : VmStatus → UInt32
  | .reject   => VM_REJECT_U32
  | .accept   => VM_ACCEPT_U32
  | .fallback => VM_FALLBACK_U32
  | .trap     => VM_TRAP_U32
  | .oof      => VM_OOF_U32

theorem VmStatus.toUInt32_injective {a b : VmStatus}
    (h : a.toUInt32 = b.toUInt32) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

/-- Diagnostic trap sub-codes (`core/seed/core.h`, Lock 1 §2.3). -/
inductive TrapCode where
  | none     -- 0 = TRAP_NONE
  | pc       -- 1 = TRAP_PC
  | badOp    -- 2 = TRAP_BAD_OP
  | badField -- 3 = TRAP_BAD_FIELD
  | memOob   -- 4 = TRAP_MEM_OOB
  | roWrite  -- 5 = TRAP_RO_WRITE
  | divZero  -- 6 = TRAP_DIV_ZERO
  deriving DecidableEq, Repr, BEq

def TrapCode.toUInt32 : TrapCode → UInt32
  | .none     => TRAP_NONE_U32
  | .pc       => TRAP_PC_U32
  | .badOp    => TRAP_BAD_OP_U32
  | .badField => TRAP_BAD_FIELD_U32
  | .memOob   => TRAP_MEM_OOB_U32
  | .roWrite  => TRAP_RO_WRITE_U32
  | .divZero  => TRAP_DIV_ZERO_U32

/-- Exact mirror of `typedef struct { uint32_t status, trap, pc, pad; uint64_t fuel_used; } VmOut;`. -/
structure VmOut where
  status    : UInt32
  trap      : UInt32
  pc        : UInt32
  pad       : UInt32
  fuel_used : UInt64
  deriving DecidableEq, Repr, BEq

/-- Total byte-addressed memory map (only indices `< VM_MEM_BYTES` exist in the 8 MiB buffer). -/
abbrev Mem := Nat → UInt8

/-- 16 general-purpose 64-bit unsigned registers (`r0..r15`). -/
abbrev Regs := Fin 16 → UInt64

def zeroRegs : Regs := fun _ => 0

def regSet (regs : Regs) (r : Fin 16) (v : UInt64) : Regs :=
  fun i => if i == r then v else regs i

def memSet (m : Mem) (addr : Nat) (v : UInt8) : Mem :=
  fun i => if i == addr then v else m i

def initMem (env : List UInt8) : Mem :=
  fun i => env.getD i 0

def zeroMem : Mem := fun _ => 0

/-- Pointwise agreement on the entire 8 MiB VM memory `[0 .. VM_MEM_BYTES)`. -/
def MemEq (m1 m2 : Mem) : Prop :=
  ∀ i : Nat, i < VM_MEM_BYTES → m1 i = m2 i

/-- Pointwise agreement on all 16 registers. -/
def RegsEq (r1 r2 : Regs) : Prop :=
  ∀ i : Fin 16, r1 i = r2 i

/-- Rule 2.4 high-water invariant: every byte in `[hi .. VM_MEM_BYTES)` is zero. -/
def MemZeroAbove (m : Mem) (hi : Nat) : Prop :=
  ∀ i : Nat, hi ≤ i → i < VM_MEM_BYTES → m i = 0

/-- Mirror of `memset(mem, 0, len)` in `hol.c` (Rule 2.4). -/
def memZeroPrefix (m : Mem) (len : Nat) : Mem :=
  fun i => if i < len then 0 else m i

/-- Mirror of envelope packing into a freshly cleared buffer in `hol.c` (Rule 2.4). -/
def packMemBuf (m : Mem) (env : List UInt8) : Mem :=
  fun i => if h : i < env.length then env[i] else m i

/-- Raw 4-byte ChkISA instruction word `op, dst, a, b` (Rule 2.1). -/
structure RawInstr where
  op  : UInt8
  dst : UInt8
  a   : UInt8
  b   : UInt8
  deriving DecidableEq, Repr, BEq

def RawInstr.toWord32 (ins : RawInstr) : UInt32 :=
  ins.op.toUInt32 |||
  (ins.dst.toUInt32 <<< 8) |||
  (ins.a.toUInt32 <<< 16) |||
  (ins.b.toUInt32 <<< 24)

def RawInstr.ofWord32 (w : UInt32) : RawInstr :=
  { op  := (w &&& 0xFF).toUInt8
    dst := ((w >>> 8) &&& 0xFF).toUInt8
    a   := ((w >>> 16) &&& 0xFF).toUInt8
    b   := ((w >>> 24) &&& 0xFF).toUInt8 }

/-- Decoded ChkISA instruction (all 23 valid opcodes `0..22`, Lock 1 §2.2). -/
inductive DecodedInstr where
  | const   (reg : Fin 16) (lane : Fin 4) (keep : Bool) (imm16 : UInt16) -- 0: CONST
  | mov     (dst a : Fin 16)                                             -- 1: MOV
  | add     (dst a b : Fin 16)                                           -- 2: ADD
  | sub     (dst a b : Fin 16)                                           -- 3: SUB
  | mul     (dst a b : Fin 16)                                           -- 4: MUL
  | divu    (dst a b : Fin 16)                                           -- 5: DIVU
  | modu    (dst a b : Fin 16)                                           -- 6: MODU
  | bitAnd  (dst a b : Fin 16)                                           -- 7: AND
  | bitOr   (dst a b : Fin 16)                                           -- 8: OR
  | bitXor  (dst a b : Fin 16)                                           -- 9: XOR
  | shl     (dst a b : Fin 16)                                           -- 10: SHL
  | shru    (dst a b : Fin 16)                                           -- 11: SHRU
  | eq      (dst a b : Fin 16)                                           -- 12: EQ
  | ltu     (dst a b : Fin 16)                                           -- 13: LTU
  | load8   (dst a : Fin 16) (imm8 : UInt8)                              -- 14: LOAD8
  | load32  (dst a : Fin 16) (imm8 : UInt8)                              -- 15: LOAD32
  | load64  (dst a : Fin 16) (imm8 : UInt8)                              -- 16: LOAD64
  | store8  (dst a : Fin 16) (imm8 : UInt8)                              -- 17: STORE8
  | store32 (dst a : Fin 16) (imm8 : UInt8)                              -- 18: STORE32
  | store64 (dst a : Fin 16) (imm8 : UInt8)                              -- 19: STORE64
  | jz      (dst : Fin 16) (target : UInt16)                             -- 20: JZ
  | jmp     (target : UInt16)                                            -- 21: JMP
  | halt    (code : VmStatus)                                            -- 22: HALT
  deriving DecidableEq, Repr, BEq

/-- A ChkISA program as a sequence of 32-bit LE instruction words. -/
abbrev Prog := List UInt32

/-- Balanced program binary tree matching Lock 1 §3.7 (`C_PROG_LEAF` / `C_PROG_NODE`). -/
inductive ProgTree where
  | leaf (w : UInt32)
  | node (l r : ProgTree)
  deriving DecidableEq, Repr, BEq

def ProgTree.len : ProgTree → Nat
  | .leaf _   => 1
  | .node l r => l.len + r.len

def ProgTree.fetch : ProgTree → Nat → Option UInt32
  | .leaf w,   0 => some w
  | .leaf _,   _ => none
  | .node l r, i => if i < l.len then l.fetch i else r.fetch (i - l.len)

def ProgTree.toList : ProgTree → Prog
  | .leaf w   => [w]
  | .node l r => l.toList ++ r.toList

theorem progTree_len_eq (t : ProgTree) : t.len = t.toList.length := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
      simp [ProgTree.len, ProgTree.toList, List.length_append, ihl, ihr]

theorem progTree_fetch_eq (t : ProgTree) (i : Nat) : t.fetch i = t.toList[i]? := by
  induction t generalizing i with
  | leaf w =>
      cases i with
      | zero => rfl
      | succ n => rfl
  | node l r ihl ihr =>
      simp only [ProgTree.fetch, ProgTree.toList, progTree_len_eq l]
      split
      · rename_i hlt
        rw [List.getElem?_append_left hlt, ihl]
      · rename_i hge
        have hle : l.toList.length ≤ i := Nat.le_of_not_lt hge
        rw [List.getElem?_append_right hle, ihr]

/-! ## 2. Pure Mathematical `ChkISA` Specification (Lock 1 §2.2–§2.4 & §5.2) -/

/-- Pure base-256 little-endian decode of `k` bytes starting at `addr`. -/
def readLeNat (m : Mem) (addr : Nat) : Nat → Nat
  | 0     => 0
  | k + 1 => (m addr).toNat + 256 * readLeNat m (addr + 1) k

/-- Pure base-256 little-endian write of `k` bytes of `v` starting at `addr`. -/
def writeLeNat (m : Mem) (addr : Nat) (v : Nat) : Nat → Mem
  | 0     => m
  | k + 1 => writeLeNat (memSet m addr (UInt8.ofNat (v % 256))) (addr + 1) (v / 256) k

/-- Pure specification of `CONST` MOVZ/MOVK lane update (Lock 1 §2.2, op 0). -/
def constLaneUpdate (old : UInt64) (lane : Fin 4) (keep : Bool) (imm16 : UInt16) : UInt64 :=
  let sh : UInt64 := UInt64.ofNat (16 * lane.val)
  let v : UInt64 := imm16.toUInt64 <<< sh
  if keep then
    (old &&& ~~~((0xFFFF : UInt64) <<< sh)) ||| v
  else
    v

/-- Exact 23-opcode decoder enforcing every field check in Lock 1 §2.2. -/
def decodeInstr (raw : RawInstr) : Option DecodedInstr :=
  let imm16 : UInt16 := UInt16.ofNat (raw.a.toNat + 256 * raw.b.toNat)
  match raw.op.toNat with
  | 0 =>
      if raw.dst.toNat ≥ 128 then none
      else
        let reg : Fin 16 := ⟨raw.dst.toNat % 16, Nat.mod_lt _ (by decide)⟩
        let lane : Fin 4 := ⟨(raw.dst.toNat / 16) % 4, Nat.mod_lt _ (by decide)⟩
        let keep : Bool := (raw.dst.toNat / 64) % 2 == 1
        some (.const reg lane keep imm16)
  | 1 =>
      if hd : raw.dst.toNat < 16 then
        if ha : raw.a.toNat < 16 then
          if raw.b.toNat == 0 then some (.mov ⟨raw.dst.toNat, hd⟩ ⟨raw.a.toNat, ha⟩)
          else none
        else none
      else none
  | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 =>
      if hd : raw.dst.toNat < 16 then
        if ha : raw.a.toNat < 16 then
          if hb : raw.b.toNat < 16 then
            let d : Fin 16 := ⟨raw.dst.toNat, hd⟩
            let ra : Fin 16 := ⟨raw.a.toNat, ha⟩
            let rb : Fin 16 := ⟨raw.b.toNat, hb⟩
            match raw.op.toNat with
            | 2  => some (.add d ra rb)
            | 3  => some (.sub d ra rb)
            | 4  => some (.mul d ra rb)
            | 5  => some (.divu d ra rb)
            | 6  => some (.modu d ra rb)
            | 7  => some (.bitAnd d ra rb)
            | 8  => some (.bitOr d ra rb)
            | 9  => some (.bitXor d ra rb)
            | 10 => some (.shl d ra rb)
            | 11 => some (.shru d ra rb)
            | 12 => some (.eq d ra rb)
            | _  => some (.ltu d ra rb)
          else none
        else none
      else none
  | 14 | 15 | 16 | 17 | 18 | 19 =>
      if hd : raw.dst.toNat < 16 then
        if ha : raw.a.toNat < 16 then
          let d : Fin 16 := ⟨raw.dst.toNat, hd⟩
          let ra : Fin 16 := ⟨raw.a.toNat, ha⟩
          match raw.op.toNat with
          | 14 => some (.load8 d ra raw.b)
          | 15 => some (.load32 d ra raw.b)
          | 16 => some (.load64 d ra raw.b)
          | 17 => some (.store8 d ra raw.b)
          | 18 => some (.store32 d ra raw.b)
          | _  => some (.store64 d ra raw.b)
        else none
      else none
  | 20 =>
      if hd : raw.dst.toNat < 16 then
        some (.jz ⟨raw.dst.toNat, hd⟩ imm16)
      else none
  | 21 =>
      if raw.dst.toNat == 0 then some (.jmp imm16) else none
  | 22 =>
      if raw.a.toNat == 0 && raw.b.toNat == 0 then
        match raw.dst.toNat with
        | 0 => some (.halt .reject)
        | 1 => some (.halt .accept)
        | 2 => some (.halt .fallback)
        | _ => none
      else none
  | _ => none

/-- Pure VM architectural state. -/
structure SpecState where
  regs   : Regs
  mem    : Mem
  pc     : Nat
  ro_end : Nat

def initSpecState (env : List UInt8) : SpecState :=
  { regs := zeroRegs, mem := initMem env, pc := 0, ro_end := env.length }

/-- Pure mathematical instruction execution given decoded `RawInstr`. -/
def vm_step_raw (s : SpecState) (raw : RawInstr) : Sum VmStatus SpecState :=
  match decodeInstr raw with
  | none => .inl .trap
  | some ins =>
      match ins with
      | .const reg lane keep imm16 =>
          let v := constLaneUpdate (s.regs reg) lane keep imm16
          .inr { s with regs := regSet s.regs reg v, pc := s.pc + 1 }
      | .mov dst a =>
          .inr { s with regs := regSet s.regs dst (s.regs a), pc := s.pc + 1 }
      | .add dst a b =>
          .inr { s with regs := regSet s.regs dst (s.regs a + s.regs b), pc := s.pc + 1 }
      | .sub dst a b =>
          .inr { s with regs := regSet s.regs dst (s.regs a - s.regs b), pc := s.pc + 1 }
      | .mul dst a b =>
          .inr { s with regs := regSet s.regs dst (s.regs a * s.regs b), pc := s.pc + 1 }
      | .divu dst a b =>
          if s.regs b == 0 then .inl .trap
          else .inr { s with regs := regSet s.regs dst (s.regs a / s.regs b), pc := s.pc + 1 }
      | .modu dst a b =>
          if s.regs b == 0 then .inl .trap
          else .inr { s with regs := regSet s.regs dst (s.regs a % s.regs b), pc := s.pc + 1 }
      | .bitAnd dst a b =>
          .inr { s with regs := regSet s.regs dst (s.regs a &&& s.regs b), pc := s.pc + 1 }
      | .bitOr dst a b =>
          .inr { s with regs := regSet s.regs dst (s.regs a ||| s.regs b), pc := s.pc + 1 }
      | .bitXor dst a b =>
          .inr { s with regs := regSet s.regs dst (s.regs a ^^^ s.regs b), pc := s.pc + 1 }
      | .shl dst a b =>
          let sh := UInt64.ofNat (s.regs b).toNat % 64
          .inr { s with regs := regSet s.regs dst (s.regs a <<< sh), pc := s.pc + 1 }
      | .shru dst a b =>
          let sh := UInt64.ofNat (s.regs b).toNat % 64
          .inr { s with regs := regSet s.regs dst (s.regs a >>> sh), pc := s.pc + 1 }
      | .eq dst a b =>
          let res : UInt64 := if s.regs a == s.regs b then 1 else 0
          .inr { s with regs := regSet s.regs dst res, pc := s.pc + 1 }
      | .ltu dst a b =>
          let res : UInt64 := if s.regs a < s.regs b then 1 else 0
          .inr { s with regs := regSet s.regs dst res, pc := s.pc + 1 }
      | .load8 dst a imm8 =>
          let ea := (s.regs a).toNat + imm8.toNat
          if ea + 1 > VM_MEM_BYTES then .inl .trap
          else
            let v := UInt64.ofNat (readLeNat s.mem ea 1)
            .inr { s with regs := regSet s.regs dst v, pc := s.pc + 1 }
      | .load32 dst a imm8 =>
          let ea := (s.regs a).toNat + imm8.toNat
          if ea + 4 > VM_MEM_BYTES then .inl .trap
          else
            let v := UInt64.ofNat (readLeNat s.mem ea 4)
            .inr { s with regs := regSet s.regs dst v, pc := s.pc + 1 }
      | .load64 dst a imm8 =>
          let ea := (s.regs a).toNat + imm8.toNat
          if ea + 8 > VM_MEM_BYTES then .inl .trap
          else
            let v := UInt64.ofNat (readLeNat s.mem ea 8)
            .inr { s with regs := regSet s.regs dst v, pc := s.pc + 1 }
      | .store8 dst a imm8 =>
          let ea := (s.regs a).toNat + imm8.toNat
          if ea + 1 > VM_MEM_BYTES then .inl .trap
          else if ea < s.ro_end then .inl .trap
          else
            let m' := writeLeNat s.mem ea (s.regs dst).toNat 1
            .inr { s with mem := m', pc := s.pc + 1 }
      | .store32 dst a imm8 =>
          let ea := (s.regs a).toNat + imm8.toNat
          if ea + 4 > VM_MEM_BYTES then .inl .trap
          else if ea < s.ro_end then .inl .trap
          else
            let m' := writeLeNat s.mem ea (s.regs dst).toNat 4
            .inr { s with mem := m', pc := s.pc + 1 }
      | .store64 dst a imm8 =>
          let ea := (s.regs a).toNat + imm8.toNat
          if ea + 8 > VM_MEM_BYTES then .inl .trap
          else if ea < s.ro_end then .inl .trap
          else
            let m' := writeLeNat s.mem ea (s.regs dst).toNat 8
            .inr { s with mem := m', pc := s.pc + 1 }
      | .jz dst target =>
          let pc' := if s.regs dst == 0 then target.toNat else s.pc + 1
          .inr { s with pc := pc' }
      | .jmp target =>
          .inr { s with pc := target.toNat }
      | .halt code =>
          .inl code

/-- Pure mathematical single-step transition (`vm_step_spec`, Lock 1 §2.2, §2.3, §5.2). -/
def vm_step_spec (P : Prog) (s : SpecState) : Sum VmStatus SpecState :=
  match P[s.pc]? with
  | none => .inl .trap
  | some w => vm_step_raw s (RawInstr.ofWord32 w)

/-- Execute up to `k` steps, returning `Sum.inl r` on early halt/trap or `Sum.inr s'` after `k` steps. -/
def vm_exec_k (P : Prog) : Nat → SpecState → Sum VmStatus SpecState
  | 0,     s => .inr s
  | k + 1, s =>
      match vm_step_spec P s with
      | .inl r  => .inl r
      | .inr s' => vm_exec_k P k s'

/-- Fuel-bounded execution (`vm_exec_n`, Lock 1 §5.2 exact definition). -/
def vm_exec_n (P : Prog) : Nat → SpecState → VmStatus
  | 0,     _ => .oof
  | n + 1, s =>
      match vm_step_spec P s with
      | .inl r  => r
      | .inr s' => vm_exec_n P n s'

/-- State-returning companion to `vm_exec_n` (for stating RO frame on full spec runs). -/
def vm_exec_n_state (P : Prog) : Nat → SpecState → VmStatus × SpecState
  | 0,     s => (.oof, s)
  | n + 1, s =>
      match vm_step_spec P s with
      | .inl r  => (r, s)
      | .inr s' => vm_exec_n_state P n s'

theorem vm_exec_n_state_fst (P : Prog) (n : Nat) (s : SpecState) :
    (vm_exec_n_state P n s).1 = vm_exec_n P n s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
      simp only [vm_exec_n_state, vm_exec_n]
      cases vm_step_spec P s with
      | inl r => rfl
      | inr s' => exact ih s'

/-- Top-level pure mathematical VM specification (`vm_run_spec`, Lock 1 §5.2 exact definition). -/
def vm_run_spec (P : Prog) (env : List UInt8) (fuel : UInt64) : VmStatus :=
  if env.length > MAX_CHK_ENV then .trap
  else vm_exec_n P fuel.toNat (initSpecState env)

/-- State-returning top-level pure VM specification. -/
def vm_run_spec_state (P : Prog) (env : List UInt8) (fuel : UInt64) : VmStatus × SpecState :=
  if env.length > MAX_CHK_ENV then (.trap, initSpecState env)
  else vm_exec_n_state P fuel.toNat (initSpecState env)

theorem vm_run_spec_state_fst (P : Prog) (env : List UInt8) (fuel : UInt64) :
    (vm_run_spec_state P env fuel).1 = vm_run_spec P env fuel := by
  unfold vm_run_spec_state vm_run_spec
  split
  · rfl
  · exact vm_exec_n_state_fst P fuel.toNat (initSpecState env)

/-! ## 3. Exact Operational Mirror of `core/seed/vm.c` -/

/-- Exact mirror of `le_rd16` (`core/seed/vm.c:4`). -/
def le_rd16 (m : Mem) (p : Nat) : UInt16 :=
  (m p).toUInt16 ||| ((m (p + 1)).toUInt16 <<< 8)

/-- Exact mirror of `le_rd32` (`core/seed/vm.c:5-7`). -/
def le_rd32 (m : Mem) (p : Nat) : UInt32 :=
  (m p).toUInt32 |||
  ((m (p + 1)).toUInt32 <<< 8) |||
  ((m (p + 2)).toUInt32 <<< 16) |||
  ((m (p + 3)).toUInt32 <<< 24)

/-- Exact mirror of `le_rd64` (`core/seed/vm.c:8`). -/
def le_rd64 (m : Mem) (p : Nat) : UInt64 :=
  (le_rd32 m p).toUInt64 ||| ((le_rd32 m (p + 4)).toUInt64 <<< 32)

/-- Exact mirror of `le_wr16` (`core/seed/vm.c:9`). -/
def le_wr16 (m : Mem) (p : Nat) (v : UInt16) : Mem :=
  let m1 := memSet m p (v &&& 0xFF).toUInt8
  memSet m1 (p + 1) (v >>> 8).toUInt8

/-- Exact mirror of `le_wr32` (`core/seed/vm.c:10-13`). -/
def le_wr32 (m : Mem) (p : Nat) (v : UInt32) : Mem :=
  let m1 := memSet m p (v &&& 0xFF).toUInt8
  let m2 := memSet m1 (p + 1) ((v >>> 8) &&& 0xFF).toUInt8
  let m3 := memSet m2 (p + 2) ((v >>> 16) &&& 0xFF).toUInt8
  memSet m3 (p + 3) (v >>> 24).toUInt8

/-- Exact mirror of `le_wr64` (`core/seed/vm.c:14`). -/
def le_wr64 (m : Mem) (p : Nat) (v : UInt64) : Mem :=
  let m1 := le_wr32 m p (v &&& 0xFFFFFFFF).toUInt32
  le_wr32 m1 (p + 4) (v >>> 32).toUInt32

/-- Exact mirror of `vm_ret` (`core/seed/vm.c:16-19`). -/
def vm_ret (st trap pc : UInt32) (used : UInt64) : VmOut :=
  { status := st, trap := trap, pc := pc, pad := 0, fuel_used := used }

/-- Complete observable result of calling `vm_run(...)` in `core/seed/vm.c`. -/
structure VmCResult where
  ret    : UInt32
  out    : VmOut
  mem    : Mem
  mem_hi : UInt32

def mkRet (st trap pc : UInt32) (used : UInt64) (mem : Mem) (mem_hi : UInt32) : VmCResult :=
  let out := vm_ret st trap pc used
  { ret := out.status, out := out, mem := mem, mem_hi := mem_hi }

/-- Safe register accessors mirroring `regs[i]` in C (all calls are guarded by `i < 16`). -/
def regAt (regs : Regs) (i : UInt8) : UInt64 :=
  if h : i.toNat < 16 then regs ⟨i.toNat, h⟩ else 0

def regPut (regs : Regs) (i : UInt8) (v : UInt64) : Regs :=
  if h : i.toNat < 16 then regSet regs ⟨i.toNat, h⟩ v else regs

/-- Width selector for ChkISA memory ops (`core/seed/vm.c:58`). -/
def memOpWidth (op : UInt8) : UInt32 :=
  if op == 14 || op == 17 then 1
  else if op == 15 || op == 18 then 4
  else 8

theorem memOpWidth_le8 (op : UInt8) : (memOpWidth op).toNat ≤ 8 := by
  unfold memOpWidth
  split
  · decide
  · split <;> decide

/-- Exact mirror of the loop body of `vm_run` (`core/seed/vm.c:28-86`) given decoded bytes `op, dst, a, b`. -/
def vm_body_c_core (ro_end : UInt32) (regs : Regs) (mem : Mem)
    (pc mem_hi : UInt32) (used : UInt64) (op dst a b : UInt8) :
    Sum VmCResult (Regs × Mem × UInt32 × UInt32) :=
  let imm16 : UInt32 := a.toUInt32 ||| (b.toUInt32 <<< 8)
  if op >= 23 then
    .inl (mkRet VM_TRAP_U32 TRAP_BAD_OP_U32 pc used mem mem_hi)
  else if op == 0 then
    let reg : UInt8 := dst &&& 15
    let sh : UInt32 := ((dst >>> 4) &&& 3).toUInt32 * 16
    let v : UInt64 := imm16.toUInt64 <<< sh.toUInt64
    if (dst &&& 0x80) != 0 then
      .inl (mkRet VM_TRAP_U32 TRAP_BAD_FIELD_U32 pc used mem mem_hi)
    else
      let newVal :=
        if (dst &&& 0x40) != 0 then
          ((regAt regs reg) &&& ~~~((0xFFFF : UInt64) <<< sh.toUInt64)) ||| v
        else
          v
      .inr (regPut regs reg newVal, mem, pc + 1, mem_hi)
  else if op == 1 then
    if dst >= 16 || a >= 16 || b != 0 then
      .inl (mkRet VM_TRAP_U32 TRAP_BAD_FIELD_U32 pc used mem mem_hi)
    else
      .inr (regPut regs dst (regAt regs a), mem, pc + 1, mem_hi)
  else if op <= 13 then
    if dst >= 16 || a >= 16 || b >= 16 then
      .inl (mkRet VM_TRAP_U32 TRAP_BAD_FIELD_U32 pc used mem mem_hi)
    else
      let x := regAt regs a
      let y := regAt regs b
      if op == 2 then
        .inr (regPut regs dst (x + y), mem, pc + 1, mem_hi)
      else if op == 3 then
        .inr (regPut regs dst (x - y), mem, pc + 1, mem_hi)
      else if op == 4 then
        .inr (regPut regs dst (x * y), mem, pc + 1, mem_hi)
      else if op == 5 then
        if y == 0 then .inl (mkRet VM_TRAP_U32 TRAP_DIV_ZERO_U32 pc used mem mem_hi)
        else .inr (regPut regs dst (x / y), mem, pc + 1, mem_hi)
      else if op == 6 then
        if y == 0 then .inl (mkRet VM_TRAP_U32 TRAP_DIV_ZERO_U32 pc used mem mem_hi)
        else .inr (regPut regs dst (x % y), mem, pc + 1, mem_hi)
      else if op == 7 then
        .inr (regPut regs dst (x &&& y), mem, pc + 1, mem_hi)
      else if op == 8 then
        .inr (regPut regs dst (x ||| y), mem, pc + 1, mem_hi)
      else if op == 9 then
        .inr (regPut regs dst (x ^^^ y), mem, pc + 1, mem_hi)
      else if op == 10 then
        .inr (regPut regs dst (x <<< (y &&& 63)), mem, pc + 1, mem_hi)
      else if op == 11 then
        .inr (regPut regs dst (x >>> (y &&& 63)), mem, pc + 1, mem_hi)
      else if op == 12 then
        .inr (regPut regs dst (if x == y then 1 else 0), mem, pc + 1, mem_hi)
      else
        .inr (regPut regs dst (if x < y then 1 else 0), mem, pc + 1, mem_hi)
  else if op <= 19 then
    let w : UInt32 := memOpWidth op
    if dst >= 16 || a >= 16 then
      .inl (mkRet VM_TRAP_U32 TRAP_BAD_FIELD_U32 pc used mem mem_hi)
    else if regAt regs a > (VM_MEM_BYTES_U32 - w - b.toUInt32).toUInt64 then
      .inl (mkRet VM_TRAP_U32 TRAP_MEM_OOB_U32 pc used mem mem_hi)
    else
      let ea : UInt32 := (regAt regs a).toUInt32 + b.toUInt32
      if op >= 17 && ea < ro_end then
        .inl (mkRet VM_TRAP_U32 TRAP_RO_WRITE_U32 pc used mem mem_hi)
      else if op == 14 then
        .inr (regPut regs dst (mem ea.toNat).toUInt64, mem, pc + 1, mem_hi)
      else if op == 15 then
        .inr (regPut regs dst (le_rd32 mem ea.toNat).toUInt64, mem, pc + 1, mem_hi)
      else if op == 16 then
        .inr (regPut regs dst (le_rd64 mem ea.toNat), mem, pc + 1, mem_hi)
      else
        let mem' :=
          if op == 17 then memSet mem ea.toNat (regAt regs dst).toUInt8
          else if op == 18 then le_wr32 mem ea.toNat (regAt regs dst).toUInt32
          else le_wr64 mem ea.toNat (regAt regs dst)
        let mem_hi' := if ea + w > mem_hi then ea + w else mem_hi
        .inr (regs, mem', pc + 1, mem_hi')
  else if op == 20 then
    if dst >= 16 then
      .inl (mkRet VM_TRAP_U32 TRAP_BAD_FIELD_U32 pc used mem mem_hi)
    else
      let pc' := if regAt regs dst == 0 then imm16 else pc + 1
      .inr (regs, mem, pc', mem_hi)
  else if op == 21 then
    if dst != 0 then
      .inl (mkRet VM_TRAP_U32 TRAP_BAD_FIELD_U32 pc used mem mem_hi)
    else
      .inr (regs, mem, imm16, mem_hi)
  else
    if dst > 2 || a != 0 || b != 0 then
      .inl (mkRet VM_TRAP_U32 TRAP_BAD_FIELD_U32 pc used mem mem_hi)
    else
      .inl (mkRet dst.toUInt32 TRAP_NONE_U32 pc used mem mem_hi)

/-- Exact mirror of the loop body of `vm_run` (`core/seed/vm.c:27-86`) after `fl--; used++;`. -/
def vm_body_c (code : Nat → UInt8) (ro_end : UInt32)
    (regs : Regs) (mem : Mem) (pc mem_hi : UInt32) (used : UInt64) :
    Sum VmCResult (Regs × Mem × UInt32 × UInt32) :=
  let baseIdx : UInt32 := 4 * pc
  vm_body_c_core ro_end regs mem pc mem_hi used
    (code baseIdx.toNat) (code (baseIdx + 1).toNat)
    (code (baseIdx + 2).toNat) (code (baseIdx + 3).toNat)

/-- Exact mirror of the `for (;;)` loop in `core/seed/vm.c:24-87` (structurally recursive on `fl.toNat`). -/
def vm_loop_c (code : Nat → UInt8) (n_instrs ro_end : UInt32) :
    Nat → Regs → Mem → UInt32 → UInt32 → UInt64 → UInt64 → VmCResult
  | 0, _, mem, pc, mem_hi, _, used =>
      mkRet VM_OOF_U32 TRAP_NONE_U32 pc used mem mem_hi
  | rem + 1, regs, mem, pc, mem_hi, fl, used =>
      if fl == 0 then
        mkRet VM_OOF_U32 TRAP_NONE_U32 pc used mem mem_hi
      else if pc >= n_instrs then
        mkRet VM_TRAP_U32 TRAP_PC_U32 pc used mem mem_hi
      else
        let fl' := fl - 1
        let used' := used + 1
        match vm_body_c code ro_end regs mem pc mem_hi used' with
        | .inl res => res
        | .inr (regs', mem', pc', mem_hi') =>
            vm_loop_c code n_instrs ro_end rem regs' mem' pc' mem_hi' fl' used'

/-- Exact top-level operational mirror of `vm_run` (`core/seed/vm.c:21-88`). -/
def vm_run_c (code : Nat → UInt8) (n_instrs : UInt32) (mem : Mem)
    (ro_end : UInt32) (fuel : UInt64) (mem_hi : UInt32) : VmCResult :=
  if ro_end > MAX_CHK_ENV_U32 then
    mkRet VM_TRAP_U32 TRAP_MEM_OOB_U32 0 0 mem mem_hi
  else
    vm_loop_c code n_instrs ro_end fuel.toNat zeroRegs mem 0 mem_hi fuel 0

/-! ## 4. Program Byte-Buffer Correspondence -/

/-- Byte-level encoding of a `Prog` as a flat byte map (`4 * i + k`, LE order). -/
def progBytes (P : Prog) : Nat → UInt8 :=
  fun idx =>
    match P[idx / 4]? with
    | none => 0
    | some w => ((w >>> UInt32.ofNat (8 * (idx % 4))) &&& 0xFF).toUInt8

/-- Flat `List UInt8` serialization of a `Prog` (`4 * P.length` bytes). -/
def encodeProg : Prog → List UInt8
  | [] => []
  | w :: ws =>
      let r := RawInstr.ofWord32 w
      r.op :: r.dst :: r.a :: r.b :: encodeProg ws

/-- Decode `n` LE 32-bit instructions from a raw byte map `code` via `le_rd32`. -/
def decodeProgAux (code : Nat → UInt8) : Nat → Nat → Prog
  | _, 0     => []
  | i, n + 1 => le_rd32 code (4 * i) :: decodeProgAux code (i + 1) n

def decodeProg (code : Nat → UInt8) (n : Nat) : Prog :=
  decodeProgAux code 0 n

/-- Predicate asserting a raw byte buffer `code` encodes program `P` on `[0 .. 4 * P.length)`. -/
def CodeMatchesProg (code : Nat → UInt8) (P : Prog) : Prop :=
  ∀ (i : Nat) (hi : i < P.length),
    RawInstr.ofWord32 P[i] =
      { op  := code (4 * i)
        dst := code (4 * i + 1)
        a   := code (4 * i + 2)
        b   := code (4 * i + 3) }

/-! ## 5. Bit-Level & Arithmetic Bridge Lemmas -/

private theorem nat_div_two_pow_eq_zero {a k : Nat} (h : a < 2 ^ k) : a / 2 ^ k = 0 :=
  Nat.div_eq_of_lt h

private theorem nat_testBit_eq_false_of_lt {a i : Nat} (h : a < 2 ^ i) : a.testBit i = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

private theorem nat_or_shiftLeft_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    (a ||| (b <<< k)) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hge : ¬ (i ≥ k) := Nat.not_le.mpr hi
    simp only [hge, decide_false, Bool.false_and, Bool.or_false]
    -- Show `(a + b * 2^k).testBit i = a.testBit i`
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
    have hk_pos : 1 ≤ k - i := Nat.sub_pos_of_lt hi
    have h2div : 2 ∣ 2 ^ (k - i) := by
      have : k - i = (k - i - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
      rw [this, Nat.pow_succ]
      exact Nat.dvd_mul_left 2 _
    obtain ⟨m, hm⟩ := h2div
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc]
      exact Nat.add_mul_div_left a (b * 2 ^ (k - i)) (Nat.two_pow_pos i)
    rw [hdiv, hm]
    have hmod : (a / 2 ^ i + b * (2 * m)) % 2 = (a / 2 ^ i) % 2 := by
      have : b * (2 * m) = 2 * (b * m) := by
        rw [← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
      rw [this, Nat.add_mul_mod_self_left]
    simp [hmod]
  · have hge : i ≥ k := Nat.le_of_not_lt hi
    have hpow_le : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
    have ha_lt : a < 2 ^ i := Nat.lt_of_lt_of_le ha hpow_le
    rw [nat_testBit_eq_false_of_lt ha_lt]
    simp only [hge, decide_true, Bool.true_and, Bool.false_or]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdivk : (a + b * 2 ^ k) / 2 ^ k = b := by
      rw [Nat.add_mul_div_right a b (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hdivk]

private theorem nat_or_mul_pow_eq_add (a b k : Nat) (ha : a < 2 ^ k) :
    (a ||| (b * 2 ^ k)) = a + b * 2 ^ k := by
  have := nat_or_shiftLeft_eq_add a b k ha
  rw [Nat.shiftLeft_eq] at this
  exact this

private theorem nat_and_255 (n : Nat) : n &&& 255 = n % 256 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 8

private theorem nat_and_63 (n : Nat) : n &&& 63 = n % 64 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 6

private theorem nat_and_15 (n : Nat) : n &&& 15 = n % 16 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 4

private theorem nat_and_3 (n : Nat) : n &&& 3 = n % 4 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 2

private theorem nat_and_u32_mask (n : Nat) : n &&& 0xFFFFFFFF = n % 2 ^ 32 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 32

/-- Exact equivalence: `le_rd16` equals base-256 `readLeNat m p 2`. -/
theorem le_rd16_eq_spec (m : Mem) (p : Nat) :
    (le_rd16 m p).toNat = readLeNat m p 2 := by
  unfold le_rd16
  simp only [readLeNat]
  have h0 : (m p).toNat < 2 ^ 8 := (m p).toBitVec.isLt
  have h1 : (m (p + 1)).toNat < 2 ^ 8 := (m (p + 1)).toBitVec.isLt
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, Nat.shiftLeft_eq]
  have hmod8 : (8 : UInt16).toNat % 16 = 8 := rfl
  rw [hmod8]
  have h1m : (m (p + 1)).toNat * 2 ^ 8 % 2 ^ 16 = (m (p + 1)).toNat * 2 ^ 8 :=
    Nat.mod_eq_of_lt (by omega)
  rw [h1m, nat_or_mul_pow_eq_add _ _ 8 h0]
  omega

/-- Exact equivalence: `le_rd32` equals base-256 `readLeNat m p 4`. -/
theorem le_rd32_eq_spec (m : Mem) (p : Nat) :
    (le_rd32 m p).toNat = readLeNat m p 4 := by
  unfold le_rd32
  simp only [readLeNat]
  have hp2 : p + 1 + 1 = p + 2 := by omega
  have hp3 : p + 1 + 1 + 1 = p + 3 := by omega
  rw [hp2, hp3]
  have h0 : (m p).toNat < 2 ^ 8 := (m p).toBitVec.isLt
  have h1 : (m (p + 1)).toNat < 2 ^ 8 := (m (p + 1)).toBitVec.isLt
  have h2 : (m (p + 2)).toNat < 2 ^ 8 := (m (p + 2)).toBitVec.isLt
  have h3 : (m (p + 3)).toNat < 2 ^ 8 := (m (p + 3)).toBitVec.isLt
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.shiftLeft_eq]
  have hm8 : (8 : UInt32).toNat % 32 = 8 := rfl
  have hm16 : (16 : UInt32).toNat % 32 = 16 := rfl
  have hm24 : (24 : UInt32).toNat % 32 = 24 := rfl
  rw [hm8, hm16, hm24]
  have h1m : (m (p + 1)).toNat * 2 ^ 8 % 2 ^ 32 = (m (p + 1)).toNat * 2 ^ 8 :=
    Nat.mod_eq_of_lt (by omega)
  have h2m : (m (p + 2)).toNat * 2 ^ 16 % 2 ^ 32 = (m (p + 2)).toNat * 2 ^ 16 :=
    Nat.mod_eq_of_lt (by omega)
  have h3m : (m (p + 3)).toNat * 2 ^ 24 % 2 ^ 32 = (m (p + 3)).toNat * 2 ^ 24 :=
    Nat.mod_eq_of_lt (by omega)
  rw [h1m, h2m, h3m]
  rw [nat_or_mul_pow_eq_add _ _ 8 h0]
  have h01 : (m p).toNat + (m (p + 1)).toNat * 2 ^ 8 < 2 ^ 16 := by omega
  rw [nat_or_mul_pow_eq_add _ _ 16 h01]
  have h012 : (m p).toNat + (m (p + 1)).toNat * 2 ^ 8 + (m (p + 2)).toNat * 2 ^ 16 < 2 ^ 24 := by omega
  rw [nat_or_mul_pow_eq_add _ _ 24 h012]
  omega

/-- Exact equivalence: `le_rd64` equals base-256 `readLeNat m p 8`. -/
theorem le_rd64_eq_spec (m : Mem) (p : Nat) :
    (le_rd64 m p).toNat = readLeNat m p 8 := by
  unfold le_rd64
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, Nat.shiftLeft_eq]
  have hm32 : (32 : UInt64).toNat % 64 = 32 := rfl
  rw [hm32]
  have hlo : (le_rd32 m p).toNat < 2 ^ 32 := (le_rd32 m p).toBitVec.isLt
  have hhi : (le_rd32 m (p + 4)).toNat < 2 ^ 32 := (le_rd32 m (p + 4)).toBitVec.isLt
  have hhim : (le_rd32 m (p + 4)).toNat * 2 ^ 32 % 2 ^ 64 = (le_rd32 m (p + 4)).toNat * 2 ^ 32 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hhim, nat_or_mul_pow_eq_add _ _ 32 hlo]
  rw [le_rd32_eq_spec m p, le_rd32_eq_spec m (p + 4)]
  simp only [readLeNat]
  have hp4 : p + 1 + 1 + 1 + 1 = p + 4 := by omega
  have hp5 : p + 1 + 1 + 1 + 1 + 1 = p + 4 + 1 := by omega
  have hp6 : p + 1 + 1 + 1 + 1 + 1 + 1 = p + 4 + 1 + 1 := by omega
  have hp7 : p + 1 + 1 + 1 + 1 + 1 + 1 + 1 = p + 4 + 1 + 1 + 1 := by omega
  rw [hp4, hp5, hp6, hp7]
  omega

theorem le_rd32_u64_eq_spec (m : Mem) (p : Nat) :
    (le_rd32 m p).toUInt64 = UInt64.ofNat (readLeNat m p 4) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (le_rd32 m p).toUInt64.toNat = (UInt64.ofNat (readLeNat m p 4)).toNat
  have h := le_rd32_eq_spec m p
  have hlt : (le_rd32 m p).toNat < 2 ^ 32 := (le_rd32 m p).toBitVec.isLt
  have hlt64 : readLeNat m p 4 < 2 ^ 64 := by omega
  rw [UInt32.toNat_toUInt64, UInt64.toNat_ofNat', h, Nat.mod_eq_of_lt hlt64]

theorem le_rd64_u64_eq_spec (m : Mem) (p : Nat) :
    le_rd64 m p = UInt64.ofNat (readLeNat m p 8) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (le_rd64 m p).toNat = (UInt64.ofNat (readLeNat m p 8)).toNat
  have h := le_rd64_eq_spec m p
  have hlt64 : readLeNat m p 8 < 2 ^ 64 := by
    rw [← h]; exact (le_rd64 m p).toBitVec.isLt
  rw [UInt64.toNat_ofNat', h, Nat.mod_eq_of_lt hlt64]

/-- Exact bytewise equivalence: `le_wr16` equals `writeLeNat m p v.toNat 2`. -/
theorem le_wr16_eq_spec (m : Mem) (p : Nat) (v : UInt16) (i : Nat) :
    le_wr16 m p v i = writeLeNat m p v.toNat 2 i := by
  unfold le_wr16
  simp only [writeLeNat, memSet]
  have hv : v.toNat < 2 ^ 16 := v.toBitVec.isLt
  have hb0 : (v &&& 0xFF).toUInt8 = UInt8.ofNat (v.toNat % 256) := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (v &&& 0xFF).toUInt8.toNat = (UInt8.ofNat (v.toNat % 256)).toNat
    simp only [UInt16.toNat_toUInt8, UInt16.toNat_and, UInt8.toNat_ofNat']
    rw [show (0xFF : UInt16).toNat = 255 from rfl, nat_and_255]
  have hb1 : (v >>> 8).toUInt8 = UInt8.ofNat (v.toNat / 256 % 256) := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (v >>> 8).toUInt8.toNat = (UInt8.ofNat (v.toNat / 256 % 256)).toNat
    simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
    rw [show (8 : UInt16).toNat % 16 = 8 from rfl]
    omega
  rw [hb0, hb1]

/-- Exact bytewise equivalence: `le_wr32` equals `writeLeNat m p v.toNat 4`. -/
theorem le_wr32_eq_spec (m : Mem) (p : Nat) (v : UInt32) (i : Nat) :
    le_wr32 m p v i = writeLeNat m p v.toNat 4 i := by
  unfold le_wr32
  simp only [writeLeNat, memSet]
  have hv : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  have hb0 : (v &&& 0xFF).toUInt8 = UInt8.ofNat (v.toNat % 256) := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (v &&& 0xFF).toUInt8.toNat = (UInt8.ofNat (v.toNat % 256)).toNat
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt8.toNat_ofNat']
    rw [show (0xFF : UInt32).toNat = 255 from rfl, nat_and_255]
  have hb1 : ((v >>> 8) &&& 0xFF).toUInt8 = UInt8.ofNat (v.toNat / 256 % 256) := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((v >>> 8) &&& 0xFF).toUInt8.toNat = (UInt8.ofNat (v.toNat / 256 % 256)).toNat
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
               UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
    rw [show (8 : UInt32).toNat % 32 = 8 from rfl, show (0xFF : UInt32).toNat = 255 from rfl, nat_and_255]
  have hb2 : ((v >>> 16) &&& 0xFF).toUInt8 = UInt8.ofNat (v.toNat / 256 / 256 % 256) := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((v >>> 16) &&& 0xFF).toUInt8.toNat = (UInt8.ofNat (v.toNat / 256 / 256 % 256)).toNat
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
               UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
    rw [show (16 : UInt32).toNat % 32 = 16 from rfl, show (0xFF : UInt32).toNat = 255 from rfl, nat_and_255]
    omega
  have hb3 : (v >>> 24).toUInt8 = UInt8.ofNat (v.toNat / 256 / 256 / 256 % 256) := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (v >>> 24).toUInt8.toNat = (UInt8.ofNat (v.toNat / 256 / 256 / 256 % 256)).toNat
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
    rw [show (24 : UInt32).toNat % 32 = 24 from rfl]
    omega
  have h2 : p + 1 + 1 = p + 2 := by omega
  have h3 : p + 1 + 1 + 1 = p + 3 := by omega
  rw [hb0, hb1, hb2, hb3, h2, h3]

/-- Exact bytewise equivalence: `le_wr32 m p v.toUInt32` equals `writeLeNat m p v.toNat 4`. -/
theorem le_wr32_u64_eq_spec (m : Mem) (p : Nat) (v : UInt64) (i : Nat) :
    le_wr32 m p v.toUInt32 i = writeLeNat m p v.toNat 4 i := by
  rw [le_wr32_eq_spec]
  simp only [writeLeNat, memSet]
  have hmod : v.toUInt32.toNat = v.toNat % 2 ^ 32 := UInt64.toNat_toUInt32 v
  have h0 : v.toUInt32.toNat % 256 = v.toNat % 256 := by rw [hmod]; omega
  have h1 : v.toUInt32.toNat / 256 % 256 = v.toNat / 256 % 256 := by rw [hmod]; omega
  have h2 : v.toUInt32.toNat / 256 / 256 % 256 = v.toNat / 256 / 256 % 256 := by rw [hmod]; omega
  have h3 : v.toUInt32.toNat / 256 / 256 / 256 % 256 = v.toNat / 256 / 256 / 256 % 256 := by rw [hmod]; omega
  rw [h0, h1, h2, h3]

/-- Exact bytewise equivalence: `le_wr64` equals `writeLeNat m p v.toNat 8`. -/
theorem le_wr64_eq_spec (m : Mem) (p : Nat) (v : UInt64) (i : Nat) :
    le_wr64 m p v i = writeLeNat m p v.toNat 8 i := by
  unfold le_wr64
  rw [le_wr32_eq_spec]
  have hlo_val : (v &&& 0xFFFFFFFF).toUInt32.toNat = v.toNat % 2 ^ 32 := by
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_and]
    rw [show (0xFFFFFFFF : UInt64).toNat = 0xFFFFFFFF from rfl, nat_and_u32_mask]
    omega
  have hhi_val : (v >>> 32).toUInt32.toNat = v.toNat / 2 ^ 32 := by
    have hv : v.toNat < 2 ^ 64 := v.toBitVec.isLt
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have hm32 : (32 : UInt64).toNat % 64 = 32 := rfl
    rw [hm32]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [writeLeNat, memSet]
  rw [le_wr32_eq_spec]
  simp only [writeLeNat, memSet]
  have hp4 : p + 1 + 1 + 1 + 1 = p + 4 := by omega
  have hp5 : p + 1 + 1 + 1 + 1 + 1 = p + 4 + 1 := by omega
  have hp6 : p + 1 + 1 + 1 + 1 + 1 + 1 = p + 4 + 1 + 1 := by omega
  have hp7 : p + 1 + 1 + 1 + 1 + 1 + 1 + 1 = p + 4 + 1 + 1 + 1 := by omega
  rw [hp4, hp5, hp6, hp7, hlo_val, hhi_val]
  have b0 : v.toNat % 2 ^ 32 % 256 = v.toNat % 256 := by omega
  have b1 : v.toNat % 2 ^ 32 / 256 % 256 = v.toNat / 256 % 256 := by omega
  have b2 : v.toNat % 2 ^ 32 / 256 / 256 % 256 = v.toNat / 256 / 256 % 256 := by omega
  have b3 : v.toNat % 2 ^ 32 / 256 / 256 / 256 % 256 = v.toNat / 256 / 256 / 256 % 256 := by omega
  have b4 : v.toNat / 2 ^ 32 % 256 = v.toNat / 256 / 256 / 256 / 256 % 256 := by omega
  have b5 : v.toNat / 2 ^ 32 / 256 % 256 = v.toNat / 256 / 256 / 256 / 256 / 256 % 256 := by omega
  have b6 : v.toNat / 2 ^ 32 / 256 / 256 % 256 = v.toNat / 256 / 256 / 256 / 256 / 256 / 256 % 256 := by omega
  have b7 : v.toNat / 2 ^ 32 / 256 / 256 / 256 % 256 = v.toNat / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256 := by omega
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

/-- Round-trip theorems for C little-endian load/store helpers. -/
theorem le_rd16_wr16 (m : Mem) (p : Nat) (v : UInt16) :
    le_rd16 (le_wr16 m p v) p = v := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (le_rd16 (le_wr16 m p v) p).toNat = v.toNat
  rw [le_rd16_eq_spec]
  simp only [readLeNat, le_wr16_eq_spec, writeLeNat, memSet]
  have h01 : (p == p + 1) = false := beq_false_of_ne (by omega)
  have h11 : (p + 1 == p + 1) = true := beq_self_eq_true _
  have h00 : (p == p) = true := beq_self_eq_true _
  rw [h01, h11, h00]
  have hv : v.toNat < 2 ^ 16 := v.toBitVec.isLt
  simp only [Bool.false_eq_true, ite_true, ite_false, UInt8.toNat_ofNat']
  omega

theorem le_rd32_wr32 (m : Mem) (p : Nat) (v : UInt32) :
    le_rd32 (le_wr32 m p v) p = v := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (le_rd32 (le_wr32 m p v) p).toNat = v.toNat
  rw [le_rd32_eq_spec]
  simp only [readLeNat, le_wr32_eq_spec, writeLeNat, memSet]
  have hv : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  simp only [show (p == p + 1 + 1 + 1) = false from beq_false_of_ne (by omega),
             show (p == p + 1 + 1) = false from beq_false_of_ne (by omega),
             show (p == p + 1) = false from beq_false_of_ne (by omega),
             show (p == p) = true from beq_self_eq_true _,
             show (p + 1 == p + 1 + 1 + 1) = false from beq_false_of_ne (by omega),
             show (p + 1 == p + 1 + 1) = false from beq_false_of_ne (by omega),
             show (p + 1 == p + 1) = true from beq_self_eq_true _,
             show (p + 1 + 1 == p + 1 + 1 + 1) = false from beq_false_of_ne (by omega),
             show (p + 1 + 1 == p + 1 + 1) = true from beq_self_eq_true _,
             show (p + 1 + 1 + 1 == p + 1 + 1 + 1) = true from beq_self_eq_true _,
             Bool.false_eq_true, ite_true, ite_false, UInt8.toNat_ofNat']
  omega

theorem le_rd64_wr64 (m : Mem) (p : Nat) (v : UInt64) :
    le_rd64 (le_wr64 m p v) p = v := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (le_rd64 (le_wr64 m p v) p).toNat = v.toNat
  rw [le_rd64_eq_spec]
  simp only [readLeNat, le_wr64_eq_spec, writeLeNat, memSet]
  have hv : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  have hne : ∀ a b : Nat, a ≠ b → (p + a == p + b) = false := fun a b h => beq_false_of_ne (by omega)
  simp only [Nat.add_assoc, beq_self_eq_true,
             show (p == p + 7) = false from beq_false_of_ne (by omega),
             show (p == p + 6) = false from beq_false_of_ne (by omega),
             show (p == p + 5) = false from beq_false_of_ne (by omega),
             show (p == p + 4) = false from beq_false_of_ne (by omega),
             show (p == p + 3) = false from beq_false_of_ne (by omega),
             show (p == p + 2) = false from beq_false_of_ne (by omega),
             show (p == p + 1) = false from beq_false_of_ne (by omega),
             hne 1 7 (by decide), hne 1 6 (by decide), hne 1 5 (by decide), hne 1 4 (by decide),
             hne 1 3 (by decide), hne 1 2 (by decide),
             hne 2 7 (by decide), hne 2 6 (by decide), hne 2 5 (by decide), hne 2 4 (by decide),
             hne 2 3 (by decide),
             hne 3 7 (by decide), hne 3 6 (by decide), hne 3 5 (by decide), hne 3 4 (by decide),
             hne 4 7 (by decide), hne 4 6 (by decide), hne 4 5 (by decide),
             hne 5 7 (by decide), hne 5 6 (by decide),
             hne 6 7 (by decide),
             Bool.false_eq_true, ite_true, ite_false, UInt8.toNat_ofNat']
  omega

/-- Frame lemmas for `writeLeNat`, `le_wr32`, `le_wr64`: bytes outside `[p, p + w)` are untouched. -/
theorem writeLeNat_frame (m : Mem) (p v w i : Nat) (h : i < p ∨ p + w ≤ i) :
    writeLeNat m p v w i = m i := by
  induction w generalizing m p v with
  | zero => rfl
  | succ k ih =>
      simp only [writeLeNat]
      have h' : i < p + 1 ∨ p + 1 + k ≤ i := by omega
      rw [ih _ _ _ h']
      unfold memSet
      have hne : (i == p) = false := beq_false_of_ne (by omega)
      rw [hne]
      rfl

theorem le_wr32_frame (m : Mem) (p : Nat) (v : UInt32) (i : Nat) (h : i < p ∨ p + 4 ≤ i) :
    le_wr32 m p v i = m i := by
  rw [le_wr32_eq_spec]
  exact writeLeNat_frame m p v.toNat 4 i h

theorem le_wr64_frame (m : Mem) (p : Nat) (v : UInt64) (i : Nat) (h : i < p ∨ p + 8 ≤ i) :
    le_wr64 m p v i = m i := by
  rw [le_wr64_eq_spec]
  exact writeLeNat_frame m p v.toNat 8 i h

theorem readLeNat_congr {m1 m2 : Mem} {p w : Nat}
    (h : ∀ j, j < w → m1 (p + j) = m2 (p + j)) :
    readLeNat m1 p w = readLeNat m2 p w := by
  induction w generalizing p with
  | zero => rfl
  | succ k ih =>
      simp only [readLeNat]
      have h0 : m1 p = m2 p := by simpa using h 0 (Nat.zero_lt_succ k)
      have hrest : readLeNat m1 (p + 1) k = readLeNat m2 (p + 1) k := by
        apply ih
        intro j hj
        have := h (j + 1) (Nat.succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      rw [h0, hrest]

theorem writeLeNat_congr {m1 m2 : Mem} {p v w : Nat}
    (h : MemEq m1 m2) : MemEq (writeLeNat m1 p v w) (writeLeNat m2 p v w) := by
  induction w generalizing m1 m2 p v with
  | zero => exact h
  | succ k ih =>
      apply ih
      intro i hi
      unfold memSet
      by_cases heq : i == p
      · simp [heq]
      · simp [heq, h i hi]

/-- `RawInstr.ofWord32` and `RawInstr.toWord32` are inverses. -/
theorem rawInstr_ofWord32_toWord32 (ins : RawInstr) :
    RawInstr.ofWord32 ins.toWord32 = ins := by
  cases ins with
  | mk op dst a b =>
      unfold RawInstr.ofWord32 RawInstr.toWord32
      dsimp only
      have ho : op.toNat < 2 ^ 8 := op.toBitVec.isLt
      have hd : dst.toNat < 2 ^ 8 := dst.toBitVec.isLt
      have ha : a.toNat < 2 ^ 8 := a.toBitVec.isLt
      have hb : b.toNat < 2 ^ 8 := b.toBitVec.isLt
      have hword :
          (op.toUInt32 ||| (dst.toUInt32 <<< 8) ||| (a.toUInt32 <<< 16) ||| (b.toUInt32 <<< 24)).toNat =
          op.toNat + 256 * (dst.toNat + 256 * (a.toNat + 256 * b.toNat)) := by
        let f : Mem := fun i =>
          if i == 0 then op
          else if i == 1 then dst
          else if i == 2 then a
          else b
        have hle := le_rd32_eq_spec f 0
        dsimp only [le_rd32, readLeNat, f] at hle
        exact hle
      simp only [RawInstr.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      all_goals
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        show UInt8.toNat _ = UInt8.toNat _
        simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
                   Nat.shiftRight_eq_div_pow]
        rw [show (0xFF : UInt32).toNat = 255 from rfl, nat_and_255]
        try rw [show (8 : UInt32).toNat % 32 = 8 from rfl]
        try rw [show (16 : UInt32).toNat % 32 = 16 from rfl]
        try rw [show (24 : UInt32).toNat % 32 = 24 from rfl]
        rw [hword]
        omega

theorem rawInstr_toWord32_ofWord32 (w : UInt32) :
    (RawInstr.ofWord32 w).toWord32 = w := by
  unfold RawInstr.ofWord32 RawInstr.toWord32
  dsimp only
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  show UInt32.toNat _ = w.toNat
  have hw : w.toNat < 2 ^ 32 := w.toBitVec.isLt
  let f : Mem := fun i =>
    if i == 0 then (w &&& 0xFF).toUInt8
    else if i == 1 then ((w >>> 8) &&& 0xFF).toUInt8
    else if i == 2 then ((w >>> 16) &&& 0xFF).toUInt8
    else ((w >>> 24) &&& 0xFF).toUInt8
  have hle :
      ((w &&& 0xFF).toUInt8.toUInt32 |||
       (((w >>> 8) &&& 0xFF).toUInt8.toUInt32 <<< 8) |||
       (((w >>> 16) &&& 0xFF).toUInt8.toUInt32 <<< 16) |||
       (((w >>> 24) &&& 0xFF).toUInt8.toUInt32 <<< 24)).toNat =
      (w &&& 0xFF).toUInt8.toNat + 256 * (
        ((w >>> 8) &&& 0xFF).toUInt8.toNat + 256 * (
          ((w >>> 16) &&& 0xFF).toUInt8.toNat + 256 * (
            ((w >>> 24) &&& 0xFF).toUInt8.toNat + 256 * 0))) :=
    le_rd32_eq_spec f 0
  rw [hle]
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
             Nat.shiftRight_eq_div_pow,
             show (0xFF : UInt32).toNat = 255 from rfl, nat_and_255,
             show (8 : UInt32).toNat % 32 = 8 from rfl,
             show (16 : UInt32).toNat % 32 = 16 from rfl,
             show (24 : UInt32).toNat % 32 = 24 from rfl]
  omega

/-- `progBytes P` satisfies `CodeMatchesProg`. -/
theorem progBytes_matches (P : Prog) : CodeMatchesProg (progBytes P) P := by
  intro i hi
  unfold progBytes RawInstr.ofWord32
  have h0 : 4 * i / 4 = i := by omega
  have h1 : (4 * i + 1) / 4 = i := by omega
  have h2 : (4 * i + 2) / 4 = i := by omega
  have h3 : (4 * i + 3) / 4 = i := by omega
  have m0 : 4 * i % 4 = 0 := by omega
  have m1 : (4 * i + 1) % 4 = 1 := by omega
  have m2 : (4 * i + 2) % 4 = 2 := by omega
  have m3 : (4 * i + 3) % 4 = 3 := by omega
  have hget : P[i]? = some P[i] := List.getElem?_eq_getElem hi
  simp only [h0, h1, h2, h3, m0, m1, m2, m3, hget]
  rfl

/-- `encodeProg P` satisfies `CodeMatchesProg`. -/
theorem encodeProg_matches (P : Prog) :
    CodeMatchesProg (fun idx => (encodeProg P).getD idx 0) P := by
  induction P with
  | nil =>
      intro i hi
      cases hi
  | cons w ws ih =>
      intro i hi
      cases i with
      | zero =>
          simp [encodeProg, List.getD]
      | succ j =>
          have hj : j < ws.length := Nat.lt_of_succ_lt_succ hi
          have hih := ih j hj
          have hidx0 : 4 * (j + 1) = (4 * j) + 4 := by omega
          have hidx1 : 4 * (j + 1) + 1 = (4 * j + 1) + 4 := by omega
          have hidx2 : 4 * (j + 1) + 2 = (4 * j + 2) + 4 := by omega
          have hidx3 : 4 * (j + 1) + 3 = (4 * j + 3) + 4 := by omega
          simpa [encodeProg, List.getD, hidx0, hidx1, hidx2, hidx3] using hih

private theorem decodeProgAux_length (code : Nat → UInt8) (base n : Nat) :
    (decodeProgAux code base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih => simp [decodeProgAux, ih]

theorem decodeProg_length (code : Nat → UInt8) (n : Nat) :
    (decodeProg code n).length = n :=
  decodeProgAux_length code 0 n

private theorem decodeProgAux_getElem (code : Nat → UInt8) (base n i : Nat) (hi : i < n) :
    (decodeProgAux code base n)[i]'(by rw [decodeProgAux_length]; exact hi) =
      le_rd32 code (4 * (base + i)) := by
  induction n generalizing base i with
  | zero => cases hi
  | succ k ih =>
      cases i with
      | zero => simp [decodeProgAux]
      | succ j =>
          have hj : j < k := Nat.lt_of_succ_lt_succ hi
          have h := ih (base + 1) j hj
          have ha : base + 1 + j = base + (j + 1) := by omega
          simpa [decodeProgAux, ha] using h

/-- Any raw byte buffer `code` satisfies `CodeMatchesProg` for `decodeProg code n`. -/
theorem decodeProg_matches (code : Nat → UInt8) (n : Nat) :
    CodeMatchesProg code (decodeProg code n) := by
  intro i hi
  have hin : i < n := by rw [← decodeProg_length code n]; exact hi
  have hget : (decodeProg code n)[i] = le_rd32 code (4 * i) := by
    simpa [decodeProg] using decodeProgAux_getElem code 0 n i hin
  rw [hget]
  have hle : le_rd32 code (4 * i) =
      (RawInstr.mk (code (4 * i)) (code (4 * i + 1)) (code (4 * i + 2)) (code (4 * i + 3))).toWord32 := by
    rfl
  rw [hle, rawInstr_ofWord32_toWord32]

/-- C's `imm16 = a | (b << 8)` matches the mathematical `a + 256 * b`. -/
theorem c_imm16_toNat (a b : UInt8) :
    (a.toUInt32 ||| (b.toUInt32 <<< 8)).toNat = a.toNat + 256 * b.toNat := by
  have ha : a.toNat < 2 ^ 8 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 8 := b.toBitVec.isLt
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.shiftLeft_eq]
  rw [show (8 : UInt32).toNat % 32 = 8 from rfl]
  have hbm : b.toNat * 2 ^ 8 % 2 ^ 32 = b.toNat * 2 ^ 8 := Nat.mod_eq_of_lt (by omega)
  rw [hbm, nat_or_mul_pow_eq_add _ _ 8 ha]
  omega

/-- C's `CONST` lane-update arithmetic matches pure `constLaneUpdate` bit-for-bit. -/
theorem c_const_eq_spec (old : UInt64) (dst a b : UInt8) :
    let sh : UInt32 := ((dst >>> 4) &&& 3).toUInt32 * 16
    let imm16_c : UInt32 := a.toUInt32 ||| (b.toUInt32 <<< 8)
    let v : UInt64 := imm16_c.toUInt64 <<< sh.toUInt64
    let res_c : UInt64 :=
      if (dst &&& 0x40) != 0 then (old &&& ~~~((0xFFFF : UInt64) <<< sh.toUInt64)) ||| v else v
    res_c = constLaneUpdate old
      ⟨(dst.toNat / 16) % 4, Nat.mod_lt _ (by decide)⟩
      ((dst.toNat / 64) % 2 == 1)
      (UInt16.ofNat (a.toNat + 256 * b.toNat)) := by
  have hd : dst.toNat < 2 ^ 8 := dst.toBitVec.isLt
  have ha : a.toNat < 2 ^ 8 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 8 := b.toBitVec.isLt
  have hlane : ((dst >>> 4) &&& 3).toNat = (dst.toNat / 16) % 4 := by
    simp [UInt8.toNat_and, UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow, nat_and_3]
  have hsh : (((dst >>> 4) &&& 3).toUInt32 * 16).toUInt64 =
      UInt64.ofNat (16 * ((dst.toNat / 16) % 4)) := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (((dst >>> 4) &&& 3).toUInt32 * 16).toUInt64.toNat =
      (UInt64.ofNat (16 * ((dst.toNat / 16) % 4))).toNat
    simp only [UInt32.toNat_toUInt64, UInt32.toNat_mul, UInt8.toNat_toUInt32,
               UInt64.toNat_ofNat', hlane]
    have hlt : (dst.toNat / 16) % 4 < 4 := Nat.mod_lt _ (by decide)
    have : (16 : UInt32).toNat = 16 := rfl
    rw [this]
    omega
  have himm : (a.toUInt32 ||| (b.toUInt32 <<< 8)).toUInt64 =
      (UInt16.ofNat (a.toNat + 256 * b.toNat)).toUInt64 := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (a.toUInt32 ||| (b.toUInt32 <<< 8)).toUInt64.toNat =
      (UInt16.ofNat (a.toNat + 256 * b.toNat)).toUInt64.toNat
    simp only [UInt32.toNat_toUInt64, UInt16.toNat_toUInt64, UInt16.toNat_ofNat', c_imm16_toNat]
    have hlt16 : a.toNat + 256 * b.toNat < 2 ^ 16 := by omega
    rw [Nat.mod_eq_of_lt hlt16]
  have hkeep : ((dst &&& 0x40) != 0) = ((dst.toNat / 64) % 2 == 1) := by
    have h64 : (dst &&& 0x40).toNat = if (dst.toNat / 64) % 2 == 1 then 64 else 0 := by
      rw [UInt8.toNat_and]
      have hmask : (0x40 : UInt8).toNat = 64 := rfl
      rw [hmask]
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and]
      by_cases hk : k = 6
      · subst hk
        have h64_6 : (64 : Nat).testBit 6 = true := rfl
        rw [h64_6, Bool.and_true]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        rw [show (2 ^ 6 : Nat) = 64 from rfl, Nat.and_comm 1 (dst.toNat / 64), Nat.and_one_is_mod]
        split <;> rename_i hc
        · simp only [beq_iff_eq] at hc
          rw [hc]; rfl
        · have h0 : dst.toNat / 64 % 2 = 0 := by
            have : dst.toNat / 64 % 2 ≠ 1 := fun h => hc (beq_iff_eq.mpr h)
            omega
          rw [h0]; rfl
      · have h64_k : (64 : Nat).testBit k = false := by
          have : k < 6 ∨ k > 6 := by omega
          rcases this with hlt | hgt
          · match k, hlt with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
          · exact nat_testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 64 < 2 ^ 7)
              (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h64_k, Bool.and_false]
        split <;> simp [h64_k]
    by_cases hq : (dst.toNat / 64) % 2 == 1
    · rw [hq] at h64 ⊢
      simp only [ite_true] at h64
      have hne : dst &&& 0x40 ≠ 0 := by
        intro heq; rw [heq] at h64; exact absurd h64 (by decide)
      simp [hne]
    · rw [Bool.eq_false_iff.mpr hq] at h64 ⊢
      simp only [Bool.false_eq_true, ite_false] at h64
      have heq : dst &&& 0x40 = 0 := by
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        exact h64
      simp [heq]
  dsimp only [constLaneUpdate]
  rw [hsh, himm, hkeep]

/-- Bit-level correctness of `constLaneUpdate`: MOVZ places `imm16` in lane `l` and zeroes other bits;
    MOVK replaces bits `[16*l .. 16*l + 15]` while preserving all other bits of `old`. -/
theorem constLaneUpdate_movz_toNat (old : UInt64) (lane : Fin 4) (imm16 : UInt16) :
    (constLaneUpdate old lane false imm16).toNat = imm16.toNat * 2 ^ (16 * lane.val) := by
  unfold constLaneUpdate
  simp only [Bool.false_eq_true, ite_false, UInt64.toNat_shiftLeft, UInt16.toNat_toUInt64,
             UInt64.toNat_ofNat', Nat.shiftLeft_eq]
  have hl : lane.val < 4 := lane.isLt
  have himm : imm16.toNat < 2 ^ 16 := imm16.toBitVec.isLt
  have hsh : 16 * lane.val % 2 ^ 64 % 64 = 16 * lane.val := by omega
  rw [hsh]
  have hlt : imm16.toNat * 2 ^ (16 * lane.val) < 2 ^ 64 := by
    match lane with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => dsimp only; omega
  exact Nat.mod_eq_of_lt hlt

/-- Exact equivalence of C's overflow-free memory bounds check `regs[a] > VM_MEM_BYTES - w - b`
    against the mathematical check `regs[a].toNat + b.toNat + w.toNat > VM_MEM_BYTES`. -/
theorem c_mem_bounds_iff (base : UInt64) (w : UInt32) (b : UInt8)
    (hw : w.toNat ≤ 8) :
    (base > (VM_MEM_BYTES_U32 - w - b.toUInt32).toUInt64) ↔
      base.toNat + b.toNat + w.toNat > VM_MEM_BYTES := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hmem : VM_MEM_BYTES = 8388608 := rfl
  have hsub1 : (VM_MEM_BYTES_U32 - w).toNat = VM_MEM_BYTES - w.toNat := by
    simp only [UInt32.toNat_sub, VM_MEM_BYTES_U32, VM_MEM_BYTES]
    have : (8388608 : UInt32).toNat = 8388608 := rfl
    rw [this]; omega
  have hsub2 : (VM_MEM_BYTES_U32 - w - b.toUInt32).toNat = VM_MEM_BYTES - w.toNat - b.toNat := by
    simp only [UInt32.toNat_sub, UInt8.toNat_toUInt32, hsub1]
    omega
  constructor
  · intro hgt
    have hlt : (VM_MEM_BYTES_U32 - w - b.toUInt32).toUInt64.toNat < base.toNat := hgt
    rw [UInt32.toNat_toUInt64, hsub2] at hlt
    omega
  · intro hgt
    change (VM_MEM_BYTES_U32 - w - b.toUInt32).toUInt64.toNat < base.toNat
    rw [UInt32.toNat_toUInt64, hsub2]
    omega

/-- When C's memory bounds check passes, `(uint32_t)base + (uint32_t)b` never overflows `UInt32`. -/
theorem c_ea_no_overflow (base : UInt64) (w : UInt32) (b : UInt8)
    (hw : w.toNat ≤ 8)
    (hok : ¬ (base > (VM_MEM_BYTES_U32 - w - b.toUInt32).toUInt64)) :
    (base.toUInt32 + b.toUInt32).toNat = base.toNat + b.toNat ∧
    ((base.toUInt32 + b.toUInt32) + w).toNat = base.toNat + b.toNat + w.toNat ∧
    base.toNat + b.toNat + w.toNat ≤ VM_MEM_BYTES := by
  have hle : base.toNat + b.toNat + w.toNat ≤ VM_MEM_BYTES := by
    have hnot : ¬ (base.toNat + b.toNat + w.toNat > VM_MEM_BYTES) :=
      fun h => hok ((c_mem_bounds_iff base w b hw).mpr h)
    omega
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hmem : VM_MEM_BYTES = 8388608 := rfl
  have hbase32 : base.toUInt32.toNat = base.toNat := by
    rw [UInt64.toNat_toUInt32]
    exact Nat.mod_eq_of_lt (by omega)
  have hea : (base.toUInt32 + b.toUInt32).toNat = base.toNat + b.toNat := by
    rw [UInt32.toNat_add, hbase32, UInt8.toNat_toUInt32]
    exact Nat.mod_eq_of_lt (by omega)
  have heaw : ((base.toUInt32 + b.toUInt32) + w).toNat = base.toNat + b.toNat + w.toNat := by
    rw [UInt32.toNat_add, hea]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨hea, heaw, hle⟩

/-- `4 * pc + k` never overflows `UInt32` when `pc < n_instrs` and `n_instrs ≤ MAX_CHK_INSTRS`. -/
theorem c_code_idx_no_overflow (pc n_instrs : UInt32)
    (hn : n_instrs.toNat ≤ MAX_CHK_INSTRS) (hpc : pc.toNat < n_instrs.toNat) :
    (4 * pc).toNat = 4 * pc.toNat ∧
    (4 * pc + 1).toNat = 4 * pc.toNat + 1 ∧
    (4 * pc + 2).toNat = 4 * pc.toNat + 2 ∧
    (4 * pc + 3).toNat = 4 * pc.toNat + 3 := by
  have hmax : MAX_CHK_INSTRS = 65536 := rfl
  have h1c : (1 : UInt32).toNat = 1 := rfl
  have h2c : (2 : UInt32).toNat = 2 := rfl
  have h3c : (3 : UInt32).toNat = 3 := rfl
  have h4c : (4 : UInt32).toNat = 4 := rfl
  have h0 : (4 * pc).toNat = 4 * pc.toNat := by
    rw [UInt32.toNat_mul, h4c]; exact Nat.mod_eq_of_lt (by omega)
  have h1 : (4 * pc + 1).toNat = 4 * pc.toNat + 1 := by
    rw [UInt32.toNat_add, h0, h1c]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (4 * pc + 2).toNat = 4 * pc.toNat + 2 := by
    rw [UInt32.toNat_add, h0, h2c]; exact Nat.mod_eq_of_lt (by omega)
  have h3 : (4 * pc + 3).toNat = 4 * pc.toNat + 3 := by
    rw [UInt32.toNat_add, h0, h3c]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨h0, h1, h2, h3⟩

/-- `pc + 1` never overflows `UInt32` whenever `pc < n_instrs`. -/
theorem c_pc_succ_no_overflow (pc n_instrs : UInt32) (hpc : pc.toNat < n_instrs.toNat) :
    (pc + 1).toNat = pc.toNat + 1 := by
  have hn : n_instrs.toNat < 2 ^ 32 := n_instrs.toBitVec.isLt
  have h1c : (1 : UInt32).toNat = 1 := rfl
  rw [UInt32.toNat_add, h1c]
  exact Nat.mod_eq_of_lt (by omega)

/-- Helper: `regAt` and `regPut` agree with `Regs` / `regSet` when index `< 16`. -/
private theorem regAt_eq (regs : Regs) (i : UInt8) (hi : i.toNat < 16) :
    regAt regs i = regs ⟨i.toNat, hi⟩ := by
  unfold regAt; simp [hi]

private theorem regPut_eq (regs : Regs) (i : UInt8) (v : UInt64) (hi : i.toNat < 16) :
    regPut regs i v = regSet regs ⟨i.toNat, hi⟩ v := by
  unfold regPut; simp [hi]

private theorem regsEq_regSet {r1 r2 : Regs} (hr : RegsEq r1 r2) (idx : Fin 16) (v : UInt64) :
    RegsEq (regSet r1 idx v) (regSet r2 idx v) := by
  intro j
  unfold regSet
  by_cases h : j == idx
  · simp [h]
  · simp [h, hr j]

/-! ## 6. Read-Only Input Prefix Frame Invariance (`vm_run_ro_frame`) -/

/-- Single-step RO frame for `vm_step_spec`. -/
theorem vm_step_spec_ro_frame (P : Prog) (s s' : SpecState)
    (hstep : vm_step_spec P s = .inr s') :
    s'.ro_end = s.ro_end ∧ ∀ i : Nat, i < s.ro_end → s'.mem i = s.mem i := by
  unfold vm_step_spec at hstep
  cases hw : P[s.pc]? with
  | none => rw [hw] at hstep; cases hstep
  | some w =>
      rw [hw] at hstep
      dsimp only [vm_step_raw] at hstep
      cases hd : decodeInstr (RawInstr.ofWord32 w) with
      | none => rw [hd] at hstep; cases hstep
      | some ins =>
          rw [hd] at hstep
          dsimp only at hstep
          cases ins with
          | const _ _ _ _ | mov _ _ | add _ _ _ | sub _ _ _ | mul _ _ _
          | bitAnd _ _ _ | bitOr _ _ _ | bitXor _ _ _ | shl _ _ _ | shru _ _ _
          | eq _ _ _ | ltu _ _ _ | jz _ _ | jmp _ =>
              cases hstep; exact ⟨rfl, fun _ _ => rfl⟩
          | divu _ _ _ | modu _ _ _ =>
              dsimp only at hstep
              split at hstep
              · cases hstep
              · cases hstep; exact ⟨rfl, fun _ _ => rfl⟩
          | load8 _ _ _ | load32 _ _ _ | load64 _ _ _ =>
              dsimp only at hstep
              split at hstep
              · cases hstep
              · cases hstep; exact ⟨rfl, fun _ _ => rfl⟩
          | store8 dst a imm8 =>
              dsimp only at hstep
              split at hstep
              · cases hstep
              · split at hstep
                · cases hstep
                · rename_i _ hge
                  cases hstep
                  refine ⟨rfl, fun i hi => ?_⟩
                  exact writeLeNat_frame s.mem ((s.regs a).toNat + imm8.toNat) (s.regs dst).toNat 1 i
                    (Or.inl (by omega))
          | store32 dst a imm8 =>
              dsimp only at hstep
              split at hstep
              · cases hstep
              · split at hstep
                · cases hstep
                · rename_i _ hge
                  cases hstep
                  refine ⟨rfl, fun i hi => ?_⟩
                  exact writeLeNat_frame s.mem ((s.regs a).toNat + imm8.toNat) (s.regs dst).toNat 4 i
                    (Or.inl (by omega))
          | store64 dst a imm8 =>
              dsimp only at hstep
              split at hstep
              · cases hstep
              · split at hstep
                · cases hstep
                · rename_i _ hge
                  cases hstep
                  refine ⟨rfl, fun i hi => ?_⟩
                  exact writeLeNat_frame s.mem ((s.regs a).toNat + imm8.toNat) (s.regs dst).toNat 8 i
                    (Or.inl (by omega))
          | halt _ =>
              cases hstep

/-- Multi-step RO frame for `vm_exec_k`. -/
theorem vm_exec_k_ro_frame (P : Prog) (k : Nat) (s s' : SpecState)
    (hk : vm_exec_k P k s = .inr s') :
    s'.ro_end = s.ro_end ∧ ∀ i : Nat, i < s.ro_end → s'.mem i = s.mem i := by
  induction k generalizing s with
  | zero =>
      cases hk; exact ⟨rfl, fun _ _ => rfl⟩
  | succ m ih =>
      simp only [vm_exec_k] at hk
      cases hs : vm_step_spec P s with
      | inl r => rw [hs] at hk; cases hk
      | inr s1 =>
          rw [hs] at hk
          have ⟨hro1, hm1⟩ := vm_step_spec_ro_frame P s s1 hs
          have ⟨hro2, hm2⟩ := ih s1 hk
          refine ⟨by rw [hro2, hro1], fun i hi => ?_⟩
          rw [hm2 i (by rw [hro1]; exact hi), hm1 i hi]

/-- Full-run RO frame for `vm_exec_n_state`. -/
theorem vm_exec_n_state_ro_frame (P : Prog) (n : Nat) (s : SpecState) :
    ∀ i : Nat, i < s.ro_end → (vm_exec_n_state P n s).2.mem i = s.mem i := by
  induction n generalizing s with
  | zero => intro _ _; rfl
  | succ k ih =>
      simp only [vm_exec_n_state]
      cases hs : vm_step_spec P s with
      | inl r => intro _ _; rfl
      | inr s' =>
          have ⟨hro, hm⟩ := vm_step_spec_ro_frame P s s' hs
          intro i hi
          rw [ih s' i (by rw [hro]; exact hi), hm i hi]

/-- Read-only input prefix frame invariance (`vm_run_ro_frame`, Lock 1 §5.2):
    bytes at `i < s.ro_end` are NEVER modified by any execution of `vm_exec_n_state`. -/
theorem vm_run_ro_frame (P : Prog) (n : Nat) (s : SpecState) :
    ∀ i : Nat, i < s.ro_end → (vm_exec_n_state P n s).2.mem i = s.mem i :=
  vm_exec_n_state_ro_frame P n s

/-- Top-level RO input prefix frame invariance for `vm_run_spec_state`. -/
theorem vm_run_spec_ro_frame (P : Prog) (env : List UInt8) (fuel : UInt64) :
    ∀ i : Nat, i < env.length → (vm_run_spec_state P env fuel).2.mem i = initMem env i := by
  unfold vm_run_spec_state
  split
  · intro _ _; rfl
  · exact vm_exec_n_state_ro_frame P fuel.toNat (initSpecState env)

/-- Core body RO frame and Rule 2.4 high-water mark preservation for `vm_body_c_core`. -/
theorem vm_body_c_core_frame_and_mem_hi
    (ro_end : UInt32) (regs : Regs) (mem : Mem)
    (pc mem_hi : UInt32) (used : UInt64) (op dst a b : UInt8) :
    match vm_body_c_core ro_end regs mem pc mem_hi used op dst a b with
    | .inl res =>
        res.mem = mem ∧ res.mem_hi = mem_hi
    | .inr (_, mem', _, mem_hi') =>
        (∀ i : Nat, i < ro_end.toNat → mem' i = mem i) ∧
        mem_hi.toNat ≤ mem_hi'.toNat ∧
        (mem_hi.toNat ≤ VM_MEM_BYTES → mem_hi'.toNat ≤ VM_MEM_BYTES) ∧
        (MemZeroAbove mem mem_hi.toNat → MemZeroAbove mem' mem_hi'.toNat) := by
  unfold vm_body_c_core
  by_cases hop23 : op ≥ 23
  · simp only [hop23]; exact ⟨rfl, rfl⟩
  · simp only [hop23]
    by_cases hop0 : op == 0
    · simp only [hop0]
      by_cases h7 : (dst &&& 0x80) != 0
      · simp only [h7]; exact ⟨rfl, rfl⟩
      · simp only [h7]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
    · simp only [hop0]
      by_cases hop1 : op == 1
      · simp only [hop1]
        by_cases hbf : (dst >= 16 || a >= 16 || b != 0) = true
        · simp only [hbf]; exact ⟨rfl, rfl⟩
        · simp only [hbf]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
      · simp only [hop1]
        by_cases hop13 : op ≤ 13
        · simp only [hop13]
          by_cases hbf : (dst >= 16 || a >= 16 || b >= 16) = true
          · simp only [hbf]; exact ⟨rfl, rfl⟩
          · simp only [hbf]
            by_cases h2 : op == 2
            · simp only [h2]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
            · simp only [h2]
              by_cases h3 : op == 3
              · simp only [h3]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
              · simp only [h3]
                by_cases h4 : op == 4
                · simp only [h4]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
                · simp only [h4]
                  by_cases h5 : op == 5
                  · simp only [h5]
                    by_cases hz : regAt regs b == 0
                    · simp only [hz]; exact ⟨rfl, rfl⟩
                    · simp only [hz]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
                  · simp only [h5]
                    by_cases h6 : op == 6
                    · simp only [h6]
                      by_cases hz : regAt regs b == 0
                      · simp only [hz]; exact ⟨rfl, rfl⟩
                      · simp only [hz]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
                    · simp only [h6]
                      by_cases h7 : op == 7
                      · simp only [h7]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
                      · simp only [h7]
                        by_cases h8 : op == 8
                        · simp only [h8]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
                        · simp only [h8]
                          by_cases h9 : op == 9
                          · simp only [h9]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
                          · simp only [h9]
                            by_cases h10 : op == 10
                            · simp only [h10]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
                            · simp only [h10]
                              by_cases h11 : op == 11
                              · simp only [h11]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
                              · simp only [h11]
                                by_cases h12 : op == 12
                                · simp only [h12]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
                                · simp only [h12]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
        · simp only [hop13]
          by_cases hop19 : op ≤ 19
          · simp only [hop19]
            by_cases hbf : (dst >= 16 || a >= 16) = true
            · simp only [hbf]; exact ⟨rfl, rfl⟩
            · simp only [hbf]
              by_cases hoob : regAt regs a > (VM_MEM_BYTES_U32 - memOpWidth op - b.toUInt32).toUInt64
              · simp only [hoob]; exact ⟨rfl, rfl⟩
              · simp only [hoob]
                by_cases hro : (op >= 17 && (regAt regs a).toUInt32 + b.toUInt32 < ro_end) = true
                · simp only [hro]; exact ⟨rfl, rfl⟩
                · simp only [hro]
                  by_cases h14 : op == 14
                  · simp only [h14]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
                  · simp only [h14]
                    by_cases h15 : op == 15
                    · simp only [h15]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
                    · simp only [h15]
                      by_cases h16 : op == 16
                      · simp only [h16]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
                      · simp only [h16]
                        -- Stores: op is 17, 18, or 19
                        have hop_ge17 : op ≥ 17 := by
                          have hgt13 : ¬ (op.toNat ≤ 13) := hop13
                          have h14n : op.toNat ≠ 14 := fun h => h14 (beq_iff_eq.mpr
                            (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))
                          have h15n : op.toNat ≠ 15 := fun h => h15 (beq_iff_eq.mpr
                            (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))
                          have h16n : op.toNat ≠ 16 := fun h => h16 (beq_iff_eq.mpr
                            (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))
                          change 17 ≤ op.toNat
                          omega
                        let ea : UInt32 := (regAt regs a).toUInt32 + b.toUInt32
                        let w : UInt32 := memOpWidth op
                        have hea_ge_ro : ¬ (ea < ro_end) := by
                          intro hlt
                          apply hro
                          simp [ea, hop_ge17, hlt]
                        have hro_le_ea : ro_end.toNat ≤ ea.toNat := Nat.le_of_not_lt hea_ge_ro
                        have ⟨hea_nat, heaw_nat, heaw_le⟩ :=
                          c_ea_no_overflow (regAt regs a) (memOpWidth op) b (memOpWidth_le8 op) hoob
                        have hea_eq : ea.toNat = (regAt regs a).toNat + b.toNat := hea_nat
                        have heaw_nat' : (ea + w).toNat = (regAt regs a).toNat + b.toNat + w.toNat := heaw_nat
                        have heaw_le' : (regAt regs a).toNat + b.toNat + w.toNat ≤ VM_MEM_BYTES := heaw_le
                        have heaw_eq : (ea + w).toNat = ea.toNat + w.toNat := by omega
                        have hframe_mem : ∀ i : Nat, (i < ea.toNat ∨ (ea + w).toNat ≤ i) →
                            (if op == 17 then memSet mem ea.toNat (regAt regs dst).toUInt8
                             else if op == 18 then le_wr32 mem ea.toNat (regAt regs dst).toUInt32
                             else le_wr64 mem ea.toNat (regAt regs dst)) i = mem i := by
                          intro i hi
                          by_cases h17 : op == 17
                          · have hw1 : w = 1 := by simp [w, memOpWidth, h17]
                            rw [ite_eq_left h17]
                            unfold memSet
                            have heaw1 : (ea + w).toNat = ea.toNat + 1 := by
                              rw [heaw_eq, hw1]; rfl
                            have hne : (i == ea.toNat) = false := beq_false_of_ne (by omega)
                            rw [hne]; rfl
                          · rw [ite_eq_right h17]
                            by_cases h18 : op == 18
                            · have hw4 : w = 4 := by
                                have h14b : (op == 14) = false := Bool.eq_false_iff.mpr h14
                                simp [w, memOpWidth, h14b, h17, h18]
                              rw [ite_eq_left h18]
                              apply le_wr32_frame
                              have heaw4 : (ea + w).toNat = ea.toNat + 4 := by
                                rw [heaw_eq, hw4]; rfl
                              omega
                            · have hw8 : w = 8 := by
                                have h14b : (op == 14) = false := Bool.eq_false_iff.mpr h14
                                have h15b : (op == 15) = false := Bool.eq_false_iff.mpr h15
                                simp [w, memOpWidth, h14b, h15b, h17, h18]
                              rw [ite_eq_right h18]
                              apply le_wr64_frame
                              have heaw8 : (ea + w).toNat = ea.toNat + 8 := by
                                rw [heaw_eq, hw8]; rfl
                              omega
                        refine ⟨?_, ?_, ?_, ?_⟩
                        · intro i hi
                          exact hframe_mem i (Or.inl (by omega))
                        · change mem_hi.toNat ≤ (if ea + w > mem_hi then ea + w else mem_hi).toNat
                          by_cases hgt : ea + w > mem_hi
                          · rw [ite_eq_left hgt]
                            exact Nat.le_of_lt hgt
                          · rw [ite_eq_right hgt]
                            exact Nat.le_refl _
                        · intro hhi_le
                          change (if ea + w > mem_hi then ea + w else mem_hi).toNat ≤ VM_MEM_BYTES
                          by_cases hgt : ea + w > mem_hi
                          · rw [ite_eq_left hgt]; omega
                          · rw [ite_eq_right hgt]; exact hhi_le
                        · intro hza i hi_ge hi_lt
                          change (if ea + w > mem_hi then ea + w else mem_hi).toNat ≤ i at hi_ge
                          by_cases hgt : ea + w > mem_hi
                          · rw [ite_eq_left hgt] at hi_ge
                            rw [hframe_mem i (Or.inr hi_ge)]
                            have h1 : mem_hi.toNat < (ea + w).toNat := hgt
                            exact hza i (by omega) hi_lt
                          · rw [ite_eq_right hgt] at hi_ge
                            have hle_hi : (ea + w).toNat ≤ mem_hi.toNat := Nat.le_of_not_lt hgt
                            rw [hframe_mem i (Or.inr (Nat.le_trans hle_hi hi_ge))]
                            exact hza i hi_ge hi_lt
          · simp only [hop19]
            by_cases hop20 : op == 20
            · simp only [hop20]
              by_cases hbf : dst ≥ 16
              · simp only [hbf]; exact ⟨rfl, rfl⟩
              · simp only [hbf]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
            · simp only [hop20]
              by_cases hop21 : op == 21
              · simp only [hop21]
                by_cases hbf : (dst != 0) = true
                · simp only [hbf]; exact ⟨rfl, rfl⟩
                · simp only [hbf]; exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
              · simp only [hop21]
                by_cases hbf : (dst > 2 || a != 0 || b != 0) = true
                · simp only [hbf]; exact ⟨rfl, rfl⟩
                · simp only [hbf]; exact ⟨rfl, rfl⟩

/-- Body-step RO frame and Rule 2.4 high-water mark preservation for `vm_body_c`. -/
theorem vm_body_c_frame_and_mem_hi
    (code : Nat → UInt8) (ro_end : UInt32) (regs : Regs) (mem : Mem)
    (pc mem_hi : UInt32) (used : UInt64) :
    match vm_body_c code ro_end regs mem pc mem_hi used with
    | .inl res =>
        res.mem = mem ∧ res.mem_hi = mem_hi
    | .inr (_, mem', _, mem_hi') =>
        (∀ i : Nat, i < ro_end.toNat → mem' i = mem i) ∧
        mem_hi.toNat ≤ mem_hi'.toNat ∧
        (mem_hi.toNat ≤ VM_MEM_BYTES → mem_hi'.toNat ≤ VM_MEM_BYTES) ∧
        (MemZeroAbove mem mem_hi.toNat → MemZeroAbove mem' mem_hi'.toNat) :=
  vm_body_c_core_frame_and_mem_hi ro_end regs mem pc mem_hi used
    (code (4 * pc).toNat) (code (4 * pc + 1).toNat)
    (code (4 * pc + 2).toNat) (code (4 * pc + 3).toNat)

/-- Loop-level RO frame and Rule 2.4 high-water mark preservation for `vm_loop_c`. -/
theorem vm_loop_c_frame_and_mem_hi
    (code : Nat → UInt8) (n_instrs ro_end : UInt32)
    (rem : Nat) (regs : Regs) (mem : Mem) (pc mem_hi : UInt32) (fl used : UInt64) :
    let res := vm_loop_c code n_instrs ro_end rem regs mem pc mem_hi fl used
    (∀ i : Nat, i < ro_end.toNat → res.mem i = mem i) ∧
    mem_hi.toNat ≤ res.mem_hi.toNat ∧
    (mem_hi.toNat ≤ VM_MEM_BYTES → res.mem_hi.toNat ≤ VM_MEM_BYTES) ∧
    (MemZeroAbove mem mem_hi.toNat → MemZeroAbove res.mem res.mem_hi.toNat) := by
  induction rem generalizing regs mem pc mem_hi fl used with
  | zero =>
      exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
  | succ k ih =>
      simp only [vm_loop_c]
      split
      · exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
      · split
        · exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
        · have hbody := vm_body_c_frame_and_mem_hi code ro_end regs mem pc mem_hi (used + 1)
          cases hb : vm_body_c code ro_end regs mem pc mem_hi (used + 1) with
          | inl res =>
              rw [hb] at hbody
              obtain ⟨hmem, hhi⟩ := hbody
              rw [hmem, hhi]
              exact ⟨fun _ _ => rfl, Nat.le_refl _, id, id⟩
          | inr st =>
              rcases st with ⟨regs', mem', pc', mem_hi'⟩
              rw [hb] at hbody
              obtain ⟨hro1, hmono1, hcap1, hza1⟩ := hbody
              have hrec := ih regs' mem' pc' mem_hi' (fl - 1) (used + 1)
              obtain ⟨hro2, hmono2, hcap2, hza2⟩ := hrec
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro i hi
                rw [hro2 i hi, hro1 i hi]
              · exact Nat.le_trans hmono1 hmono2
              · intro hcap; exact hcap2 (hcap1 hcap)
              · intro hza; exact hza2 (hza1 hza)

/-- Top-level read-only input prefix frame invariance for `vm_run_c` (`vm_run_c_ro_frame`). -/
theorem vm_run_c_ro_frame (code : Nat → UInt8) (n_instrs : UInt32) (mem : Mem)
    (ro_end : UInt32) (fuel : UInt64) (mem_hi : UInt32) :
    ∀ i : Nat, i < ro_end.toNat →
      (vm_run_c code n_instrs mem ro_end fuel mem_hi).mem i = mem i := by
  unfold vm_run_c
  split
  · intro _ _; rfl
  · exact (vm_loop_c_frame_and_mem_hi code n_instrs ro_end fuel.toNat zeroRegs mem 0 mem_hi fuel 0).1

/-- Rule 2.4 high-water mark invariant for `vm_run_c`. -/
theorem vm_run_c_mem_hi_invariant (code : Nat → UInt8) (n_instrs : UInt32) (mem : Mem)
    (ro_end : UInt32) (fuel : UInt64) (mem_hi : UInt32)
    (hcap : mem_hi.toNat ≤ VM_MEM_BYTES)
    (hza : MemZeroAbove mem mem_hi.toNat) :
    let res := vm_run_c code n_instrs mem ro_end fuel mem_hi
    mem_hi.toNat ≤ res.mem_hi.toNat ∧
    res.mem_hi.toNat ≤ VM_MEM_BYTES ∧
    MemZeroAbove res.mem res.mem_hi.toNat := by
  unfold vm_run_c
  split
  · exact ⟨Nat.le_refl _, hcap, hza⟩
  · have h := vm_loop_c_frame_and_mem_hi code n_instrs ro_end fuel.toNat zeroRegs mem 0 mem_hi fuel 0
    exact ⟨h.2.1, h.2.2.1 hcap, h.2.2.2 hza⟩

/-- Rule 2.4 memory reset exactness: clearing `[0..mem_hi)` on a buffer satisfying
    `MemZeroAbove mem mem_hi` yields an all-zero 8 MiB buffer, and packing `env` into it
    agrees with `initMem env` on all `[0..VM_MEM_BYTES)` with fresh `mem_hi' = env.length`. -/
theorem vm_reset_exact (mem : Mem) (mem_hi : Nat) (env : List UInt8)
    (hza : MemZeroAbove mem mem_hi)
    (_henv : env.length ≤ MAX_CHK_ENV) :
    let cleared := memZeroPrefix mem mem_hi
    let packed := packMemBuf cleared env
    MemEq cleared zeroMem ∧
    MemEq packed (initMem env) ∧
    MemZeroAbove packed env.length := by
  have hcl : MemEq (memZeroPrefix mem mem_hi) zeroMem := by
    intro i hi
    unfold memZeroPrefix zeroMem
    by_cases hlt : i < mem_hi
    · simp [hlt]
    · simp [hlt]
      exact hza i (Nat.le_of_not_lt hlt) hi
  refine ⟨hcl, ?_, ?_⟩
  · intro i hi
    unfold packMemBuf initMem
    by_cases hlt : i < env.length
    · simp [hlt, List.getD]
    · simp [hlt, List.getD]
      exact hcl i hi
  · intro i hge hi
    unfold packMemBuf
    have hnot : ¬ (i < env.length) := Nat.not_lt.mpr hge
    simp [hnot]
    exact hcl i hi

/-! ## 7. Exact `VmOut` Fuel Accounting and Trap-Code Invariants -/

private theorem mkRet_trap_invariants (trap pc : UInt32) (used : UInt64) (mem : Mem) (mem_hi : UInt32)
    (ht : trap ≠ TRAP_NONE_U32) :
    let res := mkRet VM_TRAP_U32 trap pc used mem mem_hi
    res.ret = res.out.status ∧
    res.out.pad = 0 ∧
    res.out.fuel_used = used ∧
    res.out.status ≠ VM_OOF_U32 ∧
    (res.out.status = VM_TRAP_U32 ↔ res.out.trap ≠ TRAP_NONE_U32) := by
  dsimp only [mkRet, vm_ret]
  exact ⟨rfl, rfl, rfl, by decide, ⟨fun _ => ht, fun _ => rfl⟩⟩

theorem vm_body_c_core_out_invariants
    (ro_end : UInt32) (regs : Regs) (mem : Mem)
    (pc mem_hi : UInt32) (used : UInt64) (op dst a b : UInt8) :
    match vm_body_c_core ro_end regs mem pc mem_hi used op dst a b with
    | .inl res =>
        res.ret = res.out.status ∧
        res.out.pad = 0 ∧
        res.out.fuel_used = used ∧
        res.out.status ≠ VM_OOF_U32 ∧
        (res.out.status = VM_TRAP_U32 ↔ res.out.trap ≠ TRAP_NONE_U32)
    | .inr _ => True := by
  unfold vm_body_c_core
  by_cases hop23 : op ≥ 23
  · simp only [hop23]; exact mkRet_trap_invariants _ _ _ _ _ (by decide)
  · simp only [hop23]
    by_cases hop0 : op == 0
    · simp only [hop0]
      by_cases h7 : (dst &&& 0x80) != 0
      · simp only [h7]; exact mkRet_trap_invariants _ _ _ _ _ (by decide)
      · simp only [h7]; exact trivial
    · simp only [hop0]
      by_cases hop1 : op == 1
      · simp only [hop1]
        by_cases hbf : (dst >= 16 || a >= 16 || b != 0) = true
        · simp only [hbf]; exact mkRet_trap_invariants _ _ _ _ _ (by decide)
        · simp only [hbf]; exact trivial
      · simp only [hop1]
        by_cases hop13 : op ≤ 13
        · simp only [hop13]
          by_cases hbf : (dst >= 16 || a >= 16 || b >= 16) = true
          · simp only [hbf]; exact mkRet_trap_invariants _ _ _ _ _ (by decide)
          · simp only [hbf]
            by_cases h2 : op == 2
            · simp only [h2]; exact trivial
            · simp only [h2]
              by_cases h3 : op == 3
              · simp only [h3]; exact trivial
              · simp only [h3]
                by_cases h4 : op == 4
                · simp only [h4]; exact trivial
                · simp only [h4]
                  by_cases h5 : op == 5
                  · simp only [h5]
                    by_cases hz : regAt regs b == 0
                    · simp only [hz]; exact mkRet_trap_invariants _ _ _ _ _ (by decide)
                    · simp only [hz]; exact trivial
                  · simp only [h5]
                    by_cases h6 : op == 6
                    · simp only [h6]
                      by_cases hz : regAt regs b == 0
                      · simp only [hz]; exact mkRet_trap_invariants _ _ _ _ _ (by decide)
                      · simp only [hz]; exact trivial
                    · simp only [h6]
                      by_cases h7 : op == 7
                      · simp only [h7]; exact trivial
                      · simp only [h7]
                        by_cases h8 : op == 8
                        · simp only [h8]; exact trivial
                        · simp only [h8]
                          by_cases h9 : op == 9
                          · simp only [h9]; exact trivial
                          · simp only [h9]
                            by_cases h10 : op == 10
                            · simp only [h10]; exact trivial
                            · simp only [h10]
                              by_cases h11 : op == 11
                              · simp only [h11]; exact trivial
                              · simp only [h11]
                                by_cases h12 : op == 12
                                · simp only [h12]; exact trivial
                                · simp only [h12]; exact trivial
        · simp only [hop13]
          by_cases hop19 : op ≤ 19
          · simp only [hop19]
            by_cases hbf : (dst >= 16 || a >= 16) = true
            · simp only [hbf]; exact mkRet_trap_invariants _ _ _ _ _ (by decide)
            · simp only [hbf]
              by_cases hoob : regAt regs a > (VM_MEM_BYTES_U32 - memOpWidth op - b.toUInt32).toUInt64
              · simp only [hoob]; exact mkRet_trap_invariants _ _ _ _ _ (by decide)
              · simp only [hoob]
                by_cases hro : (op >= 17 && (regAt regs a).toUInt32 + b.toUInt32 < ro_end) = true
                · simp only [hro]; exact mkRet_trap_invariants _ _ _ _ _ (by decide)
                · simp only [hro]
                  by_cases h14 : op == 14
                  · simp only [h14]; exact trivial
                  · simp only [h14]
                    by_cases h15 : op == 15
                    · simp only [h15]; exact trivial
                    · simp only [h15]
                      by_cases h16 : op == 16
                      · simp only [h16]; exact trivial
                      · simp only [h16]; exact trivial
          · simp only [hop19]
            by_cases hop20 : op == 20
            · simp only [hop20]
              by_cases hbf : dst ≥ 16
              · simp only [hbf]; exact mkRet_trap_invariants _ _ _ _ _ (by decide)
              · simp only [hbf]; exact trivial
            · simp only [hop20]
              by_cases hop21 : op == 21
              · simp only [hop21]
                by_cases hbf : (dst != 0) = true
                · simp only [hbf]; exact mkRet_trap_invariants _ _ _ _ _ (by decide)
                · simp only [hbf]; exact trivial
              · simp only [hop21]
                by_cases hbf : (dst > 2 || a != 0 || b != 0) = true
                · simp only [hbf]; exact mkRet_trap_invariants _ _ _ _ _ (by decide)
                · simp only [hbf, mkRet, vm_ret]
                  have hle2 : dst.toNat ≤ 2 := by
                    have : ¬ (dst > 2) := fun h => hbf (by simp [h])
                    exact Nat.le_of_not_lt this
                  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
                  · intro hoof
                    have h4 : dst.toUInt32.toNat = VM_OOF_U32.toNat := congrArg UInt32.toNat hoof
                    rw [UInt8.toNat_toUInt32] at h4
                    change dst.toNat = 4 at h4
                    omega
                  · constructor
                    · intro hst
                      exfalso
                      have h3 : dst.toUInt32.toNat = VM_TRAP_U32.toNat := congrArg UInt32.toNat hst
                      rw [UInt8.toNat_toUInt32] at h3
                      change dst.toNat = 3 at h3
                      omega
                    · intro hne; exact absurd rfl hne

theorem vm_body_c_out_invariants
    (code : Nat → UInt8) (ro_end : UInt32) (regs : Regs) (mem : Mem)
    (pc mem_hi : UInt32) (used : UInt64) :
    match vm_body_c code ro_end regs mem pc mem_hi used with
    | .inl res =>
        res.ret = res.out.status ∧
        res.out.pad = 0 ∧
        res.out.fuel_used = used ∧
        res.out.status ≠ VM_OOF_U32 ∧
        (res.out.status = VM_TRAP_U32 ↔ res.out.trap ≠ TRAP_NONE_U32)
    | .inr _ => True :=
  vm_body_c_core_out_invariants ro_end regs mem pc mem_hi used
    (code (4 * pc).toNat) (code (4 * pc + 1).toNat)
    (code (4 * pc + 2).toNat) (code (4 * pc + 3).toNat)

theorem vm_loop_c_out_invariants
    (code : Nat → UInt8) (n_instrs ro_end : UInt32)
    (rem : Nat) (regs : Regs) (mem : Mem) (pc mem_hi : UInt32) (fl used fuel : UInt64)
    (hrem : fl.toNat = rem)
    (hsum : fl.toNat + used.toNat = fuel.toNat) :
    let res := vm_loop_c code n_instrs ro_end rem regs mem pc mem_hi fl used
    res.ret = res.out.status ∧
    res.out.pad = 0 ∧
    res.out.fuel_used.toNat ≤ fuel.toNat ∧
    (res.out.status = VM_OOF_U32 → res.out.fuel_used = fuel) ∧
    (res.out.status = VM_TRAP_U32 ↔ res.out.trap ≠ TRAP_NONE_U32) := by
  induction rem generalizing regs mem pc mem_hi fl used with
  | zero =>
      simp only [vm_loop_c, mkRet, vm_ret, VM_OOF_U32, VM_TRAP_U32, TRAP_NONE_U32]
      have hused_eq : used = fuel := by
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change used.toNat = fuel.toNat; omega
      exact ⟨trivial, trivial, by omega, fun _ => hused_eq, by decide⟩
  | succ k ih =>
      simp only [vm_loop_c]
      have hfl_ne : fl ≠ 0 := by
        intro h; rw [h] at hrem; exact Nat.noConfusion hrem
      have hfl_beq : (fl == 0) = false := beq_false_of_ne hfl_ne
      simp only [hfl_beq, Bool.false_eq_true, ite_false]
      split
      · simp only [mkRet, vm_ret, VM_OOF_U32, VM_TRAP_U32, TRAP_NONE_U32, TRAP_PC_U32]
        exact ⟨trivial, trivial, by omega, fun h => absurd h (by decide), by decide⟩
      · have hfuel_lt : fuel.toNat < 2 ^ 64 := fuel.toBitVec.isLt
        have hfl_sub : (fl - 1).toNat = k := by
          rw [UInt64.toNat_sub]; have : (1 : UInt64).toNat = 1 := rfl; rw [this, hrem]; omega
        have hused_add : (used + 1).toNat = used.toNat + 1 := by
          rw [UInt64.toNat_add]; have : (1 : UInt64).toNat = 1 := rfl; rw [this]; omega
        have hbody := vm_body_c_out_invariants code ro_end regs mem pc mem_hi (used + 1)
        cases hb : vm_body_c code ro_end regs mem pc mem_hi (used + 1) with
        | inl res =>
            rw [hb] at hbody
            obtain ⟨hret, hpad, hfused, hnooof, htrap⟩ := hbody
            exact ⟨hret, hpad, by rw [hfused, hused_add]; omega, fun h => absurd h hnooof, htrap⟩
        | inr st =>
            rcases st with ⟨regs', mem', pc', mem_hi'⟩
            exact ih regs' mem' pc' mem_hi' (fl - 1) (used + 1) hfl_sub (by omega)

/-- Top-level `VmOut` invariants for `vm_run_c`. -/
theorem vm_run_c_out_invariants (code : Nat → UInt8) (n_instrs : UInt32) (mem : Mem)
    (ro_end : UInt32) (fuel : UInt64) (mem_hi : UInt32) :
    let res := vm_run_c code n_instrs mem ro_end fuel mem_hi
    res.ret = res.out.status ∧
    res.out.pad = 0 ∧
    res.out.fuel_used.toNat ≤ fuel.toNat ∧
    (res.out.status = VM_OOF_U32 → res.out.fuel_used = fuel) ∧
    (res.out.status = VM_TRAP_U32 ↔ res.out.trap ≠ TRAP_NONE_U32) := by
  unfold vm_run_c
  split
  · simp only [mkRet, vm_ret, VM_OOF_U32, VM_TRAP_U32, TRAP_NONE_U32, TRAP_MEM_OOB_U32]
    exact ⟨trivial, trivial, Nat.zero_le _, fun h => absurd h (by decide), by decide⟩
  · exact vm_loop_c_out_invariants code n_instrs ro_end fuel.toNat zeroRegs mem 0 mem_hi fuel 0 fuel
      rfl (by simp)

/-! ## 8. Exact Refinement Theorem (`vm_run_c` Refines `vm_run_spec`) -/

/-- Single-step lockstep simulation predicate between C body and spec step. -/
private def StepRefines (ro_end : UInt32)
    (cRes : Sum VmCResult (Regs × Mem × UInt32 × UInt32))
    (sRes : Sum VmStatus SpecState) : Prop :=
  match cRes, sRes with
  | .inl res_c, .inl st_s =>
      res_c.out.status = st_s.toUInt32
  | .inr (regs_c', mem_c', pc_c', _), .inr s' =>
      pc_c'.toNat = s'.pc ∧
      ro_end.toNat = s'.ro_end ∧
      RegsEq s'.regs regs_c' ∧
      MemEq s'.mem mem_c'
  | _, _ => False

private theorem not_bad3_regs {dst a b : UInt8}
    (hbad : ¬ (dst >= 16 || a >= 16 || b >= 16) = true) :
    dst.toNat < 16 ∧ a.toNat < 16 ∧ b.toNat < 16 :=
  ⟨Nat.lt_of_not_le (fun (h : dst ≥ 16) => hbad (by simp [h])),
   Nat.lt_of_not_le (fun (h : a ≥ 16) => hbad (by simp [h])),
   Nat.lt_of_not_le (fun (h : b ≥ 16) => hbad (by simp [h]))⟩

private theorem not_bad2_regs {dst a : UInt8}
    (hbad : ¬ (dst >= 16 || a >= 16) = true) :
    dst.toNat < 16 ∧ a.toNat < 16 :=
  ⟨Nat.lt_of_not_le (fun (h : dst ≥ 16) => hbad (by simp [h])),
   Nat.lt_of_not_le (fun (h : a ≥ 16) => hbad (by simp [h]))⟩

private theorem sh_mask_eq (v : UInt64) :
    (v &&& 63) = UInt64.ofNat v.toNat % 64 := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp [nat_and_63]

private theorem c_imm16_eq_u16 (a b : UInt8) :
    (a.toUInt32 ||| (b.toUInt32 <<< 8)).toNat =
      (UInt16.ofNat (a.toNat + 256 * b.toNat)).toNat := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  rw [c_imm16_toNat, UInt16.toNat_ofNat']
  exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem refines_core_ge23 (ro_end : UInt32) (regs_c : Regs) (mem_c : Mem)
    (pc_c mem_hi : UInt32) (used : UInt64) (s : SpecState) (op dst a b : UInt8)
    (hge : op ≥ 23) :
    StepRefines ro_end
      (vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used op dst a b)
      (vm_step_raw s ⟨op, dst, a, b⟩) := by
  have hk : op.toNat = (op.toNat - 23) + 23 := (Nat.sub_add_cancel hge).symm
  have hdec : decodeInstr ⟨op, dst, a, b⟩ = none := by
    unfold decodeInstr; dsimp only; rw [hk]; rfl
  unfold StepRefines vm_body_c_core vm_step_raw
  rw [ite_eq_left hge, hdec]
  rfl

private theorem refines_core_op0 (ro_end : UInt32) (regs_c : Regs) (mem_c : Mem)
    (pc_c mem_hi : UInt32) (used : UInt64) (s : SpecState) (dst a b : UInt8)
    (hpc_succ : (pc_c + 1).toNat = s.pc + 1) (hro_eq : ro_end.toNat = s.ro_end)
    (hregs : RegsEq s.regs regs_c) (hmem : MemEq s.mem mem_c) :
    StepRefines ro_end
      (vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used 0 dst a b)
      (vm_step_raw s ⟨0, dst, a, b⟩) := by
  have hdst_lt : dst.toNat < 256 := dst.toBitVec.isLt
  have hcore : vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used 0 dst a b =
      let imm16 : UInt32 := a.toUInt32 ||| (b.toUInt32 <<< 8)
      let reg : UInt8 := dst &&& 15
      let sh : UInt32 := ((dst >>> 4) &&& 3).toUInt32 * 16
      let v : UInt64 := imm16.toUInt64 <<< sh.toUInt64
      if (dst &&& 0x80) != 0 then
        .inl (mkRet VM_TRAP_U32 TRAP_BAD_FIELD_U32 pc_c used mem_c mem_hi)
      else
        let newVal :=
          if (dst &&& 0x40) != 0 then
            ((regAt regs_c reg) &&& ~~~((0xFFFF : UInt64) <<< sh.toUInt64)) ||| v
          else
            v
        .inr (regPut regs_c reg newVal, mem_c, pc_c + 1, mem_hi) := rfl
  rw [hcore]; dsimp only
  by_cases hbit7 : (dst &&& 0x80) != 0
  · have hge128 : dst.toNat ≥ 128 := by
      have hne : (dst &&& 0x80) ≠ 0 := by simpa using hbit7
      match Nat.lt_or_ge dst.toNat 128 with
      | Or.inr h => exact h
      | Or.inl hlt =>
        exfalso; apply hne
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (dst &&& 0x80).toNat = (0 : UInt8).toNat
        rw [UInt8.toNat_and]
        apply Nat.eq_of_testBit_eq
        intro k; rw [Nat.testBit_and]
        by_cases hk : k = 7
        · subst hk; rw [nat_testBit_eq_false_of_lt hlt]; rfl
        · have h128_k : (0x80 : UInt8).toNat.testBit k = false := by
            change (128 : Nat).testBit k = false
            have : k < 7 ∨ k > 7 := by omega
            rcases this with hlt7 | hgt7
            · match k, hlt7 with
              | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
            · exact nat_testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 128 < 2 ^ 8)
                (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [h128_k, Bool.and_false]
          exact (Nat.zero_testBit k).symm
    have hdec : decodeInstr ⟨0, dst, a, b⟩ = none := by
      unfold decodeInstr; simp [hge128]
    rw [ite_eq_left hbit7]; unfold StepRefines vm_step_raw; rw [hdec]; rfl
  · have hbit7_zero : (dst &&& 0x80) = 0 := by simpa using hbit7
    have hlt128 : ¬ (dst.toNat ≥ 128) := by
      intro hge
      have htb : (dst &&& 0x80).toNat.testBit 7 = true := by
        rw [UInt8.toNat_and, Nat.testBit_and]
        have h1 : (0x80 : UInt8).toNat.testBit 7 = true := rfl
        rw [h1, Bool.and_true]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : dst.toNat / 2 ^ 7 = 1 := by omega
        rw [hdiv]; rfl
      rw [hbit7_zero] at htb
      exact absurd htb (by decide)
    have hdec : decodeInstr ⟨0, dst, a, b⟩ =
        some (.const ⟨dst.toNat % 16, Nat.mod_lt _ (by decide)⟩
                     ⟨(dst.toNat / 16) % 4, Nat.mod_lt _ (by decide)⟩
                     ((dst.toNat / 64) % 2 == 1)
                     (UInt16.ofNat (a.toNat + 256 * b.toNat))) := by
      unfold decodeInstr; simp [hlt128]
    rw [ite_eq_right hbit7]; unfold StepRefines vm_step_raw; rw [hdec]; dsimp only
    have hreg_lt : (dst &&& 15).toNat < 16 := by
      rw [UInt8.toNat_and, show (15 : UInt8).toNat = 15 from rfl, nat_and_15]
      exact Nat.mod_lt _ (by decide)
    have hreg_fin : (⟨(dst &&& 15).toNat, hreg_lt⟩ : Fin 16) =
        ⟨dst.toNat % 16, Nat.mod_lt _ (by decide)⟩ := by
      apply Fin.ext; dsimp only
      rw [UInt8.toNat_and, show (15 : UInt8).toNat = 15 from rfl, nat_and_15]
    rw [regAt_eq regs_c (dst &&& 15) hreg_lt, regPut_eq regs_c (dst &&& 15) _ hreg_lt, hreg_fin]
    rw [← hregs ⟨dst.toNat % 16, Nat.mod_lt _ (by decide)⟩]
    have hconst := c_const_eq_spec (s.regs ⟨dst.toNat % 16, Nat.mod_lt _ (by decide)⟩) dst a b
    dsimp only at hconst
    rw [hconst]
    exact ⟨hpc_succ, hro_eq, regsEq_regSet hregs _ _, hmem⟩

private theorem refines_core_op1 (ro_end : UInt32) (regs_c : Regs) (mem_c : Mem)
    (pc_c mem_hi : UInt32) (used : UInt64) (s : SpecState) (dst a b : UInt8)
    (hpc_succ : (pc_c + 1).toNat = s.pc + 1) (hro_eq : ro_end.toNat = s.ro_end)
    (hregs : RegsEq s.regs regs_c) (hmem : MemEq s.mem mem_c) :
    StepRefines ro_end
      (vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used 1 dst a b)
      (vm_step_raw s ⟨1, dst, a, b⟩) := by
  have hcore : vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used 1 dst a b =
      if dst >= 16 || a >= 16 || b != 0 then
        .inl (mkRet VM_TRAP_U32 TRAP_BAD_FIELD_U32 pc_c used mem_c mem_hi)
      else
        .inr (regPut regs_c dst (regAt regs_c a), mem_c, pc_c + 1, mem_hi) := rfl
  rw [hcore]
  by_cases hbad : (dst >= 16 || a >= 16 || b != 0) = true
  · have hdec : decodeInstr ⟨1, dst, a, b⟩ = none := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hbad
      unfold decodeInstr
      rcases hbad with (h1 | h2) | h3
      · have : ¬ dst.toNat < 16 := Nat.not_lt.mpr h1; simp [this]
      · have : ¬ a.toNat < 16 := Nat.not_lt.mpr h2; simp [this]
      · have : b.toNat ≠ 0 := fun h => h3 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
        simp [this]
    rw [ite_eq_left hbad]; unfold StepRefines vm_step_raw; rw [hdec]; rfl
  · have hd : dst.toNat < 16 := Nat.lt_of_not_le (fun (h : dst ≥ 16) => hbad (by simp [h]))
    have ha : a.toNat < 16 := Nat.lt_of_not_le (fun (h : a ≥ 16) => hbad (by simp [h]))
    have hb0 : b.toNat = 0 := by
      have hb_eq : b = 0 := if h : b = 0 then h else absurd (by simp [h]) hbad
      rw [hb_eq]; rfl
    have hdec : decodeInstr ⟨1, dst, a, b⟩ = some (.mov ⟨dst.toNat, hd⟩ ⟨a.toNat, ha⟩) := by
      unfold decodeInstr; simp [hd, ha, hb0]
    rw [ite_eq_right hbad]; unfold StepRefines vm_step_raw; rw [hdec]; dsimp only
    rw [regAt_eq regs_c a ha, regPut_eq regs_c dst _ hd, ← hregs ⟨a.toNat, ha⟩]
    exact ⟨hpc_succ, hro_eq, regsEq_regSet hregs _ _, hmem⟩

private theorem refines_core_alu_binop
    (ro_end : UInt32) (regs_c : Regs) (mem_c : Mem) (pc_c mem_hi : UInt32) (used : UInt64)
    (s : SpecState) (op dst a b : UInt8) (fc fs : UInt64 → UInt64 → UInt64)
    (hcore : vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used op dst a b =
      if dst >= 16 || a >= 16 || b >= 16 then
        .inl (mkRet VM_TRAP_U32 TRAP_BAD_FIELD_U32 pc_c used mem_c mem_hi)
      else
        .inr (regPut regs_c dst (fc (regAt regs_c a) (regAt regs_c b)), mem_c, pc_c + 1, mem_hi))
    (hspec_bad : (dst >= 16 || a >= 16 || b >= 16) = true → decodeInstr ⟨op, dst, a, b⟩ = none)
    (hspec_ok : ∀ (hd : dst.toNat < 16) (ha : a.toNat < 16) (hb : b.toNat < 16),
      vm_step_raw s ⟨op, dst, a, b⟩ =
        .inr { s with regs := regSet s.regs ⟨dst.toNat, hd⟩
                        (fs (s.regs ⟨a.toNat, ha⟩) (s.regs ⟨b.toNat, hb⟩)),
                      pc := s.pc + 1 })
    (hf : ∀ x y, fc x y = fs x y)
    (hpc_succ : (pc_c + 1).toNat = s.pc + 1) (hro_eq : ro_end.toNat = s.ro_end)
    (hregs : RegsEq s.regs regs_c) (hmem : MemEq s.mem mem_c) :
    StepRefines ro_end
      (vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used op dst a b)
      (vm_step_raw s ⟨op, dst, a, b⟩) := by
  rw [hcore]
  by_cases hbad : (dst >= 16 || a >= 16 || b >= 16) = true
  · rw [ite_eq_left hbad]; unfold StepRefines vm_step_raw; rw [hspec_bad hbad]; rfl
  · have ⟨hd, ha, hb⟩ := not_bad3_regs hbad
    rw [ite_eq_right hbad, hspec_ok hd ha hb]; unfold StepRefines; dsimp only
    rw [regAt_eq regs_c a ha, regAt_eq regs_c b hb, regPut_eq regs_c dst _ hd,
        ← hregs ⟨a.toNat, ha⟩, ← hregs ⟨b.toNat, hb⟩, hf]
    exact ⟨hpc_succ, hro_eq, regsEq_regSet hregs _ _, hmem⟩

private theorem refines_core_alu_divmod
    (ro_end : UInt32) (regs_c : Regs) (mem_c : Mem) (pc_c mem_hi : UInt32) (used : UInt64)
    (s : SpecState) (op dst a b : UInt8) (f : UInt64 → UInt64 → UInt64)
    (hcore : vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used op dst a b =
      if dst >= 16 || a >= 16 || b >= 16 then
        .inl (mkRet VM_TRAP_U32 TRAP_BAD_FIELD_U32 pc_c used mem_c mem_hi)
      else if regAt regs_c b == 0 then
        .inl (mkRet VM_TRAP_U32 TRAP_DIV_ZERO_U32 pc_c used mem_c mem_hi)
      else
        .inr (regPut regs_c dst (f (regAt regs_c a) (regAt regs_c b)), mem_c, pc_c + 1, mem_hi))
    (hspec_bad : (dst >= 16 || a >= 16 || b >= 16) = true → decodeInstr ⟨op, dst, a, b⟩ = none)
    (hspec_ok : ∀ (hd : dst.toNat < 16) (ha : a.toNat < 16) (hb : b.toNat < 16),
      vm_step_raw s ⟨op, dst, a, b⟩ =
        if s.regs ⟨b.toNat, hb⟩ == 0 then .inl .trap
        else .inr { s with regs := regSet s.regs ⟨dst.toNat, hd⟩
                             (f (s.regs ⟨a.toNat, ha⟩) (s.regs ⟨b.toNat, hb⟩)),
                           pc := s.pc + 1 })
    (hpc_succ : (pc_c + 1).toNat = s.pc + 1) (hro_eq : ro_end.toNat = s.ro_end)
    (hregs : RegsEq s.regs regs_c) (hmem : MemEq s.mem mem_c) :
    StepRefines ro_end
      (vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used op dst a b)
      (vm_step_raw s ⟨op, dst, a, b⟩) := by
  rw [hcore]
  by_cases hbad : (dst >= 16 || a >= 16 || b >= 16) = true
  · rw [ite_eq_left hbad]; unfold StepRefines vm_step_raw; rw [hspec_bad hbad]; rfl
  · have ⟨hd, ha, hb⟩ := not_bad3_regs hbad
    rw [ite_eq_right hbad, hspec_ok hd ha hb]
    rw [regAt_eq regs_c a ha, regAt_eq regs_c b hb, ← hregs ⟨a.toNat, ha⟩, ← hregs ⟨b.toNat, hb⟩]
    by_cases hz : (s.regs ⟨b.toNat, hb⟩ == 0) = true
    · rw [ite_eq_left hz, ite_eq_left hz]; rfl
    · rw [ite_eq_right hz, ite_eq_right hz]; unfold StepRefines; dsimp only
      rw [regPut_eq regs_c dst _ hd]
      exact ⟨hpc_succ, hro_eq, regsEq_regSet hregs _ _, hmem⟩

private theorem decodeInstr_bad3_of (op dst a b : UInt8)
    (hbad : (dst >= 16 || a >= 16 || b >= 16) = true)
    (h_op : op.toNat = 2 ∨ op.toNat = 3 ∨ op.toNat = 4 ∨ op.toNat = 5 ∨ op.toNat = 6 ∨
            op.toNat = 7 ∨ op.toNat = 8 ∨ op.toNat = 9 ∨ op.toNat = 10 ∨ op.toNat = 11 ∨
            op.toNat = 12 ∨ op.toNat = 13) :
    decodeInstr ⟨op, dst, a, b⟩ = none := by
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
  rcases h_op with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    unfold decodeInstr; rw [h]
    rcases hbad with (h1 | h2) | h3
    · have : ¬ dst.toNat < 16 := Nat.not_lt.mpr h1; simp [this]
    · have : ¬ a.toNat < 16 := Nat.not_lt.mpr h2; simp [this]
    · have : ¬ b.toNat < 16 := Nat.not_lt.mpr h3; simp [this]

private theorem decodeInstr_bad2_of (op dst a b : UInt8)
    (hbad : (dst >= 16 || a >= 16) = true)
    (h_op : op.toNat = 14 ∨ op.toNat = 15 ∨ op.toNat = 16 ∨
            op.toNat = 17 ∨ op.toNat = 18 ∨ op.toNat = 19) :
    decodeInstr ⟨op, dst, a, b⟩ = none := by
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
  rcases h_op with h | h | h | h | h | h
  all_goals
    unfold decodeInstr; rw [h]
    rcases hbad with h1 | h2
    · have : ¬ dst.toNat < 16 := Nat.not_lt.mpr h1; simp [this]
    · have : ¬ a.toNat < 16 := Nat.not_lt.mpr h2; simp [this]

private theorem vm_body_c_core_mem_unfold
    (ro_end : UInt32) (regs : Regs) (mem : Mem) (pc mem_hi : UInt32) (used : UInt64)
    (op dst a b : UInt8) (hlo : ¬ op ≤ 13) (hhi : op ≤ 19) :
    vm_body_c_core ro_end regs mem pc mem_hi used op dst a b =
      let w : UInt32 := memOpWidth op
      if dst >= 16 || a >= 16 then
        .inl (mkRet VM_TRAP_U32 TRAP_BAD_FIELD_U32 pc used mem mem_hi)
      else if regAt regs a > (VM_MEM_BYTES_U32 - w - b.toUInt32).toUInt64 then
        .inl (mkRet VM_TRAP_U32 TRAP_MEM_OOB_U32 pc used mem mem_hi)
      else
        let ea : UInt32 := (regAt regs a).toUInt32 + b.toUInt32
        if op >= 17 && ea < ro_end then
          .inl (mkRet VM_TRAP_U32 TRAP_RO_WRITE_U32 pc used mem mem_hi)
        else if op == 14 then
          .inr (regPut regs dst (mem ea.toNat).toUInt64, mem, pc + 1, mem_hi)
        else if op == 15 then
          .inr (regPut regs dst (le_rd32 mem ea.toNat).toUInt64, mem, pc + 1, mem_hi)
        else if op == 16 then
          .inr (regPut regs dst (le_rd64 mem ea.toNat), mem, pc + 1, mem_hi)
        else
          let mem' :=
            if op == 17 then memSet mem ea.toNat (regAt regs dst).toUInt8
            else if op == 18 then le_wr32 mem ea.toNat (regAt regs dst).toUInt32
            else le_wr64 mem ea.toNat (regAt regs dst)
          let mem_hi' := if ea + w > mem_hi then ea + w else mem_hi
          .inr (regs, mem', pc + 1, mem_hi') := by
  have hop23 : ¬ op ≥ 23 := by change ¬ 23 ≤ op.toNat; change op.toNat ≤ 19 at hhi; omega
  have hop0 : ¬ (op == 0) = true := by intro h; have := eq_of_beq h; subst this; exact hlo (by decide)
  have hop1 : ¬ (op == 1) = true := by intro h; have := eq_of_beq h; subst this; exact hlo (by decide)
  unfold vm_body_c_core
  rw [ite_eq_right hop23, ite_eq_right hop0, ite_eq_right hop1, ite_eq_right hlo, ite_eq_left hhi]

private theorem refines_core_load
    (ro_end : UInt32) (regs_c : Regs) (mem_c : Mem) (pc_c mem_hi : UInt32) (used : UInt64)
    (s : SpecState) (op dst a b : UInt8) (w : UInt32)
    (hlo : ¬ op ≤ 13) (hhi : op ≤ 19) (hnst : ¬ op ≥ 17)
    (hw : w.toNat ≤ 8) (hw_eq : memOpWidth op = w)
    (rdC : Mem → Nat → UInt64)
    (hinner : ∀ (ea : UInt32),
      (if op == 14 then .inr (regPut regs_c dst (mem_c ea.toNat).toUInt64, mem_c, pc_c + 1, mem_hi)
       else if op == 15 then .inr (regPut regs_c dst (le_rd32 mem_c ea.toNat).toUInt64, mem_c, pc_c + 1, mem_hi)
       else if op == 16 then .inr (regPut regs_c dst (le_rd64 mem_c ea.toNat), mem_c, pc_c + 1, mem_hi)
       else
         let mem' :=
           if op == 17 then memSet mem_c ea.toNat (regAt regs_c dst).toUInt8
           else if op == 18 then le_wr32 mem_c ea.toNat (regAt regs_c dst).toUInt32
           else le_wr64 mem_c ea.toNat (regAt regs_c dst)
         let mem_hi' := if ea + w > mem_hi then ea + w else mem_hi
         .inr (regs_c, mem', pc_c + 1, mem_hi')) =
      (Sum.inr (regPut regs_c dst (rdC mem_c ea.toNat), mem_c, pc_c + 1, mem_hi) :
        Sum VmCResult (Regs × Mem × UInt32 × UInt32)))
    (hspec_bad : (dst >= 16 || a >= 16) = true → decodeInstr ⟨op, dst, a, b⟩ = none)
    (hspec_ok : ∀ (hd : dst.toNat < 16) (ha : a.toNat < 16),
      vm_step_raw s ⟨op, dst, a, b⟩ =
        let ea := (s.regs ⟨a.toNat, ha⟩).toNat + b.toNat
        if ea + w.toNat > VM_MEM_BYTES then .inl .trap
        else .inr { s with regs := regSet s.regs ⟨dst.toNat, hd⟩ (UInt64.ofNat (readLeNat s.mem ea w.toNat)),
                           pc := s.pc + 1 })
    (hrd : ∀ ea, ea + w.toNat ≤ VM_MEM_BYTES → rdC mem_c ea = UInt64.ofNat (readLeNat s.mem ea w.toNat))
    (hpc_succ : (pc_c + 1).toNat = s.pc + 1) (hro_eq : ro_end.toNat = s.ro_end)
    (hregs : RegsEq s.regs regs_c) (hmem : MemEq s.mem mem_c) :
    StepRefines ro_end
      (vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used op dst a b)
      (vm_step_raw s ⟨op, dst, a, b⟩) := by
  rw [vm_body_c_core_mem_unfold ro_end regs_c mem_c pc_c mem_hi used op dst a b hlo hhi]
  dsimp only
  rw [hw_eq]
  by_cases hbad : (dst >= 16 || a >= 16) = true
  · rw [ite_eq_left hbad]; unfold StepRefines vm_step_raw; rw [hspec_bad hbad]; rfl
  · have ⟨hd, ha⟩ := not_bad2_regs hbad
    rw [ite_eq_right hbad, hspec_ok hd ha]
    dsimp only
    rw [regAt_eq regs_c a ha, ← hregs ⟨a.toNat, ha⟩]
    have hoob_iff := c_mem_bounds_iff (s.regs ⟨a.toNat, ha⟩) w b hw
    by_cases hoob : s.regs ⟨a.toNat, ha⟩ > (VM_MEM_BYTES_U32 - w - b.toUInt32).toUInt64
    · have hoob_s : (s.regs ⟨a.toNat, ha⟩).toNat + b.toNat + w.toNat > VM_MEM_BYTES := hoob_iff.mp hoob
      rw [ite_eq_left hoob, ite_eq_left hoob_s]; rfl
    · have hoob_s : ¬ ((s.regs ⟨a.toNat, ha⟩).toNat + b.toNat + w.toNat > VM_MEM_BYTES) :=
        fun hs => hoob (hoob_iff.mpr hs)
      have ⟨hea_nat, _, hea_le⟩ := c_ea_no_overflow (s.regs ⟨a.toNat, ha⟩) w b hw hoob
      rw [ite_eq_right hoob, ite_eq_right hoob_s]
      have hno_ro : ¬ ((decide (op ≥ 17) && decide ((s.regs ⟨a.toNat, ha⟩).toUInt32 + b.toUInt32 < ro_end)) = true) := by
        simp [hnst]
      rw [ite_eq_right hno_ro, hinner]
      unfold StepRefines; dsimp only
      rw [regPut_eq regs_c dst _ hd, hea_nat, hrd _ hea_le]
      exact ⟨hpc_succ, hro_eq, regsEq_regSet hregs _ _, hmem⟩

private theorem refines_core_store
    (ro_end : UInt32) (regs_c : Regs) (mem_c : Mem) (pc_c mem_hi : UInt32) (used : UInt64)
    (s : SpecState) (op dst a b : UInt8) (w : UInt32)
    (hlo : ¬ op ≤ 13) (hhi : op ≤ 19) (hst : op ≥ 17)
    (hw : w.toNat ≤ 8) (hw_eq : memOpWidth op = w)
    (wrC : Mem → Nat → UInt64 → Mem)
    (hinner : ∀ (ea : UInt32),
      (if op == 14 then .inr (regPut regs_c dst (mem_c ea.toNat).toUInt64, mem_c, pc_c + 1, mem_hi)
       else if op == 15 then .inr (regPut regs_c dst (le_rd32 mem_c ea.toNat).toUInt64, mem_c, pc_c + 1, mem_hi)
       else if op == 16 then .inr (regPut regs_c dst (le_rd64 mem_c ea.toNat), mem_c, pc_c + 1, mem_hi)
       else
         let mem' :=
           if op == 17 then memSet mem_c ea.toNat (regAt regs_c dst).toUInt8
           else if op == 18 then le_wr32 mem_c ea.toNat (regAt regs_c dst).toUInt32
           else le_wr64 mem_c ea.toNat (regAt regs_c dst)
         let mem_hi' := if ea + w > mem_hi then ea + w else mem_hi
         .inr (regs_c, mem', pc_c + 1, mem_hi')) =
      (Sum.inr (regs_c, wrC mem_c ea.toNat (regAt regs_c dst), pc_c + 1,
                if ea + w > mem_hi then ea + w else mem_hi) :
        Sum VmCResult (Regs × Mem × UInt32 × UInt32)))
    (hspec_bad : (dst >= 16 || a >= 16) = true → decodeInstr ⟨op, dst, a, b⟩ = none)
    (hspec_ok : ∀ (hd : dst.toNat < 16) (ha : a.toNat < 16),
      vm_step_raw s ⟨op, dst, a, b⟩ =
        let ea := (s.regs ⟨a.toNat, ha⟩).toNat + b.toNat
        if ea + w.toNat > VM_MEM_BYTES then .inl .trap
        else if ea < s.ro_end then .inl .trap
        else .inr { s with mem := writeLeNat s.mem ea (s.regs ⟨dst.toNat, hd⟩).toNat w.toNat,
                           pc := s.pc + 1 })
    (hwr : ∀ ea v, MemEq (writeLeNat s.mem ea v.toNat w.toNat) (wrC mem_c ea v))
    (hpc_succ : (pc_c + 1).toNat = s.pc + 1) (hro_eq : ro_end.toNat = s.ro_end)
    (hregs : RegsEq s.regs regs_c) :
    StepRefines ro_end
      (vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used op dst a b)
      (vm_step_raw s ⟨op, dst, a, b⟩) := by
  rw [vm_body_c_core_mem_unfold ro_end regs_c mem_c pc_c mem_hi used op dst a b hlo hhi]
  dsimp only
  rw [hw_eq]
  by_cases hbad : (dst >= 16 || a >= 16) = true
  · rw [ite_eq_left hbad]; unfold StepRefines vm_step_raw; rw [hspec_bad hbad]; rfl
  · have ⟨hd, ha⟩ := not_bad2_regs hbad
    rw [ite_eq_right hbad, hspec_ok hd ha]
    dsimp only
    rw [regAt_eq regs_c a ha, ← hregs ⟨a.toNat, ha⟩]
    have hoob_iff := c_mem_bounds_iff (s.regs ⟨a.toNat, ha⟩) w b hw
    by_cases hoob : s.regs ⟨a.toNat, ha⟩ > (VM_MEM_BYTES_U32 - w - b.toUInt32).toUInt64
    · have hoob_s : (s.regs ⟨a.toNat, ha⟩).toNat + b.toNat + w.toNat > VM_MEM_BYTES := hoob_iff.mp hoob
      rw [ite_eq_left hoob, ite_eq_left hoob_s]; rfl
    · have hoob_s : ¬ ((s.regs ⟨a.toNat, ha⟩).toNat + b.toNat + w.toNat > VM_MEM_BYTES) :=
        fun hs => hoob (hoob_iff.mpr hs)
      have ⟨hea_nat, _, _⟩ := c_ea_no_overflow (s.regs ⟨a.toNat, ha⟩) w b hw hoob
      rw [ite_eq_right hoob, ite_eq_right hoob_s]
      have hro_iff : ((s.regs ⟨a.toNat, ha⟩).toUInt32 + b.toUInt32 < ro_end) ↔
          (s.regs ⟨a.toNat, ha⟩).toNat + b.toNat < s.ro_end := by
        change ((s.regs ⟨a.toNat, ha⟩).toUInt32 + b.toUInt32).toNat < ro_end.toNat ↔ _
        rw [hea_nat, hro_eq]
      by_cases hro : (s.regs ⟨a.toNat, ha⟩).toUInt32 + b.toUInt32 < ro_end
      · have hro_s := hro_iff.mp hro
        have hro_d : (decide (op ≥ 17) && decide ((s.regs ⟨a.toNat, ha⟩).toUInt32 + b.toUInt32 < ro_end)) = true := by
          simp [hst, hro]
        rw [ite_eq_left hro_d, ite_eq_left hro_s]; rfl
      · have hro_s : ¬ ((s.regs ⟨a.toNat, ha⟩).toNat + b.toNat < s.ro_end) :=
          fun hs => hro (hro_iff.mpr hs)
        have hro_d : ¬ ((decide (op ≥ 17) && decide ((s.regs ⟨a.toNat, ha⟩).toUInt32 + b.toUInt32 < ro_end)) = true) := by
          simp [hro]
        rw [ite_eq_right hro_d, ite_eq_right hro_s, hinner]
        unfold StepRefines; dsimp only
        rw [regAt_eq regs_c dst hd, ← hregs ⟨dst.toNat, hd⟩, hea_nat]
        exact ⟨hpc_succ, hro_eq, hregs, hwr _ _⟩

private theorem refines_core_op20 (ro_end : UInt32) (regs_c : Regs) (mem_c : Mem)
    (pc_c mem_hi : UInt32) (used : UInt64) (s : SpecState) (dst a b : UInt8)
    (hpc_succ : (pc_c + 1).toNat = s.pc + 1) (hro_eq : ro_end.toNat = s.ro_end)
    (hregs : RegsEq s.regs regs_c) (hmem : MemEq s.mem mem_c) :
    StepRefines ro_end
      (vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used 20 dst a b)
      (vm_step_raw s ⟨20, dst, a, b⟩) := by
  have hcore : vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used 20 dst a b =
      let imm16 : UInt32 := a.toUInt32 ||| (b.toUInt32 <<< 8)
      if dst >= 16 then
        .inl (mkRet VM_TRAP_U32 TRAP_BAD_FIELD_U32 pc_c used mem_c mem_hi)
      else
        .inr (regs_c, mem_c, if regAt regs_c dst == 0 then imm16 else pc_c + 1, mem_hi) := rfl
  rw [hcore]; dsimp only
  by_cases hbad : dst ≥ 16
  · have hnotlt : ¬ (dst.toNat < 16) := Nat.not_lt.mpr hbad
    have hdec : decodeInstr ⟨20, dst, a, b⟩ = none := by unfold decodeInstr; simp [hnotlt]
    rw [ite_eq_left hbad]; unfold StepRefines vm_step_raw; rw [hdec]; rfl
  · have hd : dst.toNat < 16 := Nat.lt_of_not_le hbad
    have hdec : decodeInstr ⟨20, dst, a, b⟩ =
        some (.jz ⟨dst.toNat, hd⟩ (UInt16.ofNat (a.toNat + 256 * b.toNat))) := by
      unfold decodeInstr; simp [hd]
    rw [ite_eq_right hbad]; unfold StepRefines vm_step_raw; rw [hdec]; dsimp only
    rw [regAt_eq regs_c dst hd, ← hregs ⟨dst.toNat, hd⟩]
    by_cases hz : (s.regs ⟨dst.toNat, hd⟩ == 0) = true
    · rw [ite_eq_left hz, ite_eq_left hz]
      exact ⟨c_imm16_eq_u16 a b, hro_eq, hregs, hmem⟩
    · rw [ite_eq_right hz, ite_eq_right hz]
      exact ⟨hpc_succ, hro_eq, hregs, hmem⟩

private theorem refines_core_op21 (ro_end : UInt32) (regs_c : Regs) (mem_c : Mem)
    (pc_c mem_hi : UInt32) (used : UInt64) (s : SpecState) (dst a b : UInt8)
    (hro_eq : ro_end.toNat = s.ro_end)
    (hregs : RegsEq s.regs regs_c) (hmem : MemEq s.mem mem_c) :
    StepRefines ro_end
      (vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used 21 dst a b)
      (vm_step_raw s ⟨21, dst, a, b⟩) := by
  have hcore : vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used 21 dst a b =
      let imm16 : UInt32 := a.toUInt32 ||| (b.toUInt32 <<< 8)
      if dst != 0 then
        .inl (mkRet VM_TRAP_U32 TRAP_BAD_FIELD_U32 pc_c used mem_c mem_hi)
      else
        .inr (regs_c, mem_c, imm16, mem_hi) := rfl
  rw [hcore]; dsimp only
  by_cases hbad : (dst != 0) = true
  · have hne0 : dst.toNat ≠ 0 := by
      intro h; apply (bne_iff_ne.mp hbad)
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h
    have hdec : decodeInstr ⟨21, dst, a, b⟩ = none := by unfold decodeInstr; simp [hne0]
    rw [ite_eq_left hbad]; unfold StepRefines vm_step_raw; rw [hdec]; rfl
  · have hd0 : dst.toNat = 0 := by
      have : dst = 0 := by simpa using hbad
      rw [this]; rfl
    have hdec : decodeInstr ⟨21, dst, a, b⟩ =
        some (.jmp (UInt16.ofNat (a.toNat + 256 * b.toNat))) := by
      unfold decodeInstr; simp [hd0]
    rw [ite_eq_right hbad]; unfold StepRefines vm_step_raw; rw [hdec]; dsimp only
    exact ⟨c_imm16_eq_u16 a b, hro_eq, hregs, hmem⟩

private theorem refines_core_op22 (ro_end : UInt32) (regs_c : Regs) (mem_c : Mem)
    (pc_c mem_hi : UInt32) (used : UInt64) (s : SpecState) (dst a b : UInt8) :
    StepRefines ro_end
      (vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used 22 dst a b)
      (vm_step_raw s ⟨22, dst, a, b⟩) := by
  have hcore : vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used 22 dst a b =
      if dst > 2 || a != 0 || b != 0 then
        .inl (mkRet VM_TRAP_U32 TRAP_BAD_FIELD_U32 pc_c used mem_c mem_hi)
      else
        .inl (mkRet dst.toUInt32 TRAP_NONE_U32 pc_c used mem_c mem_hi) := rfl
  rw [hcore]
  by_cases hbad : (dst > 2 || a != 0 || b != 0) = true
  · have hdec : decodeInstr ⟨22, dst, a, b⟩ = none := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hbad
      change (if a.toNat == 0 && b.toNat == 0 then
          match dst.toNat with
          | 0 => some (DecodedInstr.halt .reject)
          | 1 => some (DecodedInstr.halt .accept)
          | 2 => some (DecodedInstr.halt .fallback)
          | _ => none
        else none) = none
      rcases hbad with (h1 | h2) | h3
      · have hgt2 : dst.toNat > 2 := h1
        have hdst_gt : dst.toNat = (dst.toNat - 3) + 3 := (Nat.sub_add_cancel (by omega : 3 ≤ dst.toNat)).symm
        rw [hdst_gt]
        by_cases hab : (a.toNat == 0 && b.toNat == 0) = true
        · rw [ite_eq_left hab]; rfl
        · rw [ite_eq_right hab]
      · have hna : a.toNat ≠ 0 := fun h => h2 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
        simp [hna]
      · have hnb : b.toNat ≠ 0 := fun h => h3 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
        simp [hnb]
    rw [ite_eq_left hbad]; unfold StepRefines vm_step_raw; rw [hdec]; rfl
  · have hle2 : dst.toNat ≤ 2 := Nat.le_of_not_lt (fun (h : dst > 2) => hbad (by simp [h]))
    have ha0 : a.toNat = 0 := by
      have ha_eq : a = 0 := if h : a = 0 then h else absurd (by simp [h]) hbad
      rw [ha_eq]; rfl
    have hb0 : b.toNat = 0 := by
      have hb_eq : b = 0 := if h : b = 0 then h else absurd (by simp [h]) hbad
      rw [hb_eq]; rfl
    rw [ite_eq_right hbad]; unfold StepRefines vm_step_raw
    have hdst_cases : dst.toNat = 0 ∨ dst.toNat = 1 ∨ dst.toNat = 2 := by omega
    rcases hdst_cases with hd0 | hd1 | hd2
    · have hdec : decodeInstr ⟨22, dst, a, b⟩ = some (.halt .reject) := by
        unfold decodeInstr; simp [ha0, hb0, hd0]
      rw [hdec]; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp [mkRet, vm_ret, VmStatus.toUInt32, VM_REJECT_U32, hd0]
    · have hdec : decodeInstr ⟨22, dst, a, b⟩ = some (.halt .accept) := by
        unfold decodeInstr; simp [ha0, hb0, hd1]
      rw [hdec]; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp [mkRet, vm_ret, VmStatus.toUInt32, VM_ACCEPT_U32, hd1]
    · have hdec : decodeInstr ⟨22, dst, a, b⟩ = some (.halt .fallback) := by
        unfold decodeInstr; simp [ha0, hb0, hd2]
      rw [hdec]; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp [mkRet, vm_ret, VmStatus.toUInt32, VM_FALLBACK_U32, hd2]

private theorem vm_body_c_core_refines_raw
    (ro_end : UInt32) (regs_c : Regs) (mem_c : Mem) (pc_c mem_hi : UInt32) (used : UInt64)
    (s : SpecState) (op dst a b : UInt8)
    (hpc_succ : (pc_c + 1).toNat = s.pc + 1) (hro_eq : ro_end.toNat = s.ro_end)
    (hregs : RegsEq s.regs regs_c) (hmem : MemEq s.mem mem_c) :
    StepRefines ro_end
      (vm_body_c_core ro_end regs_c mem_c pc_c mem_hi used op dst a b)
      (vm_step_raw s ⟨op, dst, a, b⟩) := by
  by_cases hop23 : op ≥ 23
  · exact refines_core_ge23 ro_end regs_c mem_c pc_c mem_hi used s op dst a b hop23
  · have hlt23 : op.toNat < 23 := Nat.lt_of_not_le hop23
    have mkEq : ∀ k : UInt8, op.toNat = k.toNat → op = k := fun k h =>
      UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
    match h : op.toNat with
    | 0 =>
        rw [mkEq 0 h]
        exact refines_core_op0 ro_end regs_c mem_c pc_c mem_hi used s dst a b hpc_succ hro_eq hregs hmem
    | 1 =>
        rw [mkEq 1 h]
        exact refines_core_op1 ro_end regs_c mem_c pc_c mem_hi used s dst a b hpc_succ hro_eq hregs hmem
    | 2 =>
        rw [mkEq 2 h]
        exact refines_core_alu_binop ro_end regs_c mem_c pc_c mem_hi used s 2 dst a b (· + ·) (· + ·) rfl
          (fun hb => decodeInstr_bad3_of 2 dst a b hb (by decide))
          (fun hd ha hb => by unfold vm_step_raw decodeInstr; simp [hd, ha, hb])
          (fun _ _ => rfl) hpc_succ hro_eq hregs hmem
    | 3 =>
        rw [mkEq 3 h]
        exact refines_core_alu_binop ro_end regs_c mem_c pc_c mem_hi used s 3 dst a b (· - ·) (· - ·) rfl
          (fun hb => decodeInstr_bad3_of 3 dst a b hb (by decide))
          (fun hd ha hb => by unfold vm_step_raw decodeInstr; simp [hd, ha, hb])
          (fun _ _ => rfl) hpc_succ hro_eq hregs hmem
    | 4 =>
        rw [mkEq 4 h]
        exact refines_core_alu_binop ro_end regs_c mem_c pc_c mem_hi used s 4 dst a b (· * ·) (· * ·) rfl
          (fun hb => decodeInstr_bad3_of 4 dst a b hb (by decide))
          (fun hd ha hb => by unfold vm_step_raw decodeInstr; simp [hd, ha, hb])
          (fun _ _ => rfl) hpc_succ hro_eq hregs hmem
    | 5 =>
        rw [mkEq 5 h]
        exact refines_core_alu_divmod ro_end regs_c mem_c pc_c mem_hi used s 5 dst a b (· / ·) rfl
          (fun hb => decodeInstr_bad3_of 5 dst a b hb (by decide))
          (fun hd ha hb => by unfold vm_step_raw decodeInstr; simp [hd, ha, hb])
          hpc_succ hro_eq hregs hmem
    | 6 =>
        rw [mkEq 6 h]
        exact refines_core_alu_divmod ro_end regs_c mem_c pc_c mem_hi used s 6 dst a b (· % ·) rfl
          (fun hb => decodeInstr_bad3_of 6 dst a b hb (by decide))
          (fun hd ha hb => by unfold vm_step_raw decodeInstr; simp [hd, ha, hb])
          hpc_succ hro_eq hregs hmem
    | 7 =>
        rw [mkEq 7 h]
        exact refines_core_alu_binop ro_end regs_c mem_c pc_c mem_hi used s 7 dst a b (· &&& ·) (· &&& ·) rfl
          (fun hb => decodeInstr_bad3_of 7 dst a b hb (by decide))
          (fun hd ha hb => by unfold vm_step_raw decodeInstr; simp [hd, ha, hb])
          (fun _ _ => rfl) hpc_succ hro_eq hregs hmem
    | 8 =>
        rw [mkEq 8 h]
        exact refines_core_alu_binop ro_end regs_c mem_c pc_c mem_hi used s 8 dst a b (· ||| ·) (· ||| ·) rfl
          (fun hb => decodeInstr_bad3_of 8 dst a b hb (by decide))
          (fun hd ha hb => by unfold vm_step_raw decodeInstr; simp [hd, ha, hb])
          (fun _ _ => rfl) hpc_succ hro_eq hregs hmem
    | 9 =>
        rw [mkEq 9 h]
        exact refines_core_alu_binop ro_end regs_c mem_c pc_c mem_hi used s 9 dst a b (· ^^^ ·) (· ^^^ ·) rfl
          (fun hb => decodeInstr_bad3_of 9 dst a b hb (by decide))
          (fun hd ha hb => by unfold vm_step_raw decodeInstr; simp [hd, ha, hb])
          (fun _ _ => rfl) hpc_succ hro_eq hregs hmem
    | 10 =>
        rw [mkEq 10 h]
        exact refines_core_alu_binop ro_end regs_c mem_c pc_c mem_hi used s 10 dst a b
          (fun x y => x <<< (y &&& 63)) (fun x y => x <<< (UInt64.ofNat y.toNat % 64)) rfl
          (fun hb => decodeInstr_bad3_of 10 dst a b hb (by decide))
          (fun hd ha hb => by unfold vm_step_raw decodeInstr; simp [hd, ha, hb])
          (fun x y => by rw [sh_mask_eq]) hpc_succ hro_eq hregs hmem
    | 11 =>
        rw [mkEq 11 h]
        exact refines_core_alu_binop ro_end regs_c mem_c pc_c mem_hi used s 11 dst a b
          (fun x y => x >>> (y &&& 63)) (fun x y => x >>> (UInt64.ofNat y.toNat % 64)) rfl
          (fun hb => decodeInstr_bad3_of 11 dst a b hb (by decide))
          (fun hd ha hb => by unfold vm_step_raw decodeInstr; simp [hd, ha, hb])
          (fun x y => by rw [sh_mask_eq]) hpc_succ hro_eq hregs hmem
    | 12 =>
        rw [mkEq 12 h]
        exact refines_core_alu_binop ro_end regs_c mem_c pc_c mem_hi used s 12 dst a b
          (fun x y => if x == y then 1 else 0) (fun x y => if x == y then 1 else 0) rfl
          (fun hb => decodeInstr_bad3_of 12 dst a b hb (by decide))
          (fun hd ha hb => by unfold vm_step_raw decodeInstr; simp [hd, ha, hb])
          (fun _ _ => rfl) hpc_succ hro_eq hregs hmem
    | 13 =>
        rw [mkEq 13 h]
        exact refines_core_alu_binop ro_end regs_c mem_c pc_c mem_hi used s 13 dst a b
          (fun x y => if x < y then 1 else 0) (fun x y => if x < y then 1 else 0) rfl
          (fun hb => decodeInstr_bad3_of 13 dst a b hb (by decide))
          (fun hd ha hb => by unfold vm_step_raw decodeInstr; simp [hd, ha, hb])
          (fun _ _ => rfl) hpc_succ hro_eq hregs hmem
    | 14 =>
        rw [mkEq 14 h]
        exact refines_core_load ro_end regs_c mem_c pc_c mem_hi used s 14 dst a b 1
          (by decide) (by decide) (by decide) (by decide) rfl
          (fun m ea => (m ea).toUInt64) (fun _ => rfl)
          (fun hb => decodeInstr_bad2_of 14 dst a b hb (by decide))
          (fun hd ha => by unfold vm_step_raw decodeInstr; simp [hd, ha])
          (fun ea hle => by
            change ea + 1 ≤ VM_MEM_BYTES at hle
            rw [← hmem ea (by omega)]
            apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            have hb8 : (s.mem ea).toNat < 256 := (s.mem ea).toBitVec.isLt
            change (s.mem ea).toUInt64.toNat = (UInt64.ofNat (readLeNat s.mem ea 1)).toNat
            simp only [readLeNat, UInt8.toNat_toUInt64, UInt64.toNat_ofNat']
            omega)
          hpc_succ hro_eq hregs hmem
    | 15 =>
        rw [mkEq 15 h]
        exact refines_core_load ro_end regs_c mem_c pc_c mem_hi used s 15 dst a b 4
          (by decide) (by decide) (by decide) (by decide) rfl
          (fun m ea => (le_rd32 m ea).toUInt64) (fun _ => rfl)
          (fun hb => decodeInstr_bad2_of 15 dst a b hb (by decide))
          (fun hd ha => by unfold vm_step_raw decodeInstr; simp [hd, ha])
          (fun ea hle => by
            change ea + 4 ≤ VM_MEM_BYTES at hle
            rw [le_rd32_u64_eq_spec]
            congr 1
            exact readLeNat_congr fun j hj => (hmem (ea + j) (by omega)).symm)
          hpc_succ hro_eq hregs hmem
    | 16 =>
        rw [mkEq 16 h]
        exact refines_core_load ro_end regs_c mem_c pc_c mem_hi used s 16 dst a b 8
          (by decide) (by decide) (by decide) (by decide) rfl
          (fun m ea => le_rd64 m ea) (fun _ => rfl)
          (fun hb => decodeInstr_bad2_of 16 dst a b hb (by decide))
          (fun hd ha => by unfold vm_step_raw decodeInstr; simp [hd, ha])
          (fun ea hle => by
            change ea + 8 ≤ VM_MEM_BYTES at hle
            rw [le_rd64_u64_eq_spec]
            congr 1
            exact readLeNat_congr fun j hj => (hmem (ea + j) (by omega)).symm)
          hpc_succ hro_eq hregs hmem
    | 17 =>
        rw [mkEq 17 h]
        exact refines_core_store ro_end regs_c mem_c pc_c mem_hi used s 17 dst a b 1
          (by decide) (by decide) (by decide) (by decide) rfl
          (fun m ea v => memSet m ea v.toUInt8) (fun _ => rfl)
          (fun hb => decodeInstr_bad2_of 17 dst a b hb (by decide))
          (fun hd ha => by unfold vm_step_raw decodeInstr; simp [hd, ha])
          (fun ea v i hi => by
            rw [show (1 : UInt32).toNat = 1 from rfl]
            simp only [writeLeNat, memSet]
            by_cases heq : i == ea
            · rw [ite_eq_left heq, ite_eq_left heq]
              apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
              change (UInt8.ofNat (v.toNat % 256)).toNat = v.toUInt8.toNat
              simp [UInt8.toNat_ofNat']
            · rw [ite_eq_right heq, ite_eq_right heq]
              exact hmem i hi)
          hpc_succ hro_eq hregs
    | 18 =>
        rw [mkEq 18 h]
        exact refines_core_store ro_end regs_c mem_c pc_c mem_hi used s 18 dst a b 4
          (by decide) (by decide) (by decide) (by decide) rfl
          (fun m ea v => le_wr32 m ea v.toUInt32) (fun _ => rfl)
          (fun hb => decodeInstr_bad2_of 18 dst a b hb (by decide))
          (fun hd ha => by unfold vm_step_raw decodeInstr; simp [hd, ha])
          (fun ea v i hi => by rw [le_wr32_u64_eq_spec]; exact writeLeNat_congr hmem i hi)
          hpc_succ hro_eq hregs
    | 19 =>
        rw [mkEq 19 h]
        exact refines_core_store ro_end regs_c mem_c pc_c mem_hi used s 19 dst a b 8
          (by decide) (by decide) (by decide) (by decide) rfl
          (fun m ea v => le_wr64 m ea v) (fun _ => rfl)
          (fun hb => decodeInstr_bad2_of 19 dst a b hb (by decide))
          (fun hd ha => by unfold vm_step_raw decodeInstr; simp [hd, ha])
          (fun ea v i hi => by rw [le_wr64_eq_spec]; exact writeLeNat_congr hmem i hi)
          hpc_succ hro_eq hregs
    | 20 =>
        rw [mkEq 20 h]
        exact refines_core_op20 ro_end regs_c mem_c pc_c mem_hi used s dst a b hpc_succ hro_eq hregs hmem
    | 21 =>
        rw [mkEq 21 h]
        exact refines_core_op21 ro_end regs_c mem_c pc_c mem_hi used s dst a b hro_eq hregs hmem
    | 22 =>
        rw [mkEq 22 h]
        exact refines_core_op22 ro_end regs_c mem_c pc_c mem_hi used s dst a b
    | _ + 23 => exact absurd hlt23 (by omega)

/-- Single-step lockstep simulation between `vm_body_c` and `vm_step_spec`. -/
theorem vm_body_c_refines_step
    (P : Prog) (code : Nat → UInt8) (n_instrs ro_end : UInt32)
    (regs_c : Regs) (mem_c : Mem) (pc_c mem_hi : UInt32) (used : UInt64)
    (s : SpecState)
    (hn_eq : n_instrs.toNat = P.length)
    (hn_cap : n_instrs.toNat ≤ MAX_CHK_INSTRS)
    (hcode : CodeMatchesProg code P)
    (hpc_eq : pc_c.toNat = s.pc)
    (hpc_lt : pc_c.toNat < n_instrs.toNat)
    (hro_eq : ro_end.toNat = s.ro_end)
    (hregs : RegsEq s.regs regs_c)
    (hmem : MemEq s.mem mem_c) :
    match vm_body_c code ro_end regs_c mem_c pc_c mem_hi used, vm_step_spec P s with
    | .inl res_c, .inl st_s =>
        res_c.out.status = st_s.toUInt32
    | .inr (regs_c', mem_c', pc_c', _), .inr s' =>
        pc_c'.toNat = s'.pc ∧
        ro_end.toNat = s'.ro_end ∧
        RegsEq s'.regs regs_c' ∧
        MemEq s'.mem mem_c'
    | _, _ => False := by
  have hpc_len : s.pc < P.length := by omega
  have hget : P[s.pc]? = some P[s.pc] := List.getElem?_eq_getElem hpc_len
  have hraw := hcode s.pc hpc_len
  have ⟨hidx0, hidx1, hidx2, hidx3⟩ := c_code_idx_no_overflow pc_c n_instrs hn_cap hpc_lt
  have hpc_succ : (pc_c + 1).toNat = s.pc + 1 := by
    rw [c_pc_succ_no_overflow pc_c n_instrs hpc_lt, hpc_eq]
  unfold vm_body_c vm_step_spec
  rw [hget]
  dsimp only
  rw [hraw, hidx0, hidx1, hidx2, hidx3, hpc_eq]
  exact vm_body_c_core_refines_raw ro_end regs_c mem_c pc_c mem_hi used s
    (code (4 * s.pc)) (code (4 * s.pc + 1)) (code (4 * s.pc + 2)) (code (4 * s.pc + 3))
    hpc_succ hro_eq hregs hmem

/-- Loop-level simulation: `vm_loop_c` produces the exact `VmStatus` of `vm_exec_n`. -/
theorem vm_loop_c_refines_exec_n
    (P : Prog) (code : Nat → UInt8) (n_instrs ro_end : UInt32)
    (rem : Nat) (regs_c : Regs) (mem_c : Mem) (pc_c mem_hi : UInt32) (fl used : UInt64)
    (s : SpecState)
    (hn_eq : n_instrs.toNat = P.length)
    (hn_cap : n_instrs.toNat ≤ MAX_CHK_INSTRS)
    (hcode : CodeMatchesProg code P)
    (hrem : fl.toNat = rem)
    (hpc_eq : pc_c.toNat = s.pc)
    (hro_eq : ro_end.toNat = s.ro_end)
    (hregs : RegsEq s.regs regs_c)
    (hmem : MemEq s.mem mem_c) :
    (vm_loop_c code n_instrs ro_end rem regs_c mem_c pc_c mem_hi fl used).out.status =
      (vm_exec_n P rem s).toUInt32 := by
  induction rem generalizing regs_c mem_c pc_c mem_hi fl used s with
  | zero =>
      rfl
  | succ k ih =>
      simp only [vm_loop_c, vm_exec_n]
      have hfl_ne : fl ≠ 0 := by
        intro h; rw [h] at hrem; exact Nat.noConfusion hrem
      have hfl_beq : (fl == 0) = false := beq_false_of_ne hfl_ne
      simp only [hfl_beq, Bool.false_eq_true, ite_false]
      by_cases hpc_ge : pc_c ≥ n_instrs
      · have hs_ge : s.pc ≥ P.length := by
          have : n_instrs.toNat ≤ pc_c.toNat := hpc_ge
          omega
        have hstep_trap : vm_step_spec P s = .inl .trap := by
          unfold vm_step_spec
          rw [List.getElem?_eq_none hs_ge]
        simp only [hpc_ge, ite_true, hstep_trap]
        rfl
      · have hpc_lt : pc_c.toNat < n_instrs.toNat := Nat.lt_of_not_le hpc_ge
        simp only [hpc_ge, ite_false]
        have hfl_lt : fl.toNat < 2 ^ 64 := fl.toBitVec.isLt
        have hfl_sub : (fl - 1).toNat = k := by
          rw [UInt64.toNat_sub]; have : (1 : UInt64).toNat = 1 := rfl; rw [this, hrem]; omega
        have hbody := vm_body_c_refines_step P code n_instrs ro_end regs_c mem_c pc_c mem_hi (used + 1)
          s hn_eq hn_cap hcode hpc_eq hpc_lt hro_eq hregs hmem
        cases hb : vm_body_c code ro_end regs_c mem_c pc_c mem_hi (used + 1) with
        | inl res_c =>
            rw [hb] at hbody
            cases hs : vm_step_spec P s with
            | inl st_s =>
                rw [hs] at hbody
                exact hbody
            | inr s' =>
                rw [hs] at hbody
                exact False.elim hbody
        | inr st_c =>
            rcases st_c with ⟨regs_c', mem_c', pc_c', mem_hi'⟩
            rw [hb] at hbody
            cases hs : vm_step_spec P s with
            | inl st_s =>
                rw [hs] at hbody
                exact False.elim hbody
            | inr s' =>
                rw [hs] at hbody
                obtain ⟨hpc', hro', hregs', hmem'⟩ := hbody
                exact ih regs_c' mem_c' pc_c' mem_hi' (fl - 1) (used + 1) s'
                  hfl_sub hpc' hro' hregs' hmem'

/-- **Main Refinement Theorem (Lock 1 §5.7 Obligation (a)):**
    For ALL programs `P` (`P.length ≤ MAX_CHK_INSTRS`), ALL byte buffers `code` encoding `P`,
    ALL envelopes `env` (`env.length < 2^32`), ALL memory buffers `mem` agreeing with `initMem env`
    on `[0..VM_MEM_BYTES)`, ALL fuel budgets `fuel : UInt64`, and ALL initial `mem_hi : UInt32`,
    `vm_run_c` returns the EXACT `VmStatus` of `vm_run_spec` (both in its return value `ret`
    and in `out.status`), collapsing all 6 diagnostic trap sub-codes to `VM_TRAP`. -/
theorem vm_run_c_refines_spec
    (P : Prog) (code : Nat → UInt8) (env : List UInt8) (mem : Mem)
    (fuel : UInt64) (mem_hi : UInt32)
    (hp : P.length ≤ MAX_CHK_INSTRS)
    (hcode : CodeMatchesProg code P)
    (henv : env.length < 2 ^ 32)
    (hmem : MemEq (initMem env) mem) :
    let res := vm_run_c code (UInt32.ofNat P.length) mem (UInt32.ofNat env.length) fuel mem_hi
    res.ret = (vm_run_spec P env fuel).toUInt32 ∧
    res.out.status = (vm_run_spec P env fuel).toUInt32 := by
  have hmax_lt : MAX_CHK_INSTRS < 2 ^ 32 := by decide
  have hn_eq : (UInt32.ofNat P.length).toNat = P.length := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hp hmax_lt)
  have hro_eq : (UInt32.ofNat env.length).toNat = env.length := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt henv
  have hret_eq := (vm_run_c_out_invariants code (UInt32.ofNat P.length) mem (UInt32.ofNat env.length) fuel mem_hi).1
  suffices hst : (vm_run_c code (UInt32.ofNat P.length) mem (UInt32.ofNat env.length) fuel mem_hi).out.status =
      (vm_run_spec P env fuel).toUInt32 by
    exact ⟨by rw [hret_eq, hst], hst⟩
  unfold vm_run_c vm_run_spec
  have hgt_iff : (UInt32.ofNat env.length > MAX_CHK_ENV_U32) ↔ env.length > MAX_CHK_ENV := by
    change MAX_CHK_ENV_U32.toNat < (UInt32.ofNat env.length).toNat ↔ _
    rw [hro_eq]
    rfl
  by_cases hgt : UInt32.ofNat env.length > MAX_CHK_ENV_U32
  · have hgt_s := hgt_iff.mp hgt
    simp only [hgt, hgt_s, ite_true]
    rfl
  · have hgt_s : ¬ (env.length > MAX_CHK_ENV) := fun hs => hgt (hgt_iff.mpr hs)
    simp only [hgt, hgt_s, ite_false]
    exact vm_loop_c_refines_exec_n P code (UInt32.ofNat P.length) (UInt32.ofNat env.length)
      fuel.toNat zeroRegs mem 0 mem_hi fuel 0 (initSpecState env)
      hn_eq (by rw [hn_eq]; exact hp) hcode rfl rfl hro_eq (fun _ => rfl) hmem

/-- Corollary: refinement instantiated for ANY arbitrary raw byte buffer `code` and `n_instrs`. -/
theorem vm_run_c_raw_refines_spec
    (code : Nat → UInt8) (n_instrs : UInt32) (env : List UInt8) (mem : Mem)
    (fuel : UInt64) (mem_hi : UInt32)
    (hn : n_instrs.toNat ≤ MAX_CHK_INSTRS)
    (henv : env.length < 2 ^ 32)
    (hmem : MemEq (initMem env) mem) :
    let res := vm_run_c code n_instrs mem (UInt32.ofNat env.length) fuel mem_hi
    res.ret = (vm_run_spec (decodeProg code n_instrs.toNat) env fuel).toUInt32 ∧
    res.out.status = (vm_run_spec (decodeProg code n_instrs.toNat) env fuel).toUInt32 := by
  have hlen : (decodeProg code n_instrs.toNat).length = n_instrs.toNat := decodeProg_length code _
  have hni : UInt32.ofNat (decodeProg code n_instrs.toNat).length = n_instrs := by
    rw [hlen]
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt32.ofNat n_instrs.toNat).toNat = n_instrs.toNat
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt n_instrs.toBitVec.isLt
  have h := vm_run_c_refines_spec (decodeProg code n_instrs.toNat) code env mem fuel mem_hi
    (by rw [hlen]; exact hn) (decodeProg_matches code n_instrs.toNat) henv hmem
  simpa [hni] using h

/-- Corollary: refinement for `encodeProg P` (flat wire bytes) and Rule 2.4 cleared-and-packed memory. -/
theorem vm_run_c_encodeProg_after_reset_refines_spec
    (P : Prog) (prev_mem : Mem) (prev_mem_hi : Nat) (env : List UInt8) (fuel : UInt64)
    (hp : P.length ≤ MAX_CHK_INSTRS)
    (henv : env.length ≤ MAX_CHK_ENV)
    (hza : MemZeroAbove prev_mem prev_mem_hi) :
    let mem := packMemBuf (memZeroPrefix prev_mem prev_mem_hi) env
    let res := vm_run_c (fun i => (encodeProg P).getD i 0) (UInt32.ofNat P.length)
                 mem (UInt32.ofNat env.length) fuel (UInt32.ofNat env.length)
    res.ret = (vm_run_spec P env fuel).toUInt32 ∧
    res.out.status = (vm_run_spec P env fuel).toUInt32 ∧
    MemZeroAbove res.mem res.mem_hi.toNat ∧
    res.mem_hi.toNat ≤ VM_MEM_BYTES := by
  have hreset := vm_reset_exact prev_mem prev_mem_hi env hza henv
  have henv32 : env.length < 2 ^ 32 := Nat.lt_of_le_of_lt henv (by decide)
  have hro_eq : (UInt32.ofNat env.length).toNat = env.length := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt henv32
  have href := vm_run_c_refines_spec P (fun i => (encodeProg P).getD i 0) env
    (packMemBuf (memZeroPrefix prev_mem prev_mem_hi) env) fuel (UInt32.ofNat env.length)
    hp (encodeProg_matches P) henv32 (fun i hi => (hreset.2.1 i hi).symm)
  have hhi := vm_run_c_mem_hi_invariant (fun i => (encodeProg P).getD i 0) (UInt32.ofNat P.length)
    (packMemBuf (memZeroPrefix prev_mem prev_mem_hi) env) (UInt32.ofNat env.length)
    fuel (UInt32.ofNat env.length)
    (by rw [hro_eq]; exact Nat.le_trans henv (by decide))
    (by rw [hro_eq]; exact hreset.2.2)
  exact ⟨href.1, href.2, hhi.2.2, hhi.2.1⟩

/-! ## 9. Compositional & Fuel-Induction Lemmas (Lock 1 §5.2) -/

/-- `vm_exec_k` composes sequentially: `k1` steps followed by `k2` steps equals `k1 + k2` steps. -/
theorem vm_exec_k_add (P : Prog) (k1 k2 : Nat) (s : SpecState) :
    vm_exec_k P (k1 + k2) s =
      match vm_exec_k P k1 s with
      | .inl r  => .inl r
      | .inr s' => vm_exec_k P k2 s' := by
  induction k1 generalizing s with
  | zero =>
      simp [vm_exec_k]
  | succ m ih =>
      rw [Nat.succ_add]
      simp only [vm_exec_k]
      cases vm_step_spec P s with
      | inl r => rfl
      | inr s1 => exact ih s1

/-- **Compositional Step-Block Lemma (`vm_run_compose`, Lock 1 §5.2):**
    Executing `k + n` steps decomposes into a `k`-step prefix (`vm_exec_k`) followed by `n` steps. -/
theorem vm_run_compose (P : Prog) (k n : Nat) (s : SpecState) :
    vm_exec_n P (k + n) s =
      match vm_exec_k P k s with
      | .inl r  => r
      | .inr s' => vm_exec_n P n s' := by
  induction k generalizing s with
  | zero =>
      simp [vm_exec_k]
  | succ m ih =>
      rw [Nat.succ_add]
      simp only [vm_exec_n, vm_exec_k]
      cases vm_step_spec P s with
      | inl r => rfl
      | inr s1 => exact ih s1

/-- Continuation corollary of `vm_run_compose`: if a `k`-step block reaches `s'`, remaining `n` steps run from `s'`. -/
theorem vm_run_compose_cont (P : Prog) (k n : Nat) (s s' : SpecState)
    (hk : vm_exec_k P k s = .inr s') :
    vm_exec_n P (k + n) s = vm_exec_n P n s' := by
  rw [vm_run_compose, hk]

/-- Halt/trap short-circuit corollary of `vm_run_compose`: once a `k`-step block exits with `r`,
    extra fuel `n` does not alter the exit status. -/
theorem vm_run_compose_halt (P : Prog) (k n : Nat) (s : SpecState) (r : VmStatus)
    (hk : vm_exec_k P k s = .inl r) :
    vm_exec_n P (k + n) s = r := by
  rw [vm_run_compose, hk]

/-- Fuel-subtraction corollary of `vm_run_compose` for `k ≤ fuel`. -/
theorem vm_run_compose_le (P : Prog) (k fuel : Nat) (s : SpecState) (hle : k ≤ fuel) :
    vm_exec_n P fuel s =
      match vm_exec_k P k s with
      | .inl r  => r
      | .inr s' => vm_exec_n P (fuel - k) s' := by
  have hadd : k + (fuel - k) = fuel := Nat.add_sub_cancel' hle
  conv => lhs; rw [← hadd]
  exact vm_run_compose P k (fuel - k) s

/-- Relation between `vm_exec_n` and `vm_exec_k`. -/
theorem vm_exec_n_of_exec_k (P : Prog) (n : Nat) (s : SpecState) :
    vm_exec_n P n s =
      match vm_exec_k P n s with
      | .inl r  => r
      | .inr _  => .oof := by
  simpa [vm_exec_n] using vm_run_compose P n 0 s

/-- **Fuel Strong Induction (`vm_run_loop_ind`, Lock 1 §5.2):**
    Strong induction on remaining fuel with zero termination measure needed;
    `Post(r) := (r = .accept → Goal)` is discharged vacuously on `oof`, `trap`, `reject`, `fallback`. -/
theorem vm_run_loop_ind
    (P : Prog)
    (Inv : SpecState → Prop)
    (Post : VmStatus → Prop)
    (h_oof : Post .oof)
    (h_step : ∀ (n : Nat) (s : SpecState),
      Inv s →
      (∀ (m : Nat) (s' : SpecState), m < n + 1 → Inv s' → Post (vm_exec_n P m s')) →
      Post (vm_exec_n P (n + 1) s)) :
    ∀ (fuel : Nat) (s : SpecState), Inv s → Post (vm_exec_n P fuel s) := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro n ih s hinv
  cases n with
  | zero =>
      exact h_oof
  | succ k =>
      exact h_step k s hinv (fun m s' hlt hinv' => ih m hlt s' hinv')

/-- Specialized `While`-loop soundness rule (Lock 1 §5.2 & §5.4 `CheckerForge`):
    No termination measure is needed! Every iteration takes `k ≥ 1` steps, strictly reducing
    fuel, and any OOF/trap/reject/fallback exit discharges `r = .accept → Goal` vacuously. -/
theorem vm_run_while_accept
    (P : Prog)
    (Inv Exit : SpecState → Prop)
    (Goal : Prop)
    (h_body : ∀ s : SpecState, Inv s →
      (∃ k s', 1 ≤ k ∧ vm_exec_k P k s = .inr s' ∧ Inv s') ∨
      (∃ k s', 1 ≤ k ∧ vm_exec_k P k s = .inr s' ∧ Exit s') ∨
      (∃ k r,  1 ≤ k ∧ vm_exec_k P k s = .inl r  ∧ (r = .accept → Goal)))
    (h_exit : ∀ (rem : Nat) (s : SpecState), Exit s → vm_exec_n P rem s = .accept → Goal) :
    ∀ (fuel : Nat) (s : SpecState), Inv s → vm_exec_n P fuel s = .accept → Goal := by
  apply vm_run_loop_ind P Inv (fun r => r = .accept → Goal)
  · intro h; cases h
  · intro n s hinv ih hacc
    rcases h_body s hinv with ⟨k, s', hk_pos, hk_exec, hinv'⟩ | ⟨k, s', hk_pos, hk_exec, hexit⟩ | ⟨k, r, hk_pos, hk_exec, hr_goal⟩
    · by_cases hle : k ≤ n + 1
      · rw [vm_run_compose_le P k (n + 1) s hle, hk_exec] at hacc
        exact ih (n + 1 - k) s' (by omega) hinv' hacc
      · -- Ran out of fuel mid-iteration: `n + 1 < k`, so `vm_exec_k P (n + 1) s` cannot have halted before `k`
        have hlt : n + 1 < k := Nat.lt_of_not_le hle
        have hsplit : (n + 1) + (k - (n + 1)) = k := Nat.add_sub_cancel' (Nat.le_of_lt hlt)
        rw [← hsplit, vm_exec_k_add] at hk_exec
        rw [vm_exec_n_of_exec_k] at hacc
        cases hpre : vm_exec_k P (n + 1) s with
        | inl r =>
            rw [hpre] at hk_exec
            cases hk_exec
        | inr _ =>
            rw [hpre] at hacc
            cases hacc
    · by_cases hle : k ≤ n + 1
      · rw [vm_run_compose_le P k (n + 1) s hle, hk_exec] at hacc
        exact h_exit (n + 1 - k) s' hexit hacc
      · have hlt : n + 1 < k := Nat.lt_of_not_le hle
        have hsplit : (n + 1) + (k - (n + 1)) = k := Nat.add_sub_cancel' (Nat.le_of_lt hlt)
        rw [← hsplit, vm_exec_k_add] at hk_exec
        rw [vm_exec_n_of_exec_k] at hacc
        cases hpre : vm_exec_k P (n + 1) s with
        | inl r =>
            rw [hpre] at hk_exec
            cases hk_exec
        | inr _ =>
            rw [hpre] at hacc
            cases hacc
    · by_cases hle : k ≤ n + 1
      · rw [vm_run_compose_le P k (n + 1) s hle, hk_exec] at hacc
        exact hr_goal hacc
      · have hlt : n + 1 < k := Nat.lt_of_not_le hle
        have hsplit : (n + 1) + (k - (n + 1)) = k := Nat.add_sub_cancel' (Nat.le_of_lt hlt)
        rw [← hsplit, vm_exec_k_add] at hk_exec
        rw [vm_exec_n_of_exec_k] at hacc
        cases hpre : vm_exec_k P (n + 1) s with
        | inl r' =>
            rw [hpre] at hk_exec hacc
            cases hk_exec
            exact hr_goal hacc
        | inr _ =>
            rw [hpre] at hacc
            cases hacc

/-! ## 10. Concrete Decidable / Kernel-Checked (`rfl`) Trace Sanity Suite

Covers ALL 23 opcodes (`0..22`), `CONST` MOVZ/MOVK lanes `0..3`, 64-bit wraparound arithmetic,
`& 63` shift masking, LE 8/32/64 loads & stores, ALL 6 diagnostic trap sub-codes
(`TRAP_PC`, `TRAP_BAD_OP`, `TRAP_BAD_FIELD`, `TRAP_MEM_OOB`, `TRAP_RO_WRITE`, `TRAP_DIV_ZERO`),
and `VM_OOF` — verified on BOTH `vm_run_c` AND `vm_run_spec` by pure `rfl` (zero axioms). -/

namespace SanityTraces

/-- Encode a single 4-byte instruction word `(op, dst, a, b)`. -/
def enc (op dst a b : UInt8) : UInt32 :=
  (RawInstr.mk op dst a b).toWord32

/-- Convenience instruction assemblers for readable sanity programs. -/
def iConst (reg lane : UInt8) (keep : Bool) (imm16 : UInt16) : UInt32 :=
  let dst : UInt8 := (reg &&& (15 : UInt8)) ||| ((lane &&& (3 : UInt8)) <<< (4 : UInt8)) ||| (if keep then (0x40 : UInt8) else 0)
  enc 0 dst (imm16 &&& 0xFF).toUInt8 (imm16 >>> 8).toUInt8

def iMov (dst a : UInt8) : UInt32 := enc 1 dst a 0
def iAdd (dst a b : UInt8) : UInt32 := enc 2 dst a b
def iSub (dst a b : UInt8) : UInt32 := enc 3 dst a b
def iMul (dst a b : UInt8) : UInt32 := enc 4 dst a b
def iDivu (dst a b : UInt8) : UInt32 := enc 5 dst a b
def iModu (dst a b : UInt8) : UInt32 := enc 6 dst a b
def iAnd (dst a b : UInt8) : UInt32 := enc 7 dst a b
def iOr (dst a b : UInt8) : UInt32 := enc 8 dst a b
def iXor (dst a b : UInt8) : UInt32 := enc 9 dst a b
def iShl (dst a b : UInt8) : UInt32 := enc 10 dst a b
def iShru (dst a b : UInt8) : UInt32 := enc 11 dst a b
def iEq (dst a b : UInt8) : UInt32 := enc 12 dst a b
def iLtu (dst a b : UInt8) : UInt32 := enc 13 dst a b
def iLoad8 (dst a imm8 : UInt8) : UInt32 := enc 14 dst a imm8
def iLoad32 (dst a imm8 : UInt8) : UInt32 := enc 15 dst a imm8
def iLoad64 (dst a imm8 : UInt8) : UInt32 := enc 16 dst a imm8
def iStore8 (dst a imm8 : UInt8) : UInt32 := enc 17 dst a imm8
def iStore32 (dst a imm8 : UInt8) : UInt32 := enc 18 dst a imm8
def iStore64 (dst a imm8 : UInt8) : UInt32 := enc 19 dst a imm8
def iJz (dst : UInt8) (target : UInt16) : UInt32 :=
  enc 20 dst (target &&& 0xFF).toUInt8 (target >>> 8).toUInt8
def iJmp (target : UInt16) : UInt32 :=
  enc 21 0 (target &&& 0xFF).toUInt8 (target >>> 8).toUInt8
def iHalt (code : UInt8) : UInt32 := enc 22 code 0 0

def runC (P : Prog) (env : List UInt8) (fuel : UInt64) : VmCResult :=
  vm_run_c (progBytes P) (UInt32.ofNat P.length) (initMem env)
    (UInt32.ofNat env.length) fuel (UInt32.ofNat env.length)

/-! ### 10.1 Opcode 0 (`CONST`: MOVZ/MOVK lanes 0..3) & Opcode 1 (`MOV`) & Opcode 22 (`HALT` 0/1/2) -/

/-- Builds `r0 = 0x0123456789ABCDEF` via MOVZ lane 0 + MOVK lanes 1,2,3, overwrites lane 2
    with `0xCAFE` via MOVK (yielding `0x0123CAFE89ABCDEF`), copies via `MOV`, compares with
    `EQ`, branches via `JZ` to `HALT 1` (ACCEPT). Also tests MOVZ lane 3 zeroing lower lanes. -/
def progConstMov : Prog := [
  iConst 0 0 false 0xCDEF,  -- 0: r0 = 0x0000_0000_0000_CDEF (MOVZ lane 0)
  iConst 0 1 true  0x89AB,  -- 1: r0 = 0x0000_0000_89AB_CDEF (MOVK lane 1)
  iConst 0 2 true  0x4567,  -- 2: r0 = 0x0000_4567_89AB_CDEF (MOVK lane 2)
  iConst 0 3 true  0x0123,  -- 3: r0 = 0x0123_4567_89AB_CDEF (MOVK lane 3)
  iConst 0 2 true  0xCAFE,  -- 4: r0 = 0x0123_CAFE_89AB_CDEF (MOVK overwrite lane 2)
  iMov   1 0,               -- 5: r1 = r0
  iConst 2 3 false 0x0123,  -- 6: r2 = 0x0123_0000_0000_0000 (MOVZ lane 3)
  iConst 2 2 true  0xCAFE,  -- 7: r2 = 0x0123_CAFE_0000_0000
  iConst 2 1 true  0x89AB,  -- 8: r2 = 0x0123_CAFE_89AB_0000
  iConst 2 0 true  0xCDEF,  -- 9: r2 = 0x0123_CAFE_89AB_CDEF
  iEq    3 1 2,             -- 10: r3 = (r1 == r2) = 1
  iJz    3 13,              -- 11: not taken (r3 = 1)
  iHalt  1,                 -- 12: ACCEPT
  iHalt  0                  -- 13: REJECT
]

theorem sanity_const_mov_halt_accept :
    (runC progConstMov [] 20).out =
      { status := VM_ACCEPT_U32, trap := TRAP_NONE_U32, pc := 12, pad := 0, fuel_used := 13 } ∧
    vm_run_spec progConstMov [] 20 = .accept := ⟨rfl, rfl⟩

theorem sanity_halt_reject :
    (runC [iHalt 0] [] 5).out =
      { status := VM_REJECT_U32, trap := TRAP_NONE_U32, pc := 0, pad := 0, fuel_used := 1 } ∧
    vm_run_spec [iHalt 0] [] 5 = .reject := ⟨rfl, rfl⟩

theorem sanity_halt_fallback :
    (runC [iHalt 2] [] 5).out =
      { status := VM_FALLBACK_U32, trap := TRAP_NONE_U32, pc := 0, pad := 0, fuel_used := 1 } ∧
    vm_run_spec [iHalt 2] [] 5 = .fallback := ⟨rfl, rfl⟩

/-! ### 10.2 Opcodes 2..13 (ALU: ADD, SUB, MUL, DIVU, MODU, AND, OR, XOR, SHL, SHRU, EQ, LTU) -/

/-- Exercises ALL 12 ALU opcodes including 64-bit wraparound (`0 - 1 = 0xFFFF..FFFF`, `+ 1 = 0`),
    unsigned `DIVU`/`MODU` with bit 63 set (`0x8000..0005 / 2 = 0x4000..0002`, `% 2 = 1`),
    `SHL`/`SHRU` with shift amount `65` (`65 & 63 = 1`), `AND`/`OR`/`XOR`, `EQ`, and unsigned `LTU`. -/
def progAllAlu : Prog := [
  -- Wraparound SUB & ADD: r1 = 0 - 1 = MAX_U64, r2 = r1 + 1 = 0
  iConst 0 0 false 1,       -- 0: r0 = 1
  iSub   1 15 0,            -- 1: r1 = 0 - 1 = 0xFFFF_FFFF_FFFF_FFFF
  iAdd   2 1 0,             -- 2: r2 = r1 + 1 = 0
  iJz    2 5,               -- 3: taken -> pc 5
  iHalt  0,                 -- 4: fail
  -- Unsigned LTU: 1 < 0xFFFF_FFFF_FFFF_FFFF is 1; 0xFFFF..FFFF < 1 is 0
  iLtu   3 0 1,             -- 5: r3 = (1 < MAX_U64) = 1
  iLtu   4 1 0,             -- 6: r4 = (MAX_U64 < 1) = 0
  iJz    3 4,               -- 7: not taken
  iJz    4 10,              -- 8: taken -> pc 10
  iHalt  0,                 -- 9: fail
  -- MUL, DIVU, MODU (unsigned with high bit set): r5 = 0x8000_0000_0000_0005
  iConst 5 3 false 0x8000,  -- 10: r5 = 0x8000_0000_0000_0000
  iConst 6 0 false 5,       -- 11: r6 = 5
  iOr    5 5 6,             -- 12: r5 = 0x8000_0000_0000_0005 (OR)
  iConst 7 0 false 2,       -- 13: r7 = 2
  iDivu  8 5 7,             -- 14: r8 = 0x4000_0000_0000_0002 (DIVU)
  iModu  9 5 7,             -- 15: r9 = 1 (MODU)
  iMul   10 8 7,            -- 16: r10 = 0x8000_0000_0000_0004 (MUL)
  iAdd   10 10 9,           -- 17: r10 = 0x8000_0000_0000_0005
  iEq    11 10 5,           -- 18: r11 = 1 (EQ)
  iJz    11 4,              -- 19: not taken
  -- AND, XOR, SHL (& 63), SHRU (& 63): shift amount = 65 -> effective shift = 1
  iConst 12 0 false 65,     -- 20: r12 = 65
  iShru  13 5 12,           -- 21: r13 = r5 >>> 1 = 0x4000_0000_0000_0002 (logical SHRU!)
  iEq    11 13 8,           -- 22: r11 = 1
  iJz    11 4,              -- 23: not taken
  iShl   14 13 12,          -- 24: r14 = r13 <<< 1 = 0x8000_0000_0000_0004 (SHL)
  iXor   14 14 5,           -- 25: r14 = 1 (XOR)
  iAnd   14 14 6,           -- 26: r14 = 1 & 5 = 1 (AND)
  iEq    11 14 0,           -- 27: r11 = (1 == 1) = 1
  iJz    11 4,              -- 28: not taken
  iHalt  1                  -- 29: ACCEPT
]

theorem sanity_all_alu_opcodes :
    (runC progAllAlu [] 40).out =
      { status := VM_ACCEPT_U32, trap := TRAP_NONE_U32, pc := 29, pad := 0, fuel_used := 28 } ∧
    vm_run_spec progAllAlu [] 40 = .accept := ⟨rfl, rfl⟩

/-! ### 10.3 Opcodes 14..19 (LOAD8/32/64, STORE8/32/64, LE byte order, `mem_hi`) & 20..21 (`JZ`, `JMP`) -/

/-- Reads 8-byte RO envelope via `LOAD8`, `LOAD32`, `LOAD64` with non-zero `imm8` offsets,
    writes into writable scratch `[8..)` via `STORE8`, `STORE32`, `STORE64`, verifies LE
    round-trip and `mem_hi` high-water update, and exercises `JMP` in a 3-iteration loop. -/
def envLeSample : List UInt8 :=
  [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88]

def progMem8_32 : Prog := [
  -- r0 = 0 (base for RO prefix [0..8))
  iLoad8   1 0 3,           -- 0: r1 = mem[3] = 0x44
  iLoad32  2 0 1,           -- 1: r2 = le32(mem[1..5]) = 0x55443322
  iConst   4 0 false 8,     -- 2: r4 = 8 (ro_end = 8)
  iStore8  1 4 0,           -- 3: mem[8] = 0x44 (mem_hi -> 9)
  iStore32 2 4 4,           -- 4: mem[12..16] = 0x22,0x33,0x44,0x55 (mem_hi -> 16)
  iLoad8   5 4 0,           -- 5: r5 = 0x44
  iEq      6 5 1,           -- 6: r6 = 1
  iJz      6 12,            -- 7: not taken
  iLoad32  7 4 4,           -- 8: r7 = 0x55443322
  iEq      6 7 2,           -- 9: r6 = 1
  iJz      6 12,            -- 10: not taken
  iHalt    1,               -- 11: ACCEPT
  iHalt    0                -- 12: REJECT
]

def progMem64 : Prog := [
  iLoad64  3 0 0,           -- 0: r3 = le64(mem[0..8]) = 0x8877665544332211
  iConst   4 0 false 8,     -- 1: r4 = 8
  iStore64 3 4 8,           -- 2: mem[16..24] = 0x11..0x88 (mem_hi -> 24)
  iLoad64  8 4 8,           -- 3: r8 = 0x8877665544332211
  iEq      6 8 3,           -- 4: r6 = 1
  iJz      6 7,             -- 5: not taken
  iHalt    1,               -- 6: ACCEPT
  iHalt    0                -- 7: REJECT
]

def progJmpLoop : Prog := [
  iConst   9 0 false 3,     -- 0: r9 = 3
  iConst   10 0 false 1,    -- 1: r10 = 1
  iJz      9 5,             -- 2: loop header; exits when r9 == 0
  iSub     9 9 10,          -- 3: r9 -= 1
  iJmp     2,               -- 4: JMP back to loop header (op 21)
  iHalt    1                -- 5: ACCEPT
]

def obsMem8_32 : VmOut × UInt32 × UInt8 × UInt8 :=
  match runC progMem8_32 envLeSample 15 with
  | ⟨_, out, mem, mem_hi⟩ => (out, mem_hi, mem 8, mem 15)

def obsMem64 : VmOut × UInt32 × UInt8 × UInt8 :=
  match runC progMem64 envLeSample 10 with
  | ⟨_, out, mem, mem_hi⟩ => (out, mem_hi, mem 16, mem 23)

theorem sanity_mem_le8_32_c :
    obsMem8_32 =
      ({ status := VM_ACCEPT_U32, trap := TRAP_NONE_U32, pc := 11, pad := 0, fuel_used := 12 },
       16, 0x44, 0x55) := rfl

theorem sanity_mem_le8_32_spec :
    vm_run_spec progMem8_32 envLeSample 15 = .accept := by
  have h := (vm_run_c_refines_spec progMem8_32 (progBytes progMem8_32) envLeSample
    (initMem envLeSample) 15 (UInt32.ofNat envLeSample.length)
    (by decide) (progBytes_matches progMem8_32) (by decide) (fun _ _ => rfl)).2
  have hc : (runC progMem8_32 envLeSample 15).out.status = VM_ACCEPT_U32 := by
    have h1 := congrArg (fun x => x.1.status) sanity_mem_le8_32_c
    simpa [obsMem8_32] using h1
  exact VmStatus.toUInt32_injective (by rw [← h]; exact hc)

theorem sanity_mem_le8_32 :
    obsMem8_32 =
      ({ status := VM_ACCEPT_U32, trap := TRAP_NONE_U32, pc := 11, pad := 0, fuel_used := 12 },
       16, 0x44, 0x55) ∧
    vm_run_spec progMem8_32 envLeSample 15 = .accept :=
  ⟨sanity_mem_le8_32_c, sanity_mem_le8_32_spec⟩

theorem sanity_mem_le64 :
    obsMem64 =
      ({ status := VM_ACCEPT_U32, trap := TRAP_NONE_U32, pc := 6, pad := 0, fuel_used := 7 },
       24, 0x11, 0x88) ∧
    vm_run_spec progMem64 envLeSample 10 = .accept := ⟨rfl, rfl⟩

theorem sanity_jmp_loop :
    (runC progJmpLoop [] 20).out =
      { status := VM_ACCEPT_U32, trap := TRAP_NONE_U32, pc := 5, pad := 0, fuel_used := 13 } ∧
    vm_run_spec progJmpLoop [] 20 = .accept := ⟨rfl, rfl⟩

/-! ### 10.4 All 6 Diagnostic Trap Conditions + `VM_OOF` -/

/-- Trap 1 (`TRAP_PC`): fall off end of program (`pc == n_instrs`), `fuel_used` NOT incremented on fetch trap. -/
theorem sanity_trap_pc_falloff :
    (runC [iConst 0 0 false 1] [] 10).out =
      { status := VM_TRAP_U32, trap := TRAP_PC_U32, pc := 1, pad := 0, fuel_used := 1 } ∧
    vm_run_spec [iConst 0 0 false 1] [] 10 = .trap := ⟨rfl, rfl⟩

/-- Trap 1b (`TRAP_PC`): `JMP` to out-of-range target caught at next fetch (Lock 1 §2.2). -/
theorem sanity_trap_pc_bad_jmp :
    (runC [iJmp 99] [] 10).out =
      { status := VM_TRAP_U32, trap := TRAP_PC_U32, pc := 99, pad := 0, fuel_used := 1 } ∧
    vm_run_spec [iJmp 99] [] 10 = .trap := ⟨rfl, rfl⟩

/-- Trap 2 (`TRAP_BAD_OP`): opcode `23` and opcode `255`. -/
theorem sanity_trap_bad_op :
    (runC [enc 23 0 0 0] [] 10).out =
      { status := VM_TRAP_U32, trap := TRAP_BAD_OP_U32, pc := 0, pad := 0, fuel_used := 1 } ∧
    vm_run_spec [enc 23 0 0 0] [] 10 = .trap ∧
    (runC [enc 255 0 0 0] [] 10).out =
      { status := VM_TRAP_U32, trap := TRAP_BAD_OP_U32, pc := 0, pad := 0, fuel_used := 1 } ∧
    vm_run_spec [enc 255 0 0 0] [] 10 = .trap := ⟨rfl, rfl, rfl, rfl⟩

/-- Trap 3 (`TRAP_BAD_FIELD`): covers CONST bit 7, MOV nonzero b, ALU reg >= 16, LOAD reg >= 16,
    JZ reg >= 16, JMP nonzero dst, HALT dst > 2, and HALT nonzero a. -/
theorem sanity_trap_bad_field_all :
    (runC [enc 0 0x80 0 0] [] 5).out.trap = TRAP_BAD_FIELD_U32 ∧
    vm_run_spec [enc 0 0x80 0 0] [] 5 = .trap ∧
    (runC [enc 1 0 0 1] [] 5).out.trap = TRAP_BAD_FIELD_U32 ∧
    vm_run_spec [enc 1 0 0 1] [] 5 = .trap ∧
    (runC [enc 2 0 0 16] [] 5).out.trap = TRAP_BAD_FIELD_U32 ∧
    vm_run_spec [enc 2 0 0 16] [] 5 = .trap ∧
    (runC [enc 14 0 16 0] [] 5).out.trap = TRAP_BAD_FIELD_U32 ∧
    vm_run_spec [enc 14 0 16 0] [] 5 = .trap ∧
    (runC [enc 20 16 0 0] [] 5).out.trap = TRAP_BAD_FIELD_U32 ∧
    vm_run_spec [enc 20 16 0 0] [] 5 = .trap ∧
    (runC [enc 21 1 0 0] [] 5).out.trap = TRAP_BAD_FIELD_U32 ∧
    vm_run_spec [enc 21 1 0 0] [] 5 = .trap ∧
    (runC [enc 22 3 0 0] [] 5).out.trap = TRAP_BAD_FIELD_U32 ∧
    vm_run_spec [enc 22 3 0 0] [] 5 = .trap ∧
    (runC [enc 22 1 1 0] [] 5).out.trap = TRAP_BAD_FIELD_U32 ∧
    vm_run_spec [enc 22 1 1 0] [] 5 = .trap :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Trap 4a (`TRAP_MEM_OOB`): pre-loop `ro_end > MAX_CHK_ENV` traps even when `fuel == 0`. -/
theorem sanity_trap_mem_oob_oversized_env :
    (vm_run_c (progBytes [iHalt 1]) 1 zeroMem (MAX_CHK_ENV_U32 + 1) 0 0).out =
      { status := VM_TRAP_U32, trap := TRAP_MEM_OOB_U32, pc := 0, pad := 0, fuel_used := 0 } := rfl

/-- Trap 4b (`TRAP_MEM_OOB`): `LOAD64` straddling end of 8 MiB buffer (`ea = 8388601`, `ea + 8 > 8388608`). -/
def progMemOobStraddle : Prog := [
  iConst 0 1 false 0x0080,  -- 0: r0 = 0x0080_0000 = 8388608 = VM_MEM_BYTES
  iConst 1 0 false 7,       -- 1: r1 = 7
  iSub   0 0 1,             -- 2: r0 = 8388601
  iLoad64 2 0 0,            -- 3: LOAD64 at 8388601 -> TRAP_MEM_OOB!
  iHalt  1
]

theorem sanity_trap_mem_oob_straddle :
    (runC progMemOobStraddle [] 10).out =
      { status := VM_TRAP_U32, trap := TRAP_MEM_OOB_U32, pc := 3, pad := 0, fuel_used := 4 } ∧
    vm_run_spec progMemOobStraddle [] 10 = .trap := ⟨rfl, rfl⟩

/-- Trap 4c (`TRAP_MEM_OOB`): `STORE32` with `base = 0xFFFFFFFFFFFFFFFF` (wraparound attack caught). -/
def progMemOobWrap : Prog := [
  iConst 1 0 false 1,       -- 0: r1 = 1
  iSub   0 2 1,             -- 1: r0 = 0 - 1 = 0xFFFF_FFFF_FFFF_FFFF
  iStore32 1 0 1,           -- 2: base + 1 would wrap if unchecked -> TRAP_MEM_OOB!
  iHalt  1
]

theorem sanity_trap_mem_oob_wraparound :
    (runC progMemOobWrap [] 10).out =
      { status := VM_TRAP_U32, trap := TRAP_MEM_OOB_U32, pc := 2, pad := 0, fuel_used := 3 } ∧
    vm_run_spec progMemOobWrap [] 10 = .trap := ⟨rfl, rfl⟩

/-- Trap 5 (`TRAP_RO_WRITE`): `STORE8` at `ea = 0` and `STORE64` at `ea = 7` when `ro_end = 8`,
    preserving every RO byte untouched. -/
theorem sanity_trap_ro_write :
    let res1 := runC [iStore8 0 0 0, iHalt 1] envLeSample 10
    let res2 := runC [iStore64 0 0 7, iHalt 1] envLeSample 10
    res1.out = { status := VM_TRAP_U32, trap := TRAP_RO_WRITE_U32, pc := 0, pad := 0, fuel_used := 1 } ∧
    res1.mem 0 = 0x11 ∧
    vm_run_spec [iStore8 0 0 0, iHalt 1] envLeSample 10 = .trap ∧
    res2.out = { status := VM_TRAP_U32, trap := TRAP_RO_WRITE_U32, pc := 0, pad := 0, fuel_used := 1 } ∧
    res2.mem 7 = 0x88 ∧
    vm_run_spec [iStore64 0 0 7, iHalt 1] envLeSample 10 = .trap :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Trap 6 (`TRAP_DIV_ZERO`): `DIVU` and `MODU` by zero. -/
theorem sanity_trap_div_zero :
    (runC [iDivu 2 0 1] [] 5).out =
      { status := VM_TRAP_U32, trap := TRAP_DIV_ZERO_U32, pc := 0, pad := 0, fuel_used := 1 } ∧
    vm_run_spec [iDivu 2 0 1] [] 5 = .trap ∧
    (runC [iModu 2 0 1] [] 5).out =
      { status := VM_TRAP_U32, trap := TRAP_DIV_ZERO_U32, pc := 0, pad := 0, fuel_used := 1 } ∧
    vm_run_spec [iModu 2 0 1] [] 5 = .trap := ⟨rfl, rfl, rfl, rfl⟩

/-- `VM_OOF`: zero initial fuel AND infinite loop (`JMP 0`) exhausting fuel `= 5`. -/
theorem sanity_oof :
    (runC [iHalt 1] [] 0).out =
      { status := VM_OOF_U32, trap := TRAP_NONE_U32, pc := 0, pad := 0, fuel_used := 0 } ∧
    vm_run_spec [iHalt 1] [] 0 = .oof ∧
    (runC [iJmp 0] [] 5).out =
      { status := VM_OOF_U32, trap := TRAP_NONE_U32, pc := 0, pad := 0, fuel_used := 5 } ∧
    vm_run_spec [iJmp 0] [] 5 = .oof := ⟨rfl, rfl, rfl, rfl⟩

end SanityTraces

end SeedProofs.Vm

/-! ## 11. Mechanical `#print axioms` Audit (Must be ⊆ `{propext, Classical.choice, Quot.sound}`) -/

#print axioms SeedProofs.Vm.VmStatus.toUInt32_injective
#print axioms SeedProofs.Vm.progTree_len_eq
#print axioms SeedProofs.Vm.progTree_fetch_eq
#print axioms SeedProofs.Vm.vm_exec_n_state_fst
#print axioms SeedProofs.Vm.vm_run_spec_state_fst
#print axioms SeedProofs.Vm.memOpWidth_le8
#print axioms SeedProofs.Vm.le_rd16_eq_spec
#print axioms SeedProofs.Vm.le_rd32_eq_spec
#print axioms SeedProofs.Vm.le_rd64_eq_spec
#print axioms SeedProofs.Vm.le_rd32_u64_eq_spec
#print axioms SeedProofs.Vm.le_rd64_u64_eq_spec
#print axioms SeedProofs.Vm.le_wr16_eq_spec
#print axioms SeedProofs.Vm.le_wr32_eq_spec
#print axioms SeedProofs.Vm.le_wr32_u64_eq_spec
#print axioms SeedProofs.Vm.le_wr64_eq_spec
#print axioms SeedProofs.Vm.le_rd16_wr16
#print axioms SeedProofs.Vm.le_rd32_wr32
#print axioms SeedProofs.Vm.le_rd64_wr64
#print axioms SeedProofs.Vm.writeLeNat_frame
#print axioms SeedProofs.Vm.le_wr32_frame
#print axioms SeedProofs.Vm.le_wr64_frame
#print axioms SeedProofs.Vm.readLeNat_congr
#print axioms SeedProofs.Vm.writeLeNat_congr
#print axioms SeedProofs.Vm.rawInstr_ofWord32_toWord32
#print axioms SeedProofs.Vm.rawInstr_toWord32_ofWord32
#print axioms SeedProofs.Vm.progBytes_matches
#print axioms SeedProofs.Vm.encodeProg_matches
#print axioms SeedProofs.Vm.decodeProg_length
#print axioms SeedProofs.Vm.decodeProg_matches
#print axioms SeedProofs.Vm.c_imm16_toNat
#print axioms SeedProofs.Vm.c_const_eq_spec
#print axioms SeedProofs.Vm.constLaneUpdate_movz_toNat
#print axioms SeedProofs.Vm.c_mem_bounds_iff
#print axioms SeedProofs.Vm.c_ea_no_overflow
#print axioms SeedProofs.Vm.c_code_idx_no_overflow
#print axioms SeedProofs.Vm.c_pc_succ_no_overflow
#print axioms SeedProofs.Vm.vm_step_spec_ro_frame
#print axioms SeedProofs.Vm.vm_exec_k_ro_frame
#print axioms SeedProofs.Vm.vm_exec_n_state_ro_frame
#print axioms SeedProofs.Vm.vm_run_ro_frame
#print axioms SeedProofs.Vm.vm_run_spec_ro_frame
#print axioms SeedProofs.Vm.vm_body_c_core_frame_and_mem_hi
#print axioms SeedProofs.Vm.vm_body_c_frame_and_mem_hi
#print axioms SeedProofs.Vm.vm_loop_c_frame_and_mem_hi
#print axioms SeedProofs.Vm.vm_run_c_ro_frame
#print axioms SeedProofs.Vm.vm_run_c_mem_hi_invariant
#print axioms SeedProofs.Vm.vm_reset_exact
#print axioms SeedProofs.Vm.vm_body_c_core_out_invariants
#print axioms SeedProofs.Vm.vm_body_c_out_invariants
#print axioms SeedProofs.Vm.vm_loop_c_out_invariants
#print axioms SeedProofs.Vm.vm_run_c_out_invariants
#print axioms SeedProofs.Vm.vm_body_c_refines_step
#print axioms SeedProofs.Vm.vm_loop_c_refines_exec_n
#print axioms SeedProofs.Vm.vm_run_c_refines_spec
#print axioms SeedProofs.Vm.vm_run_c_raw_refines_spec
#print axioms SeedProofs.Vm.vm_run_c_encodeProg_after_reset_refines_spec
#print axioms SeedProofs.Vm.vm_exec_k_add
#print axioms SeedProofs.Vm.vm_run_compose
#print axioms SeedProofs.Vm.vm_run_compose_cont
#print axioms SeedProofs.Vm.vm_run_compose_halt
#print axioms SeedProofs.Vm.vm_run_compose_le
#print axioms SeedProofs.Vm.vm_exec_n_of_exec_k
#print axioms SeedProofs.Vm.vm_run_loop_ind
#print axioms SeedProofs.Vm.vm_run_while_accept
#print axioms SeedProofs.Vm.SanityTraces.sanity_const_mov_halt_accept
#print axioms SeedProofs.Vm.SanityTraces.sanity_halt_reject
#print axioms SeedProofs.Vm.SanityTraces.sanity_halt_fallback
#print axioms SeedProofs.Vm.SanityTraces.sanity_all_alu_opcodes
#print axioms SeedProofs.Vm.SanityTraces.sanity_mem_le8_32_c
#print axioms SeedProofs.Vm.SanityTraces.sanity_mem_le8_32_spec
#print axioms SeedProofs.Vm.SanityTraces.sanity_mem_le8_32
#print axioms SeedProofs.Vm.SanityTraces.sanity_mem_le64
#print axioms SeedProofs.Vm.SanityTraces.sanity_jmp_loop
#print axioms SeedProofs.Vm.SanityTraces.sanity_trap_pc_falloff
#print axioms SeedProofs.Vm.SanityTraces.sanity_trap_pc_bad_jmp
#print axioms SeedProofs.Vm.SanityTraces.sanity_trap_bad_op
#print axioms SeedProofs.Vm.SanityTraces.sanity_trap_bad_field_all
#print axioms SeedProofs.Vm.SanityTraces.sanity_trap_mem_oob_oversized_env
#print axioms SeedProofs.Vm.SanityTraces.sanity_trap_mem_oob_straddle
#print axioms SeedProofs.Vm.SanityTraces.sanity_trap_mem_oob_wraparound
#print axioms SeedProofs.Vm.SanityTraces.sanity_trap_ro_write
#print axioms SeedProofs.Vm.SanityTraces.sanity_trap_div_zero
#print axioms SeedProofs.Vm.SanityTraces.sanity_oof
