namespace Metatheory.DetWasmRefl

/-- Narrow verified value representation (32-bit integers). -/
inductive Val where
  | i32 (v : UInt32)
deriving DecidableEq, Repr, BEq

/-- All 12 deterministic VM traps matching `core/src/wasm.rs::Trap`. -/
inductive Trap where
  | unreachable
  | outOfFuel
  | stackUnderflow
  | typeMismatch
  | badLocal
  | badGlobal
  | badFunc
  | badIndirectCall
  | outOfBounds
  | divByZero
  | intOverflow
  | callDepthExceeded
deriving DecidableEq, Repr, BEq

/-- Outcome of evaluating a narrow DetWasm module. -/
inductive VmOutcome where
  | ok (val : Option UInt32)
  | trap (t : Trap)
deriving DecidableEq, Repr, BEq

/-- Result of running a narrow DetWasm module, including exact fuel consumed. -/
structure RunResult where
  outcome : VmOutcome
  fuelUsed : Nat
deriving DecidableEq, Repr, BEq

/-- Binary decode errors for the narrow Wasm 1.0 subset. -/
inductive DecodeError where
  | badHeader
  | unexpectedEof
  | forbiddenFloat
  | forbiddenImport
  | forbiddenExtension (byte : UInt8)
  | unsupportedOpcode (byte : UInt8)
  | unsupportedSection (secId : UInt8)
  | badModule (msg : String)
deriving DecidableEq, Repr, BEq

/-- The 14 total symbolic i32 ALU operations matching `core/src/wasm_axioms.rs::SymbolicAluOp`. -/
inductive SymbolicAluOp where
  | i32Add
  | i32Sub
  | i32Mul
  | i32Xor
  | i32And
  | i32Or
  | i32Shl
  | i32ShrU
  | i32Eq
  | i32Ne
  | i32LtU
  | i32LeS
  | i32GeU
  | i32Eqz
deriving DecidableEq, Repr, BEq

/-- The 4 trapping i32 division and remainder operations. -/
inductive DivRemOp where
  | i32DivS
  | i32DivU
  | i32RemS
  | i32RemU
deriving DecidableEq, Repr, BEq

/-- Interpret a 32-bit unsigned integer as a two's-complement signed integer. -/
def toSigned32 (x : UInt32) : Int :=
  if x.toNat < 0x80000000 then (x.toNat : Int)
  else (x.toNat : Int) - 0x100000000

/-- Wrap an integer modulo 2^32 into `UInt32`. -/
def ofSigned32 (z : Int) : UInt32 :=
  UInt32.ofNat (Int.emod z 0x100000000).toNat

/-- Wasm 1.0 opcode byte for each `SymbolicAluOp`. -/
def SymbolicAluOp.opcodeByte : SymbolicAluOp → UInt8
  | .i32Eqz  => 0x45
  | .i32Eq   => 0x46
  | .i32Ne   => 0x47
  | .i32LtU  => 0x49
  | .i32LeS  => 0x4c
  | .i32GeU  => 0x4f
  | .i32Add  => 0x6a
  | .i32Sub  => 0x6b
  | .i32Mul  => 0x6c
  | .i32And  => 0x71
  | .i32Or   => 0x72
  | .i32Xor  => 0x73
  | .i32Shl  => 0x74
  | .i32ShrU => 0x76

/-- Decode a Wasm opcode byte into a `SymbolicAluOp`, if in the symbolic set. -/
def SymbolicAluOp.ofOpcodeByte : UInt8 → Option SymbolicAluOp
  | 0x45 => some .i32Eqz
  | 0x46 => some .i32Eq
  | 0x47 => some .i32Ne
  | 0x49 => some .i32LtU
  | 0x4c => some .i32LeS
  | 0x4f => some .i32GeU
  | 0x6a => some .i32Add
  | 0x6b => some .i32Sub
  | 0x6c => some .i32Mul
  | 0x71 => some .i32And
  | 0x72 => some .i32Or
  | 0x73 => some .i32Xor
  | 0x74 => some .i32Shl
  | 0x76 => some .i32ShrU
  | _    => none

theorem SymbolicAluOp.ofOpcodeByte_opcodeByte (op : SymbolicAluOp) :
    SymbolicAluOp.ofOpcodeByte op.opcodeByte = some op := by
  cases op <;> rfl

/-- Decode a Wasm opcode byte into a `DivRemOp`. -/
def DivRemOp.ofOpcodeByte : UInt8 → Option DivRemOp
  | 0x6d => some .i32DivS
  | 0x6e => some .i32DivU
  | 0x6f => some .i32RemS
  | 0x70 => some .i32RemU
  | _    => none

/-- Pure evaluation of each total `SymbolicAluOp`, matching `core/src/isa.rs` and `core/src/wasm_axioms.rs`. -/
def SymbolicAluOp.eval : SymbolicAluOp → UInt32 → UInt32 → UInt32
  | .i32Add,  a, b => a + b
  | .i32Sub,  a, b => a - b
  | .i32Mul,  a, b => a * b
  | .i32Xor,  a, b => a ^^^ b
  | .i32And,  a, b => a &&& b
  | .i32Or,   a, b => a ||| b
  | .i32Shl,  a, b => a <<< b
  | .i32ShrU, a, b => a >>> b
  | .i32Eq,   a, b => if a == b then 1 else 0
  | .i32Ne,   a, b => if a != b then 1 else 0
  | .i32LtU,  a, b => if a < b then 1 else 0
  | .i32LeS,  a, b => if toSigned32 a ≤ toSigned32 b then 1 else 0
  | .i32GeU,  a, b => if a ≥ b then 1 else 0
  | .i32Eqz,  a, _ => if a == 0 then 1 else 0

/-- Semantic model of `CONST_WASM_STEP (opByte, a, b)` from `core/src/wasm_axioms.rs`. -/
def wasmStepEval (opByte a b : UInt32) : UInt32 :=
  if opByte < 256 then
    match SymbolicAluOp.ofOpcodeByte opByte.toUInt8 with
    | some op => op.eval a b
    | none => 0
  else
    0

theorem wasmStepEval_symbolic (op : SymbolicAluOp) (a b : UInt32) :
    wasmStepEval op.opcodeByte.toUInt32 a b = op.eval a b := by
  cases op <;> rfl

/-- Evaluation of trapping i32 division and remainder ops matching `core/src/isa.rs`. -/
def DivRemOp.eval : DivRemOp → UInt32 → UInt32 → Except Trap UInt32
  | .i32DivS, a, b =>
    if b == 0 then .error .divByZero
    else if a == 0x80000000 && b == 0xffffffff then .error .intOverflow
    else .ok (ofSigned32 (Int.tdiv (toSigned32 a) (toSigned32 b)))
  | .i32DivU, a, b =>
    if b == 0 then .error .divByZero
    else .ok (a / b)
  | .i32RemS, a, b =>
    if b == 0 then .error .divByZero
    else if a == 0x80000000 && b == 0xffffffff then .ok 0
    else .ok (ofSigned32 (Int.tmod (toSigned32 a) (toSigned32 b)))
  | .i32RemU, a, b =>
    if b == 0 then .error .divByZero
    else .ok (a % b)

/-- All instructions in the narrow verified `DetWasm` fragment. -/
inductive NarrowOp where
  | unreachable
  | nop
  | block (endPc : Nat) (hasResult : Bool)
  | loop (hasResult : Bool)
  | if_ (elsePc : Option Nat) (endPc : Nat) (hasResult : Bool)
  | else_ (endPc : Nat)
  | end_
  | br (depth : Nat)
  | brIf (depth : Nat)
  | return_
  | drop
  | select
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | localTee (idx : Nat)
  | i32Const (v : UInt32)
  | alu (op : SymbolicAluOp)
  | divRem (op : DivRemOp)
deriving DecidableEq, Repr, BEq

structure FuncType where
  paramCount : Nat
  hasResult : Bool
deriving DecidableEq, Repr, BEq

inductive ExportKind where
  | func
  | table
  | memory
  | global
deriving DecidableEq, Repr, BEq

structure Export where
  name : String
  kind : ExportKind
  index : Nat
deriving DecidableEq, Repr, BEq

structure NarrowFunc where
  typeIdx : Nat
  paramCount : Nat
  hasResult : Bool
  localCount : Nat
  ops : Array NarrowOp
deriving DecidableEq, Repr, BEq

structure NarrowModule where
  types : Array FuncType
  funcs : Array NarrowFunc
  exports : Array Export
deriving DecidableEq, Repr, BEq

-- ============================================================================
-- Binary Wasm 1.0 MVP decoder for the narrow verified fragment
-- ============================================================================

private def maxLocals : Nat := 4096

private structure ByteReader where
  bytes : ByteArray
  pos : Nat

private abbrev DecodeM α := ByteReader → Except DecodeError (α × ByteReader)

private def ByteReader.remaining (r : ByteReader) : Nat :=
  r.bytes.size - r.pos

private def ByteReader.isEof (r : ByteReader) : Bool :=
  r.pos ≥ r.bytes.size

private def readU8 : DecodeM UInt8 := fun r =>
  if h : r.pos < r.bytes.size then
    .ok (r.bytes[r.pos], { r with pos := r.pos + 1 })
  else
    .error .unexpectedEof

private def readSlice (len : Nat) : DecodeM ByteArray := fun r =>
  if r.pos + len ≤ r.bytes.size then
    .ok (r.bytes.extract r.pos (r.pos + len), { r with pos := r.pos + len })
  else
    .error .unexpectedEof

private def readU32Loop : Nat → UInt32 → UInt32 → DecodeM UInt32
  | 0, _, _ => fun _ => .error (.badModule "u32 leb128 too long")
  | k + 1, res, shift => fun r => do
    let (b, r) ← readU8 r
    if shift == 28 && b > 0x0f then
      .error (.badModule "u32 leb128 overflow")
    else
      let res' := res ||| ((b &&& 0x7f).toUInt32 <<< shift)
      if (b &&& 0x80) == 0 then
        .ok (res', r)
      else
        readU32Loop k res' (shift + 7) r

private def readU32 : DecodeM UInt32 := fun r => do
  let (b0, r) ← readU8 r
  if (b0 &&& 0x80) == 0 then
    .ok (b0.toUInt32, r)
  else
    readU32Loop 4 (b0 &&& 0x7f).toUInt32 7 r

private def readSignedLoop (bits : Nat) (maxBytes : Nat) :
    Nat → Nat → UInt64 → DecodeM UInt64
  | 0, _, _ => fun _ => .error (.badModule "signed leb128 too long")
  | k + 1, idx, res => fun r => do
    let shift : Nat := 7 * idx
    let (b, r) ← readU8 r
    if idx + 1 == maxBytes then
      let rem : Nat := bits - shift
      let signMask : UInt8 := (1 : UInt8) <<< (rem - 1).toUInt8
      let unused : UInt8 := 0x7f &&& ~~~(((1 : UInt8) <<< rem.toUInt8) - 1)
      let sign := b &&& signMask
      let upper := b &&& unused
      if !((b &&& 0x80) == 0 && ((sign == 0 && upper == 0) || (sign != 0 && upper == unused))) then
        return ← .error (.badModule "signed leb128 overflow")
    let res' := res ||| ((b &&& 0x7f).toUInt64 <<< shift.toUInt64)
    let nextShift := shift + 7
    if (b &&& 0x80) == 0 then
      let out :=
        if nextShift < 64 && (b &&& 0x40) != 0 then
          res' ||| ((0xffffffffffffffff : UInt64) <<< nextShift.toUInt64)
        else
          res'
      .ok (out, r)
    else
      readSignedLoop bits maxBytes k (idx + 1) res' r

private def readSigned (bits : Nat) : DecodeM UInt64 := fun r => do
  let (b0, r) ← readU8 r
  if (b0 &&& 0x80) == 0 then
    let v := (b0 &&& 0x7f).toUInt64
    let v := if (b0 &&& 0x40) != 0 then v ||| ((0xffffffffffffffff : UInt64) <<< 7) else v
    .ok (v, r)
  else
    let maxBytes := (bits + 6) / 7
    readSignedLoop bits maxBytes (maxBytes - 1) 1 (b0 &&& 0x7f).toUInt64 r

private def readNarrowValType : DecodeM Unit := fun r => do
  let (b, r) ← readU8 r
  match b with
  | 0x7f => .ok ((), r)
  | 0x7d | 0x7c => .error .forbiddenFloat
  | 0x7b => .error (.forbiddenExtension 0xfd)
  | _ => .error (.badModule "unsupported value type in narrow fragment")

private def readName : DecodeM String := fun r => do
  let (len, r) ← readU32 r
  let (slice, r) ← readSlice len.toNat r
  match String.fromUTF8? slice with
  | some s => .ok (s, r)
  | none => .error (.badModule "invalid utf8 name")

private def isForbiddenFloatOp (b : UInt8) : Bool :=
  b == 0x2a || b == 0x2b || b == 0x38 || b == 0x39 || b == 0x43 || b == 0x44 ||
  (0x5b ≤ b && b ≤ 0x66) || (0x8b ≤ b && b ≤ 0xa6) || (0xa8 ≤ b && b ≤ 0xab) ||
  (0xae ≤ b && b ≤ 0xbf)

private def readBlockType (types : Array FuncType) : DecodeM Bool := fun r => do
  let (b, r1) ← readU8 r
  match b with
  | 0x40 => .ok (false, r1)
  | 0x7f => .ok (true, r1)
  | 0x7d | 0x7c => .error .forbiddenFloat
  | 0x7b => .error (.forbiddenExtension 0xfd)
  | 0x7e => .error (.badModule "i64 block type unsupported in narrow fragment")
  | _ =>
    let (raw, r2) ← readSigned 33 r
    if raw ≥ 0x8000000000000000 then
      .error (.badModule "invalid block type")
    else
      let idx := raw.toNat
      match types[idx]? with
      | none => .error (.badModule "block type out of range")
      | some ft =>
        if ft.paramCount ≠ 0 then
          .error (.badModule "block parameters unsupported")
        else
          .ok (ft.hasResult, r2)

private inductive CtrlKind where
  | func
  | block
  | loop
  | if_
deriving DecidableEq

private structure CtrlFrame where
  kind : CtrlKind
  opIdx : Nat
  elseIdx : Option Nat
  hasResult : Bool

private def readParamTypes : Nat → DecodeM Unit
  | 0 => fun r => .ok ((), r)
  | n + 1 => fun r => do
    let (_, r) ← readNarrowValType r
    readParamTypes n r

private def parseTypeEntries : Nat → Array FuncType → DecodeM (Array FuncType)
  | 0, acc => fun r => .ok (acc, r)
  | n + 1, acc => fun r => do
    let (tag, r) ← readU8 r
    if tag ≠ 0x60 then
      .error (.badModule "expected func type 0x60")
    else
      let (pCnt, r) ← readU32 r
      if pCnt.toNat > maxLocals then
        .error (.badModule "too many params")
      else
        let (_, r) ← readParamTypes pCnt.toNat r
        let (rCnt, r) ← readU32 r
        if rCnt.toNat > 1 then
          .error (.badModule "multi-value return unsupported")
        else if rCnt.toNat == 1 then
          let (_, r) ← readNarrowValType r
          parseTypeEntries n (acc.push { paramCount := pCnt.toNat, hasResult := true }) r
        else
          parseTypeEntries n (acc.push { paramCount := pCnt.toNat, hasResult := false }) r

private def parseFuncTypeIndices (numTypes : Nat) : Nat → Array Nat → DecodeM (Array Nat)
  | 0, acc => fun r => .ok (acc, r)
  | n + 1, acc => fun r => do
    let (tidx, r) ← readU32 r
    if tidx.toNat ≥ numTypes then
      .error (.badModule "function type index out of range")
    else
      parseFuncTypeIndices numTypes n (acc.push tidx.toNat) r

private def parseExports : Nat → Array Export → DecodeM (Array Export)
  | 0, acc => fun r => .ok (acc, r)
  | n + 1, acc => fun r => do
    let (name, r) ← readName r
    let (kindByte, r) ← readU8 r
    let kind ← match kindByte with
      | 0x00 => .ok ExportKind.func
      | 0x01 => .ok ExportKind.table
      | 0x02 => .ok ExportKind.memory
      | 0x03 => .ok ExportKind.global
      | _ => .error (.badModule "invalid export kind")
    let (idx, r) ← readU32 r
    parseExports n (acc.push { name := name, kind := kind, index := idx.toNat }) r

private def parseLocalDecls (paramCount : Nat) : Nat → Nat → DecodeM Nat
  | 0, localCnt => fun r => .ok (localCnt, r)
  | groups + 1, localCnt => fun r => do
    let (repeatCnt, r) ← readU32 r
    let (_, r) ← readNarrowValType r
    if paramCount + localCnt + repeatCnt.toNat > maxLocals then
      .error (.badModule "too many locals")
    else
      parseLocalDecls paramCount groups (localCnt + repeatCnt.toNat) r

private def parseFuncOps (types : Array FuncType) (totalLocals : Nat) :
    Nat → Array NarrowOp → List CtrlFrame → DecodeM (Array NarrowOp)
  | _, ops, [] => fun r => .ok (ops, r)
  | 0, _, _ :: _ => fun _ => .error .unexpectedEof
  | limit + 1, ops, ctrl => fun r => do
    let (byte, r) ← readU8 r
    if isForbiddenFloatOp byte then
      .error .forbiddenFloat
    else
      match byte with
      | 0x00 =>
        parseFuncOps types totalLocals limit (ops.push .unreachable) ctrl r
      | 0x01 =>
        parseFuncOps types totalLocals limit (ops.push .nop) ctrl r
      | 0x02 =>
        let (hasRes, r) ← readBlockType types r
        let opIdx := ops.size
        let ops' := ops.push (.block 0 hasRes)
        let frame : CtrlFrame := { kind := .block, opIdx := opIdx, elseIdx := none, hasResult := hasRes }
        parseFuncOps types totalLocals limit ops' (frame :: ctrl) r
      | 0x03 =>
        let (hasRes, r) ← readBlockType types r
        let opIdx := ops.size
        let ops' := ops.push (.loop hasRes)
        let frame : CtrlFrame := { kind := .loop, opIdx := opIdx, elseIdx := none, hasResult := hasRes }
        parseFuncOps types totalLocals limit ops' (frame :: ctrl) r
      | 0x04 =>
        let (hasRes, r) ← readBlockType types r
        let opIdx := ops.size
        let ops' := ops.push (.if_ none 0 hasRes)
        let frame : CtrlFrame := { kind := .if_, opIdx := opIdx, elseIdx := none, hasResult := hasRes }
        parseFuncOps types totalLocals limit ops' (frame :: ctrl) r
      | 0x05 =>
        match ctrl with
        | top :: rest =>
          if top.kind == .if_ && top.elseIdx.isNone then
            let ep := ops.size
            let top' := { top with elseIdx := some ep }
            parseFuncOps types totalLocals limit (ops.push (.else_ 0)) (top' :: rest) r
          else
            .error (.badModule "unexpected else")
        | [] => .error (.badModule "unexpected else")
      | 0x0b =>
        match ctrl with
        | [] => .error (.badModule "unexpected end")
        | frame :: rest =>
          let endPc := ops.size
          let opsPatched ← match frame.kind with
            | .block =>
              .ok (ops.set! frame.opIdx (.block endPc frame.hasResult))
            | .if_ =>
              if frame.elseIdx.isNone && frame.hasResult then
                .error (.badModule "if without else cannot return value")
              else
                let ops1 := ops.set! frame.opIdx (.if_ frame.elseIdx endPc frame.hasResult)
                let ops2 := match frame.elseIdx with
                  | some ep => ops1.set! ep (.else_ endPc)
                  | none => ops1
                .ok ops2
            | .loop | .func => .ok ops
          parseFuncOps types totalLocals limit (opsPatched.push .end_) rest r
      | 0x0c =>
        let (depth, r) ← readU32 r
        if depth.toNat ≥ ctrl.length then
          .error (.badModule "invalid branch depth")
        else
          parseFuncOps types totalLocals limit (ops.push (.br depth.toNat)) ctrl r
      | 0x0d =>
        let (depth, r) ← readU32 r
        if depth.toNat ≥ ctrl.length then
          .error (.badModule "invalid branch depth")
        else
          parseFuncOps types totalLocals limit (ops.push (.brIf depth.toNat)) ctrl r
      | 0x0f =>
        parseFuncOps types totalLocals limit (ops.push .return_) ctrl r
      | 0x1a =>
        parseFuncOps types totalLocals limit (ops.push .drop) ctrl r
      | 0x1b =>
        parseFuncOps types totalLocals limit (ops.push .select) ctrl r
      | 0x20 =>
        let (idx, r) ← readU32 r
        if idx.toNat ≥ totalLocals then
          .error (.badModule "local index out of range")
        else
          parseFuncOps types totalLocals limit (ops.push (.localGet idx.toNat)) ctrl r
      | 0x21 =>
        let (idx, r) ← readU32 r
        if idx.toNat ≥ totalLocals then
          .error (.badModule "local index out of range")
        else
          parseFuncOps types totalLocals limit (ops.push (.localSet idx.toNat)) ctrl r
      | 0x22 =>
        let (idx, r) ← readU32 r
        if idx.toNat ≥ totalLocals then
          .error (.badModule "local index out of range")
        else
          parseFuncOps types totalLocals limit (ops.push (.localTee idx.toNat)) ctrl r
      | 0x41 =>
        let (raw, r) ← readSigned 32 r
        parseFuncOps types totalLocals limit (ops.push (.i32Const raw.toUInt32)) ctrl r
      | 0xfc =>
        let (sub, _) ← readU32 r
        if sub ≤ 7 then .error .forbiddenFloat
        else .error (.forbiddenExtension 0xfc)
      | 0xfd => .error (.forbiddenExtension 0xfd)
      | 0xfe => .error (.forbiddenExtension 0xfe)
      | other =>
        match SymbolicAluOp.ofOpcodeByte other with
        | some symOp =>
          parseFuncOps types totalLocals limit (ops.push (.alu symOp)) ctrl r
        | none =>
          match DivRemOp.ofOpcodeByte other with
          | some divOp =>
            parseFuncOps types totalLocals limit (ops.push (.divRem divOp)) ctrl r
          | none => .error (.unsupportedOpcode other)

private def parseFuncBody (body : ByteArray) (typeIdx : Nat) (types : Array FuncType) :
    Except DecodeError NarrowFunc := do
  let ft ← match types[typeIdx]? with
    | some ft => .ok ft
    | none => .error (.badModule "function type index out of range")
  let r0 : ByteReader := { bytes := body, pos := 0 }
  let (groupCnt, r1) ← readU32 r0
  let (localCnt, r2) ← parseLocalDecls ft.paramCount groupCnt.toNat 0 r1
  let totalLocals := ft.paramCount + localCnt
  let rootCtrl : CtrlFrame := { kind := .func, opIdx := 0, elseIdx := none, hasResult := ft.hasResult }
  let (ops, r3) ← parseFuncOps types totalLocals (body.size + 1) #[] [rootCtrl] r2
  if !r3.isEof then
    .error (.badModule "trailing bytes in function body")
  else
    .ok {
      typeIdx := typeIdx
      paramCount := ft.paramCount
      hasResult := ft.hasResult
      localCount := localCnt
      ops := ops
    }

private def parseCodeBodies (types : Array FuncType) :
    List Nat → Array NarrowFunc → DecodeM (Array NarrowFunc)
  | [], acc => fun r => .ok (acc, r)
  | tidx :: rest, acc => fun r => do
    let (bodyLen, r) ← readU32 r
    let (body, r) ← readSlice bodyLen.toNat r
    let fn ← parseFuncBody body tidx types
    parseCodeBodies types rest (acc.push fn) r

private structure ParseState where
  types : Array FuncType
  funcTypes : Array Nat
  funcs : Array NarrowFunc
  exports : Array Export
  lastSection : UInt8

private def parseSections : Nat → ParseState → ByteReader → Except DecodeError ParseState
  | 0, st, r =>
    if r.isEof then .ok st else .error .unexpectedEof
  | limit + 1, st, r =>
    if r.isEof then
      .ok st
    else do
      let (secId, r) ← readU8 r
      let (secLen, r) ← readU32 r
      let (payload, r) ← readSlice secLen.toNat r
      if secId == 0 then
        parseSections limit st r
      else if secId == 2 then
        .error .forbiddenImport
      else if !(secId > st.lastSection) then
        .error (.badModule "out-of-order or duplicate section")
      else
        let sr0 : ByteReader := { bytes := payload, pos := 0 }
        let (st', srEnd) ← match secId with
          | 1 => do
            let (cnt, sr1) ← readU32 sr0
            let (ts, sr2) ← parseTypeEntries cnt.toNat st.types sr1
            .ok ({ st with types := ts, lastSection := secId }, sr2)
          | 3 => do
            let (cnt, sr1) ← readU32 sr0
            let (fts, sr2) ← parseFuncTypeIndices st.types.size cnt.toNat st.funcTypes sr1
            .ok ({ st with funcTypes := fts, lastSection := secId }, sr2)
          | 7 => do
            let (cnt, sr1) ← readU32 sr0
            let (exps, sr2) ← parseExports cnt.toNat st.exports sr1
            .ok ({ st with exports := exps, lastSection := secId }, sr2)
          | 10 => do
            let (cnt, sr1) ← readU32 sr0
            if cnt.toNat ≠ st.funcTypes.size then
              .error (.badModule "code count mismatch")
            else
              let (fns, sr2) ← parseCodeBodies st.types st.funcTypes.toList st.funcs sr1
              .ok ({ st with funcs := fns, lastSection := secId }, sr2)
          | other =>
            .error (.unsupportedSection other)
        if !srEnd.isEof then
          .error (.badModule "trailing bytes in section")
        else
          parseSections limit st' r

private def hasWasmMagic (bytes : ByteArray) : Bool :=
  if h : bytes.size ≥ 8 then
    bytes[0] == 0x00 && bytes[1] == 0x61 && bytes[2] == 0x73 && bytes[3] == 0x6d &&
    bytes[4] == 0x01 && bytes[5] == 0x00 && bytes[6] == 0x00 && bytes[7] == 0x00
  else
    false

private def validateExports (numFuncs : Nat) (exports : Array Export) : Bool :=
  exports.all fun exp =>
    match exp.kind with
    | .func => exp.index < numFuncs
    | .table | .memory | .global => false

/-- Decode a Wasm 1.0 MVP binary belonging to the narrow verified DetWasm fragment. -/
def decodeNarrowWasm (bytes : ByteArray) : Except DecodeError NarrowModule := do
  if !hasWasmMagic bytes then
    .error .badHeader
  else
    let init : ParseState := {
      types := #[]
      funcTypes := #[]
      funcs := #[]
      exports := #[]
      lastSection := 0
    }
    let st ← parseSections (bytes.size + 1) init { bytes := bytes, pos := 8 }
    if st.funcs.size ≠ st.funcTypes.size then
      .error (.badModule "missing code section")
    else if !validateExports st.funcs.size st.exports then
      .error (.badModule "export index out of range")
    else
      .ok { types := st.types, funcs := st.funcs, exports := st.exports }

-- ============================================================================
-- Fuel-metered small-step evaluator matching `core/src/wasm.rs::eval_module_bytes`
-- ============================================================================

structure Label where
  targetPc : Nat
  stackHeight : Nat
  brHasResult : Bool
  resultHasVal : Bool
  isLoop : Bool
deriving DecidableEq, Repr, BEq

def Label.mkBlock (targetPc stackHeight : Nat) (hasResult : Bool) : Label :=
  { targetPc := targetPc, stackHeight := stackHeight, brHasResult := hasResult, resultHasVal := hasResult, isLoop := false }

def Label.mkLoop (targetPc stackHeight : Nat) (hasResult : Bool) : Label :=
  { targetPc := targetPc, stackHeight := stackHeight, brHasResult := false, resultHasVal := hasResult, isLoop := true }

/-- Execution state for the single-function narrow VM (stack and labels have top at head). -/
structure VmState where
  pc : Nat
  stack : List UInt32
  locals : Array UInt32
  labels : List Label
deriving DecidableEq, Repr, BEq

inductive StepOutcome where
  | cont (st : VmState)
  | done (out : VmOutcome)
deriving DecidableEq, Repr, BEq

private def checkBlockEnd (stack : List UInt32) (lbl : Label) : Except Trap Unit :=
  if lbl.resultHasVal then
    if stack.length < lbl.stackHeight + 1 then .error .stackUnderflow
    else if stack.length ≠ lbl.stackHeight + 1 then .error .typeMismatch
    else .ok ()
  else
    if stack.length ≠ lbl.stackHeight then .error .typeMismatch
    else .ok ()

private def finishFrame (hasResult : Bool) (stack : List UInt32) : VmOutcome :=
  if hasResult then .ok stack.head? else .ok none

private def doBranch (hasResult : Bool) (depth : Nat) (st : VmState) : StepOutcome :=
  match st.labels[depth]? with
  | none => .done (.trap .unreachable)
  | some target =>
    let stackRes : Except Trap (List UInt32) :=
      if target.brHasResult then
        if st.stack.length ≤ target.stackHeight then
          .error .stackUnderflow
        else
          match st.stack with
          | [] => .error .stackUnderflow
          | val :: rest =>
            let kept := rest.drop (rest.length - target.stackHeight)
            .ok (val :: kept)
      else
        .ok (st.stack.drop (st.stack.length - target.stackHeight))
    match stackRes with
    | .error t => .done (.trap t)
    | .ok stack' =>
      if target.isLoop then
        .cont { st with pc := target.targetPc, stack := stack', labels := st.labels.drop depth }
      else
        let labels' := st.labels.drop (depth + 1)
        if labels'.isEmpty then
          .done (finishFrame hasResult stack')
        else
          .cont { st with pc := target.targetPc, stack := stack', labels := labels' }

/-- Execute one instruction (fuel accounting happens in `runSteps` before calling `stepOne`). -/
def stepOne (ops : Array NarrowOp) (hasResult : Bool) (st : VmState) : StepOutcome :=
  match ops[st.pc]? with
  | none => .done (.trap .unreachable)
  | some op =>
    let nextPc := st.pc + 1
    let st1 := { st with pc := nextPc }
    match op with
    | .unreachable => .done (.trap .unreachable)
    | .nop => .cont st1
    | .block endPc res =>
      .cont { st1 with labels := Label.mkBlock (endPc + 1) st.stack.length res :: st.labels }
    | .loop res =>
      .cont { st1 with labels := Label.mkLoop nextPc st.stack.length res :: st.labels }
    | .if_ elsePc endPc res =>
      match st.stack with
      | [] => .done (.trap .stackUnderflow)
      | cond :: rest =>
        match elsePc with
        | some ep =>
          let lbl := Label.mkBlock (endPc + 1) rest.length res
          let targetPc := if cond == 0 then ep + 1 else nextPc
          .cont { st with pc := targetPc, stack := rest, labels := lbl :: st.labels }
        | none =>
          if cond ≠ 0 then
            let lbl := Label.mkBlock (endPc + 1) rest.length res
            .cont { st with pc := nextPc, stack := rest, labels := lbl :: st.labels }
          else
            .cont { st with pc := endPc + 1, stack := rest }
    | .else_ endPc =>
      match st.labels with
      | [] => .done (.trap .unreachable)
      | lbl :: restLabels =>
        match checkBlockEnd st.stack lbl with
        | .error t => .done (.trap t)
        | .ok () => .cont { st with pc := endPc + 1, labels := restLabels }
    | .end_ =>
      match st.labels with
      | [] => .done (.trap .unreachable)
      | lbl :: restLabels =>
        match checkBlockEnd st.stack lbl with
        | .error t => .done (.trap t)
        | .ok () =>
          if restLabels.isEmpty then
            .done (finishFrame hasResult st.stack)
          else
            .cont { st1 with labels := restLabels }
    | .br depth => doBranch hasResult depth st1
    | .brIf depth =>
      match st.stack with
      | [] => .done (.trap .stackUnderflow)
      | cond :: rest =>
        let stPop := { st1 with stack := rest }
        if cond ≠ 0 then doBranch hasResult depth stPop else .cont stPop
    | .return_ =>
      match st.labels with
      | [] => .done (.trap .unreachable)
      | _ => doBranch hasResult (st.labels.length - 1) st1
    | .drop =>
      match st.stack with
      | [] => .done (.trap .stackUnderflow)
      | _ :: rest => .cont { st1 with stack := rest }
    | .select =>
      match st.stack with
      | cond :: v2 :: v1 :: rest =>
        .cont { st1 with stack := (if cond ≠ 0 then v1 else v2) :: rest }
      | _ => .done (.trap .stackUnderflow)
    | .localGet idx =>
      match st.locals[idx]? with
      | some v => .cont { st1 with stack := v :: st.stack }
      | none => .done (.trap .badLocal)
    | .localSet idx =>
      match st.stack with
      | [] => .done (.trap .stackUnderflow)
      | v :: rest =>
        if idx < st.locals.size then
          .cont { st1 with stack := rest, locals := st.locals.set! idx v }
        else
          .done (.trap .badLocal)
    | .localTee idx =>
      match st.stack with
      | [] => .done (.trap .stackUnderflow)
      | v :: _ =>
        if idx < st.locals.size then
          .cont { st1 with locals := st.locals.set! idx v }
        else
          .done (.trap .badLocal)
    | .i32Const v => .cont { st1 with stack := v :: st.stack }
    | .alu .i32Eqz =>
      match st.stack with
      | [] => .done (.trap .stackUnderflow)
      | a :: rest => .cont { st1 with stack := (SymbolicAluOp.i32Eqz.eval a 0) :: rest }
    | .alu symOp =>
      match st.stack with
      | b :: a :: rest => .cont { st1 with stack := (symOp.eval a b) :: rest }
      | _ => .done (.trap .stackUnderflow)
    | .divRem divOp =>
      match st.stack with
      | b :: a :: rest =>
        match divOp.eval a b with
        | .ok res => .cont { st1 with stack := res :: rest }
        | .error t => .done (.trap t)
      | _ => .done (.trap .stackUnderflow)

/-- Run at most `fuel` single-step transitions, charging 1 fuel before each instruction. -/
def runSteps (ops : Array NarrowOp) (hasResult : Bool) : Nat → VmState → Nat → RunResult
  | 0, _, used => { outcome := .trap .outOfFuel, fuelUsed := used }
  | fuel + 1, st, used =>
    match stepOne ops hasResult st with
    | .done out => { outcome := out, fuelUsed := used + 1 }
    | .cont st' => runSteps ops hasResult fuel st' (used + 1)

private def findExportByName (exports : Array Export) (name : String) : Option Export :=
  exports.find? fun e => e.kind == .func && e.name == name

private def resolveEntryExport (exports : Array Export) : Option Export :=
  (findExportByName exports "check")
    <|> (findExportByName exports "run")
    <|> (findExportByName exports "search")
    <|> (exports.find? fun e => e.kind == .func)

private def readU32Le (input : ByteArray) : Option UInt32 :=
  if h : input.size = 4 then
    let b0 := input[0]'(by omega)
    let b1 := input[1]'(by omega)
    let b2 := input[2]'(by omega)
    let b3 := input[3]'(by omega)
    some (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24))
  else
    none

/-- Fuel-independent entry lookup, argument decoding, and initial VM state construction. -/
def prepareEntry (m : NarrowModule) (input : ByteArray) : Except Trap (NarrowFunc × VmState) :=
  match resolveEntryExport m.exports with
  | none => .error .badFunc
  | some exp =>
    match m.funcs[exp.index]? with
    | none => .error .badFunc
    | some fn =>
      let args : Array UInt32 :=
        match readU32Le input with
        | some v => #[v]
        | none => #[]
      if args.size ≠ fn.paramCount then
        .error .typeMismatch
      else
        let locals := args ++ Array.replicate fn.localCount (0 : UInt32)
        let rootLabel := Label.mkBlock fn.ops.size 0 fn.hasResult
        .ok (fn, { pc := 0, stack := [], locals := locals, labels := [rootLabel] })

/-- Evaluate a decoded narrow DetWasm module on `input` with a `fuel` budget. -/
def evalNarrowBytes (m : NarrowModule) (input : ByteArray) (fuel : Nat) : RunResult :=
  match prepareEntry m input with
  | .error t => { outcome := .trap t, fuelUsed := 0 }
  | .ok (fn, initSt) => runSteps fn.ops fn.hasResult fuel initSt 0

/-- End-to-end reflection oracle: decode raw `.wasm` bytes and evaluate on `(input, fuel)`. -/
def evalWasmBytesOracle (wasmBytes inputBytes : ByteArray) (fuel : Nat) :
    Except DecodeError RunResult :=
  match decodeNarrowWasm wasmBytes with
  | .error e => .error e
  | .ok mod => .ok (evalNarrowBytes mod inputBytes fuel)

-- ============================================================================
-- Formal Metatheory Theorems (ZERO sorry, ZERO native_decide)
-- ============================================================================

/-- Decoding is deterministic: identical byte sequences produce identical decode results. -/
theorem decode_deterministic (b1 b2 : ByteArray) (h : b1 = b2) :
    decodeNarrowWasm b1 = decodeNarrowWasm b2 := by
  subst h
  rfl

private theorem finishFrame_ne_outOfFuel (hasResult : Bool) (stack : List UInt32) :
    finishFrame hasResult stack ≠ .trap .outOfFuel := by
  unfold finishFrame
  split <;> intro h <;> cases h

private theorem checkBlockEnd_ne_outOfFuel (stack : List UInt32) (lbl : Label) :
    checkBlockEnd stack lbl ≠ .error .outOfFuel := by
  unfold checkBlockEnd
  split
  · split
    · intro h; cases h
    · split <;> intro h <;> cases h
  · split <;> intro h <;> cases h

private theorem doBranch_ne_outOfFuel (hasResult : Bool) (depth : Nat) (st : VmState) :
    doBranch hasResult depth st ≠ .done (.trap .outOfFuel) := by
  unfold doBranch
  split
  · intro h; cases h
  · dsimp only
    split
    · rename_i hRes
      intro h; injection h with h1; injection h1 with h2; subst h2
      split at hRes
      · split at hRes
        · cases hRes
        · split at hRes <;> cases hRes
      · cases hRes
    · split
      · intro h; cases h
      · split
        · intro h; injection h with h'; exact finishFrame_ne_outOfFuel _ _ h'
        · intro h; cases h

private theorem divRem_eval_ne_outOfFuel (op : DivRemOp) (a b : UInt32) :
    op.eval a b ≠ .error .outOfFuel := by
  cases op <;> simp only [DivRemOp.eval] <;> repeat (split <;> try (intro h; cases h))

/-- `stepOne` never emits `Trap.outOfFuel` (only fuel exhaustion in `runSteps` can). -/
theorem stepOne_ne_outOfFuel (ops : Array NarrowOp) (hasResult : Bool) (st : VmState) :
    stepOne ops hasResult st ≠ .done (.trap .outOfFuel) := by
  unfold stepOne
  cases ops[st.pc]? with
  | none => intro h; cases h
  | some op =>
    dsimp only
    cases op with
    | unreachable => intro h; cases h
    | nop => intro h; cases h
    | block _ _ => intro h; cases h
    | loop _ => intro h; cases h
    | if_ elsePc endPc res =>
      dsimp only
      split
      · intro h; cases h
      · split
        · intro h; cases h
        · split <;> intro h <;> cases h
    | else_ endPc =>
      dsimp only
      split
      · intro h; cases h
      · split
        · rename_i hChk
          intro h; injection h with h1; injection h1 with h2; subst h2
          exact checkBlockEnd_ne_outOfFuel _ _ hChk
        · intro h; cases h
    | end_ =>
      dsimp only
      split
      · intro h; cases h
      · split
        · rename_i hChk
          intro h; injection h with h1; injection h1 with h2; subst h2
          exact checkBlockEnd_ne_outOfFuel _ _ hChk
        · split
          · intro h; injection h with h'; exact finishFrame_ne_outOfFuel _ _ h'
          · intro h; cases h
    | br depth => exact doBranch_ne_outOfFuel hasResult depth _
    | brIf depth =>
      dsimp only
      split
      · intro h; cases h
      · split
        · exact doBranch_ne_outOfFuel hasResult depth _
        · intro h; cases h
    | return_ =>
      dsimp only
      split
      · intro h; cases h
      · exact doBranch_ne_outOfFuel hasResult _ _
    | drop =>
      dsimp only
      split <;> intro h <;> cases h
    | select =>
      dsimp only
      split <;> intro h <;> cases h
    | localGet idx =>
      dsimp only
      split <;> intro h <;> cases h
    | localSet idx =>
      dsimp only
      split
      · intro h; cases h
      · split <;> intro h <;> cases h
    | localTee idx =>
      dsimp only
      split
      · intro h; cases h
      · split <;> intro h <;> cases h
    | i32Const _ => intro h; cases h
    | alu symOp =>
      cases symOp <;> (dsimp only; split <;> intro h <;> cases h)
    | divRem divOp =>
      dsimp only
      split
      · split
        · intro h; cases h
        · rename_i hDiv
          intro h; injection h with h1; injection h1 with h2; subst h2
          exact divRem_eval_ne_outOfFuel _ _ _ hDiv
      · intro h; cases h

/-- `prepareEntry` never emits `Trap.outOfFuel`. -/
theorem prepareEntry_ne_outOfFuel (m : NarrowModule) (input : ByteArray) :
    prepareEntry m input ≠ .error .outOfFuel := by
  unfold prepareEntry
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · dsimp only
      split <;> (split <;> intro h <;> cases h)

/-- Exact fuel upper bound for `runSteps`. -/
theorem runSteps_fuelUsed_le (ops : Array NarrowOp) (hasResult : Bool) :
    ∀ (fuel : Nat) (st : VmState) (used : Nat),
      (runSteps ops hasResult fuel st used).fuelUsed ≤ used + fuel
  | 0, _, used => by simp [runSteps]
  | fuel + 1, st, used => by
    simp only [runSteps]
    cases h : stepOne ops hasResult st with
    | done out =>
      dsimp only
      omega
    | cont st' =>
      dsimp only
      have ih := runSteps_fuelUsed_le ops hasResult fuel st' (used + 1)
      omega

/-- Exact fuel consumption when `runSteps` runs out of fuel. -/
theorem runSteps_outOfFuel_exact (ops : Array NarrowOp) (hasResult : Bool) :
    ∀ (fuel : Nat) (st : VmState) (used : Nat),
      (runSteps ops hasResult fuel st used).outcome = .trap .outOfFuel →
      (runSteps ops hasResult fuel st used).fuelUsed = used + fuel
  | 0, _, used, _ => by simp [runSteps]
  | fuel + 1, st, used, hOut => by
    simp only [runSteps] at hOut ⊢
    cases h : stepOne ops hasResult st with
    | done out =>
      rw [h] at hOut
      dsimp only at hOut
      exfalso
      apply stepOne_ne_outOfFuel ops hasResult st
      rw [h, hOut]
    | cont st' =>
      rw [h] at hOut
      dsimp only at hOut ⊢
      have ih := runSteps_outOfFuel_exact ops hasResult fuel st' (used + 1) hOut
      omega

/-- Core small-step fuel monotonicity: any two non-`OutOfFuel` runs from the same state agree on outcome. -/
theorem runSteps_fuel_monotonicity (ops : Array NarrowOp) (hasResult : Bool) :
    ∀ (f1 f2 : Nat) (st : VmState) (u1 u2 : Nat),
      (runSteps ops hasResult f1 st u1).outcome ≠ .trap .outOfFuel →
      (runSteps ops hasResult f2 st u2).outcome ≠ .trap .outOfFuel →
      (runSteps ops hasResult f1 st u1).outcome = (runSteps ops hasResult f2 st u2).outcome
  | 0, _, _, _, _, h1, _ => by simp [runSteps] at h1
  | _ + 1, 0, _, _, _, _, h2 => by simp [runSteps] at h2
  | f1 + 1, f2 + 1, st, u1, u2, h1, h2 => by
    simp only [runSteps] at h1 h2 ⊢
    cases h : stepOne ops hasResult st with
    | done out => rfl
    | cont st' =>
      rw [h] at h1 h2
      exact runSteps_fuel_monotonicity ops hasResult f1 f2 st' (u1 + 1) (u2 + 1) h1 h2

/-- Stronger fuel preservation: increasing fuel beyond a terminating run preserves both `outcome` and `fuelUsed`. -/
theorem runSteps_fuel_preserve (ops : Array NarrowOp) (hasResult : Bool) :
    ∀ (f1 f2 : Nat) (st : VmState) (u : Nat),
      f1 ≤ f2 →
      (runSteps ops hasResult f1 st u).outcome ≠ .trap .outOfFuel →
      runSteps ops hasResult f2 st u = runSteps ops hasResult f1 st u
  | 0, _, _, _, _, h1 => by simp [runSteps] at h1
  | f1 + 1, 0, _, _, hle, _ => by omega
  | f1 + 1, f2 + 1, st, u, hle, h1 => by
    simp only [runSteps] at h1 ⊢
    cases h : stepOne ops hasResult st with
    | done out => rfl
    | cont st' =>
      rw [h] at h1
      exact runSteps_fuel_preserve ops hasResult f1 f2 st' (u + 1) (Nat.le_of_succ_le_succ hle) h1

/-- Fuel monotonicity for `evalNarrowBytes` matching `WasmAxiomKind::FuelMonotonicity`. -/
theorem fuel_monotonicity (m : NarrowModule) (inp : ByteArray) (f1 f2 : Nat)
    (h1 : (evalNarrowBytes m inp f1).outcome ≠ .trap .outOfFuel)
    (h2 : (evalNarrowBytes m inp f2).outcome ≠ .trap .outOfFuel) :
    (evalNarrowBytes m inp f1).outcome = (evalNarrowBytes m inp f2).outcome := by
  unfold evalNarrowBytes at h1 h2 ⊢
  cases hPrep : prepareEntry m inp with
  | error t => rfl
  | ok pair =>
    rw [hPrep] at h1 h2
    exact runSteps_fuel_monotonicity pair.1.ops pair.1.hasResult f1 f2 pair.2 0 0 h1 h2

/-- Stronger monotonicity: adding extra fuel leaves both `outcome` and `fuelUsed` unchanged. -/
theorem evalNarrowBytes_fuel_preserve (m : NarrowModule) (inp : ByteArray) (f1 f2 : Nat)
    (hle : f1 ≤ f2)
    (h1 : (evalNarrowBytes m inp f1).outcome ≠ .trap .outOfFuel) :
    evalNarrowBytes m inp f2 = evalNarrowBytes m inp f1 := by
  unfold evalNarrowBytes at h1 ⊢
  cases hPrep : prepareEntry m inp with
  | error t => rfl
  | ok pair =>
    rw [hPrep] at h1
    exact runSteps_fuel_preserve pair.1.ops pair.1.hasResult f1 f2 pair.2 0 hle h1

/-- Zero-fuel theorem matching `WasmAxiomKind::OutOfFuelZero`. -/
theorem out_of_fuel_zero (m : NarrowModule) (inp : ByteArray) (f : Nat) (v : Option UInt32)
    (hok : (evalNarrowBytes m inp f).outcome = .ok v) :
    (evalNarrowBytes m inp 0).outcome = .trap .outOfFuel := by
  unfold evalNarrowBytes at hok ⊢
  cases hPrep : prepareEntry m inp with
  | error t =>
    rw [hPrep] at hok
    cases hok
  | ok pair =>
    rfl

/-- Fuel consumed never exceeds the fuel budget. -/
theorem evalNarrowBytes_fuel_bound (m : NarrowModule) (inp : ByteArray) (fuel : Nat) :
    (evalNarrowBytes m inp fuel).fuelUsed ≤ fuel := by
  unfold evalNarrowBytes
  cases prepareEntry m inp with
  | error t => simp
  | ok pair =>
    have h := runSteps_fuelUsed_le pair.1.ops pair.1.hasResult fuel pair.2 0
    simpa using h

/-- An `OutOfFuel` outcome consumes exactly the entire fuel budget. -/
theorem evalNarrowBytes_outOfFuel_exact (m : NarrowModule) (inp : ByteArray) (fuel : Nat)
    (hOof : (evalNarrowBytes m inp fuel).outcome = .trap .outOfFuel) :
    (evalNarrowBytes m inp fuel).fuelUsed = fuel := by
  unfold evalNarrowBytes at hOof ⊢
  cases hPrep : prepareEntry m inp with
  | error t =>
    rw [hPrep] at hOof
    simp only at hOof
    exfalso
    apply prepareEntry_ne_outOfFuel m inp
    cases hOof
    exact hPrep
  | ok pair =>
    rw [hPrep] at hOof
    have h := runSteps_outOfFuel_exact pair.1.ops pair.1.hasResult fuel pair.2 0 hOof
    simpa using h

/-- RHS specification of each of the 14 `WasmAxiomKind::AluIdentity` axioms. -/
def aluIdentitySpec (op : SymbolicAluOp) (a : UInt32) : Prop :=
  let b := op.opcodeByte.toUInt32
  match op with
  | .i32Add | .i32Shl | .i32ShrU => wasmStepEval b a 0 = a
  | .i32Mul                      => wasmStepEval b a 1 = a
  | .i32Sub | .i32Xor            => wasmStepEval b a a = 0
  | .i32And | .i32Or             => wasmStepEval b a a = a
  | .i32Eq | .i32LeS | .i32GeU   => wasmStepEval b a a = 1
  | .i32Ne | .i32LtU             => wasmStepEval b a a = 0
  | .i32Eqz                      => wasmStepEval b a 0 = wasmStepEval SymbolicAluOp.i32Eq.opcodeByte.toUInt32 a 0

/-- Soundness of all 14 `WasmAxiomKind::AluIdentity` axioms for all 32-bit words `a`. -/
theorem alu_identity_sound (op : SymbolicAluOp) (a : UInt32) : aluIdentitySpec op a := by
  cases op with
  | i32Add =>
    simp [aluIdentitySpec, wasmStepEval_symbolic, SymbolicAluOp.eval, UInt32.add_zero]
  | i32Shl =>
    simp [aluIdentitySpec, wasmStepEval_symbolic, SymbolicAluOp.eval, UInt32.shiftLeft_zero]
  | i32ShrU =>
    simp [aluIdentitySpec, wasmStepEval_symbolic, SymbolicAluOp.eval, UInt32.shiftRight_zero]
  | i32Mul =>
    simp [aluIdentitySpec, wasmStepEval_symbolic, SymbolicAluOp.eval, UInt32.mul_one]
  | i32Sub =>
    simp [aluIdentitySpec, wasmStepEval_symbolic, SymbolicAluOp.eval, UInt32.sub_self]
  | i32Xor =>
    simp [aluIdentitySpec, wasmStepEval_symbolic, SymbolicAluOp.eval, UInt32.xor_self]
  | i32And =>
    simp [aluIdentitySpec, wasmStepEval_symbolic, SymbolicAluOp.eval, UInt32.and_self]
  | i32Or =>
    simp [aluIdentitySpec, wasmStepEval_symbolic, SymbolicAluOp.eval, UInt32.or_self]
  | i32Eq =>
    simp [aluIdentitySpec, wasmStepEval_symbolic, SymbolicAluOp.eval]
  | i32LeS =>
    simp [aluIdentitySpec, wasmStepEval_symbolic, SymbolicAluOp.eval]
  | i32GeU =>
    simp [aluIdentitySpec, wasmStepEval_symbolic, SymbolicAluOp.eval]
  | i32Ne =>
    simp [aluIdentitySpec, wasmStepEval_symbolic, SymbolicAluOp.eval]
  | i32LtU =>
    simp [aluIdentitySpec, wasmStepEval_symbolic, SymbolicAluOp.eval, UInt32.lt_irrefl]
  | i32Eqz =>
    simp [aluIdentitySpec, wasmStepEval_symbolic, SymbolicAluOp.eval]

/-- Soundness of concrete `WasmAxiomKind::AluStepEval` evaluation. -/
theorem alu_step_eval_sound (op : SymbolicAluOp) (a b : UInt32) :
    wasmStepEval op.opcodeByte.toUInt32 a b = op.eval a b :=
  wasmStepEval_symbolic op a b

/-- Reflection soundness: the concrete `(wasmBytes, inputBytes, fuel)` reflection oracle agrees
identically with `decodeNarrowWasm` followed by `evalNarrowBytes`, preserving decode errors,
traps, `OutOfFuel`, and exact fuel bounds. -/
theorem wasm_eval_reflection_sound (wasmBytes inputBytes : ByteArray) (fuel : Nat) :
    (∀ err, decodeNarrowWasm wasmBytes = .error err →
      evalWasmBytesOracle wasmBytes inputBytes fuel = .error err) ∧
    (∀ mod, decodeNarrowWasm wasmBytes = .ok mod →
      ∃ res,
        evalWasmBytesOracle wasmBytes inputBytes fuel = .ok res ∧
        res = evalNarrowBytes mod inputBytes fuel ∧
        res.fuelUsed ≤ fuel ∧
        (res.outcome = .trap .outOfFuel → res.fuelUsed = fuel) ∧
        (∀ v, res.outcome = .ok v → (evalNarrowBytes mod inputBytes 0).outcome = .trap .outOfFuel)) := by
  constructor
  · intro err hErr
    simp [evalWasmBytesOracle, hErr]
  · intro mod hOk
    refine ⟨evalNarrowBytes mod inputBytes fuel, ?_, rfl, ?_, ?_, ?_⟩
    · simp [evalWasmBytesOracle, hOk]
    · exact evalNarrowBytes_fuel_bound mod inputBytes fuel
    · exact evalNarrowBytes_outOfFuel_exact mod inputBytes fuel
    · intro v hVal
      exact out_of_fuel_zero mod inputBytes fuel v hVal

-- ============================================================================
-- `wasm.mem`: Bounded Linear Memory + Bulk Memory Operations + Extra i32 ALU
-- ============================================================================

/-- Maximum linear memory pages matching `core/src/wasm.rs::MAX_MEM_PAGES`. -/
def maxMemPages : Nat := 64

/-- WebAssembly linear memory page size (64 KiB) matching `core/src/wasm.rs::PAGE_SIZE`. -/
def pageSize : Nat := 65536

/-- Additional total `i32` ALU operations in `wasm.mem` matching `core/src/isa.rs`. -/
inductive MemExtraAluOp where
  | i32LtS
  | i32GtS
  | i32GtU
  | i32LeU
  | i32GeS
  | i32ShrS
deriving DecidableEq, Repr, BEq

def MemExtraAluOp.ofOpcodeByte : UInt8 → Option MemExtraAluOp
  | 0x48 => some .i32LtS
  | 0x4a => some .i32GtS
  | 0x4b => some .i32GtU
  | 0x4d => some .i32LeU
  | 0x4e => some .i32GeS
  | 0x75 => some .i32ShrS
  | _    => none

def MemExtraAluOp.eval : MemExtraAluOp → UInt32 → UInt32 → UInt32
  | .i32LtS,  a, b => if toSigned32 a < toSigned32 b then 1 else 0
  | .i32GtS,  a, b => if toSigned32 a > toSigned32 b then 1 else 0
  | .i32GtU,  a, b => if a > b then 1 else 0
  | .i32LeU,  a, b => if a ≤ b then 1 else 0
  | .i32GeS,  a, b => if toSigned32 a ≥ toSigned32 b then 1 else 0
  | .i32ShrS, a, b =>
    let s : Nat := (b &&& 31).toNat
    if a < 0x80000000 then
      a >>> s.toUInt32
    else if s == 0 then
      a
    else
      (a >>> s.toUInt32) ||| ((0xffffffff : UInt32) <<< (32 - s).toUInt32)

/-- `i32` linear memory load kinds matching `core/src/wasm.rs::LoadKind`. -/
inductive MemLoadKind where
  | i32
  | i32S8
  | i32U8
  | i32S16
  | i32U16
deriving DecidableEq, Repr, BEq

/-- `i32` linear memory store kinds matching `core/src/wasm.rs::StoreKind`. -/
inductive MemStoreKind where
  | i32
  | i32_8
  | i32_16
deriving DecidableEq, Repr, BEq

/-- Active data segment from Section 11. -/
structure DataSegment where
  offset : Nat
  bytes : ByteArray
deriving DecidableEq, BEq

/-- Instructions in the `wasm.mem` verified DetWasm fragment (strict superset of `NarrowOp`). -/
inductive MemOp where
  | unreachable
  | nop
  | block (endPc : Nat) (hasResult : Bool)
  | loop (hasResult : Bool)
  | if_ (elsePc : Option Nat) (endPc : Nat) (hasResult : Bool)
  | else_ (endPc : Nat)
  | end_
  | br (depth : Nat)
  | brIf (depth : Nat)
  | return_
  | drop
  | select
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | localTee (idx : Nat)
  | load (kind : MemLoadKind) (offset : Nat)
  | store (kind : MemStoreKind) (offset : Nat)
  | memSize
  | memGrow
  | memCopy
  | memFill
  | i32Const (v : UInt32)
  | alu (op : SymbolicAluOp)
  | extraAlu (op : MemExtraAluOp)
  | divRem (op : DivRemOp)
deriving DecidableEq, Repr, BEq

structure MemFunc where
  typeIdx : Nat
  paramCount : Nat
  hasResult : Bool
  localCount : Nat
  ops : Array MemOp
deriving DecidableEq, Repr, BEq

structure MemModule where
  types : Array FuncType
  funcs : Array MemFunc
  exports : Array Export
  hasMemory : Bool
  memMin : Nat
  memMax : Nat
  dataSegments : Array DataSegment
deriving DecidableEq, BEq

-- ============================================================================
-- Binary Wasm 1.0 MVP decoder for `wasm.mem`
-- ============================================================================

private def readLimits : DecodeM (UInt32 × Option UInt32) := fun r => do
  let (flag, r) ← readU8 r
  match flag with
  | 0x00 =>
    let (mn, r) ← readU32 r
    .ok ((mn, none), r)
  | 0x01 =>
    let (mn, r) ← readU32 r
    let (mx, r) ← readU32 r
    if mx < mn then
      .error (.badModule "limits max < min")
    else
      .ok ((mn, some mx), r)
  | 0x02 | 0x03 => .error (.forbiddenExtension 0xfe)
  | _ => .error (.badModule "invalid limits flags")

private def readMemarg (maxAlign : Nat) : DecodeM Nat := fun r => do
  let (align, r) ← readU32 r
  let (offset, r) ← readU32 r
  if align.toNat > maxAlign then
    .error (.badModule "memarg alignment exceeds width")
  else
    .ok (offset.toNat, r)

private def evalConstI32 : DecodeM UInt32 := fun r => do
  let (op, r) ← readU8 r
  match op with
  | 0x41 =>
    let (raw, r) ← readSigned 32 r
    let (endByte, r) ← readU8 r
    if endByte ≠ 0x0b then
      .error (.badModule "const expr missing end")
    else
      .ok (raw.toUInt32, r)
  | 0x43 | 0x44 => .error .forbiddenFloat
  | _ => .error (.badModule "unsupported const expr opcode")

private def parseMemFuncOps (types : Array FuncType) (totalLocals : Nat) (hasMemory : Bool) :
    Nat → Array MemOp → List CtrlFrame → DecodeM (Array MemOp)
  | _, ops, [] => fun r => .ok (ops, r)
  | 0, _, _ :: _ => fun _ => .error .unexpectedEof
  | limit + 1, ops, ctrl => fun r => do
    let (byte, r) ← readU8 r
    if isForbiddenFloatOp byte then
      .error .forbiddenFloat
    else
      match byte with
      | 0x00 =>
        parseMemFuncOps types totalLocals hasMemory limit (ops.push .unreachable) ctrl r
      | 0x01 =>
        parseMemFuncOps types totalLocals hasMemory limit (ops.push .nop) ctrl r
      | 0x02 =>
        let (hasRes, r) ← readBlockType types r
        let opIdx := ops.size
        let ops' := ops.push (.block 0 hasRes)
        let frame : CtrlFrame := { kind := .block, opIdx := opIdx, elseIdx := none, hasResult := hasRes }
        parseMemFuncOps types totalLocals hasMemory limit ops' (frame :: ctrl) r
      | 0x03 =>
        let (hasRes, r) ← readBlockType types r
        let opIdx := ops.size
        let ops' := ops.push (.loop hasRes)
        let frame : CtrlFrame := { kind := .loop, opIdx := opIdx, elseIdx := none, hasResult := hasRes }
        parseMemFuncOps types totalLocals hasMemory limit ops' (frame :: ctrl) r
      | 0x04 =>
        let (hasRes, r) ← readBlockType types r
        let opIdx := ops.size
        let ops' := ops.push (.if_ none 0 hasRes)
        let frame : CtrlFrame := { kind := .if_, opIdx := opIdx, elseIdx := none, hasResult := hasRes }
        parseMemFuncOps types totalLocals hasMemory limit ops' (frame :: ctrl) r
      | 0x05 =>
        match ctrl with
        | top :: rest =>
          if top.kind == .if_ && top.elseIdx.isNone then
            let ep := ops.size
            let top' := { top with elseIdx := some ep }
            parseMemFuncOps types totalLocals hasMemory limit (ops.push (.else_ 0)) (top' :: rest) r
          else
            .error (.badModule "unexpected else")
        | [] => .error (.badModule "unexpected else")
      | 0x0b =>
        match ctrl with
        | [] => .error (.badModule "unexpected end")
        | frame :: rest =>
          let endPc := ops.size
          let opsPatched ← match frame.kind with
            | .block =>
              .ok (ops.set! frame.opIdx (.block endPc frame.hasResult))
            | .if_ =>
              if frame.elseIdx.isNone && frame.hasResult then
                .error (.badModule "if without else cannot return value")
              else
                let ops1 := ops.set! frame.opIdx (.if_ frame.elseIdx endPc frame.hasResult)
                let ops2 := match frame.elseIdx with
                  | some ep => ops1.set! ep (.else_ endPc)
                  | none => ops1
                .ok ops2
            | .loop | .func => .ok ops
          parseMemFuncOps types totalLocals hasMemory limit (opsPatched.push .end_) rest r
      | 0x0c =>
        let (depth, r) ← readU32 r
        if depth.toNat ≥ ctrl.length then
          .error (.badModule "invalid branch depth")
        else
          parseMemFuncOps types totalLocals hasMemory limit (ops.push (.br depth.toNat)) ctrl r
      | 0x0d =>
        let (depth, r) ← readU32 r
        if depth.toNat ≥ ctrl.length then
          .error (.badModule "invalid branch depth")
        else
          parseMemFuncOps types totalLocals hasMemory limit (ops.push (.brIf depth.toNat)) ctrl r
      | 0x0f =>
        parseMemFuncOps types totalLocals hasMemory limit (ops.push .return_) ctrl r
      | 0x1a =>
        parseMemFuncOps types totalLocals hasMemory limit (ops.push .drop) ctrl r
      | 0x1b =>
        parseMemFuncOps types totalLocals hasMemory limit (ops.push .select) ctrl r
      | 0x20 =>
        let (idx, r) ← readU32 r
        if idx.toNat ≥ totalLocals then
          .error (.badModule "local index out of range")
        else
          parseMemFuncOps types totalLocals hasMemory limit (ops.push (.localGet idx.toNat)) ctrl r
      | 0x21 =>
        let (idx, r) ← readU32 r
        if idx.toNat ≥ totalLocals then
          .error (.badModule "local index out of range")
        else
          parseMemFuncOps types totalLocals hasMemory limit (ops.push (.localSet idx.toNat)) ctrl r
      | 0x22 =>
        let (idx, r) ← readU32 r
        if idx.toNat ≥ totalLocals then
          .error (.badModule "local index out of range")
        else
          parseMemFuncOps types totalLocals hasMemory limit (ops.push (.localTee idx.toNat)) ctrl r
      | 0x28 =>
        if !hasMemory then .error (.badModule "memory load without memory")
        else
          let (off, r) ← readMemarg 2 r
          parseMemFuncOps types totalLocals hasMemory limit (ops.push (.load .i32 off)) ctrl r
      | 0x2c =>
        if !hasMemory then .error (.badModule "memory load without memory")
        else
          let (off, r) ← readMemarg 0 r
          parseMemFuncOps types totalLocals hasMemory limit (ops.push (.load .i32S8 off)) ctrl r
      | 0x2d =>
        if !hasMemory then .error (.badModule "memory load without memory")
        else
          let (off, r) ← readMemarg 0 r
          parseMemFuncOps types totalLocals hasMemory limit (ops.push (.load .i32U8 off)) ctrl r
      | 0x2e =>
        if !hasMemory then .error (.badModule "memory load without memory")
        else
          let (off, r) ← readMemarg 1 r
          parseMemFuncOps types totalLocals hasMemory limit (ops.push (.load .i32S16 off)) ctrl r
      | 0x2f =>
        if !hasMemory then .error (.badModule "memory load without memory")
        else
          let (off, r) ← readMemarg 1 r
          parseMemFuncOps types totalLocals hasMemory limit (ops.push (.load .i32U16 off)) ctrl r
      | 0x36 =>
        if !hasMemory then .error (.badModule "memory store without memory")
        else
          let (off, r) ← readMemarg 2 r
          parseMemFuncOps types totalLocals hasMemory limit (ops.push (.store .i32 off)) ctrl r
      | 0x3a =>
        if !hasMemory then .error (.badModule "memory store without memory")
        else
          let (off, r) ← readMemarg 0 r
          parseMemFuncOps types totalLocals hasMemory limit (ops.push (.store .i32_8 off)) ctrl r
      | 0x3b =>
        if !hasMemory then .error (.badModule "memory store without memory")
        else
          let (off, r) ← readMemarg 1 r
          parseMemFuncOps types totalLocals hasMemory limit (ops.push (.store .i32_16 off)) ctrl r
      | 0x3f =>
        if !hasMemory then .error (.badModule "invalid memory.size/grow")
        else
          let (b, r) ← readU8 r
          if b ≠ 0x00 then .error (.badModule "invalid memory.size/grow")
          else parseMemFuncOps types totalLocals hasMemory limit (ops.push .memSize) ctrl r
      | 0x40 =>
        if !hasMemory then .error (.badModule "invalid memory.size/grow")
        else
          let (b, r) ← readU8 r
          if b ≠ 0x00 then .error (.badModule "invalid memory.size/grow")
          else parseMemFuncOps types totalLocals hasMemory limit (ops.push .memGrow) ctrl r
      | 0x41 =>
        let (raw, r) ← readSigned 32 r
        parseMemFuncOps types totalLocals hasMemory limit (ops.push (.i32Const raw.toUInt32)) ctrl r
      | 0xfc =>
        let (sub, r) ← readU32 r
        if sub ≤ 7 then .error .forbiddenFloat
        else if sub == 0x0a then
          if !hasMemory then .error (.badModule "invalid memory.copy")
          else
            let (b1, r) ← readU8 r
            if b1 ≠ 0x00 then .error (.badModule "invalid memory.copy")
            else
              let (b2, r) ← readU8 r
              if b2 ≠ 0x00 then .error (.badModule "invalid memory.copy")
              else parseMemFuncOps types totalLocals hasMemory limit (ops.push .memCopy) ctrl r
        else if sub == 0x0b then
          if !hasMemory then .error (.badModule "invalid memory.fill")
          else
            let (b1, r) ← readU8 r
            if b1 ≠ 0x00 then .error (.badModule "invalid memory.fill")
            else parseMemFuncOps types totalLocals hasMemory limit (ops.push .memFill) ctrl r
        else
          .error (.forbiddenExtension 0xfc)
      | 0xfd => .error (.forbiddenExtension 0xfd)
      | 0xfe => .error (.forbiddenExtension 0xfe)
      | other =>
        match SymbolicAluOp.ofOpcodeByte other with
        | some symOp =>
          parseMemFuncOps types totalLocals hasMemory limit (ops.push (.alu symOp)) ctrl r
        | none =>
          match MemExtraAluOp.ofOpcodeByte other with
          | some extOp =>
            parseMemFuncOps types totalLocals hasMemory limit (ops.push (.extraAlu extOp)) ctrl r
          | none =>
            match DivRemOp.ofOpcodeByte other with
            | some divOp =>
              parseMemFuncOps types totalLocals hasMemory limit (ops.push (.divRem divOp)) ctrl r
            | none => .error (.unsupportedOpcode other)

private def parseMemFuncBody (body : ByteArray) (typeIdx : Nat) (types : Array FuncType)
    (hasMemory : Bool) : Except DecodeError MemFunc := do
  let ft ← match types[typeIdx]? with
    | some ft => .ok ft
    | none => .error (.badModule "function type index out of range")
  let r0 : ByteReader := { bytes := body, pos := 0 }
  let (groupCnt, r1) ← readU32 r0
  let (localCnt, r2) ← parseLocalDecls ft.paramCount groupCnt.toNat 0 r1
  let totalLocals := ft.paramCount + localCnt
  let rootCtrl : CtrlFrame := { kind := .func, opIdx := 0, elseIdx := none, hasResult := ft.hasResult }
  let (ops, r3) ← parseMemFuncOps types totalLocals hasMemory (body.size + 1) #[] [rootCtrl] r2
  if !r3.isEof then
    .error (.badModule "trailing bytes in function body")
  else
    .ok {
      typeIdx := typeIdx
      paramCount := ft.paramCount
      hasResult := ft.hasResult
      localCount := localCnt
      ops := ops
    }

private def parseMemCodeBodies (types : Array FuncType) (hasMemory : Bool) :
    List Nat → Array MemFunc → DecodeM (Array MemFunc)
  | [], acc => fun r => .ok (acc, r)
  | tidx :: rest, acc => fun r => do
    let (bodyLen, r) ← readU32 r
    let (body, r) ← readSlice bodyLen.toNat r
    let fn ← parseMemFuncBody body tidx types hasMemory
    parseMemCodeBodies types hasMemory rest (acc.push fn) r

private def parseDataSegments (hasMemory : Bool) (memBytes : Nat) :
    Nat → Array DataSegment → DecodeM (Array DataSegment)
  | 0, acc => fun r => .ok (acc, r)
  | n + 1, acc => fun r => do
    if !hasMemory then
      .error (.badModule "invalid data segment")
    else
      let (memIdx, r) ← readU32 r
      if memIdx ≠ 0 then
        .error (.badModule "invalid data segment")
      else
        let (off, r) ← evalConstI32 r
        let (len, r) ← readU32 r
        let (raw, r) ← readSlice len.toNat r
        if off.toNat + len.toNat > memBytes then
          .error (.badModule "data segment out of bounds")
        else
          parseDataSegments hasMemory memBytes n (acc.push { offset := off.toNat, bytes := raw }) r

private structure MemParseState where
  types : Array FuncType
  funcTypes : Array Nat
  funcs : Array MemFunc
  exports : Array Export
  hasMemory : Bool
  memMin : Nat
  memMax : Nat
  dataSegments : Array DataSegment
  lastSection : UInt8

private def parseMemSections : Nat → MemParseState → ByteReader → Except DecodeError MemParseState
  | 0, st, r =>
    if r.isEof then .ok st else .error .unexpectedEof
  | limit + 1, st, r =>
    if r.isEof then
      .ok st
    else do
      let (secId, r) ← readU8 r
      let (secLen, r) ← readU32 r
      let (payload, r) ← readSlice secLen.toNat r
      if secId == 0 then
        parseMemSections limit st r
      else if secId == 2 then
        .error .forbiddenImport
      else if !(secId > st.lastSection) then
        .error (.badModule "out-of-order or duplicate section")
      else
        let sr0 : ByteReader := { bytes := payload, pos := 0 }
        let (st', srEnd) ← match secId with
          | 1 => do
            let (cnt, sr1) ← readU32 sr0
            let (ts, sr2) ← parseTypeEntries cnt.toNat st.types sr1
            .ok ({ st with types := ts, lastSection := secId }, sr2)
          | 3 => do
            let (cnt, sr1) ← readU32 sr0
            let (fts, sr2) ← parseFuncTypeIndices st.types.size cnt.toNat st.funcTypes sr1
            .ok ({ st with funcTypes := fts, lastSection := secId }, sr2)
          | 5 => do
            let (cnt, sr1) ← readU32 sr0
            if cnt.toNat > 1 then
              .error (.badModule "multiple memories unsupported")
            else if cnt.toNat == 1 then
              let ((mn, mxOpt), sr2) ← readLimits sr1
              if mn.toNat > maxMemPages then
                .error (.badModule "memory min exceeds MAX_MEM_PAGES")
              else
                let effMax := match mxOpt with
                  | none => maxMemPages
                  | some mx => min mx.toNat maxMemPages
                .ok ({ st with hasMemory := true, memMin := mn.toNat, memMax := effMax, lastSection := secId }, sr2)
            else
              .ok ({ st with lastSection := secId }, sr1)
          | 7 => do
            let (cnt, sr1) ← readU32 sr0
            let (exps, sr2) ← parseExports cnt.toNat st.exports sr1
            .ok ({ st with exports := exps, lastSection := secId }, sr2)
          | 10 => do
            let (cnt, sr1) ← readU32 sr0
            if cnt.toNat ≠ st.funcTypes.size then
              .error (.badModule "code count mismatch")
            else
              let (fns, sr2) ← parseMemCodeBodies st.types st.hasMemory st.funcTypes.toList st.funcs sr1
              .ok ({ st with funcs := fns, lastSection := secId }, sr2)
          | 11 => do
            let (cnt, sr1) ← readU32 sr0
            let memBytes := st.memMin * pageSize
            let (segs, sr2) ← parseDataSegments st.hasMemory memBytes cnt.toNat st.dataSegments sr1
            .ok ({ st with dataSegments := segs, lastSection := secId }, sr2)
          | other =>
            .error (.unsupportedSection other)
        if !srEnd.isEof then
          .error (.badModule "trailing bytes in section")
        else
          parseMemSections limit st' r

private def validateMemExports (numFuncs : Nat) (hasMemory : Bool) (exports : Array Export) : Bool :=
  exports.all fun exp =>
    match exp.kind with
    | .func => exp.index < numFuncs
    | .memory => hasMemory && exp.index == 0
    | .table | .global => false

/-- Decode a Wasm 1.0 MVP binary belonging to the `wasm.mem` verified DetWasm fragment. -/
def decodeMemWasm (bytes : ByteArray) : Except DecodeError MemModule := do
  if !hasWasmMagic bytes then
    .error .badHeader
  else
    let init : MemParseState := {
      types := #[]
      funcTypes := #[]
      funcs := #[]
      exports := #[]
      hasMemory := false
      memMin := 0
      memMax := 0
      dataSegments := #[]
      lastSection := 0
    }
    let st ← parseMemSections (bytes.size + 1) init { bytes := bytes, pos := 8 }
    if st.funcs.size ≠ st.funcTypes.size then
      .error (.badModule "missing code section")
    else if !validateMemExports st.funcs.size st.hasMemory st.exports then
      .error (.badModule "export index out of range")
    else
      .ok {
        types := st.types
        funcs := st.funcs
        exports := st.exports
        hasMemory := st.hasMemory
        memMin := st.memMin
        memMax := st.memMax
        dataSegments := st.dataSegments
      }

-- ============================================================================
-- Fuel-metered small-step evaluator for `wasm.mem` with bulk fuel accounting
-- ============================================================================

structure MemVmState where
  pc : Nat
  stack : List UInt32
  locals : Array UInt32
  labels : List Label
  mem : ByteArray
deriving DecidableEq, BEq

inductive MemStepAction where
  | done (out : VmOutcome)
  | cont (st : MemVmState)
  | bulkCopy (st : MemVmState) (src dst n : Nat)
  | bulkFill (st : MemVmState) (dst : Nat) (val : UInt8) (n : Nat)
deriving DecidableEq, BEq

private def mkZeroBytes (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n (0 : UInt8))

private def copySliceInto (dst src : ByteArray) (dstOff idx : Nat) : Nat → ByteArray
  | 0 => dst
  | rem + 1 => copySliceInto (dst.set! (dstOff + idx) (src.get! idx)) src dstOff (idx + 1) rem

private def memFillLoop (mem : ByteArray) (val : UInt8) (idx : Nat) : Nat → ByteArray
  | 0 => mem
  | rem + 1 => memFillLoop (mem.set! idx val) val (idx + 1) rem

/-- Fill `n` bytes starting at `dst` with `val`. -/
def memFillBytes (mem : ByteArray) (dst : Nat) (val : UInt8) (n : Nat) : ByteArray :=
  memFillLoop mem val dst n

private def memCopyForward (mem : ByteArray) (src dst idx : Nat) : Nat → ByteArray
  | 0 => mem
  | rem + 1 =>
    let b := mem.get! (src + idx)
    memCopyForward (mem.set! (dst + idx) b) src dst (idx + 1) rem

private def memCopyBackward (mem : ByteArray) (src dst : Nat) : Nat → ByteArray
  | 0 => mem
  | rem + 1 =>
    let b := mem.get! (src + rem)
    memCopyBackward (mem.set! (dst + rem) b) src dst rem

/-- Overlapping-safe memory copy matching Rust `slice::copy_within` (`memmove`). -/
def memCopyBytes (mem : ByteArray) (src dst n : Nat) : ByteArray :=
  if dst ≤ src then
    memCopyForward mem src dst 0 n
  else
    memCopyBackward mem src dst n

private def execMemLoad (kind : MemLoadKind) (offset : Nat) (base : UInt32) (mem : ByteArray) :
    Except Trap UInt32 :=
  let ea := base.toNat + offset
  match kind with
  | .i32 =>
    if ea + 4 ≤ mem.size then
      let b0 := (mem.get! ea).toUInt32
      let b1 := (mem.get! (ea + 1)).toUInt32
      let b2 := (mem.get! (ea + 2)).toUInt32
      let b3 := (mem.get! (ea + 3)).toUInt32
      .ok (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
    else
      .error .outOfBounds
  | .i32S8 =>
    if ea + 1 ≤ mem.size then
      let b0 := mem.get! ea
      .ok (if b0.toNat < 128 then b0.toUInt32 else b0.toUInt32 ||| 0xffffff00)
    else
      .error .outOfBounds
  | .i32U8 =>
    if ea + 1 ≤ mem.size then
      .ok (mem.get! ea).toUInt32
    else
      .error .outOfBounds
  | .i32S16 =>
    if ea + 2 ≤ mem.size then
      let u := (mem.get! ea).toUInt32 ||| ((mem.get! (ea + 1)).toUInt32 <<< 8)
      .ok (if u < 0x8000 then u else u ||| 0xffff0000)
    else
      .error .outOfBounds
  | .i32U16 =>
    if ea + 2 ≤ mem.size then
      .ok ((mem.get! ea).toUInt32 ||| ((mem.get! (ea + 1)).toUInt32 <<< 8))
    else
      .error .outOfBounds

private def execMemStore (kind : MemStoreKind) (offset : Nat) (base val : UInt32) (mem : ByteArray) :
    Except Trap ByteArray :=
  let ea := base.toNat + offset
  match kind with
  | .i32 =>
    if ea + 4 ≤ mem.size then
      let m1 := mem.set! ea (val &&& 0xff).toUInt8
      let m2 := m1.set! (ea + 1) ((val >>> 8) &&& 0xff).toUInt8
      let m3 := m2.set! (ea + 2) ((val >>> 16) &&& 0xff).toUInt8
      let m4 := m3.set! (ea + 3) ((val >>> 24) &&& 0xff).toUInt8
      .ok m4
    else
      .error .outOfBounds
  | .i32_8 =>
    if ea + 1 ≤ mem.size then
      .ok (mem.set! ea (val &&& 0xff).toUInt8)
    else
      .error .outOfBounds
  | .i32_16 =>
    if ea + 2 ≤ mem.size then
      let m1 := mem.set! ea (val &&& 0xff).toUInt8
      let m2 := m1.set! (ea + 1) ((val >>> 8) &&& 0xff).toUInt8
      .ok m2
    else
      .error .outOfBounds

private def doMemBranch (hasResult : Bool) (depth : Nat) (st : MemVmState) : MemStepAction :=
  match st.labels[depth]? with
  | none => .done (.trap .unreachable)
  | some target =>
    let stackRes : Except Trap (List UInt32) :=
      if target.brHasResult then
        if st.stack.length ≤ target.stackHeight then
          .error .stackUnderflow
        else
          match st.stack with
          | [] => .error .stackUnderflow
          | val :: rest =>
            let kept := rest.drop (rest.length - target.stackHeight)
            .ok (val :: kept)
      else
        .ok (st.stack.drop (st.stack.length - target.stackHeight))
    match stackRes with
    | .error t => .done (.trap t)
    | .ok stack' =>
      if target.isLoop then
        .cont { st with pc := target.targetPc, stack := stack', labels := st.labels.drop depth }
      else
        let labels' := st.labels.drop (depth + 1)
        if labels'.isEmpty then
          .done (finishFrame hasResult stack')
        else
          .cont { st with pc := target.targetPc, stack := stack', labels := labels' }

/-- Execute one `wasm.mem` instruction (instruction fuel and bulk fuel are metered in `runMemSteps`). -/
def stepMem (ops : Array MemOp) (hasResult : Bool) (memMax : Nat) (st : MemVmState) : MemStepAction :=
  match ops[st.pc]? with
  | none => .done (.trap .unreachable)
  | some op =>
    let nextPc := st.pc + 1
    let st1 := { st with pc := nextPc }
    match op with
    | .unreachable => .done (.trap .unreachable)
    | .nop => .cont st1
    | .block endPc res =>
      .cont { st1 with labels := Label.mkBlock (endPc + 1) st.stack.length res :: st.labels }
    | .loop res =>
      .cont { st1 with labels := Label.mkLoop nextPc st.stack.length res :: st.labels }
    | .if_ elsePc endPc res =>
      match st.stack with
      | [] => .done (.trap .stackUnderflow)
      | cond :: rest =>
        match elsePc with
        | some ep =>
          let lbl := Label.mkBlock (endPc + 1) rest.length res
          let targetPc := if cond == 0 then ep + 1 else nextPc
          .cont { st with pc := targetPc, stack := rest, labels := lbl :: st.labels }
        | none =>
          if cond ≠ 0 then
            let lbl := Label.mkBlock (endPc + 1) rest.length res
            .cont { st with pc := nextPc, stack := rest, labels := lbl :: st.labels }
          else
            .cont { st with pc := endPc + 1, stack := rest }
    | .else_ endPc =>
      match st.labels with
      | [] => .done (.trap .unreachable)
      | lbl :: restLabels =>
        match checkBlockEnd st.stack lbl with
        | .error t => .done (.trap t)
        | .ok () => .cont { st with pc := endPc + 1, labels := restLabels }
    | .end_ =>
      match st.labels with
      | [] => .done (.trap .unreachable)
      | lbl :: restLabels =>
        match checkBlockEnd st.stack lbl with
        | .error t => .done (.trap t)
        | .ok () =>
          if restLabels.isEmpty then
            .done (finishFrame hasResult st.stack)
          else
            .cont { st1 with labels := restLabels }
    | .br depth => doMemBranch hasResult depth st1
    | .brIf depth =>
      match st.stack with
      | [] => .done (.trap .stackUnderflow)
      | cond :: rest =>
        let stPop := { st1 with stack := rest }
        if cond ≠ 0 then doMemBranch hasResult depth stPop else .cont stPop
    | .return_ =>
      match st.labels with
      | [] => .done (.trap .unreachable)
      | _ => doMemBranch hasResult (st.labels.length - 1) st1
    | .drop =>
      match st.stack with
      | [] => .done (.trap .stackUnderflow)
      | _ :: rest => .cont { st1 with stack := rest }
    | .select =>
      match st.stack with
      | cond :: v2 :: v1 :: rest =>
        .cont { st1 with stack := (if cond ≠ 0 then v1 else v2) :: rest }
      | _ => .done (.trap .stackUnderflow)
    | .localGet idx =>
      match st.locals[idx]? with
      | some v => .cont { st1 with stack := v :: st.stack }
      | none => .done (.trap .badLocal)
    | .localSet idx =>
      match st.stack with
      | [] => .done (.trap .stackUnderflow)
      | v :: rest =>
        if idx < st.locals.size then
          .cont { st1 with stack := rest, locals := st.locals.set! idx v }
        else
          .done (.trap .badLocal)
    | .localTee idx =>
      match st.stack with
      | [] => .done (.trap .stackUnderflow)
      | v :: _ =>
        if idx < st.locals.size then
          .cont { st1 with locals := st.locals.set! idx v }
        else
          .done (.trap .badLocal)
    | .load kind offset =>
      match st.stack with
      | [] => .done (.trap .stackUnderflow)
      | base :: rest =>
        match execMemLoad kind offset base st.mem with
        | .ok val => .cont { st1 with stack := val :: rest }
        | .error t => .done (.trap t)
    | .store kind offset =>
      match st.stack with
      | val :: base :: rest =>
        match execMemStore kind offset base val st.mem with
        | .ok mem' => .cont { st1 with stack := rest, mem := mem' }
        | .error t => .done (.trap t)
      | _ => .done (.trap .stackUnderflow)
    | .memSize =>
      let pages := UInt32.ofNat (st.mem.size / pageSize)
      .cont { st1 with stack := pages :: st.stack }
    | .memGrow =>
      match st.stack with
      | [] => .done (.trap .stackUnderflow)
      | delta :: rest =>
        let cur := st.mem.size / pageSize
        if cur + delta.toNat ≤ memMax then
          let mem' := st.mem ++ mkZeroBytes (delta.toNat * pageSize)
          .cont { st1 with stack := UInt32.ofNat cur :: rest, mem := mem' }
        else
          .cont { st1 with stack := (0xffffffff : UInt32) :: rest }
    | .memCopy =>
      match st.stack with
      | n :: src :: dst :: rest =>
        .bulkCopy { st1 with stack := rest } src.toNat dst.toNat n.toNat
      | _ => .done (.trap .stackUnderflow)
    | .memFill =>
      match st.stack with
      | n :: val :: dst :: rest =>
        .bulkFill { st1 with stack := rest } dst.toNat val.toUInt8 n.toNat
      | _ => .done (.trap .stackUnderflow)
    | .i32Const v => .cont { st1 with stack := v :: st.stack }
    | .alu .i32Eqz =>
      match st.stack with
      | [] => .done (.trap .stackUnderflow)
      | a :: rest => .cont { st1 with stack := (SymbolicAluOp.i32Eqz.eval a 0) :: rest }
    | .alu symOp =>
      match st.stack with
      | b :: a :: rest => .cont { st1 with stack := (symOp.eval a b) :: rest }
      | _ => .done (.trap .stackUnderflow)
    | .extraAlu extOp =>
      match st.stack with
      | b :: a :: rest => .cont { st1 with stack := (extOp.eval a b) :: rest }
      | _ => .done (.trap .stackUnderflow)
    | .divRem divOp =>
      match st.stack with
      | b :: a :: rest =>
        match divOp.eval a b with
        | .ok res => .cont { st1 with stack := res :: rest }
        | .error t => .done (.trap t)
      | _ => .done (.trap .stackUnderflow)

/-- Run `wasm.mem` steps with exact 1-fuel-per-instruction + bulk-fuel metering
    matching `core/src/wasm.rs::run_vm` and `charge_bulk_fuel`. -/
def runMemSteps (ops : Array MemOp) (hasResult : Bool) (memMax : Nat) :
    Nat → MemVmState → Nat → RunResult
  | 0, _, used => { outcome := .trap .outOfFuel, fuelUsed := used }
  | fuel + 1, st, used =>
    match stepMem ops hasResult memMax st with
    | .done out => { outcome := out, fuelUsed := used + 1 }
    | .cont st' => runMemSteps ops hasResult memMax fuel st' (used + 1)
    | .bulkCopy st' src dst n =>
      if _h : n ≤ fuel then
        if src + n ≤ st'.mem.size ∧ dst + n ≤ st'.mem.size then
          let mem' := memCopyBytes st'.mem src dst n
          runMemSteps ops hasResult memMax (fuel - n) { st' with mem := mem' } (used + 1 + n)
        else
          { outcome := .trap .outOfBounds, fuelUsed := used + 1 + n }
      else
        { outcome := .trap .outOfFuel, fuelUsed := used + 1 + fuel }
    | .bulkFill st' dst val n =>
      if _h : n ≤ fuel then
        if dst + n ≤ st'.mem.size then
          let mem' := memFillBytes st'.mem dst val n
          runMemSteps ops hasResult memMax (fuel - n) { st' with mem := mem' } (used + 1 + n)
        else
          { outcome := .trap .outOfBounds, fuelUsed := used + 1 + n }
      else
        { outcome := .trap .outOfFuel, fuelUsed := used + 1 + fuel }
termination_by fuel => fuel
decreasing_by
  · omega
  · omega
  · omega

private def applyDataSegments : List DataSegment → ByteArray → Except Trap ByteArray
  | [], mem => .ok mem
  | seg :: rest, mem =>
    if seg.offset + seg.bytes.size ≤ mem.size then
      applyDataSegments rest (copySliceInto mem seg.bytes seg.offset 0 seg.bytes.size)
    else
      .error .outOfBounds

private def memEntryArgs (hasMemory : Bool) (paramCount : Nat) (input : ByteArray) : Array UInt32 :=
  if hasMemory then
    let lenU32 := UInt32.ofNat input.size
    if paramCount == 0 then #[]
    else if paramCount == 2 then #[0, lenU32]
    else #[lenU32]
  else
    match readU32Le input with
    | some v => #[v]
    | none => #[]

/-- Fuel-independent entry preparation for `wasm.mem` matching `core/src/wasm.rs::eval_module_bytes`. -/
def prepareMemEntry (m : MemModule) (input : ByteArray) : Except Trap (MemFunc × MemVmState) :=
  match resolveEntryExport m.exports with
  | none => .error .badFunc
  | some exp =>
    match m.funcs[exp.index]? with
    | none => .error .badFunc
    | some fn =>
      let mem0 := if m.hasMemory && m.memMin > 0 then mkZeroBytes (m.memMin * pageSize) else ByteArray.empty
      match applyDataSegments m.dataSegments.toList mem0 with
      | .error t => .error t
      | .ok mem1 =>
        let memRes : Except Trap ByteArray :=
          if m.hasMemory && !input.isEmpty then
            if input.size ≤ mem1.size then
              .ok (copySliceInto mem1 input 0 0 input.size)
            else
              .error .outOfBounds
          else
            .ok mem1
        match memRes with
        | .error t => .error t
        | .ok mem2 =>
          let args := memEntryArgs m.hasMemory fn.paramCount input
          if args.size ≠ fn.paramCount then
            .error .typeMismatch
          else
            let locals := args ++ Array.replicate fn.localCount (0 : UInt32)
            let rootLabel := Label.mkBlock fn.ops.size 0 fn.hasResult
            .ok (fn, { pc := 0, stack := [], locals := locals, labels := [rootLabel], mem := mem2 })

/-- Evaluate a decoded `wasm.mem` module on `input` with a `fuel` budget. -/
def evalMemBytes (m : MemModule) (input : ByteArray) (fuel : Nat) : RunResult :=
  match prepareMemEntry m input with
  | .error t => { outcome := .trap t, fuelUsed := 0 }
  | .ok (fn, initSt) => runMemSteps fn.ops fn.hasResult m.memMax fuel initSt 0

/-- End-to-end `wasm.mem` reflection oracle: decode raw `.wasm` bytes and evaluate on `(input, fuel)`. -/
def evalMemWasmBytesOracle (wasmBytes inputBytes : ByteArray) (fuel : Nat) :
    Except DecodeError RunResult :=
  match decodeMemWasm wasmBytes with
  | .error e => .error e
  | .ok mod => .ok (evalMemBytes mod inputBytes fuel)

-- ============================================================================
-- Formal `wasm.mem` Metatheory Theorems (ZERO sorry, ZERO native_decide)
-- ============================================================================

/-- `wasm.mem` decoding is deterministic. -/
theorem decodeMemWasm_deterministic (b1 b2 : ByteArray) (h : b1 = b2) :
    decodeMemWasm b1 = decodeMemWasm b2 := by
  subst h
  rfl

private theorem execMemLoad_ne_outOfFuel (kind : MemLoadKind) (offset : Nat) (base : UInt32) (mem : ByteArray) :
    execMemLoad kind offset base mem ≠ .error .outOfFuel := by
  cases kind <;> simp only [execMemLoad] <;> split <;> intro h <;> cases h

private theorem execMemStore_ne_outOfFuel (kind : MemStoreKind) (offset : Nat) (base val : UInt32) (mem : ByteArray) :
    execMemStore kind offset base val mem ≠ .error .outOfFuel := by
  cases kind <;> simp only [execMemStore] <;> split <;> intro h <;> cases h

private theorem doMemBranch_ne_outOfFuel (hasResult : Bool) (depth : Nat) (st : MemVmState) :
    doMemBranch hasResult depth st ≠ .done (.trap .outOfFuel) := by
  unfold doMemBranch
  split
  · intro h; cases h
  · dsimp only
    split
    · rename_i hRes
      intro h; injection h with h1; injection h1 with h2; subst h2
      split at hRes
      · split at hRes
        · cases hRes
        · split at hRes <;> cases hRes
      · cases hRes
    · split
      · intro h; cases h
      · split
        · intro h; injection h with h'; exact finishFrame_ne_outOfFuel _ _ h'
        · intro h; cases h

/-- `stepMem` never emits `.done (.trap .outOfFuel)` (fuel exhaustion occurs solely in `runMemSteps`). -/
theorem stepMem_ne_outOfFuel (ops : Array MemOp) (hasResult : Bool) (memMax : Nat) (st : MemVmState) :
    stepMem ops hasResult memMax st ≠ .done (.trap .outOfFuel) := by
  unfold stepMem
  cases ops[st.pc]? with
  | none => intro h; cases h
  | some op =>
    dsimp only
    cases op with
    | unreachable => intro h; cases h
    | nop => intro h; cases h
    | block _ _ => intro h; cases h
    | loop _ => intro h; cases h
    | if_ elsePc endPc res =>
      dsimp only
      split
      · intro h; cases h
      · split
        · intro h; cases h
        · split <;> intro h <;> cases h
    | else_ endPc =>
      dsimp only
      split
      · intro h; cases h
      · split
        · rename_i hChk
          intro h; injection h with h1; injection h1 with h2; subst h2
          exact checkBlockEnd_ne_outOfFuel _ _ hChk
        · intro h; cases h
    | end_ =>
      dsimp only
      split
      · intro h; cases h
      · split
        · rename_i hChk
          intro h; injection h with h1; injection h1 with h2; subst h2
          exact checkBlockEnd_ne_outOfFuel _ _ hChk
        · split
          · intro h; injection h with h'; exact finishFrame_ne_outOfFuel _ _ h'
          · intro h; cases h
    | br depth => exact doMemBranch_ne_outOfFuel hasResult depth _
    | brIf depth =>
      dsimp only
      split
      · intro h; cases h
      · split
        · exact doMemBranch_ne_outOfFuel hasResult depth _
        · intro h; cases h
    | return_ =>
      dsimp only
      split
      · intro h; cases h
      · exact doMemBranch_ne_outOfFuel hasResult _ _
    | drop =>
      dsimp only
      split <;> intro h <;> cases h
    | select =>
      dsimp only
      split <;> intro h <;> cases h
    | localGet idx =>
      dsimp only
      split <;> intro h <;> cases h
    | localSet idx =>
      dsimp only
      split
      · intro h; cases h
      · split <;> intro h <;> cases h
    | localTee idx =>
      dsimp only
      split
      · intro h; cases h
      · split <;> intro h <;> cases h
    | load kind offset =>
      dsimp only
      split
      · intro h; cases h
      · split
        · intro h; cases h
        · rename_i hLd
          intro h; injection h with h1; injection h1 with h2; subst h2
          exact execMemLoad_ne_outOfFuel _ _ _ _ hLd
    | store kind offset =>
      dsimp only
      split
      · split
        · intro h; cases h
        · rename_i hSt
          intro h; injection h with h1; injection h1 with h2; subst h2
          exact execMemStore_ne_outOfFuel _ _ _ _ _ hSt
      · intro h; cases h
    | memSize => intro h; cases h
    | memGrow =>
      dsimp only
      split
      · intro h; cases h
      · split <;> intro h <;> cases h
    | memCopy =>
      dsimp only
      split <;> intro h <;> cases h
    | memFill =>
      dsimp only
      split <;> intro h <;> cases h
    | i32Const _ => intro h; cases h
    | alu symOp =>
      cases symOp <;> (dsimp only; split <;> intro h <;> cases h)
    | extraAlu extOp =>
      dsimp only
      split <;> intro h <;> cases h
    | divRem divOp =>
      dsimp only
      split
      · split
        · intro h; cases h
        · rename_i hDiv
          intro h; injection h with h1; injection h1 with h2; subst h2
          exact divRem_eval_ne_outOfFuel _ _ _ hDiv
      · intro h; cases h

private theorem applyDataSegments_ne_outOfFuel :
    ∀ (segs : List DataSegment) (mem : ByteArray),
      applyDataSegments segs mem ≠ .error .outOfFuel
  | [], _ => by intro h; cases h
  | seg :: rest, mem => by
    unfold applyDataSegments
    split
    · exact applyDataSegments_ne_outOfFuel rest _
    · intro h; cases h

/-- `prepareMemEntry` never emits `Trap.outOfFuel`. -/
theorem prepareMemEntry_ne_outOfFuel (m : MemModule) (input : ByteArray) :
    prepareMemEntry m input ≠ .error .outOfFuel := by
  unfold prepareMemEntry
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · dsimp only
      split
      · rename_i hSeg
        intro h; injection h with ht; subst ht
        exact applyDataSegments_ne_outOfFuel _ _ hSeg
      · split
        · rename_i hMem
          intro h; injection h with ht; subst ht
          split at hMem
          · split at hMem <;> cases hMem
          · cases hMem
        · intro h
          split at h <;> cases h

/-- Fuel upper bound for `runMemSteps` (covering both 1-fuel and bulk-fuel instructions). -/
theorem runMemSteps_fuelUsed_le (ops : Array MemOp) (hasResult : Bool) (memMax : Nat) :
    ∀ (fuel : Nat) (st : MemVmState) (used : Nat),
      (runMemSteps ops hasResult memMax fuel st used).fuelUsed ≤ used + fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro st used
    cases fuel with
    | zero => simp [runMemSteps]
    | succ k =>
      rw [runMemSteps]
      cases h : stepMem ops hasResult memMax st with
      | done out =>
        dsimp only
        omega
      | cont st' =>
        dsimp only
        have hrec := ih k (by omega) st' (used + 1)
        omega
      | bulkCopy st' src dst n =>
        dsimp only
        split
        · rename_i hle
          split
          · have hrec := ih (k - n) (by omega) { st' with mem := memCopyBytes st'.mem src dst n } (used + 1 + n)
            omega
          · dsimp only; omega
        · dsimp only; omega
      | bulkFill st' dst val n =>
        dsimp only
        split
        · rename_i hle
          split
          · have hrec := ih (k - n) (by omega) { st' with mem := memFillBytes st'.mem dst val n } (used + 1 + n)
            omega
          · dsimp only; omega
        · dsimp only; omega

/-- An `OutOfFuel` result in `runMemSteps` consumes the exact entire fuel budget,
    including partial bulk-fuel exhaustion in `memory.copy` and `memory.fill`. -/
theorem runMemSteps_outOfFuel_exact (ops : Array MemOp) (hasResult : Bool) (memMax : Nat) :
    ∀ (fuel : Nat) (st : MemVmState) (used : Nat),
      (runMemSteps ops hasResult memMax fuel st used).outcome = .trap .outOfFuel →
      (runMemSteps ops hasResult memMax fuel st used).fuelUsed = used + fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro st used hOut
    cases fuel with
    | zero => simp [runMemSteps]
    | succ k =>
      rw [runMemSteps] at hOut ⊢
      cases h : stepMem ops hasResult memMax st with
      | done out =>
        rw [h] at hOut
        dsimp only at hOut
        exfalso
        apply stepMem_ne_outOfFuel ops hasResult memMax st
        rw [h, hOut]
      | cont st' =>
        rw [h] at hOut
        dsimp only at hOut ⊢
        have hrec := ih k (by omega) st' (used + 1) hOut
        omega
      | bulkCopy st' src dst n =>
        rw [h] at hOut
        dsimp only at hOut ⊢
        split at hOut
        · rename_i hle
          simp only [hle, ↓reduceDIte]
          split at hOut
          · rename_i hBnd
            simp only [hBnd, and_self, ↓reduceIte]
            have hrec := ih (k - n) (by omega) { st' with mem := memCopyBytes st'.mem src dst n } (used + 1 + n) hOut
            omega
          · cases hOut
        · rename_i hgt
          simp only [hgt, ↓reduceDIte]
          omega
      | bulkFill st' dst val n =>
        rw [h] at hOut
        dsimp only at hOut ⊢
        split at hOut
        · rename_i hle
          simp only [hle, ↓reduceDIte]
          split at hOut
          · rename_i hBnd
            simp only [hBnd, ↓reduceIte]
            have hrec := ih (k - n) (by omega) { st' with mem := memFillBytes st'.mem dst val n } (used + 1 + n) hOut
            omega
          · cases hOut
        · rename_i hgt
          simp only [hgt, ↓reduceDIte]
          omega

/-- Strong fuel preservation for `runMemSteps`: increasing fuel beyond any non-`OutOfFuel` run
    (including bulk-fuel `memory.copy` and `memory.fill` steps) preserves both `outcome` and `fuelUsed`. -/
theorem runMemSteps_fuel_preserve (ops : Array MemOp) (hasResult : Bool) (memMax : Nat) :
    ∀ (f1 f2 : Nat) (st : MemVmState) (u : Nat),
      f1 ≤ f2 →
      (runMemSteps ops hasResult memMax f1 st u).outcome ≠ .trap .outOfFuel →
      runMemSteps ops hasResult memMax f2 st u = runMemSteps ops hasResult memMax f1 st u := by
  intro f1
  induction f1 using Nat.strongRecOn with
  | ind f1 ih =>
    intro f2 st u hle h1
    cases f1 with
    | zero =>
      simp [runMemSteps] at h1
    | succ k1 =>
      cases f2 with
      | zero => omega
      | succ k2 =>
        rw [runMemSteps] at h1 ⊢
        rw [runMemSteps]
        cases h : stepMem ops hasResult memMax st with
        | done out => rfl
        | cont st' =>
          rw [h] at h1
          dsimp only at h1 ⊢
          exact ih k1 (by omega) k2 st' (u + 1) (by omega) h1
        | bulkCopy st' src dst n =>
          rw [h] at h1
          dsimp only at h1 ⊢
          by_cases hn1 : n ≤ k1
          · have hn2 : n ≤ k2 := by omega
            simp only [hn1, hn2, ↓reduceDIte] at h1 ⊢
            by_cases hBnd : src + n ≤ st'.mem.size ∧ dst + n ≤ st'.mem.size
            · simp only [hBnd, and_self, ↓reduceIte] at h1 ⊢
              exact ih (k1 - n) (by omega) (k2 - n) { st' with mem := memCopyBytes st'.mem src dst n } (u + 1 + n) (by omega) h1
            · simp only [hBnd, ↓reduceIte]
          · simp only [hn1, ↓reduceDIte] at h1
            exact absurd rfl h1
        | bulkFill st' dst val n =>
          rw [h] at h1
          dsimp only at h1 ⊢
          by_cases hn1 : n ≤ k1
          · have hn2 : n ≤ k2 := by omega
            simp only [hn1, hn2, ↓reduceDIte] at h1 ⊢
            by_cases hBnd : dst + n ≤ st'.mem.size
            · simp only [hBnd, ↓reduceIte] at h1 ⊢
              exact ih (k1 - n) (by omega) (k2 - n) { st' with mem := memFillBytes st'.mem dst val n } (u + 1 + n) (by omega) h1
            · simp only [hBnd, ↓reduceIte]
          · simp only [hn1, ↓reduceDIte] at h1
            exact absurd rfl h1

/-- Fuel preservation for `evalMemBytes`: extra fuel preserves both `outcome` and `fuelUsed`. -/
theorem evalMemBytes_fuel_preserve (m : MemModule) (inp : ByteArray) (f1 f2 : Nat)
    (hle : f1 ≤ f2)
    (h1 : (evalMemBytes m inp f1).outcome ≠ .trap .outOfFuel) :
    evalMemBytes m inp f2 = evalMemBytes m inp f1 := by
  unfold evalMemBytes at h1 ⊢
  cases hPrep : prepareMemEntry m inp with
  | error t => rfl
  | ok pair =>
    rw [hPrep] at h1
    exact runMemSteps_fuel_preserve pair.1.ops pair.1.hasResult m.memMax f1 f2 pair.2 0 hle h1

/-- Fuel monotonicity for `wasm.mem` (covering linear memory ops and bulk `memory.copy`/`memory.fill` fuel). -/
theorem mem_fuel_monotonicity (m : MemModule) (inp : ByteArray) (f1 f2 : Nat)
    (h1 : (evalMemBytes m inp f1).outcome ≠ .trap .outOfFuel)
    (h2 : (evalMemBytes m inp f2).outcome ≠ .trap .outOfFuel) :
    (evalMemBytes m inp f1).outcome = (evalMemBytes m inp f2).outcome := by
  rcases Nat.le_total f1 f2 with hle | hle
  · rw [evalMemBytes_fuel_preserve m inp f1 f2 hle h1]
  · rw [evalMemBytes_fuel_preserve m inp f2 f1 hle h2]

/-- Zero-fuel theorem for `wasm.mem`: any module succeeding at some fuel `f` traps `OutOfFuel` at fuel `0`. -/
theorem mem_out_of_fuel_zero (m : MemModule) (inp : ByteArray) (f : Nat) (v : Option UInt32)
    (hok : (evalMemBytes m inp f).outcome = .ok v) :
    (evalMemBytes m inp 0).outcome = .trap .outOfFuel := by
  unfold evalMemBytes at hok ⊢
  cases hPrep : prepareMemEntry m inp with
  | error t =>
    rw [hPrep] at hok
    cases hok
  | ok pair =>
    simp [runMemSteps]

/-- Fuel consumed by `evalMemBytes` never exceeds the budget. -/
theorem evalMemBytes_fuel_bound (m : MemModule) (inp : ByteArray) (fuel : Nat) :
    (evalMemBytes m inp fuel).fuelUsed ≤ fuel := by
  unfold evalMemBytes
  cases prepareMemEntry m inp with
  | error t => simp
  | ok pair =>
    have h := runMemSteps_fuelUsed_le pair.1.ops pair.1.hasResult m.memMax fuel pair.2 0
    simpa using h

/-- An `OutOfFuel` outcome in `evalMemBytes` consumes the exact entire fuel budget. -/
theorem evalMemBytes_outOfFuel_exact (m : MemModule) (inp : ByteArray) (fuel : Nat)
    (hOof : (evalMemBytes m inp fuel).outcome = .trap .outOfFuel) :
    (evalMemBytes m inp fuel).fuelUsed = fuel := by
  unfold evalMemBytes at hOof ⊢
  cases hPrep : prepareMemEntry m inp with
  | error t =>
    rw [hPrep] at hOof
    simp only at hOof
    exfalso
    apply prepareMemEntry_ne_outOfFuel m inp
    cases hOof
    exact hPrep
  | ok pair =>
    rw [hPrep] at hOof
    have h := runMemSteps_outOfFuel_exact pair.1.ops pair.1.hasResult m.memMax fuel pair.2 0 hOof
    simpa using h

end Metatheory.DetWasmRefl
