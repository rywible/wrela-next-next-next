import Metatheory.DetWasmRefl
import Metatheory.HolCore

open Metatheory.DetWasmRefl
open Metatheory.HolCore

namespace Metatheory.HolConformanceCli

-- ============================================================================
-- Hex utilities
-- ============================================================================

private def hexVal (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c && c ≤ 'f' then some (10 + (c.toNat - 'a'.toNat)).toUInt8
  else if 'A' ≤ c && c ≤ 'F' then some (10 + (c.toNat - 'A'.toNat)).toUInt8
  else none

private def parseHex (s : String) : Option ByteArray :=
  if s == "-" then
    some ByteArray.empty
  else
    let chars := s.toList
    if chars.length % 2 ≠ 0 then
      none
    else
      let rec go : List Char → ByteArray → Option ByteArray
        | [], acc => some acc
        | hi :: lo :: rest, acc => do
          let h ← hexVal hi
          let l ← hexVal lo
          go rest (acc.push ((h <<< 4) ||| l))
        | [_], _ => none
      go chars (ByteArray.emptyWithCapacity (chars.length / 2))

private def nibbleChar (n : UInt8) : Char :=
  let k := n.toNat &&& 0xf
  if k < 10 then Char.ofNat ('0'.toNat + k) else Char.ofNat ('a'.toNat + (k - 10))

private def toHexLower (bs : ByteArray) : String := Id.run do
  let mut cs : Array Char := Array.mkEmpty (bs.size * 2)
  for i in [:bs.size] do
    let b := bs.get! i
    cs := cs.push (nibbleChar (b >>> 4))
    cs := cs.push (nibbleChar (b &&& 0xf))
  return String.ofList cs.toList

-- ============================================================================
-- Pure Lean SHA-256 (FIPS 180-4) matching `core/src/sha256.rs`
-- ============================================================================

private def sha256H0 : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
]

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def compressBlock (state : Array UInt32) (buf : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.replicate 64 0
  for i in [:16] do
    let j := off + i * 4
    let b0 := (buf.get! j).toUInt32
    let b1 := (buf.get! (j + 1)).toUInt32
    let b2 := (buf.get! (j + 2)).toUInt32
    let b3 := (buf.get! (j + 3)).toUInt32
    w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
  for i in [16:64] do
    let w15 := w[i - 15]!
    let w2 := w[i - 2]!
    let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
    let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
    w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := state[0]!
  let mut b := state[1]!
  let mut c := state[2]!
  let mut d := state[3]!
  let mut e := state[4]!
  let mut f := state[5]!
  let mut g := state[6]!
  let mut h := state[7]!
  for i in [:64] do
    let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := h + s1 + ch + sha256K[i]! + w[i]!
    let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := s0 + maj
    h := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return #[
    state[0]! + a, state[1]! + b, state[2]! + c, state[3]! + d,
    state[4]! + e, state[5]! + f, state[6]! + g, state[7]! + h
  ]

private def sha256 (data : ByteArray) : ByteArray := Id.run do
  let mut state := sha256H0
  let fullBlocks := data.size / 64
  for bi in [:fullBlocks] do
    state := compressBlock state data (bi * 64)
  let remOff := fullBlocks * 64
  let remLen := data.size - remOff
  let totalLen := if remLen < 56 then 64 else 128
  let mut tail := ByteArray.emptyWithCapacity totalLen
  for i in [:remLen] do
    tail := tail.push (data.get! (remOff + i))
  tail := tail.push 0x80
  while tail.size < totalLen - 8 do
    tail := tail.push 0
  let bitLen : UInt64 := data.size.toUInt64 * 8
  for shift in [56, 48, 40, 32, 24, 16, 8, 0] do
    tail := tail.push ((bitLen >>> shift.toUInt64) &&& 0xff).toUInt8
  state := compressBlock state tail 0
  if totalLen == 128 then
    state := compressBlock state tail 64
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [:8] do
    let word := state[i]!
    out := out.push ((word >>> 24) &&& 0xff).toUInt8
    out := out.push ((word >>> 16) &&& 0xff).toUInt8
    out := out.push ((word >>> 8) &&& 0xff).toUInt8
    out := out.push (word &&& 0xff).toUInt8
  return out

-- ============================================================================
-- Canonical term encoding & theorem hashing matching `core/src/holb.rs`
-- ============================================================================

private def pushU16Le (out : ByteArray) (v : Nat) : ByteArray :=
  out.push (v &&& 0xff).toUInt8 |>.push ((v >>> 8) &&& 0xff).toUInt8

private def pushU32Le (out : ByteArray) (v : Nat) : ByteArray :=
  out.push (v &&& 0xff).toUInt8
    |>.push ((v >>> 8) &&& 0xff).toUInt8
    |>.push ((v >>> 16) &&& 0xff).toUInt8
    |>.push ((v >>> 24) &&& 0xff).toUInt8

private def pushU64Le (out : ByteArray) (v : UInt64) : ByteArray :=
  let lo := (v &&& 0xffffffff).toNat
  let hi := (v >>> 32).toNat
  pushU32Le (pushU32Le out lo) hi

private def trapToU8 : Trap → UInt8
  | .unreachable => 0
  | .outOfFuel => 1
  | .stackUnderflow => 2
  | .typeMismatch => 3
  | .badLocal => 4
  | .badGlobal => 5
  | .badFunc => 6
  | .badIndirectCall => 7
  | .outOfBounds => 8
  | .divByZero => 9
  | .intOverflow => 10
  | .callDepthExceeded => 11

private def trapFromU8 : UInt8 → Option Trap
  | 0 => some .unreachable
  | 1 => some .outOfFuel
  | 2 => some .stackUnderflow
  | 3 => some .typeMismatch
  | 4 => some .badLocal
  | 5 => some .badGlobal
  | 6 => some .badFunc
  | 7 => some .badIndirectCall
  | 8 => some .outOfBounds
  | 9 => some .divByZero
  | 10 => some .intOverflow
  | 11 => some .callDepthExceeded
  | _ => none

private def aluFromTag : UInt8 → Option SymbolicAluOp
  | 0 => some .i32Add
  | 1 => some .i32Sub
  | 2 => some .i32Mul
  | 3 => some .i32Xor
  | 4 => some .i32And
  | 5 => some .i32Or
  | 6 => some .i32Shl
  | 7 => some .i32ShrU
  | 8 => some .i32Eq
  | 9 => some .i32Ne
  | 10 => some .i32LtU
  | 11 => some .i32LeS
  | 12 => some .i32GeU
  | 13 => some .i32Eqz
  | _ => none

private def constIdNat : HolConst → Nat
  | .eq => 0
  | .evalWasm => 1
  | .choice => 2
  | .wasmDecodeOk => 3
  | .wasmStep => 4
  | .wasmIsOk => 5
  | .user id => id

mutual
  private def encodeTypeCanon (ty : HolType) (out : ByteArray) : ByteArray :=
    match ty with
    | .var v => pushU16Le (out.push 0) v
    | .bool => pushU32Le (pushU32Le (out.push 1) 0) 0
    | .arr a b =>
      let out := pushU32Le (pushU32Le (out.push 1) 1) 2
      encodeTypeCanon b (encodeTypeCanon a out)
    | .bytes => pushU32Le (pushU32Le (out.push 1) 2) 0
    | .hash => pushU32Le (pushU32Le (out.push 1) 3) 0
    | .u64 => pushU32Le (pushU32Le (out.push 1) 4) 0
    | .outcome => pushU32Le (pushU32Le (out.push 1) 5) 0
    | .u32 => pushU32Le (pushU32Le (out.push 1) 6) 0
    | .ind => pushU32Le (pushU32Le (out.push 1) 7) 0
    | .user id args =>
      let out := pushU32Le (pushU32Le (out.push 1) id) args.length
      encodeTypeCanonList args out

  private def encodeTypeCanonList (ts : List HolType) (out : ByteArray) : ByteArray :=
    match ts with
    | [] => out
    | t :: rest => encodeTypeCanonList rest (encodeTypeCanon t out)
end

private def encodeTermCanon (t : HolTerm) (out : ByteArray) : ByteArray :=
  match t with
  | .bvar i ty => encodeTypeCanon ty (pushU32Le (out.push 0) i)
  | .fvar id ty => encodeTypeCanon ty (pushU32Le (out.push 1) id)
  | .const c args =>
    let out := pushU32Le (pushU32Le (out.push 2) (constIdNat c)) args.length
    encodeTypeCanonList args out
  | .app f a => encodeTermCanon a (encodeTermCanon f (out.push 3))
  | .abs ty b => encodeTermCanon b (encodeTypeCanon ty (out.push 4))
  | .hashLit h => (out.push 5) ++ h.bytes
  | .bytesLit b => (pushU32Le (out.push 6) b.size) ++ b
  | .u32Lit v => pushU32Le (out.push 7) v.toNat
  | .u64Lit v => pushU64Le (out.push 8) v
  | .outcomeLit o =>
    let out := out.push 9
    match o with
    | .ok none => out.push 0
    | .ok (some v) => pushU32Le (out.push 1) v.toNat
    | .trap tr => (out.push 3).push (trapToU8 tr)

private def hashThmConcl (t : HolTerm) : WasmHash :=
  let prefixBytes := "HOLW-THM-V1".toUTF8.push 0
  let encoded := encodeTermCanon t prefixBytes
  ⟨sha256 encoded⟩

-- ============================================================================
-- `.holb` ProofOp AST and binary decoder matching `core/src/holb.rs`
-- ============================================================================

private inductive ProofOp where
  | refl (t : HolTerm)
  | trans (a b : Nat)
  | mkComb (f a : Nat)
  | abs (fvarId : Nat) (ty : HolType) (thm : Nat)
  | beta (absTerm arg : HolTerm)
  | assume (p : HolTerm)
  | eqMp (eqThm pThm : Nat)
  | deductAntisym (a b : Nat)
  | instType (subst : List (Nat × HolType)) (thm : Nat)
  | instTerm (subst : List (Nat × HolType × HolTerm)) (thm : Nat)
  | defConst (id tyArity : Nat) (rhs : HolTerm)
  | defType (tyId tyArity absId repId witnessThm : Nat)
  | foundationalAxiom (kind : FoundationalAxiomKind)
  | refThm (h : WasmHash)
  | wasmEval (wasmHash : WasmHash) (inputBytes : ByteArray) (fuel : UInt64)

private structure Reader where
  bytes : ByteArray
  pos : Nat

private abbrev ReadM := StateT Reader (Except String)

private def remaining : ReadM Nat := do
  let r ← get
  return r.bytes.size - r.pos

private def readU8 : ReadM UInt8 := do
  let r ← get
  if r.pos < r.bytes.size then
    set { r with pos := r.pos + 1 }
    return r.bytes.get! r.pos
  else
    throw "UnexpectedEof"

private def readSlice (n : Nat) : ReadM ByteArray := do
  let r ← get
  if r.pos + n > r.bytes.size then
    throw "UnexpectedEof"
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    out := out.push (r.bytes.get! (r.pos + i))
  set { r with pos := r.pos + n }
  return out

private def readHash : ReadM WasmHash := do
  let bs ← readSlice 32
  return ⟨bs⟩

private def readU64 : ReadM UInt64 := do
  let b0 ← readU8
  if (b0 &&& 0x80) == 0 then
    return b0.toUInt64
  let mut res : UInt64 := (b0 &&& 0x7f).toUInt64
  let mut shift : UInt64 := 7
  for _ in [1:10] do
    let b ← readU8
    if shift == 63 && b > 0x01 then
      throw "InvalidHolb"
    res := res ||| ((b &&& 0x7f).toUInt64 <<< shift)
    if (b &&& 0x80) == 0 then
      return res
    shift := shift + 7
  throw "InvalidHolb"

private def readU32 : ReadM UInt32 := do
  let v ← readU64
  if v > 0xffffffff then
    throw "InvalidHolb"
  return v.toUInt32

private def readU16 : ReadM Nat := do
  let v ← readU32
  if v.toNat > 0xffff then
    throw "InvalidHolb"
  return v.toNat

private def readCount : ReadM Nat := do
  let n := (← readU32).toNat
  let rem ← remaining
  if n > rem then
    throw "UnexpectedEof"
  return n

private def decodeTypeApp (ctor : Nat) (args : List HolType) : HolType :=
  match ctor, args with
  | 0, [] => .bool
  | 1, [a, b] => .arr a b
  | 2, [] => .bytes
  | 3, [] => .hash
  | 4, [] => .u64
  | 5, [] => .outcome
  | 6, [] => .u32
  | 7, [] => .ind
  | _, _ => .user ctor args

private def decodeConstId : Nat → HolConst
  | 0 => .eq
  | 1 => .evalWasm
  | 2 => .choice
  | 3 => .wasmDecodeOk
  | 4 => .wasmStep
  | 5 => .wasmIsOk
  | id => .user id

private def decodeHolb (bytes : ByteArray) : Except String (List ProofOp) := do
  let run : ReadM (List ProofOp) := do
    let magic ← readSlice 4
    if magic != "HOLW".toUTF8 then
      throw "InvalidHolb"
    let ver ← readU8
    if ver != 1 then
      throw "InvalidHolb"
    let tyN ← readCount
    let mut tys : Array HolType := Array.mkEmpty tyN
    for _ in [:tyN] do
      let tag ← readU8
      let ty ← match tag with
        | 0 => pure (HolType.var (← readU16))
        | 1 =>
          let ctor := (← readU32).toNat
          let n ← readCount
          let mut args : Array HolType := Array.mkEmpty n
          for _ in [:n] do
            let idx := (← readU32).toNat
            match tys[idx]? with
            | some t => args := args.push t
            | none => throw "PoolIndexOutOfRange"
          pure (decodeTypeApp ctor args.toList)
        | _ => throw "UnknownTag"
      tys := tys.push ty
    let getTy := fun (idx : Nat) =>
      match tys[idx]? with
      | some t => pure t
      | none => throw "PoolIndexOutOfRange"
    let tmN ← readCount
    let mut tms : Array HolTerm := Array.mkEmpty tmN
    for _ in [:tmN] do
      let tag ← readU8
      let tm ← match tag with
        | 0 =>
          let idx := (← readU32).toNat
          let ty ← getTy (← readU32).toNat
          pure (HolTerm.bvar idx ty)
        | 1 =>
          let id := (← readU32).toNat
          let ty ← getTy (← readU32).toNat
          pure (HolTerm.fvar id ty)
        | 2 =>
          let id := (← readU32).toNat
          let n ← readCount
          let mut args : Array HolType := Array.mkEmpty n
          for _ in [:n] do
            args := args.push (← getTy (← readU32).toNat)
          pure (HolTerm.const (decodeConstId id) args.toList)
        | 3 =>
          let fi := (← readU32).toNat
          let ai := (← readU32).toNat
          match tms[fi]?, tms[ai]? with
          | some f, some a => pure (HolTerm.app f a)
          | _, _ => throw "PoolIndexOutOfRange"
        | 4 =>
          let ty ← getTy (← readU32).toNat
          let bi := (← readU32).toNat
          match tms[bi]? with
          | some b => pure (HolTerm.abs ty b)
          | none => throw "PoolIndexOutOfRange"
        | 5 => pure (HolTerm.hashLit (← readHash))
        | 6 =>
          let n ← readCount
          pure (HolTerm.bytesLit (← readSlice n))
        | 7 => pure (HolTerm.u32Lit (← readU32))
        | 8 => pure (HolTerm.u64Lit (← readU64))
        | 9 =>
          let otag ← readU8
          match otag with
          | 0 => pure (HolTerm.outcomeLit (.ok none))
          | 1 => pure (HolTerm.outcomeLit (.ok (some (← readU32))))
          | 2 =>
            let _ ← readU64
            throw "UnsupportedI64Outcome"
          | 3 =>
            let tb ← readU8
            match trapFromU8 tb with
            | some tr => pure (HolTerm.outcomeLit (.trap tr))
            | none => throw "UnknownTag"
          | _ => throw "UnknownTag"
        | _ => throw "UnknownTag"
      tms := tms.push tm
    let getTm := fun (idx : Nat) =>
      match tms[idx]? with
      | some t => pure t
      | none => throw "PoolIndexOutOfRange"
    let opN ← readCount
    let mut ops : Array ProofOp := Array.mkEmpty opN
    for _ in [:opN] do
      let tag ← readU8
      let op ← match tag with
        | 0 => pure (ProofOp.refl (← getTm (← readU32).toNat))
        | 1 => pure (ProofOp.trans (← readU32).toNat (← readU32).toNat)
        | 2 => pure (ProofOp.mkComb (← readU32).toNat (← readU32).toNat)
        | 3 =>
          let fvid := (← readU32).toNat
          let ty ← getTy (← readU32).toNat
          let thm := (← readU32).toNat
          pure (ProofOp.abs fvid ty thm)
        | 4 =>
          let absT ← getTm (← readU32).toNat
          let argT ← getTm (← readU32).toNat
          pure (ProofOp.beta absT argT)
        | 5 => pure (ProofOp.assume (← getTm (← readU32).toNat))
        | 6 => pure (ProofOp.eqMp (← readU32).toNat (← readU32).toNat)
        | 7 => pure (ProofOp.deductAntisym (← readU32).toNat (← readU32).toNat)
        | 8 =>
          let n ← readCount
          let mut subst : Array (Nat × HolType) := Array.mkEmpty n
          for _ in [:n] do
            let k ← readU16
            let ty ← getTy (← readU32).toNat
            subst := subst.push (k, ty)
          let thm := (← readU32).toNat
          pure (ProofOp.instType subst.toList thm)
        | 9 =>
          let n ← readCount
          let mut subst : Array (Nat × HolType × HolTerm) := Array.mkEmpty n
          for _ in [:n] do
            let id := (← readU32).toNat
            let ty ← getTy (← readU32).toNat
            let repl ← getTm (← readU32).toNat
            subst := subst.push (id, ty, repl)
          let thm := (← readU32).toNat
          pure (ProofOp.instTerm subst.toList thm)
        | 10 =>
          let id := (← readU32).toNat
          let ar ← readU16
          let rhs ← getTm (← readU32).toNat
          pure (ProofOp.defConst id ar rhs)
        | 11 =>
          let tyId := (← readU32).toNat
          let tyAr ← readU16
          let absId := (← readU32).toNat
          let repId := (← readU32).toNat
          let wit := (← readU32).toNat
          pure (ProofOp.defType tyId tyAr absId repId wit)
        | 12 =>
          let axTag ← readU8
          let ax ← match axTag with
            | 0 => pure FoundationalAxiomKind.holEta
            | 1 => pure FoundationalAxiomKind.holChoice
            | 2 => pure FoundationalAxiomKind.holInfinity
            | 3 => pure (FoundationalAxiomKind.wasm .decodeDeterminism)
            | 4 => pure (FoundationalAxiomKind.wasm .fuelMonotonicity)
            | 5 => pure (FoundationalAxiomKind.wasm .outOfFuelZero)
            | 6 =>
              let t ← readU8
              match aluFromTag t with
              | some op => pure (FoundationalAxiomKind.wasm (.aluIdentity op))
              | none => throw "UnknownAxiom"
            | 7 =>
              let t ← readU8
              match aluFromTag t with
              | some op =>
                let a ← readU32
                let b ← readU32
                pure (FoundationalAxiomKind.wasm (.aluStepEval op a b))
              | none => throw "UnknownAxiom"
            | _ => throw "UnknownAxiom"
          pure (ProofOp.foundationalAxiom ax)
        | 13 => pure (ProofOp.refThm (← readHash))
        | 14 =>
          let h ← readHash
          let n ← readCount
          let inp ← readSlice n
          let fuel ← readU64
          pure (ProofOp.wasmEval h inp fuel)
        | _ => throw "UnknownTag"
      ops := ops.push op
    let rem ← remaining
    if rem != 0 then
      throw "TrailingBytes"
    return ops.toList
  let (ops, _) ← run.run { bytes := bytes, pos := 0 }
  return ops

-- ============================================================================
-- Executable Lean HOL-W kernel matching `core/src/hol.rs::Kernel::verify_ops`
-- ============================================================================

private def axiomMaskOf : FoundationalAxiomKind → UInt32
  | .holEta => 1
  | .holChoice => 2
  | .holInfinity => 4
  | .wasm _ => 16

private def axiomMaskWasmEval : UInt32 := 8

private structure KernelThm where
  hyps : List HolTerm
  concl : HolTerm
  axioms : UInt32

private structure KernelState where
  sig : TheorySig
  modules : List (WasmHash × ByteArray)
  thms : List (WasmHash × KernelThm)

private def KernelState.init (mods : List (WasmHash × ByteArray)) : KernelState :=
  { sig := TheorySig.empty, modules := mods, thms := [] }

private def builtinTypeArity? : Nat → Option Nat
  | 0 => some 0
  | 1 => some 2
  | 2 => some 0
  | 3 => some 0
  | 4 => some 0
  | 5 => some 0
  | 6 => some 0
  | 7 => some 0
  | _ => none

private def isBuiltinConstId (id : Nat) : Bool := id < 6

private def lookupTypeArity (sig : TheorySig) (id : Nat) : Option Nat :=
  match builtinTypeArity? id with
  | some ar => some ar
  | none => sig.typeArity? id

private def validateTypeE (sig : TheorySig) : HolType → Except String Unit
  | .var _ => pure ()
  | .bool | .bytes | .hash | .u64 | .outcome | .u32 | .ind => pure ()
  | .arr a b => do
    validateTypeE sig a
    validateTypeE sig b
  | .user id args => do
    match lookupTypeArity sig id with
    | none => throw "UnknownType"
    | some ar =>
      if args.length != ar then
        throw "TypeArityMismatch"
      for a in args do
        validateTypeE sig a

private def destFunE : HolType → Except String (HolType × HolType)
  | .arr dom cod => pure (dom, cod)
  | _ => throw "NotFunctionType"

private def destEqE : HolTerm → Except String (HolType × HolTerm × HolTerm)
  | .app (.app (.const .eq [ty]) lhs) rhs => pure (ty, lhs, rhs)
  | _ => throw "NotEquality"

private def checkConstE (sig : TheorySig) (c : HolConst) (args : List HolType) : Except String HolType :=
  match c with
  | .eq => do
    match args with
    | [α] =>
      validateTypeE sig α
      pure (.arr α (.arr α .bool))
    | _ => throw "ConstTypeArityMismatch"
  | .choice => do
    match args with
    | [α] =>
      validateTypeE sig α
      pure (.arr (.arr α .bool) α)
    | _ => throw "ConstTypeArityMismatch"
  | .evalWasm => do
    if args.length != 0 then throw "ConstTypeArityMismatch"
    pure (.arr .hash (.arr .bytes (.arr .u64 .outcome)))
  | .wasmDecodeOk => do
    if args.length != 0 then throw "ConstTypeArityMismatch"
    pure (.arr .hash .bool)
  | .wasmStep => do
    if args.length != 0 then throw "ConstTypeArityMismatch"
    pure (.arr .u32 (.arr .u32 (.arr .u32 .u32)))
  | .wasmIsOk => do
    if args.length != 0 then throw "ConstTypeArityMismatch"
    pure (.arr .outcome .bool)
  | .user id => do
    match sig.constDecl? id with
    | none => throw "UnknownConst"
    | some d =>
      if args.length != d.tyArity then
        throw "ConstTypeArityMismatch"
      for a in args do
        validateTypeE sig a
      pure (substType (listTySubst args) d.ty)

private def typeOfE (sig : TheorySig) (bctx : List HolType) : HolTerm → Except String HolType
  | .bvar i ty =>
    match bctx[i]? with
    | none => throw "DanglingBVar"
    | some ty' => if ty' != ty then throw "TypeMismatch" else pure ty
  | .fvar _ ty => do
    validateTypeE sig ty
    pure ty
  | .const c args => checkConstE sig c args
  | .app f a => do
    let fty ← typeOfE sig bctx f
    let (dom, cod) ← destFunE fty
    let aty ← typeOfE sig bctx a
    if dom != aty then throw "TypeMismatch"
    pure cod
  | .abs domTy body => do
    validateTypeE sig domTy
    let cod ← typeOfE sig (domTy :: bctx) body
    pure (.arr domTy cod)
  | .hashLit _ => pure .hash
  | .bytesLit _ => pure .bytes
  | .u32Lit _ => pure .u32
  | .u64Lit _ => pure .u64
  | .outcomeLit _ => pure .outcome

private def mergeHyps (h1 h2 : List HolTerm) : List HolTerm :=
  h2.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) h1

private def dedupHyps (hs : List HolTerm) : List HolTerm :=
  hs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

private def lookupModule (mods : List (WasmHash × ByteArray)) (h : WasmHash) : Option ByteArray :=
  (mods.find? (fun p => p.1 == h)).map Prod.snd

private def lookupThm (thms : List (WasmHash × KernelThm)) (h : WasmHash) : Option KernelThm :=
  (thms.find? (fun p => p.1 == h)).map Prod.snd

private def insertThmIfAbsent (thms : List (WasmHash × KernelThm)) (h : WasmHash) (th : KernelThm) :
    List (WasmHash × KernelThm) :=
  match lookupThm thms h with
  | some _ => thms
  | none => (h, th) :: thms

private def insertThmOverwrite (thms : List (WasmHash × KernelThm)) (h : WasmHash) (th : KernelThm) :
    List (WasmHash × KernelThm) :=
  (h, th) :: thms

private def stepOp (st : KernelState) (steps : Array KernelThm) (op : ProofOp) :
    Except String (KernelState × KernelThm) :=
  let getStep := fun (i : Nat) =>
    match steps[i]? with
    | some t => pure t
    | none => throw "InvalidThmRef"
  match op with
  | .refl t => do
    let ty ← typeOfE st.sig [] t
    pure (st, { hyps := [], concl := mkEq ty t t, axioms := 0 })
  | .trans i1 i2 => do
    let t1 ← getStep i1
    let t2 ← getStep i2
    let (ty1, l1, r1) ← destEqE t1.concl
    let (ty2, l2, r2) ← destEqE t2.concl
    if r1 != l2 || ty1 != ty2 then throw "TermMismatch"
    pure (st, {
      hyps := mergeHyps t1.hyps t2.hyps
      concl := mkEq ty1 l1 r2
      axioms := t1.axioms ||| t2.axioms
    })
  | .mkComb iF iA => do
    let tf ← getStep iF
    let ta ← getStep iA
    let (fty, f, g) ← destEqE tf.concl
    let (aty, x, y) ← destEqE ta.concl
    let (dom, cod) ← destFunE fty
    if dom != aty then throw "TypeMismatch"
    pure (st, {
      hyps := mergeHyps tf.hyps ta.hyps
      concl := mkEq cod (.app f x) (.app g y)
      axioms := tf.axioms ||| ta.axioms
    })
  | .abs fvarId ty thmIdx => do
    validateTypeE st.sig ty
    let t ← getStep thmIdx
    let (eqTy, l, r) ← destEqE t.concl
    if t.hyps.any (fun h => containsFVar fvarId ty h) then
      throw "VarFreeInHyps"
    let lb := abstractFVar fvarId ty 0 l
    let rb := abstractFVar fvarId ty 0 r
    pure (st, {
      hyps := t.hyps
      concl := mkEq (.arr ty eqTy) (.abs ty lb) (.abs ty rb)
      axioms := t.axioms
    })
  | .beta absTerm arg => do
    match absTerm with
    | .abs domTy body =>
      let absTy ← typeOfE st.sig [] absTerm
      let argTy ← typeOfE st.sig [] arg
      if domTy != argTy then throw "TypeMismatch"
      let (_, codTy) ← destFunE absTy
      let rhs := instantiateBVar 0 arg body
      pure (st, { hyps := [], concl := mkEq codTy (.app absTerm arg) rhs, axioms := 0 })
    | _ => throw "NotAbstraction"
  | .assume p => do
    let ty ← typeOfE st.sig [] p
    if ty != .bool then throw "NotBool"
    pure (st, { hyps := [p], concl := p, axioms := 0 })
  | .eqMp eqIdx pIdx => do
    let teq ← getStep eqIdx
    let tp ← getStep pIdx
    let (ty, p, q) ← destEqE teq.concl
    if ty != .bool then throw "NotBool"
    if p != tp.concl then throw "TermMismatch"
    pure (st, {
      hyps := mergeHyps teq.hyps tp.hyps
      concl := q
      axioms := teq.axioms ||| tp.axioms
    })
  | .deductAntisym i1 i2 => do
    let t1 ← getStep i1
    let t2 ← getStep i2
    let h1 := t1.hyps.filter (· != t2.concl)
    let h2 := t2.hyps.filter (· != t1.concl)
    pure (st, {
      hyps := mergeHyps h1 h2
      concl := mkEq .bool t1.concl t2.concl
      axioms := t1.axioms ||| t2.axioms
    })
  | .instType subst thmIdx => do
    let mut seen : List Nat := []
    for (k, ty) in subst do
      validateTypeE st.sig ty
      if seen.contains k then throw "DuplicateSubst"
      seen := k :: seen
    let t ← getStep thmIdx
    let σfn := lookupTySubst subst
    pure (st, {
      hyps := dedupHyps (t.hyps.map (substTypeTerm σfn))
      concl := substTypeTerm σfn t.concl
      axioms := t.axioms
    })
  | .instTerm subst thmIdx => do
    let mut seen : List (Nat × HolType) := []
    for (id, ty, repl) in subst do
      validateTypeE st.sig ty
      let rty ← typeOfE st.sig [] repl
      if rty != ty then throw "TypeMismatch"
      if seen.contains (id, ty) then throw "DuplicateSubst"
      seen := (id, ty) :: seen
    let t ← getStep thmIdx
    pure (st, {
      hyps := dedupHyps (t.hyps.map (substFVars subst))
      concl := substFVars subst t.concl
      axioms := t.axioms
    })
  | .defConst id tyArity rhs => do
    if isBuiltinConstId id || st.sig.constDecl? id != none then
      throw "DuplicateConst"
    let rhsTy ← typeOfE st.sig [] rhs
    if hasFVar rhs then throw "NonClosedDef"
    if !(tyVarsUnderTerm tyArity rhs) || !(tyVarsUnder tyArity rhsTy) then
      throw "FreeTypeVarInDef"
    let ax := mkDefConstAxiom id tyArity rhsTy rhs
    let sig' := st.sig.addConst id tyArity rhsTy ax
    pure ({ st with sig := sig' }, { hyps := [], concl := ax, axioms := 0 })
  | .defType tyId tyArity absId repId witnessIdx => do
    if lookupTypeArity st.sig tyId != none then
      throw "DuplicateType"
    if absId == repId || isBuiltinConstId absId || isBuiltinConstId repId ||
       st.sig.constDecl? absId != none || st.sig.constDecl? repId != none then
      throw "DuplicateConst"
    let wthm ← getStep witnessIdx
    if !wthm.hyps.isEmpty then throw "UnclosedHypotheses"
    let pred ← match wthm.concl with
      | .app p _ => pure p
      | _ => throw "NotApplication"
    if hasFVar pred then throw "NonClosedDef"
    let predTy ← typeOfE st.sig [] pred
    let (repTy, cod) ← destFunE predTy
    if cod != .bool then throw "NotBool"
    if !(tyVarsUnderTerm tyArity pred) || !(tyVarsUnder tyArity repTy) then
      throw "FreeTypeVarInDef"
    let absRepAx := mkDefTypeAbsRepAxiom tyId tyArity absId repId
    let repAbsAx := mkDefTypeRepAbsAxiom tyArity absId repId repTy pred
    let sig' := st.sig.addType tyId tyArity absId repId repTy absRepAx repAbsAx
    let raThm : KernelThm := { hyps := [], concl := repAbsAx, axioms := wthm.axioms }
    let raHash := hashThmConcl repAbsAx
    let thms' := insertThmOverwrite st.thms raHash raThm
    pure ({ st with sig := sig', thms := thms' }, { hyps := [], concl := absRepAx, axioms := wthm.axioms })
  | .foundationalAxiom kind =>
    pure (st, { hyps := [], concl := axiomTerm kind, axioms := axiomMaskOf kind })
  | .refThm h => do
    match lookupThm st.thms h with
    | none => throw "UnknownThm"
    | some stored =>
      if !stored.hyps.isEmpty then throw "UnclosedHypotheses"
      pure (st, stored)
  | .wasmEval wasmHash inputBytes fuel => do
    match lookupModule st.modules wasmHash with
    | none => throw "UnknownWasmModule"
    | some wasmBytes =>
      match decodeNarrowWasm wasmBytes with
      | .error _ => throw "WasmParse"
      | .ok mod =>
        let run := evalNarrowBytes mod inputBytes fuel.toNat
        let lhs := mkEvalWasm (.hashLit wasmHash) (.bytesLit inputBytes) (.u64Lit fuel)
        let concl := mkEq .outcome lhs (.outcomeLit run.outcome)
        pure (st, { hyps := [], concl := concl, axioms := axiomMaskWasmEval })

private def verifyOps (initSt : KernelState) (ops : List ProofOp) :
    KernelState × Except String (ByteArray × UInt32) :=
  if ops.isEmpty then
    (initSt, .error "EmptyProof")
  else
    let rec go (st : KernelState) (steps : Array KernelThm) :
        List ProofOp → Except String (KernelState × Array KernelThm)
      | [] => pure (st, steps)
      | op :: rest => do
        let (st', th) ← stepOp st steps op
        go st' (steps.push th) rest
    match go initSt (Array.mkEmpty ops.length) ops with
    | .error err => (initSt, .error err)
    | .ok (st', steps) =>
      match steps.back? with
      | none => (initSt, .error "EmptyProof")
      | some last =>
        if !last.hyps.isEmpty then
          (initSt, .error "UnclosedHypotheses")
        else
          let h := hashThmConcl last.concl
          let stFinal := { st' with thms := insertThmIfAbsent st'.thms h last }
          let canon := encodeTermCanon last.concl ByteArray.empty
          (stFinal, .ok (canon, last.axioms))

-- ============================================================================
-- Line protocol driver
-- Format per line:
--   <modules_spec> <holb_hex_1> [<holb_hex_2> ...]
-- where `<modules_spec>` is `-` or `hash1:wasm1,hash2:wasm2,...`
-- Outputs per proof:
--   `OK <canonical_concl_hex> <axioms_mask>` or `ERR <error_tag>`
-- Multiple proofs on one line share a persistent `KernelState` (with rollback on error)
-- and their results are joined with ` | `.
-- ============================================================================

private def splitTokens (s : String) : List String :=
  (s.splitOn " ").flatMap (fun p => p.splitOn "\t")
    |>.flatMap (fun p => p.splitOn "\r")
    |>.flatMap (fun p => p.splitOn "\n")
    |>.filter (!·.isEmpty)

private def parseModulesSpec (spec : String) : Option (List (WasmHash × ByteArray)) :=
  if spec == "-" then
    some []
  else
    let entries := spec.splitOn ","
    let rec go : List String → List (WasmHash × ByteArray) → Option (List (WasmHash × ByteArray))
      | [], acc => some acc.reverse
      | e :: rest, acc =>
        match e.splitOn ":" with
        | [hHex, wHex] => do
          let hBytes ← parseHex hHex
          if hBytes.size != 32 then none
          let wBytes ← parseHex wHex
          go rest ((⟨hBytes⟩, wBytes) :: acc)
        | _ => none
    go entries []

private def evalProofHex (st : KernelState) (holbHex : String) : KernelState × String :=
  match parseHex holbHex with
  | none => (st, "ERR InvalidHex")
  | some bytes =>
    match decodeHolb bytes with
    | .error err => (st, s!"ERR {err}")
    | .ok ops =>
      let (st', res) := verifyOps st ops
      match res with
      | .error err => (st', s!"ERR {err}")
      | .ok (canon, mask) => (st', s!"OK {toHexLower canon} {mask.toNat}")

private def evalLine (parts : List String) : String :=
  match parts with
  | modSpec :: firstProof :: restProofs =>
    match parseModulesSpec modSpec with
    | none => "ERR InvalidModulesSpec"
    | some mods =>
      let initSt := KernelState.init mods
      let proofs := firstProof :: restProofs
      let rec go (st : KernelState) (ps : List String) (acc : List String) : List String :=
        match ps with
        | [] => acc.reverse
        | p :: ps' =>
          let (st', out) := evalProofHex st p
          go st' ps' (out :: acc)
      String.intercalate " | " (go initSt proofs [])
  | _ => "ERR InvalidFormat"

end Metatheory.HolConformanceCli

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut outLines : Array String := #[]
  while true do
    let line ← stdin.getLine
    if line.isEmpty then
      break
    let parts := Metatheory.HolConformanceCli.splitTokens line
    if !parts.isEmpty then
      outLines := outLines.push (Metatheory.HolConformanceCli.evalLine parts)
  if !outLines.isEmpty then
    stdout.putStr (String.intercalate "\n" outLines.toList ++ "\n")
  stdout.flush
