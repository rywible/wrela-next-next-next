import Metatheory.DetWasmRefl

open Metatheory.DetWasmRefl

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

private def trapName : Trap → String
  | .unreachable => "Unreachable"
  | .outOfFuel => "OutOfFuel"
  | .stackUnderflow => "StackUnderflow"
  | .typeMismatch => "TypeMismatch"
  | .badLocal => "BadLocal"
  | .badGlobal => "BadGlobal"
  | .badFunc => "BadFunc"
  | .badIndirectCall => "BadIndirectCall"
  | .outOfBounds => "OutOfBounds"
  | .divByZero => "DivByZero"
  | .intOverflow => "IntOverflow"
  | .callDepthExceeded => "CallDepthExceeded"

private def decodeErrorTag : DecodeError → String
  | .badHeader => "BadHeader"
  | .unexpectedEof => "UnexpectedEof"
  | .forbiddenFloat => "ForbiddenFloat"
  | .forbiddenImport => "ForbiddenImport"
  | .forbiddenExtension b => s!"ForbiddenExtension({b.toNat})"
  | .unsupportedOpcode b => s!"UnsupportedOpcode({b.toNat})"
  | .unsupportedSection s => s!"UnsupportedSection({s.toNat})"
  | .badModule msg => s!"BadModule({msg})"

private def splitTokens (s : String) : List String :=
  (s.splitOn " ").flatMap (fun p => p.splitOn "\t")
    |>.flatMap (fun p => p.splitOn "\r")
    |>.flatMap (fun p => p.splitOn "\n")
    |>.filter (!·.isEmpty)

private def formatRunResult (res : RunResult) : String :=
  match res.outcome with
  | .ok none => s!"OK_NONE {res.fuelUsed}"
  | .ok (some v) => s!"OK_I32 {v.toNat} {res.fuelUsed}"
  | .trap t => s!"TRAP {trapName t} {res.fuelUsed}"

private def formatSimdRunResult (res : SimdRunResult) : String :=
  match res.outcome with
  | .ok none => s!"OK_NONE {res.fuelUsed}"
  | .ok (some (.i32 v)) => s!"OK_I32 {v.toNat} {res.fuelUsed}"
  | .ok (some (.v128 v)) => s!"OK_V128 {v.toHex} {res.fuelUsed}"
  | .trap t => s!"TRAP {trapName t} {res.fuelUsed}"

private def evalCaseLine (parts : List String) : String :=
  match parts with
  | ["MEM", wasmHex, inputHex, fuelStr] =>
    match parseHex wasmHex, parseHex inputHex, fuelStr.toNat? with
    | some wasmBytes, some inputBytes, some fuel =>
      match decodeMemWasm wasmBytes with
      | .error err => s!"ERR {decodeErrorTag err}"
      | .ok mod => formatRunResult (evalMemBytes mod inputBytes fuel)
    | _, _, _ => "ERR InvalidInputLine"
  | ["SIMD", wasmHex, inputHex, fuelStr] =>
    match parseHex wasmHex, parseHex inputHex, fuelStr.toNat? with
    | some wasmBytes, some inputBytes, some fuel =>
      match decodeSimdWasm wasmBytes with
      | .error err => s!"ERR {decodeErrorTag err}"
      | .ok mod => formatSimdRunResult (evalSimdBytes mod inputBytes fuel)
    | _, _, _ => "ERR InvalidInputLine"
  | [wasmHex, inputHex, fuelStr] =>
    match parseHex wasmHex, parseHex inputHex, fuelStr.toNat? with
    | some wasmBytes, some inputBytes, some fuel =>
      match decodeNarrowWasm wasmBytes with
      | .ok mod => formatRunResult (evalNarrowBytes mod inputBytes fuel)
      | .error _ =>
        match decodeMemWasm wasmBytes with
        | .ok mod => formatRunResult (evalMemBytes mod inputBytes fuel)
        | .error _ =>
          match decodeSimdWasm wasmBytes with
          | .ok mod => formatSimdRunResult (evalSimdBytes mod inputBytes fuel)
          | .error err => s!"ERR {decodeErrorTag err}"
    | _, _, _ => "ERR InvalidInputLine"
  | _ => "ERR InvalidFormat"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut outLines : Array String := #[]
  while true do
    let line ← stdin.getLine
    if line.isEmpty then
      break
    let parts := splitTokens line
    if !parts.isEmpty then
      outLines := outLines.push (evalCaseLine parts)
  if !outLines.isEmpty then
    stdout.putStr (String.intercalate "\n" outLines.toList ++ "\n")
  stdout.flush
