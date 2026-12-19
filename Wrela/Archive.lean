import Wrela.Kernel

namespace Wrela

def showCode : Program → String
  | [] => "id"
  | p => String.intercalate " " (p.map fun op => (isa.get op).1)

def parseCode (s : String) : Except String Program := do
  if s == "id" then return []
  let tokens := s.splitOn " "
  tokens.mapM fun name => do
    let some op := (List.finRange 16).find? (fun op => (isa.get op).1 == name)
      | throw s!"unknown instruction '{name}'"
    return op

private def hex := "0123456789abcdef".toList

def showTable (t : Table) : String :=
  String.ofList (t.toArray.toList.map fun x => hex[x.val]!)

def parseTable (s : String) : Except String Table := do
  let values ← s.toList.mapM fun c => do
    let some x := (List.finRange 16).find? (fun i => hex[i.val]! == c)
      | throw s!"expected lowercase hex, got '{c}'"
    return x
  let a := values.toArray
  if h : a.size = 16 then return ⟨a, h⟩
  throw "a specification needs exactly 16 outputs"

structure Archive where
  policy : Policy := baseline
  entries : Array Entry := #[]

def Archive.lookup (a : Archive) (spec : Table) : Option (Checked spec) :=
  a.entries.findSome? fun e => if h : e.spec = spec then some (h ▸ e.witness) else none

def Archive.insert {spec : Table} (a : Archive) (w : Checked spec) : Archive :=
  let item := Entry.mk spec w
  match a.entries.findIdx? (·.spec == spec) with
  | none => { a with entries := a.entries.push item }
  | some i => { a with entries := a.entries.modify i fun prev =>
      if w.code.length < prev.witness.code.length then item else prev }

private def version := "wrela-v1 "

def Archive.encode (a : Archive) : String :=
  let header := version ++ showCode a.policy.code
  let rows := a.entries.toList.map fun e => s!"{showTable e.spec} {showCode e.witness.code}"
  String.intercalate "\n" (header :: rows) ++ "\n"

def Archive.decode (text : String) : Except String Archive := do
  let header :: lines := (text.dropSuffix "\n").toString.splitOn "\n"
    | throw "empty archive"
  unless header.startsWith version do throw "invalid archive version"
  let some policy := policy? (← parseCode (header.dropPrefix version).toString)
    | throw "policy does not cover every opcode"
  let mut a : Archive := { policy }
  for line in lines, i in [2:lines.length + 2] do
    let spec ← parseTable (line.take 16).toString
    unless (line.drop 16).startsWith " " do throw s!"malformed row {i}"
    let code ← parseCode (line.drop 17).toString
    let some item := check spec code | throw s!"failed equivalence check on row {i}"
    a := a.insert item
  return a

end Wrela
