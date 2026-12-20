import Metatheory.PolyWasm

/- Untrusted certificate writer. Only numeric literals from the binaries and the
computed costs enter the source. Check the output separately with `lake env lean`. -/
private def emit (lhs rhs : ByteArray) (lc rc : Nat) : String := s!"import Metatheory.HolCore

open Metatheory Metatheory.HolCore

namespace Certificate

def lhs : ByteArray := ByteArray.mk {repr lhs.data}
def rhs : ByteArray := ByteArray.mk {repr rhs.data}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem checked : PolyWasm.check lhs rhs = some ({lc}, {rc}) := by decide +kernel

theorem equivalent (env : ModuleEnv) (l r : WasmHash)
    (hl : env l = some lhs) (hr : env r = some rhs) :
    Valid env [] (mkEq .outcome
      (mkEvalWasm (.hashLit l) (.fvar 0 .bytes) (.u64Lit {lc}))
      (mkEvalWasm (.hashLit r) (.fvar 0 .bytes) (.u64Lit {rc}))) :=
  hol_core_sound (.wasmPolyEq l r lhs rhs {lc} {rc} {lc} {rc} hl hr checked (by decide) (by decide))

#print axioms equivalent
end Certificate"

def main (args : List String) : IO UInt32 := do
  let [left, right] := args | do
    IO.eprintln "usage: lake env lean --run PolyCheck.lean left.wasm right.wasm > Certificate.lean"
    return 2
  let lhs ← IO.FS.readBinFile left
  let rhs ← IO.FS.readBinFile right
  let some (lc, rc) := Metatheory.PolyWasm.check lhs rhs | do
    IO.eprintln "No certificate: outside the supported fragment or unequal on a probe."
    return 1
  IO.eprintln s!"Candidate certificate: {lc} and {rc} fuel. Run Lean on the output to verify."
  IO.println (emit lhs rhs lc rc)
  return 0
