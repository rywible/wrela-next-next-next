import Wrela.Search
import Wrela.Archive

namespace Wrela

-- Small bit-field transformations. Search sees only their truth tables.
def training := #["lo inc", "lo dbl", "hi dec", "shr not", "even xor8", "odd rol",
                  "dbl mul3", "shr odd", "even neg", "mul3 inc", "ror lo", "rol hi"]

def heldOut := #["lo dec", "lo mul3", "hi inc", "shr neg", "even rol", "odd xor8",
                 "dbl dec", "shr even", "even not", "mul3 dec", "ror hi", "rol lo"]

def goals (codes : Array String) : Except String (Array Table) := do
  codes.mapM fun s => do return table (← parseCode s)

def metaFuel := 48
def fuel := 128

structure Generation where
  policy : Policy
  train : Score
  test : Score
  challengers : Nat

structure Experiment where
  history : Array Generation
  stopped : Bool
  archive : Archive

def experiment (search : Search) : Except String Experiment := do
  let train ← goals training
  let test ← goals heldOut
  let bench : Benchmark := { search, training := train, fuel }
  let report := fun p tried =>
    let batch := bench.run p
    Generation.mk p (score batch train) (score batch test) tried
  let mut policy := baseline
  let mut history := #[]
  let mut stopped := false
  for _ in [:12] do
    let (next, tried) := improve bench policy metaFuel
    history := history.push (report policy tried)
    let some upgrade := next | do
      stopped := true
      break
    policy := upgrade.next
  if !stopped then history := history.push (report policy 0)
  let mut archive : Archive := { policy }
  let finalBatch := bench.run policy
  for goal in train do
    if let some hit := solve finalBatch goal then
      archive := archive.insert hit.result
  return { history, stopped, archive }

end Wrela
