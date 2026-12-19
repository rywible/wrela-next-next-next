import Wrela.Experiment

open Wrela

private def load (path : String) : IO Archive := do
  IO.ofExcept (Archive.decode (← IO.FS.readFile path))

private def save (path : String) (a : Archive) : IO Unit := do
  let tmp := path ++ ".new"
  let out ← IO.FS.Handle.mk tmp .writeNew
  try
    out.putStr a.encode
    out.flush
    IO.FS.rename tmp path
  catch e =>
    IO.FS.removeFile tmp
    throw e

private def demo (path : Option String) : IO Unit := do
  let run ← IO.ofExcept (experiment enumerate)
  IO.println s!"Cold searches: {fuel} programs each; up to {metaFuel} policy proposals per round."
  for g in run.history, i in [:run.history.size] do
    IO.println s!"{i}  {showCode g.policy.code}  train {g.train.solved}/{training.size} (position sum {g.train.positions})  held-out {g.test.solved}/{heldOut.size}  challengers {g.challengers}"
  IO.println (if run.stopped then "No strict improvement in this prefix." else "Round limit reached.")
  let a := run.archive
  let goal ← IO.ofExcept (parseTable "2468246824682468")
  let probe := fun seeds =>
    match solve (enumerate a.policy 33 seeds) goal with
    | none => "miss"
    | some hit => s!"'{showCode hit.result.code}' at #{hit.attempt}"
  IO.println s!"Archive: {a.entries.size} checked programs. @{showTable goal} at budget 33: cold {probe #[]}, warm {probe a.entries}."
  if let some file := path then
    if ← System.FilePath.pathExists file then throw (IO.userError s!"refusing to overwrite {file}")
    save file a
    IO.println s!"Saved {file}"

private def runGoal (spec budget : String) (path : Option String) : IO Unit := do
  let some n := budget.toNat? | throw (IO.userError "budget must be a natural number")
  if n > 100000 then throw (IO.userError "maximum budget is 100000")
  let goal ← IO.ofExcept <| if spec.startsWith "@" then parseTable (spec.drop 1).toString
    else table <$> parseCode spec
  let a ← match path with
    | some file => load file
    | none => pure ({} : Archive)
  let cached := a.lookup goal
  let hit := solve (enumerate a.policy n a.entries) goal
  IO.println s!"@{showTable goal}  policy {showCode a.policy.code}  budget {n}"
  if let some h := hit then
    if cached.all (fun old => h.result.code.length < old.code.length) then
      IO.println s!"#{h.attempt}: {showCode h.result.code}  cost {h.result.code.length}  checked 16/16"
      if let some file := path then save file (a.insert h.result)
      return
  if let some old := cached then
    IO.println s!"archive: {showCode old.code}  cost {old.code.length}  checked 16/16"
  else
    throw (IO.userError "no witness in this search prefix")

private def usage : String :=
  "wrela demo [NEW_ARCHIVE]\nwrela solve 'PROGRAM|@HEX_TABLE' BUDGET [ARCHIVE]\nwrela check ARCHIVE\n\nInstructions (left to right): id (empty program), " ++
  String.intercalate " " (isa.toArray.toList.map Prod.fst)

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | [] | ["demo"] => demo none
    | ["demo", path] => demo (some path)
    | ["solve", spec, budget] => runGoal spec budget none
    | ["solve", spec, budget, path] => runGoal spec budget (some path)
    | ["check", path] =>
      let a ← load path
      IO.println s!"Verified policy '{showCode a.policy.code}' and {a.entries.size} distinct tables."
    | ["--help"] => IO.println usage
    | _ => throw (IO.userError usage)
    return 0
  catch e =>
    IO.eprintln s!"wrela: {e}"
    return 1
