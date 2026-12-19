import Wrela.Experiment

open Wrela

-- A closed equivalence proved by kernel reduction, not the native test runner.
example : ∀ x, eval [0, 2, 0] x = eval [2] x := by decide

private def expect (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

private def testKernel : IO Unit := do
  for (name, expected) in [("id", "0123456789abcdef"), ("inc", "123456789abcdef0"),
      ("dec", "f0123456789abcde"), ("rol", "02468ace13579bdf"), ("ror rol", "0123456789abcdef")] do
    let code ← IO.ofExcept (parseCode name)
    expect (showTable (table code) == expected) s!"wrong semantics for {name}"
  let wrong ← IO.ofExcept (parseTable "0123456789abcdee")
  expect (check wrong []).isNone "ignored mismatch on input 15"
  expect (policy? [8]).isNone "accepted non-surjective doubling policy"
  expect (policy? [5]).isSome "rejected xor8 permutation"
  let spec := table [2]
  expect (solve #[⟨[], spec⟩] spec).isNone "trusted forged proposal outputs"
  let some hit := solve (enumerate baseline 17 #[]) (table [0, 2, 0])
    | throw (IO.userError "failed to find cheaper equivalent")
  expect (hit.result.code == [2]) "did not reduce inc not inc to not"

private def testArchive : IO Unit := do
  for bad in ["v0 id\n", "wrela-v1 lo\n", "wrela-v1 id\n0123456789abcdef inc\n",
      "wrela-v1 id\n0123456789abcdef fake\n", "wrela-v1 id\nabc id\n"] do
    expect (Archive.decode bad).toOption.isNone s!"accepted corrupt archive: {bad}"
  let a ← IO.ofExcept (Archive.decode "wrela-v1 id\n0123456789abcdef inc dec\n0123456789abcdef id\n0123456789abcdef dec inc\n")
  expect (a.encode == "wrela-v1 id\n0123456789abcdef id\n") "did not keep shortest witness"
  expect ((a.lookup (table [0, 1])).isSome && (a.lookup (table [0])).isNone) "wrong semantic key"

private def testFeedback : IO Unit := do
  let allGoals ← IO.ofExcept (goals (training ++ heldOut))
  expect (allGoals.toList.eraseDups.length == allGoals.size) "training/test overlap or duplicate task"
  let overspend : Search := fun p n seeds => enumerate p (n + 17) seeds
  let tiny : Benchmark := ⟨overspend, #[table [0]], 1⟩
  expect ((tiny.measure baseline).solved == 0) "search bypassed the scorer's budget"
  let run ← IO.ofExcept (experiment enumerate)
  let trace := run.history.map fun g =>
    (showCode g.policy.code, g.train.solved, g.train.positions, g.test.solved, g.challengers)
  expect (run.stopped && trace == #[("id", 2, 236, 3, 1), ("inc", 3, 325, 4, 3),
      ("not", 12, 1021, 9, 6), ("xor8", 12, 784, 10, 10)]) s!"unexpected trace: {repr trace}"
  let archive ← IO.ofExcept (Archive.decode run.archive.encode)
  expect (archive.encode == run.archive.encode && archive.entries.size == 12) "archive replay failed"
  for n in [0, 1, 17, 48, 128] do
    for seeds in [#[], archive.entries] do
      expect ((enumerate archive.policy n seeds).size == n) s!"wrong proposal count for budget {n}"
  let target ← IO.ofExcept (parseTable "2468246824682468")
  let probe := fun seeds n => solve (enumerate archive.policy n seeds) target
  expect ((archive.lookup target).isNone && (probe #[] 33).isNone) "probe leaked into cold search"
  expect (probe archive.entries 17).isNone "seed extension appeared before its budget"
  let some h := probe archive.entries 18 | throw (IO.userError "failed to compose archived program")
  expect (showCode h.result.code == "lo inc dbl") "unexpected archive extension"

def main : IO Unit := do
  testKernel
  testArchive
  testFeedback
  IO.println "Kernel, archive, budget and self-search checks passed."
