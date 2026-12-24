import Lean
import BPS

/-!
Run from the repository root after `lake build`. Inspect the compiled declarations in
every imported BPS module, including definitions and generated helpers. The independent
list of named theorems also catches a missing import or a silently removed result.
-/

open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut names : Array String := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`BPS).isPrefixOf mod do continue
    for info in data.constants do
      let deps ← collectAxioms info.name
      let extra := deps.filter fun ax => !allowed.contains ax
      unless extra.isEmpty do
        throwError "{info.name} depends on disallowed axioms: {extra}"
      count := count + 1
      if info.isTheorem && (`BPS).isPrefixOf info.name && !info.name.isInternal then
        names := names.push info.name.toString
  let file ← IO.FS.readFile "docs/theorems.txt"
  let expected := file.splitOn "\n" |>.map (·.trimAscii.toString) |>.filter (· != "")
  -- Field projections and generated equations are audited, but are not paper lemmas.
  let other ← IO.FS.readFile "docs/generated.txt"
  let generated := other.splitOn "\n" |>.map (·.trimAscii.toString) |>.filter (· != "")
  -- Multiple import branches can emit the same generated equational lemma.
  -- Compare the whole multiset of records, including multiplicities.
  let actual := names.qsort (· < ·)
  let allNames := (expected ++ generated).mergeSort
  if expected.isEmpty || expected != expected.mergeSort || generated != generated.mergeSort ||
      actual.toList != allNames then
    let missing := allNames.diff actual.toList
    let added := actual.toList.diff allNames
    throwError "Check docs/theorems.txt and docs/generated.txt (sorted, counting generated copies). Missing: {missing}; new: {added}"
  logInfo m!"Passed: {expected.length} named theorems + {generated.length} generated; checked axiom dependencies of {count} declarations."
