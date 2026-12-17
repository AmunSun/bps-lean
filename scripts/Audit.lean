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
  let actual := names.qsort (· < ·)
  if actual.isEmpty || actual.toList != expected then
    let missing := expected.filter fun n => !actual.contains n
    let added := actual.filter fun n => !expected.contains n
    throwError "Check docs/theorems.txt (sorted, unique). Missing: {missing}; new: {added}"
  logInfo m!"Passed: {actual.size} named theorems; checked axiom dependencies of {count} declarations."
