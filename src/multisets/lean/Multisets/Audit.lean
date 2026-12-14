import Multisets.Tests

/-!
# Proof audit

Check the transitive axiom dependencies of the project's declarations.
An unfinished proof depends on `sorryAx`, which is outside the allowed set.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let names : Array Name := env.constants.fold (fun acc n _ =>
    if (`Multisets).isPrefixOf n && !n.isInternal then acc.push n else acc) #[]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for n in names do
    if let some (.thmInfo _) := env.find? n then
      count := count + 1
    let bad := (← collectAxioms n).filter fun a => !allowed.contains a
    unless bad.isEmpty do
      throwError "Unexpected axioms in {n}: {bad}"
  logInfo m!"AUDIT: {count} theorems checked. Only standard axioms used."

#print axioms Multisets.first_two_exist
#print axioms Multisets.first_two_sum
