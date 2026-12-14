import Multisets.Tests

/-!
# Proof audit

Check the transitive axiom dependencies of public and private declarations.
An unfinished proof depends on `sorryAx`, which is outside the allowed set.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let names : Array Name := env.constants.fold (fun acc n _ =>
    let userName := privateToUserName n
    if (`Multisets).isPrefixOf userName && !userName.isInternal then acc.push n else acc) #[]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for n in names do
    if let some (.thmInfo _) := env.find? n then
      count := count + 1
    let bad := (← collectAxioms n).filter fun a => !allowed.contains a
    unless bad.isEmpty do
      throwError "Unexpected axioms in {n}: {bad}"
  logInfo m!"AUDIT: {count} theorem declarations checked, including equation lemmas. Only standard axioms used."

#print axioms Multisets.first_two_exist
#print axioms Multisets.first_two_sum
#print axioms Multisets.first_double_sum
#print axioms Multisets.first_double_rank
#print axioms Multisets.row_three_sum
#print axioms Multisets.row_three_iff
#print axioms Multisets.row_three_unique
#print axioms Multisets.column_two_count
#print axioms Multisets.infinite_twins_iff
#print axioms Multisets.cell_card
#print axioms Multisets.cell_card_symm
#print axioms Multisets.double_fraction_lower
#print axioms Multisets.double_fraction_tendsto
#print axioms Multisets.largest_pair_iff
#print axioms Multisets.infinite_twins_iff_largest
#print axioms Multisets.gcdCount_eq_hits
#print axioms Multisets.gcdCount_total
#print axioms Multisets.gcdMean_eq
#print axioms Multisets.frequency_eq
#print axioms Multisets.diagonal_symmetry
#print axioms Multisets.diagonal_mean
#print axioms Multisets.infinite_twins_iff_mean
#print axioms Multisets.zeroFraction_finite_limit
#print axioms Multisets.infinite_twins_iff_zeroFraction
#print axioms Multisets.zeroFraction_ratio
#print axioms Multisets.zeroFraction_drop
#print axioms Multisets.zeroFraction_rise
#print axioms Multisets.infinite_twins_iff_drops
