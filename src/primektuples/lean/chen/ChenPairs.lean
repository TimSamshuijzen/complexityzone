import ChenTheorem
import ChenPairs.Partition
import ChenPairs.Progressions
import ChenPairs.Results
import ChenPairs.Anchored
import ChenPairs.Coverage
import ChenPairs.Separated
import Lean.Util.CollectAxioms

/-! # Check the shifted statements and the three imported libraries -/

-- Pin the meaning of the two source predicates independently of their names.
example (h : ℕ) (hh : Even h) (h0 : 0 < h) :
    {p : ℕ | p.Prime ∧ ((p + h).Prime ∨
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p + h = q * r)}.Infinite :=
  Chen.chen_twin h hh h0

open Filter in
open scoped Classical in
example (h : ℕ) (hh : Even h) (h0 : 0 < h) :
    ∀ᶠ x : ℕ in Filter.atTop, 0.67 * (x : ℝ) * Chen.chenConst h / (Real.log x) ^ 2 ≤
      (((Finset.range (x + 1)).filter fun p => p.Prime ∧ ((p + h).Prime ∨
        ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p + h = q * r)).card : ℝ) := by
  filter_upwards [Chen.chenCountShift_lower h hh h0] with x hx
  have he : ((Finset.range (x + 1)).filter fun p => p.Prime ∧ ((p + h).Prime ∨
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p + h = q * r)) =
      ((Finset.range (x + 1)).filter fun p => p.Prime ∧ Chen.IsP2 (p + h)) := by
    ext p
    simp only [Finset.mem_filter, Chen.IsP2]
  rw [he]
  exact hx

run_cmd do
  let env ← Lean.getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for moduleRoot in [`ChenTheorem, `BitstringSieve, `ChenPairs] do
    let mut entries : Nat := 0
    let mut checked : Nat := 0
    let mut seen : Lean.NameSet := {}
    for mod in env.header.modules, data in env.header.moduleData do
      if moduleRoot.isPrefixOf mod.module then
        for info in data.constants do
          let name := info.name
          entries := entries + 1
          -- A theorem can occur in two independent modules. Check that
          -- each entry agrees with the type used by the merged environment.
          let some decl := env.find? name | throwError "Missing declaration {name}"
          unless decl.type == info.type do
            throwError "Type mismatch for {name} in {mod.module}"
          unless seen.contains name do
            seen := seen.insert name
            let axioms ← Lean.collectAxioms name
            let extra := axioms.filter fun ax => !allowed.contains ax
            unless extra.isEmpty do
              throwError "Unexpected axioms in {name}: {extra}"
            checked := checked + 1
    if checked == 0 then throwError "No imported declarations in {moduleRoot}"
    Lean.logInfo m!"Checked {checked} distinct {moduleRoot} names in {entries} module entries"

#print axioms Chen.chen_twin
#print axioms Chen.chenCountShift_lower
#print axioms ChenPairs.count_split
#print axioms ChenPairs.count_lower
#print axioms ChenPairs.infinitelyMany
#print axioms ChenPairs.gap_two
#print axioms ChenPairs.FactorMoment.factor_bound
#print axioms ChenPairs.FactorMoment.sum_bound
#print axioms ChenPairs.Anchored.large_lower
#print axioms ChenPairs.Anchored.sum_upper
#print axioms ChenPairs.Anchored.exists_light
#print axioms ChenPairs.Anchored.with_pair
#print axioms ChenPairs.Anchored.with_prime
#print axioms ChenPairs.Sieve.full_weight_iff
#print axioms ChenPairs.Sieve.balanced_eq_sum
#print axioms ChenPairs.Sieve.corrected_identity
#print axioms ChenPairs.Sieve.tupleCount_weighted
#print axioms ChenPairs.Sieve.starts_lower
#print axioms ChenPairs.Sieve.progression_upper
#print axioms ChenPairs.Sieve.outer_negligible
#print axioms ChenPairs.Sieve.separated_count
#print axioms ChenPairs.Sieve.separated_infinite
#print axioms ChenPairs.Sieve.eventual_cover_iff
