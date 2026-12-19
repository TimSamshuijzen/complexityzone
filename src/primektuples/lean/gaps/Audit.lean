import TupleGaps
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean Audit.lean`. Check the external inputs and the
project conclusions at their intended types, then inspect the declarations
of the libraries used by this proof.
-/

open Finset Filter
open scoped Classical

-- The distribution hypothesis is the unweighted prime count in reduced
-- classes, with the inclusive power cutoff and the endpoint theta < 1/2.
example : ∀ θ < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    ∑ q ∈ Icc (1 : ℕ) ⌊x ^ θ⌋₊,
      ⨆ a : (ZMod q)ˣ,
        |(({p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ≤ x}.ncard : ℝ) -
          (Nat.primeCounting ⌊x⌋₊ : ℝ) / q.totient : ℝ)| ≤ c * x / x.log ^ A :=
  bombieriVinogradov

-- This uses the certificate and the general theorem directly, independently
-- of the simp lemmas about admissibility and of the special tuple H50.
example (h : Fin 50 → ℕ) (hmono : StrictMono h)
    (ha : ∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ b ∈ univ.image h, ¬ (b ≡ a [MOD p])) :
    {n : ℕ | 2 ≤ (univ.filter fun i => (n + h i).Prime).card}.Infinite :=
  Gaps246.thm_dhl bombieriVinogradov PrimeGaps.existsEpsCert50 h hmono ha

example (H : Finset ℕ)
    (ha : ∀ p : ℕ, p.Prime → (H.image (· % p)).card < p) (hk : 50 ≤ H.card) :
    ∀ B : ℕ, ∃ n ≥ B, 2 ≤ (H.filter fun h => (n + h).Prime).card :=
  TupleGaps.two_primes ha hk

example (H : Finset ℕ) (ha : BitstringSieve.Admissible H) (hk : 50 ≤ H.card) :
    ∃ a ∈ H, ∃ b ∈ H, a < b ∧ ∀ B : ℕ, ∃ n ≥ B, (n + a).Prime ∧ (n + b).Prime := by
  simpa [BitstringSieve.InfinitelyManyPrimeTuples] using TupleGaps.some_pair ha hk

example : ∃ d : ℕ, 0 < d ∧ d ≤ 246 ∧ ∀ B : ℕ, ∃ n ≥ B, n.Prime ∧ (n + d).Prime := by
  simpa [BitstringSieve.InfinitelyManyPrimeTuples] using TupleGaps.some_gap

example : 1 / 30258 ≤ liminf (fun X : ℕ =>
    (((Icc 1 X).filter fun d => ∀ B : ℕ, ∃ n ≥ B, n.Prime ∧ (n + d).Prime).card : ℝ) / X)
    atTop := by
  simpa [TupleGaps.recurringGaps, BitstringSieve.InfinitelyManyPrimeTuples] using
    TupleGaps.positive_density

example : 1 / 30258 ≤ liminf (fun X : ℕ =>
    (((Icc 1 X).filter fun d => ∀ N : ℕ, ∃ n ≥ N,
      (BitstringSieve.windowStarts {0, d} n).Nonempty).card : ℝ) / X) atTop :=
  TupleGaps.window_density

-- Check every imported declaration of the relevant libraries, including
-- private ones and repeated names in different modules.
run_cmd do
  let env ← Lean.getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for root in [`PrimeNumberTheoremAnd, `Robin1984, `BombieriVinogradov,
      `PrimeGapsTheory, `PrimeGapsCert, `PrimeGaps, `BitstringSieve, `TupleGaps] do
    let mut modules : Nat := 0
    let mut entries : Nat := 0
    let mut checked : Nat := 0
    let mut seen : Lean.NameSet := {}
    for mod in env.header.modules, data in env.header.moduleData do
      if root.isPrefixOf mod.module then
        modules := modules + 1
        for info in data.constants do
          entries := entries + 1
          let name := info.name
          let some decl := env.find? name | throwError "Missing declaration {name}"
          unless decl.type == info.type do
            throwError "Type mismatch for {name} in {mod.module}"
          unless seen.contains name do
            seen := seen.insert name
            let axs ← Lean.collectAxioms name
            let extra := axs.filter fun ax => !allowed.contains ax
            unless extra.isEmpty do
              throwError "Unexpected axioms in {name}: {extra}"
            checked := checked + 1
    if checked == 0 then throwError "No imported declarations in {root}"
    Lean.logInfo m!"Checked {root} in {modules} modules, {entries} entries, {checked} distinct names"

#print axioms BombieriVinogradov.PrimeCountingConversion.weighted_to_prime_counting
#print axioms bombieriVinogradov
#print axioms PrimeGaps.existsEpsCert50
#print axioms Gaps246.thm_dhl
#print axioms frequently_prime_gap_le_246
#print axioms prime_gap_le_246
#print axioms nth_prime_gap_le_246
#print axioms BitstringSieve.windowSupply_iff
#print axioms TupleGaps.admissible_iff
#print axioms TupleGaps.admissible_subset
#print axioms TupleGaps.nu_dilate_le
#print axioms TupleGaps.admissible_dilate
#print axioms TupleGaps.ordered_fifty
#print axioms TupleGaps.fifty
#print axioms TupleGaps.two_primes
#print axioms TupleGaps.fixed_pair_of_two
#print axioms TupleGaps.translate_pair
#print axioms TupleGaps.dilated_fifty
#print axioms TupleGaps.half_difference
#print axioms TupleGaps.gap_of_dilated_pair
#print axioms TupleGaps.some_pair
#print axioms TupleGaps.some_pair_windows
#print axioms TupleGaps.multiple_gap
#print axioms TupleGaps.some_gap
#print axioms TupleGaps.some_gap_windows
#print axioms TupleGaps.recurringGaps_eq_windows
#print axioms TupleGaps.count_of_multiples
#print axioms TupleGaps.density_of_count
#print axioms TupleGaps.gap_count
#print axioms TupleGaps.positive_density
#print axioms TupleGaps.window_density
