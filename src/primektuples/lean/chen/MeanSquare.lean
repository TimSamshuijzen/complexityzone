import MeanSquare.Subsets
import MeanSquare.Adaptive
import Lean.Util.CollectAxioms

/-!
# Hardy–Littlewood for almost all gaps

Check the mean-square theorem using only the shared public definitions.
Audit the complete local proof, including the ported Vaughan estimate.
-/

open Filter Topology Finset BitstringSieve Real

example (A : ℕ) (H : ℕ → ℕ) (hH : ∀ᶠ x in atTop, H x ≤ x ∧ (x:ℝ) ≤ H x * (log x)^A) :
    Tendsto (fun x : ℕ => (∑ h ∈ Icc 1 (H x),
      ((tupleCount {0,h} x:ℝ)*(log x)^2/x - singularSeries {0,h})^2) / (H x:ℝ))
      atTop (𝓝 0) := TupleTransfer.MeanSquare.mean_square_power A H hH

-- The lower endpoint itself gives a nonempty example with no range hypothesis.
open TupleTransfer.MeanSquare in
example :
    Tendsto (fun x : ℕ => (∑ h ∈ Icc 1 (shortStart x),
      ((tupleCount {0,h} x:ℝ)*(log x)^2/x - singularSeries {0,h})^2) / (shortStart x:ℝ))
      atTop (𝓝 0) :=
  mean_square_adaptive shortStart (adaptive_nonempty.mono fun _ h => ⟨le_rfl,h⟩)

run_cmd do
  let env ← Lean.getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for root in [`MeanSquare] do
    let mut names : Lean.NameSet := {}
    let mut thms : Nat := 0
    for mod in env.header.modules, data in env.header.moduleData do
      if root.isPrefixOf mod.module then
        for info in data.constants do
          let name := info.name
          let some decl := env.find? name | throwError "Missing declaration {name}"
          unless decl.type == info.type do
            throwError "Type mismatch for {name} in {mod.module}"
          unless names.contains name do
            names := names.insert name
            if let .thmInfo _ := decl then thms := thms + 1
            let extra := (← Lean.collectAxioms name).filter fun ax => !allowed.contains ax
            unless extra.isEmpty do
              throwError "Unexpected axioms in {name}: {extra}"
    if thms == 0 then throwError "No imported theorems in {root}"
    Lean.logInfo m!"AUDIT {root} checked {names.size} declarations including {thms} theorems"

#print axioms TupleTransfer.MeanSquare.count_bound
#print axioms TupleTransfer.MeanSquare.hardy_littlewood_mean_square
#print axioms TupleTransfer.MeanSquare.relative_mean_square
#print axioms TupleTransfer.MeanSquare.almost_all_even
#print axioms TupleTransfer.MeanSquare.full_mean_square
#print axioms TupleTransfer.MeanSquare.relative_rate
#print axioms TupleTransfer.MeanSquare.exception_rate
#print axioms TupleTransfer.MeanSquare.uniform_fourier_power
#print axioms TupleTransfer.MeanSquare.transition_power
#print axioms TupleTransfer.MeanSquare.fixed_band_power
#print axioms TupleTransfer.MeanSquare.mean_square_power
#print axioms TupleTransfer.MeanSquare.relative_mean_square_power
#print axioms TupleTransfer.MeanSquare.relative_rate_power
#print axioms TupleTransfer.MeanSquare.exceptions_power
#print axioms TupleTransfer.MeanSquare.window_exceptions
#print axioms TupleTransfer.MeanSquare.subset_rate
#print axioms TupleTransfer.MeanSquare.subset_mean_square
#print axioms TupleTransfer.MeanSquare.PairTest.detector_second
#print axioms TupleTransfer.MeanSquare.PairTest.normalizer_lower
#print axioms TupleTransfer.MeanSquare.PairTest.pair_ceiling
#print axioms TupleTransfer.MeanSquare.PairTest.ceiling_rms
#print axioms TupleTransfer.MeanSquare.edge_power
#print axioms TupleTransfer.MeanSquare.power_parts
#print axioms TupleTransfer.MeanSquare.skew_norm
#print axioms TupleTransfer.MeanSquare.residual_ends
#print axioms TupleTransfer.MeanSquare.prime_edge_power
#print axioms TupleTransfer.MeanSquare.imaginary_edge_power
#print axioms TupleTransfer.MeanSquare.prime_band_power
#print axioms TupleTransfer.MeanSquare.logarithmic_band_power
#print axioms TupleTransfer.MeanSquare.prime_variation
#print axioms TupleTransfer.MeanSquare.band_of_real
#print axioms TupleTransfer.MeanSquare.count_of_real_band
#print axioms TupleTransfer.MeanSquare.real_band_logarithmic
#print axioms TupleTransfer.MeanSquare.band_local_energy
#print axioms TupleTransfer.MeanSquare.power_of_quiet
#print axioms TupleTransfer.MeanSquare.term_energy
#print axioms TupleTransfer.MeanSquare.resonance_unique
#print axioms TupleTransfer.MeanSquare.isolate
#print axioms TupleTransfer.MeanSquare.residual_local_energy
#print axioms TupleTransfer.MeanSquare.level_spec
#print axioms TupleTransfer.MeanSquare.level_grows
#print axioms TupleTransfer.MeanSquare.quiet_of_checks
#print axioms TupleTransfer.MeanSquare.real_of_checks
#print axioms TupleTransfer.MeanSquare.quietWidth_lower
#print axioms TupleTransfer.MeanSquare.starts_ordered
#print axioms TupleTransfer.MeanSquare.model_series_power
#print axioms TupleTransfer.MeanSquare.signedPower_eq
#print axioms TupleTransfer.MeanSquare.signed_comparison
#print axioms TupleTransfer.MeanSquare.signed_power_adaptive
#print axioms TupleTransfer.MeanSquare.real_of_signed
#print axioms TupleTransfer.MeanSquare.real_band_adaptive
#print axioms TupleTransfer.MeanSquare.progressionStart_limit
#print axioms TupleTransfer.MeanSquare.shortStart_limit
#print axioms TupleTransfer.MeanSquare.adaptive_nonempty
#print axioms TupleTransfer.MeanSquare.count_adaptive
#print axioms TupleTransfer.MeanSquare.mean_square_adaptive
#print axioms TupleTransfer.MeanSquare.relative_mean_square_adaptive
#print axioms TupleTransfer.MeanSquare.relative_rate_adaptive
