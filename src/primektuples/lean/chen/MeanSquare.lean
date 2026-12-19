import MeanSquare.Subsets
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
