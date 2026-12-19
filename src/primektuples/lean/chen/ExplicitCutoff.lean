import ExplicitCutoff.Calibration
import Lean.Util.CollectAxioms

/-!
# An unconditional explicit primorial cutoff

Check the literal formula against the shared predicate, then audit every
declaration imported from the shared modules and the quantitative proof.
-/

open Filter Topology Finset BitstringSieve Real TupleTransfer

example : Slow (fun x : ℕ => ⌊(log (log x)) ^ (1/3:ℝ)⌋₊) :=
  Explicit.slow

example (H : Finset ℕ) {a : ℕ} (ha : a ∈ H) :
    Tendsto (fun x : ℕ =>
      let z := ⌊(log (log x)) ^ (1/3:ℝ)⌋₊
      average H a (primorial z) (z+1) x)
      atTop (𝓝 (singularSeries H)) :=
  Explicit.averaged ha

run_cmd do
  let env ← Lean.getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for root in [`TupleTransfer, `ExplicitCutoff] do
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

#print axioms TupleTransfer.Explicit.theta_uniform
#print axioms TupleTransfer.Explicit.prefix_bound
#print axioms TupleTransfer.Explicit.regular_window
#print axioms TupleTransfer.Explicit.product_error
#print axioms TupleTransfer.Explicit.baseline_error
#print axioms TupleTransfer.Explicit.box_error
#print axioms TupleTransfer.Explicit.calibrated_through
#print axioms TupleTransfer.Explicit.slow
#print axioms TupleTransfer.Explicit.averaged
#print axioms TupleTransfer.Explicit.independent_limit
