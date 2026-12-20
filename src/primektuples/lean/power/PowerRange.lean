import PowerRange.Transfer
import GRHPort

/-! Final assembly with the proof of the Dirichlet zero statement. -/

open Filter Real
namespace TupleTransfer.MeanSquare

theorem power_range : Conclusions :=
  conclusions_of_online LFunction_eq_zero_re

theorem selbergInput_eventually : ∀ᶠ N in atTop, selbergInput N :=
  power_range.selberg

theorem real_band_power : ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    16*((log (2*x:ℕ))^2)^16*((2*x:ℕ):ℝ)^(2/3:ℝ) ≤ H → RealBandBound x H :=
  power_range.real_band

theorem real_band_three_quarters_eventually : ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    (x:ℝ)^(3/4:ℝ) ≤ H → RealBandBound x H :=
  power_range.three_quarters

#print axioms LFunction_eq_zero_re
#print axioms power_range
#print axioms selbergInput_eventually
#print axioms real_band_power
#print axioms real_band_three_quarters_eventually

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``power_range, ``selbergInput_eventually, ``real_band_power,
      ``real_band_three_quarters_eventually] do
    let extra := (← Lean.collectAxioms decl).filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "Unexpected axioms in {decl} {extra}"

end TupleTransfer.MeanSquare
