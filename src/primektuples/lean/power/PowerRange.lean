import PowerRange.Transfer
import PowerRange.RootTransfer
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

theorem root_range : RootConclusions :=
  root_conclusions power_range.progression

theorem real_band_sqrt : ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    √((2*x:ℕ):ℝ) * (log (2*x:ℕ))^80 ≤ H → RealBandBound x H :=
  root_range.real_band

theorem real_band_above_half (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, (x:ℝ)^(1/2+ε:ℝ) ≤ H → RealBandBound x H :=
  root_range.above_half ε he

#print axioms root_range
#print axioms real_band_sqrt
#print axioms real_band_above_half
#print axioms LFunction_eq_zero_re
#print axioms power_range
#print axioms selbergInput_eventually
#print axioms real_band_power
#print axioms real_band_three_quarters_eventually

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``power_range, ``selbergInput_eventually, ``real_band_power,
      ``real_band_three_quarters_eventually, ``root_range, ``real_band_sqrt,
      ``real_band_above_half] do
    let extra := (← Lean.collectAxioms decl).filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "Unexpected axioms in {decl} {extra}"

end TupleTransfer.MeanSquare
