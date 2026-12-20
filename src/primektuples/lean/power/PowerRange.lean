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

theorem sharp_range : SharpConclusions :=
  sharp_conclusions power_range.progression

theorem real_band_log26 : ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    √((2*x:ℕ):ℝ) * (log (2*x:ℕ))^26 ≤ H → RealBandBound x H :=
  sharp_range.real_band

theorem root_range : RootConclusions :=
  root_conclusions power_range.progression

theorem real_band_sqrt : ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    √((2*x:ℕ):ℝ) * (log (2*x:ℕ))^80 ≤ H → RealBandBound x H :=
  root_range.real_band

theorem real_band_above_half (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, (x:ℝ)^(1/2+ε:ℝ) ≤ H → RealBandBound x H :=
  root_range.above_half ε he

-- Reuse each traversal of the external proof for both reporting and checking.
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``LFunction_eq_zero_re, ``power_range, ``selbergInput_eventually, ``real_band_power,
      ``real_band_three_quarters_eventually, ``root_range, ``real_band_sqrt,
      ``real_band_above_half, ``sharp_range, ``real_band_log26] do
    let axioms ← Lean.collectAxioms decl
    Lean.logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "Unexpected axioms in {decl} {extra}"

end TupleTransfer.MeanSquare
