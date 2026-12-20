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

theorem block_range : ∃ c : ℝ, 64 ≤ c ∧ RangeConclusions (blockThreshold c) :=
  block_conclusions power_range.progression

theorem real_band_log18 : ∃ c : ℝ, 64 ≤ c ∧ ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    √((2*x:ℕ):ℝ) * (c*log (2*x:ℕ))^18 ≤ H → RealBandBound x H := by
  obtain ⟨c,hc,h⟩ := block_range
  exact ⟨c,hc,h.real_band⟩

theorem iterated_range : RangeConclusions iteratedThreshold :=
  iterated_conclusions power_range.progression

theorem real_band_iterated : ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    √((2*x:ℕ):ℝ) * (log (2*x:ℕ))^18 * log (log (2*x:ℕ)) ≤ H → RealBandBound x H :=
  iterated_range.real_band

theorem log19_range : RangeConclusions (fun x => √((2*x:ℕ):ℝ) * (log (2*x:ℕ))^19) :=
  log19_conclusions power_range.progression

theorem real_band_log19_plain : ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    √((2*x:ℕ):ℝ) * (log (2*x:ℕ))^19 ≤ H → RealBandBound x H :=
  log19_range.real_band

theorem real_band_log19 : ∃ c : ℝ, 16 ≤ c ∧ ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    √((2*x:ℕ):ℝ) * (c*log (2*x:ℕ))^19 ≤ H → RealBandBound x H := by
  refine ⟨16,le_rfl,?_⟩
  filter_upwards [real_band_log19_plain] with x h
  have hx := Real.log_natCast_nonneg (2*x)
  exact fun H hh => h H ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx
    (le_mul_of_one_le_left hx (by norm_num : (1:ℝ) ≤ 16)) 19) (by positivity)).trans hh)

theorem sharp_range : SharpConclusions :=
  sharp_conclusions power_range.progression

theorem real_band_log20 : ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    √((2*x:ℕ):ℝ) * (16*log (2*x:ℕ))^20 ≤ H → RealBandBound x H :=
  sharp_range.real_band

theorem log21_range : RangeConclusions (fun x => √((2*x:ℕ):ℝ) * (log (2*x:ℕ))^21) :=
  log21_conclusions power_range.progression

theorem real_band_log21 : ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    √((2*x:ℕ):ℝ) * (log (2*x:ℕ))^21 ≤ H → RealBandBound x H :=
  log21_range.real_band

theorem real_band_log26 : ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    √((2*x:ℕ):ℝ) * (log (2*x:ℕ))^26 ≤ H → RealBandBound x H := by
  let _ : Fact RootBound := ⟨power_range.progression⟩
  filter_upwards [real_band_log21,double_limit.eventually (log_large 1)] with x hb hx
  exact fun H hh => hb H ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (by decide : 21 ≤ 26)) (by positivity)).trans hh)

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
      ``real_band_above_half, ``sharp_range, ``real_band_log20, ``log21_range,
      ``real_band_log21, ``real_band_log26, ``block_range, ``real_band_log18,
      ``log19_range, ``real_band_log19_plain, ``real_band_log19,
      ``iterated_range, ``real_band_iterated, ``RootBands.Switch.strict_cancel] do
    let axioms ← Lean.collectAxioms decl
    Lean.logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "Unexpected axioms in {decl} {extra}"

end TupleTransfer.MeanSquare
