import ChenPairs.Patterns

/-! # Removing the endpoint and square exceptions from the lower bound -/

open Filter Real

namespace ChenPairs

/-- The loss in `compare_counts`, multiplied by log² x, is o(x). -/
theorem loss_eventually (a b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      ((a : ℝ) + (↑(x + b).sqrt : ℝ) + 1) * (log x) ^ 2 ≤ ε * x := by
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show 0 < ε / 3 by positivity)
  have hg := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog,
    hg.eventually (eventually_ge_atTop ((a : ℝ) + 1)),
    eventually_ge_atTop b] with x hl ha hb
  change (a : ℝ) + 1 ≤ √(x : ℝ) at ha
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have hsq := Real.sq_sqrt hx0
  have hb' : (b : ℝ) ≤ x := by exact_mod_cast hb
  have hr : (↑(x + b).sqrt : ℝ) * (↑(x + b).sqrt : ℝ) ≤ (x : ℝ) + b := by
    exact_mod_cast Nat.sqrt_le (x + b)
  have hs : (↑(x + b).sqrt : ℝ) ≤ 2 * √(x : ℝ) := by
    nlinarith [Real.sqrt_nonneg (x : ℝ)]
  have he : (a : ℝ) + (↑(x + b).sqrt : ℝ) + 1 ≤ 3 * √(x : ℝ) := by linarith
  have hl' : (log x) ^ 2 ≤ ε / 3 * √(x : ℝ) := by
    simpa [Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _),
      Real.norm_of_nonneg (sq_nonneg (log x))] using hl
  calc
    _ ≤ 3 * √(x : ℝ) * (ε / 3 * √(x : ℝ)) := by gcongr
    _ = ε * x := by linear_combination ε * hsq

/-- Translate a shifted lower bound to starts, retaining any strictly
smaller coefficient. The source constant here includes the gap factor. -/
theorem transfer_lower {a b : ℕ} (hab : a < b) {K c : ℝ} (hc : c < K)
    (h : ∀ᶠ x : ℕ in atTop, K * x / (log x) ^ 2 ≤ (Chen.chenCountShift (b - a) x : ℝ)) :
    ∀ᶠ x : ℕ in atTop, c * x / (log x) ^ 2 ≤ ((starts a b x).card : ℝ) := by
  filter_upwards [h, loss_eventually a b (sub_pos.mpr hc),
    eventually_gt_atTop 1] with x h₁ h₂ hx
  have hpos : 0 < (log x) ^ 2 := sq_pos_of_pos (log_pos (by exact_mod_cast hx))
  have h₃ : (Chen.chenCountShift (b - a) x : ℝ) ≤
      (starts a b x).card + (a : ℝ) + (↑(x + b).sqrt : ℝ) + 1 := by
    exact_mod_cast compare_counts hab x
  apply (div_le_iff₀ hpos).mpr
  linarith only [h₂, (div_le_iff₀ hpos).mp (h₁.trans h₃)]

end ChenPairs
