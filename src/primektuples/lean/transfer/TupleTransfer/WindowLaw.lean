import TupleTransfer.Sampling

/-!
# Equation (16) and the Hardy–Littlewood conjecture

All conversions use the original definitions of BitstringSieve. A
positive ratio gives a lower bound in arbitrarily late individual
windows, without requiring the individual ratios to converge.
-/

open Filter Topology Finset BitstringSieve

namespace TupleTransfer

variable {H : Finset ℕ} {c : ℝ}

/-- The conversion holds for every proposed limit, including zero. -/
theorem averageWindowRatio_iff_normalized (hadm : Admissible H) (c : ℝ) :
    AverageWindowRatio H c ↔
      Tendsto (normalized H) atTop (𝓝 (c * prediction H)) := by
  rw [observed_iff]
  change Tendsto (fun n => observed H n / expected H n) atTop (𝓝 c) ↔ _
  have he := expected_limit hadm
  constructor
  · intro ht
    refine (ht.mul he).congr' ?_
    filter_upwards [(tendsto_sum_expectedCount hadm).eventually_gt_atTop 0] with n hn
    rw [← mul_assoc,div_mul_cancel₀ _ (show expected H n ≠ 0 from hn.ne')]
  intro ht
  have hh := ht.div he (prediction_pos hadm).ne'
  rw [mul_div_cancel_right₀ _ (prediction_pos hadm).ne'] at hh
  refine hh.congr' ?_
  filter_upwards [square_grows.eventually (eventually_gt_atTop 1)] with n hn
  have hl := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < square n)
  have hn' : 0 < square n := by omega
  rw [Pi.div_apply,mul_div_mul_right _ _ (by unfold scale; positivity)]

/-- The calibrated form of the paper's hypothesis, in both directions. -/
theorem hardyLittlewood_iff_averageWindowRatio (hadm : Admissible H) :
    HardyLittlewood H ↔ AverageWindowRatio H (calibration H.card) := by
  rw [hardyLittlewood_iff_normalized hadm,averageWindowRatio_iff_normalized hadm,
    prediction,mul_div_cancel₀ _ (calibration_pos _).ne']

theorem singleton_admissible (a : ℕ) : Admissible {a} := by
  intro p hp
  rw [nu_singleton]
  exact hp.one_lt

theorem singleton_average (a : ℕ) :
    AverageWindowRatio {a} (Real.exp Real.eulerMascheroniConstant / 2) := by
  simpa only [calibration,card_singleton,pow_one] using
    (hardyLittlewood_iff_averageWindowRatio (singleton_admissible a)).mp
      (hardyLittlewood_singleton a)

theorem ratio_unique (hadm : Admissible H) (hl : HardyLittlewood H)
    (hc : AverageWindowRatio H c) : c = calibration H.card :=
  tendsto_nhds_unique hc ((hardyLittlewood_iff_averageWindowRatio hadm).mp hl)

theorem singleton_not_representative (a : ℕ) : ¬ StatisticallyRepresentative {a} := by
  intro h
  have he := ratio_unique (singleton_admissible a) (hardyLittlewood_singleton a)
    (averageWindowRatio_of_windowRatio (singleton_admissible a)
      ((statisticallyRepresentative_iff _).mp h))
  exact (calibration_lt_one (show 0 < ({a}:Finset ℕ).card by simp)).ne he.symm

theorem twins_iff_averageWindowRatio :
    HardyLittlewood {0,2} ↔
      AverageWindowRatio {0,2} ((Real.exp Real.eulerMascheroniConstant / 2)^2) := by
  rw [hardyLittlewood_iff_averageWindowRatio twins_admissible,calibration,
    show ({0,2}:Finset ℕ).card = 2 by decide]

/-- Every level strictly below a limiting average is attained arbitrarily late. -/
theorem frequent_windows (hadm : Admissible H) (hc : AverageWindowRatio H c)
    {d : ℝ} (hd : d < c) :
    ∃ᶠ n in atTop, d * expectedCount H n < ((windowStarts H n).card:ℝ) := by
  by_contra h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (not_frequently.mp h)
  let B := observed H N - d * expected H N
  have hb (n : ℕ) (hn : N ≤ n) : observed H n ≤ B + d * expected H n := by
    induction n, hn using Nat.le_induction with
    | base => simp [B]
    | succ i hi ih =>
      have he := le_of_not_gt (hN i hi)
      simp only [observed,expected,Finset.sum_range_succ] at ih ⊢
      linarith
  have he : Tendsto (expected H) atTop atTop := tendsto_sum_expectedCount hadm
  have ht := (he.const_div_atTop B).add_const d
  rw [zero_add] at ht
  apply not_le_of_gt hd
  refine le_of_tendsto_of_tendsto (show Tendsto (fun n => observed H n / expected H n)
    atTop (𝓝 c) from hc) ht ?_
  filter_upwards [he.eventually_gt_atTop 0,eventually_ge_atTop N] with n hp hn
  simpa only [add_div,mul_div_assoc,div_self hp.ne',mul_one] using
    div_le_div_of_nonneg_right (hb n hn) hp.le

theorem windowLowerBound_of_average (hadm : Admissible H) (hc : AverageWindowRatio H c)
    (hp : 0 < c) : WindowLowerBound H :=
  ⟨c/2,by positivity,(frequent_windows hadm hc (half_lt_self hp)).mono fun _ h => h.le⟩

theorem singleton_windowLowerBound (a : ℕ) : WindowLowerBound {a} :=
  windowLowerBound_of_average (singleton_admissible a) (singleton_average a) (by positivity)

end TupleTransfer
