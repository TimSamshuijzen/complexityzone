import TupleTransfer.Squares

/-!
# The cumulative prediction in the prime-square windows

The density of survivors is asymptotic to the singular series times
the k-th power of the singleton density. Mertens' product theorem
determines the latter at the left endpoint of each window.
-/

open Filter Topology Finset BitstringSieve Real Asymptotics

namespace TupleTransfer

noncomputable section

def calibration (k : ℕ) := (exp eulerMascheroniConstant / 2)^k
def prediction (H : Finset ℕ) := singularSeries H / calibration H.card
def expected (H : Finset ℕ) (N : ℕ) := ∑ n ∈ range N, expectedCount H n
def observed (H : Finset ℕ) (N : ℕ) := ∑ n ∈ range N, ((windowStarts H n).card:ℝ)

variable {H : Finset ℕ}

theorem calibration_pos (k : ℕ) : 0 < calibration k := by unfold calibration; positivity

theorem calibration_lt_one {k : ℕ} (hk : 0 < k) : calibration k < 1 := by
  have he : exp eulerMascheroniConstant < 2 := by
    rw [← lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2)]
    linarith [eulerMascheroniConstant_lt_two_thirds,log_two_gt_d9]
  exact pow_lt_one₀ (by positivity) (by linarith) hk.ne'

theorem prediction_pos (hadm : Admissible H) : 0 < prediction H :=
  div_pos (singularSeries_pos hadm) (calibration_pos _)

theorem density_limit (H : Finset ℕ) :
    Tendsto (fun n => rho H (prm n) * log (square n)^H.card) atTop (𝓝 (prediction H)) := by
  have ht := ((singularPartial_tendsto H).comp prm_strictMono.tendsto_atTop).mul
    (((Mertens.product_limit.comp prm_strictMono.tendsto_atTop).const_mul 2).pow H.card)
  rw [prediction,calibration,div_eq_mul_inv,← inv_pow,inv_div,div_eq_mul_inv,← exp_neg]
  refine ht.congr (fun n => ?_)
  have hp := rho_pos single_admissible (prm n)
  simp only [Function.comp_apply,Pi.mul_apply,singularPartial,square,Nat.cast_pow,
    Real.log_pow,Nat.cast_ofNat]
  rw [show 2 * (rho {0} (prm n) * log (prm n)) =
      rho {0} (prm n) * (2 * log (prm n)) by ring,mul_pow,← mul_assoc,
    div_mul_cancel₀ _ (pow_pos hp _).ne']

theorem model_step_limit (hadm : Admissible H) :
    Tendsto (fun n => (model H.card (square (n+1)) - model H.card (square n)) /
      expectedCount H n) atTop (𝓝 (1 / prediction H)) := by
  refine ((model_slope H.card).div (density_limit H) (prediction_pos hadm).ne').congr' ?_
  filter_upwards [square_grows.eventually (eventually_gt_atTop 1)] with n hn
  have hl := log_pos (by exact_mod_cast hn : (1:ℝ) < square n)
  have he : expectedCount H n = ((square (n+1):ℝ)-square n) * rho H (prm n) := by
    simp [square,expectedCount]
  rw [Pi.div_apply,he,div_div,← mul_assoc _ (rho H (prm n)) _,mul_div_mul_right _ _ (pow_pos hl _).ne']

theorem model_over_expected (hadm : Admissible H) :
    Tendsto (fun n => model H.card (square n) / expected H n) atTop
      (𝓝 (1 / prediction H)) := by
  let c := 1 / prediction H
  let f (n) := model H.card (square n)
  have he : ∀ᶠ n in atTop, 0 < expectedCount H n :=
    (expectedCount_tendsto_atTop hadm).eventually_gt_atTop 0
  have hs : Tendsto (expected H) atTop atTop := tendsto_sum_expectedCount hadm
  have hl : (fun n => f (n+1) - f n - c * expectedCount H n) =o[atTop] expectedCount H := by
    rw [isLittleO_iff_tendsto' (he.mono fun _ h h' => (h.ne' h').elim)]
    have ht := (model_step_limit hadm).sub_const c
    rw [show 1 / prediction H - c = 0 from sub_self c] at ht
    refine ht.congr' ?_
    filter_upwards [he] with n hn
    rw [sub_div _ (c * _),mul_div_assoc,div_self hn.ne',mul_one]
  have ht := (hl.sum_range (expectedCount_nonneg H) hs).tendsto_div_nhds_zero
  have hh := (ht.add_const c).add (hs.const_div_atTop (f 0))
  rw [zero_add,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hs.eventually_gt_atTop 0] with n hn
  change (∑ i ∈ range n, (f (i+1)-f i-c*expectedCount H i)) / expected H n +
    c + f 0 / expected H n = f n / expected H n
  rw [sum_sub_distrib,Finset.sum_range_sub,← mul_sum]
  change (f n - f 0 - c * expected H n) / expected H n + c + f 0 / expected H n = _
  rw [sub_div,sub_div,mul_div_assoc,div_self hn.ne',mul_one]
  ring

/-- The expected number in the first N windows has leading constant
S(H) times (2 exp(-γ))^k on the prime-counting scale at p_N². -/
theorem expected_limit (hadm : Admissible H) :
    Tendsto (fun n => expected H n * scale H.card (square n)) atTop (𝓝 (prediction H)) := by
  have ht := (model_over_expected hadm).inv₀ (by have := prediction_pos hadm; positivity)
  rw [one_div,inv_inv] at ht
  refine ht.congr (fun n => ?_)
  rw [inv_div,model,scale,div_div_eq_mul_div,mul_div_assoc]

end
end TupleTransfer
