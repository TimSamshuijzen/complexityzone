import TupleTransfer.CollisionBound
import TupleTransfer.WeightedTest

/-!
# Moving scales for the first-hit test

The cost of deleting all nonqualifying pairs stays bounded at a
fixed starting power. The remaining sum can grow quadratically in
the logarithm of the ratio of starting population to buffer.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}

theorem factor_limit (s : Start H z α K d) :
    Tendsto (fun x => factorLimit x (z x)) atTop (𝓝 (1/α)) := by
  have hh : Tendsto (fun x : ℕ => log (2*((x:ℝ)+1)) / log x) atTop (𝓝 1) := by
    have hu := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1).const_add 1
    rw [add_zero] at hu
    have he := ((hu.const_mul 2).log (by norm_num)).div_atTop Mertens.log_grows
    have ht := he.add_const 1
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have h₁ : (1:ℝ) < x := by exact_mod_cast hx
    have hp := log_pos h₁
    have h₀ : (0:ℝ) < x := zero_lt_one.trans h₁
    change log (2*(1+1/(x:ℝ))) / log x + 1 = _
    rw [show 2*(1+1/(x:ℝ)) = 2*((x:ℝ)+1)/x by field_simp,
      log_div (by positivity) h₀.ne',sub_div,div_self hp.ne',sub_add_cancel]
  have hz := s.depth
  unfold LogDepth at hz
  refine (hh.div hz s.ap.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hp := log_pos (by exact_mod_cast hx : (1:ℝ) < x)
  exact div_div_div_cancel_right₀ hp.ne' _ _

theorem cost_limit (s : Start H z α K d) (hy : LogDepth Y (1/2)) :
    Tendsto (fun x => log (rho H (z x)) - log (rho H (Y x))) atTop (𝓝 (logCost H α)) := by
  have hh := (depth_density H s.depth s.ap).div
    (depth_density H hy (by norm_num)) (main_pos s.adm (by norm_num)).ne'
  rw [half_main] at hh
  refine (hh.log (div_pos (main_pos s.adm s.ap) (prediction_pos s.adm)).ne').congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl := log_pos (by exact_mod_cast hx : (1:ℝ) < x)
  simp only [Pi.div_apply]
  rw [mul_div_mul_right _ _ (pow_pos hl _).ne',
    log_div (rho_pos s.adm _).ne' (rho_pos s.adm _).ne']

theorem scaled_cost (s : Start H z α K d) (hy : LogDepth Y (1/2))
    (ht : Tendsto t atTop atTop) (c : ℝ) :
    Tendsto (fun x => (log (rho H (z x)) - log (rho H (Y x))) *
      (c + overhead H x (z x) / t x ^ 2)) atTop (𝓝 (logCost H α * c)) := by
  have ht' : Tendsto (fun x => t x ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ht
    filter_upwards [ht.eventually_ge_atTop 1] with x hx
    exact le_self_pow₀ hx (by decide : 2 ≠ 0)
  have hh := (((factor_limit s).const_mul (2 * (H.card:ℝ)^2)).const_add 7).div_atTop
    ht'
  simpa only [add_zero] using (cost_limit s hy).mul (hh.const_add c)

theorem log_lower_of_small (s : Segment H x u y K) (hp : 0 < B) (hd : 0 < d)
    (hs : d * expectedStarts H x u ≤ roughCount H u x)
    {C : ℝ} (hc : 0 < C) (hy : (roughCount H y x:ℝ) ≤ C*B) :
    log (expectedStarts H x u / B) + (log d - log (C+1)) ≤
      log (roughCount H u x + B) - log (roughCount H y x + B) := by
  have hl := log_le_log (mul_pos hd s.initial) (hs.trans (le_add_of_nonneg_right hp.le))
  have hh := log_le_log (add_pos_of_nonneg_of_pos (show 0 ≤ roughCount H y x from Nat.cast_nonneg _) hp)
    (show (roughCount H y x:ℝ) + B ≤ (C+1)*B by linarith)
  rw [log_mul hd.ne' s.initial.ne'] at hl
  rw [log_mul (by positivity) hp.ne'] at hh
  rw [log_div s.initial.ne' hp.ne']
  linarith only [hl,hh]

end
end TupleTransfer.Lower.Collision
