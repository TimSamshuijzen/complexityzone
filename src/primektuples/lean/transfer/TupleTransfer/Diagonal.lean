import TupleTransfer.ShiftLimits
import TupleTransfer.Box

/-!
# One growing cutoff for every fixed pattern

The rate of convergence in a fixed progression need not be uniform in
its modulus. Use finite families of tests to choose a common increasing
ceiling. Every divergent cutoff below that ceiling works. The argument
gives no explicit rate of growth.
-/

open Filter Topology Finset BitstringSieve
open scoped Classical

namespace TupleTransfer

noncomputable section

theorem eventually_calibrated (z : ℕ) : ∀ᶠ x in atTop, calibrated z x := by
  have hc : ∀ᶠ x in atTop, z ≤ choices (primorial z) (z+1) x := by
    filter_upwards [eventually_ge_atTop (z*((z+1)*primorial z))] with x hx
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.succ_pos z)
      (primorial_pos z)) |>.mpr hx).trans (Nat.le_succ _)
  have he : (0:ℝ) < 1 / ((z:ℝ)+1) := by positivity
  apply hc.and
  apply Eventually.and
  · apply (eventually_all_finset _).mpr
    intro k _
    have ht : Tendsto (fun x : ℕ => Real.log x ^ k / x) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
        tendsto_natCast_atTop_atTop
    have hq := primorial_pos z
    have hl := ht.div (choices_limit (Nat.succ_pos z) hq) (by positivity)
    rw [zero_div] at hl
    filter_upwards [hl.eventually_lt_const he,eventually_gt_atTop 0] with x hx hx'
    simpa only [Pi.div_apply,div_div_div_cancel_right₀ (by positivity : (x:ℝ) ≠ 0)] using hx
  apply (eventually_all_finset _).mpr
  intro H _
  apply Eventually.and
  · simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp (baseline_fixed H z (Nat.succ_pos z)) _ he
  apply (eventually_all_finset _).mpr
  intro a ha
  simpa only [Real.dist_eq] using
    Metric.tendsto_nhds.mp (box_fixed ha z (Nat.succ_pos z)) _ he

theorem ceiling_grows : Tendsto ceiling atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  have h : ∀ᶠ x in atTop, ∀ z ∈ Icc 1 n, ∀ y ≥ x, calibrated z y := by
    apply (eventually_all_finset _).mpr
    intro z _
    obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_calibrated z)
    filter_upwards [eventually_ge_atTop N] with x hx
    exact fun y hy => hN y (hx.trans hy)
  filter_upwards [h,eventually_ge_atTop n] with x hx hn
  exact le_ceiling_of_calibrated hn hx

theorem slow_ceiling : Slow ceiling := ⟨ceiling_grows,Eventually.of_forall fun _ => le_rfl⟩

end
end TupleTransfer
