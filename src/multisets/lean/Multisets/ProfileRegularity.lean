import Multisets.PrimeProfile
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Uniform regularity of the multiplicative profile

On the support of the outer bump the argument y/v stays away from the
singularity v = 0. This gives a Lipschitz bound uniform in y.
-/

open MeasureTheory

namespace Multisets

variable {η : ℝ}

theorem productProfile_lipschitz (hη : 0 < η) (hη' : η < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y z : ℝ,
      ‖productProfile hη hη' y - productProfile hη hη' z‖ ≤ C * ‖y-z‖ := by
  let w := primeBump hη hη'
  let K := Set.Icc (η/4) (1-η/4)
  let f (y v : ℝ) := w v * w (y/v) / v
  have hv : ∀ v ∈ K, 0 < v := fun v h => lt_of_lt_of_le (by positivity) h.1
  have hi (y : ℝ) : IntegrableOn (f y) K := by
    have hc : ContinuousOn (f y) K :=
      (w.continuous.continuousOn.mul
        (w.continuous.comp_continuousOn (continuousOn_const.div continuousOn_id
          (fun v h => (hv v h).ne')))).div continuousOn_id (fun v h => (hv v h).ne')
    exact hc.integrableOn_Icc
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport w.hasCompactSupport
    (show ContDiff ℝ 1 (w : ℝ → ℝ) from w.contDiff) le_rfl
  refine ⟨(L:ℝ) / (η/4)^2 * volume.real K,by positivity,?_⟩
  intro y z
  change ‖(∫ v in K, f y v) - ∫ v in K, f z v‖ ≤ _
  rw [← integral_sub (hi y) (hi z),mul_right_comm _ (volume.real K)]
  refine norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top ?_
  intro v h
  have hv0 := hv v h
  have hl := hL.dist_le_mul (y/v) (z/v)
  rw [dist_eq_norm,dist_eq_norm,← sub_div,norm_div,Real.norm_of_nonneg hv0.le] at hl
  change ‖f y v - f z v‖ ≤ _
  unfold f
  rw [← sub_div,← mul_sub,norm_div,norm_mul,Real.norm_of_nonneg hv0.le,
    Real.norm_of_nonneg w.nonneg]
  calc
    _ ≤ ((L:ℝ) * (‖y-z‖ / v)) / v :=
      div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) w.le_one).trans hl) hv0.le
    _ = ((L:ℝ) * ‖y-z‖) / v^2 := by rw [← mul_div_assoc,div_div,sq]
    _ ≤ ((L:ℝ) * ‖y-z‖) / (η/4)^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) h.1 _)
    _ = _ := by ring

/-- A fixed bound on the profile on the unit interval. -/
theorem productProfile_bounded (hη : 0 < η) (hη' : η < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Set.Icc (0:ℝ) 1, ‖productProfile hη hη' y‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := productProfile_lipschitz hη hη'
  refine ⟨C + ‖productProfile hη hη' 0‖,by positivity,?_⟩
  intro y hy
  have h' := h y 0
  rw [sub_zero,Real.norm_of_nonneg hy.1] at h'
  have hu := norm_add_le (productProfile hη hη' y - productProfile hη hη' 0)
    (productProfile hη hη' 0)
  rw [sub_add_cancel] at hu
  exact hu.trans (add_le_add_right (h'.trans (mul_le_of_le_one_right hC hy.2)) _)

end Multisets
