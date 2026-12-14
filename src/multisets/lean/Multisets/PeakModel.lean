import Multisets.PeriodicDifference
import Multisets.LowEnergyTests

/-!
# Where the shift polynomial is large

The smooth sample has bounded L² norm outside the peaks of the
actual prime-shift polynomial. No rational approximation or prime
exponential-sum estimate is used in this argument.
-/

open Filter Topology Finset AddCircle MeasureTheory
open scoped Classical

namespace Multisets.PrimeFourier

variable {x η C H U : ℝ} {M : ℝ → ℝ}

private theorem peak_pointwise (hU : 0 < U) (hH : 2*U ≤ H)
    (A : Signal) (t : AddCircle (1:ℝ)) :
    H * ‖(1 - cutoff A U) t‖ ≤ 2 * ‖((H:ℂ) • (1:Signal) - A) t‖ := by
  have hp : 0 < H := by linarith
  rw [ContinuousMap.sub_apply,ContinuousMap.one_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
  rcases le_total U ‖A t‖ with h|h
  · rw [cutoff_one hU h,sub_self,norm_zero,mul_zero]
    positivity
  have hn := norm_sub_norm_le (H:ℂ) (A t)
  rw [Complex.norm_real,Real.norm_of_nonneg hp.le] at hn
  exact (mul_le_of_le_one_right hp.le (cutoff_range A U t).2).trans (by linarith)

private theorem peak_l2 (hU : 0 < U) (hH : 2*U ≤ H) (A F : Signal) :
    H * ‖asL2 ((1 - cutoff A U) * F)‖ ≤
      2 * ‖asL2 (((H:ℂ) • (1:Signal) - A) * F)‖ := by
  have hp : 0 < H := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,l2_integral,l2_integral,← integral_const_mul,← integral_const_mul]
  apply integral_mono
  · exact (continuous_const.mul ((map_continuous _).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (continuous_const.mul ((map_continuous _).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro t
  dsimp only
  rw [← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,norm_mul,norm_mul,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (peak_pointwise hU hH A t) (norm_nonneg _)

private theorem shift_difference (hx : 1 < x) (hC : 0 ≤ C)
    (hM : ∀ y z : ℝ, ‖M y - M z‖ ≤ C * ‖y-z‖)
    (h0 : M 0 = 0) (he : ∀ y, 1 ≤ y → M y = 0) (η : ℝ) :
    ‖asL2 (((shiftMass x η:ℂ) • (1:Signal) - shifts x η) * sampled x M)‖ ≤
      shiftMass x η * (8*C) := by
  have hx0 : 0 < x := by linarith
  have hs : (shiftMass x η:ℂ) • (1:Signal) - shifts x η =
      ∑ a ∈ active x η, (Real.log a:ℂ) • (1 - (fourier ((2*a:ℕ):ℤ) : Signal)) := by
    ext1 t
    simp only [shiftMass,shifts_active,ContinuousMap.sum_apply,ContinuousMap.sub_apply,
      ContinuousMap.smul_apply,ContinuousMap.one_apply,tone,smul_eq_mul,Complex.ofReal_sum,
      sum_mul,mul_sub,sum_sub_distrib]
  rw [hs,sum_mul,map_sum,shiftMass,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
  obtain ⟨pp,hu⟩ := (mem_primesTo hx0.le).mp (mem_filter.mp ha).1
  have hl := Real.log_nonneg (by exact_mod_cast pp.one_lt.le : (1:ℝ) ≤ a)
  rw [smul_mul_assoc,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hl]
  apply mul_le_mul_of_nonneg_left _ hl
  have hd : ((2*a:ℕ):ℝ) ≤ 2*x := by push_cast; linarith
  have h := periodic_difference hx hd hC hM h0 he (fun _ => 1)
    (by intro n; norm_num) (by intro n _; rfl)
  simp only [one_mul,packet] at h
  refine h.trans ?_
  rw [div_le_iff₀ hx0]
  linarith [mul_le_mul_of_nonneg_left hd hC]

/-- The part of the normalized comparison polynomial discarded by
the shift cutoff has norm O_η(1). The global bound is O_η(x). -/
theorem smooth_off_peak (hη : 0 < η) (hη' : η < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in atTop,
      ‖asL2 ((1 - cutoff (shifts x η) (x / Real.log x ^ 4)) *
        smoothModel x η (mainTerm hη hη'))‖ ≤ K := by
  obtain ⟨C,hC,_,hM⟩ := mainTerm_regular hη hη'
  obtain ⟨h₀,h₁⟩ := productProfile_endpoints hη hη'
  have hz : mainTerm hη hη' 0 = 0 := by simp [mainTerm,h₀]
  have he (y) (hy : 1 ≤ y) : mainTerm hη hη' y = 0 := by simp [mainTerm,h₁ _ hy]
  refine ⟨8/η * (16*C),by positivity,?_⟩
  filter_upwards [shiftMass_lower hη hη',eventually_gt_atTop 1,
    ((tendsto_pow_atTop (n := 4) (by decide)).comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (16/η))] with x hs hx hl
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos hx
  have hp : 0 < shiftMass x η := lt_trans (by positivity) hs
  have hu : 2 * (x / Real.log x ^ 4) ≤ shiftMass x η := by
    refine le_trans ?_ hs.le
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    change 16/η ≤ Real.log x^4 at hl
    rw [div_le_iff₀ hη] at hl
    linarith [mul_le_mul_of_nonneg_right hl hx0.le]
  have hm : x / shiftMass x η ≤ 8 / η := by
    rw [div_le_div_iff₀ hp hη]
    linarith
  rw [smoothModel,mul_smul_comm,map_smul,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul hm ?_ (norm_nonneg _) (by positivity)
  refine le_of_mul_le_mul_left ?_ hp
  refine (peak_l2 (by positivity) hu _ _).trans ?_
  have h := shift_difference hx hC.le hM hz he η
  linarith

end Multisets.PrimeFourier
