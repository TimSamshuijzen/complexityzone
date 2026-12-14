import Multisets.PeriodicDifference

/-!
# A cutoff defined by the rational frequencies

The minor-arc weight vanishes if some 2dt, 1 ≤ d ≤ Q, is close
to an integer. It is one away from all the enlarged arcs.
-/

open Filter Topology Finset AddCircle MeasureTheory
open scoped Classical

namespace Multisets.PrimeFourier

variable {x : ℝ} {Q d : ℕ}

noncomputable def difference (d : ℕ) : Signal := 1 - fourier ((2*d:ℕ):ℤ)

private noncomputable def gate (x : ℝ) (Q d : ℕ) : Signal :=
  ⟨fun t => ↑(min 1 (max 0 (x / Q * ‖difference d t‖ - 1)) : ℝ),by fun_prop⟩

noncomputable def minorMask (x : ℝ) (Q : ℕ) : Signal :=
  ∏ d ∈ Icc 1 Q, gate x Q d

private theorem gate_norm (x : ℝ) (Q d : ℕ) (t : AddCircle (1:ℝ)) :
    ‖gate x Q d t‖ = min 1 (max 0 (x / Q * ‖difference d t‖ - 1)) := by
  change ‖((↑(min 1 (max 0 (x / Q * ‖difference d t‖ - 1)) : ℝ)) : ℂ)‖ = _
  rw [Complex.norm_real,Real.norm_of_nonneg (le_min zero_le_one (le_max_left _ _))]

private theorem mask_prod (x : ℝ) (Q : ℕ) (s : Finset ℕ) (t : AddCircle (1:ℝ)) :
    ‖∏ d ∈ s, gate x Q d t‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) fun d _ => by rw [gate_norm]; exact min_le_left _ _

theorem minorMask_norm (x : ℝ) (Q : ℕ) (t : AddCircle (1:ℝ)) : ‖minorMask x Q t‖ ≤ 1 := by
  rw [minorMask,ContinuousMap.prod_apply]
  exact mask_prod _ _ _ _

theorem minorMask_zero (hd : d ∈ Icc 1 Q) {t : AddCircle (1:ℝ)}
    (ht : x / Q * ‖difference d t‖ ≤ 1) : minorMask x Q t = 0 := by
  rw [minorMask,ContinuousMap.prod_apply,← mul_prod_erase _ _ hd]
  have hz : gate x Q d t = 0 := by
    apply norm_eq_zero.mp
    rw [gate_norm,max_eq_left (sub_nonpos.mpr ht),min_eq_right zero_le_one]
  rw [hz,zero_mul]

theorem minorMask_one {t : AddCircle (1:ℝ)}
    (ht : ∀ d ∈ Icc 1 Q, 2 ≤ x / Q * ‖difference d t‖) : minorMask x Q t = 1 := by
  rw [minorMask,ContinuousMap.prod_apply]
  apply prod_eq_one
  intro d hd
  have he : 1 ≤ x / Q * ‖difference d t‖ - 1 := by linarith [ht d hd]
  simp [gate,min_eq_left (le_max_of_le_right he)]

theorem minorMask_difference (hx : 0 ≤ x) (hd : d ∈ Icc 1 Q) (t : AddCircle (1:ℝ)) :
    ‖minorMask x Q t‖ ≤ x / Q * ‖difference d t‖ := by
  rw [minorMask,ContinuousMap.prod_apply,← mul_prod_erase _ _ hd,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (mask_prod _ _ _ _)).trans ?_
  rw [gate_norm]
  exact (min_le_right _ _).trans (max_le (by positivity) (sub_le_self _ zero_le_one))

/-- The mask kills the central part of the arc, so the pointwise
difference bound transfers directly to the L² norm. -/
theorem mask_l2 (hx : 0 ≤ x) (hd : d ∈ Icc 1 Q) (F : Signal) :
    ‖asL2 (minorMask x Q * F)‖ ≤ x / Q * ‖asL2 (difference d * F)‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,l2_integral,l2_integral,← integral_const_mul]
  apply integral_mono
  · exact ((map_continuous _).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (continuous_const.mul ((map_continuous _).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro t
  dsimp only
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,norm_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (minorMask_difference hx hd t) (norm_nonneg _)

theorem minorMask_compl (x : ℝ) (Q : ℕ) (t : AddCircle (1:ℝ)) :
    ‖1 - minorMask x Q t‖ ≤ 1 := by
  let f (d : ℕ) := min 1 (max 0 (x / Q * ‖difference d t‖ - 1))
  let r := ∏ d ∈ Icc 1 Q, f d
  have hn (d : ℕ) : 0 ≤ f d := le_min zero_le_one (le_max_left _ _)
  have hr : 0 ≤ r := prod_nonneg fun d _ => hn d
  have hu : r ≤ 1 := prod_le_one (fun d _ => hn d) fun _ _ => min_le_left _ _
  have he : minorMask x Q t = ↑r := by
    rw [minorMask,ContinuousMap.prod_apply]
    exact (Complex.ofReal_prod _ _).symm
  rw [he,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hu)]
  linarith

end Multisets.PrimeFourier
