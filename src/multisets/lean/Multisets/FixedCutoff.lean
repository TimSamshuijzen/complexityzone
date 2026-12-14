import Multisets.FixedArcs

/-!
# An unconditional cutoff for the fixed prime interval

Keep all of the shift polynomial where its magnitude is at least U,
discard it below U/2 and interpolate continuously between those levels.
The size of the retained set is controlled by the exact second moment
of the prime sum. No approximation by rational frequencies is needed.
-/

open Filter Topology Finset AddCircle MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Multisets.PrimeFourier

noncomputable def cutoff (A : Signal) (U : ℝ) : Signal :=
  ⟨fun t => (↑(max 0 (min 1 (2 * ‖A t‖ / U - 1)) : ℝ) : ℂ), by fun_prop⟩

variable {U x η : ℝ} {A : Signal} {t : AddCircle (1:ℝ)}

theorem cutoff_zero (hu : 0 < U) (ht : ‖A t‖ ≤ U/2) : cutoff A U t = 0 := by
  have he : 2 * ‖A t‖ / U ≤ 1 := (div_le_one hu).mpr (by linarith)
  simp only [cutoff,ContinuousMap.coe_mk,max_eq_left
    (min_le_of_right_le (sub_nonpos.mpr he)),Complex.ofReal_zero]

theorem cutoff_one (hu : 0 < U) (ht : U ≤ ‖A t‖) : cutoff A U t = 1 := by
  have he : 2 ≤ 2 * ‖A t‖ / U := (le_div_iff₀ hu).mpr (by linarith)
  simp only [cutoff,ContinuousMap.coe_mk,min_eq_left
    (show 1 ≤ 2 * ‖A t‖ / U - 1 by linarith),max_eq_right zero_le_one,Complex.ofReal_one]

theorem cutoff_range (A : Signal) (U : ℝ) (t : AddCircle (1:ℝ)) :
    ‖cutoff A U t‖ ≤ 1 ∧ ‖1 - cutoff A U t‖ ≤ 1 := by
  let a := max 0 (min 1 (2 * ‖A t‖ / U - 1))
  have ha : 0 ≤ a := le_max_left _ _
  have hb : a ≤ 1 := max_le zero_le_one (min_le_left _ _)
  change ‖(a:ℂ)‖ ≤ 1 ∧ ‖1 - (a:ℂ)‖ ≤ 1
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg (sub_nonneg.mpr hb)]
  exact ⟨hb,by linarith⟩

/-- The first inequality of FixedArcBounds for an arbitrary signal. -/
theorem cutoff_error (hu : 0 < U) (A : Signal) : ‖A - cutoff A U * A‖ ≤ U := by
  apply (ContinuousMap.norm_le _ hu.le).mpr
  intro t
  rw [ContinuousMap.sub_apply,ContinuousMap.mul_apply,← one_sub_mul,norm_mul]
  rcases le_total U ‖A t‖ with h | h
  · rw [cutoff_one hu h,sub_self,norm_zero,zero_mul]
    exact hu.le
  · exact (mul_le_of_le_one_left (norm_nonneg _) (cutoff_range A U t).2).trans h

theorem cutoff_energy (hu : 0 < U) (A : Signal) :
    ‖asL2 (cutoff A U)‖^2 ≤ (2/U)^2 * ‖asL2 A‖^2 := by
  rw [l2_integral,l2_integral,← integral_const_mul]
  apply integral_mono
  · exact ((map_continuous _).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (continuous_const.mul ((map_continuous A).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro t
  dsimp only
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rcases le_total ‖A t‖ (U/2) with h | h
  · rw [cutoff_zero hu h,norm_zero]; positivity
  · refine (cutoff_range A U t).1.trans ?_
    rw [div_mul_eq_mul_div,one_le_div hu]
    linarith

/-- Parseval for the distinct frequencies 2p in the fixed interval. -/
theorem shifts_energy_eq (x η : ℝ) :
    ‖asL2 (shifts x η)‖^2 =
      ∑ p ∈ primesTo x, if η*x/4 < (p:ℝ) ∧ (p:ℝ) ≤ η*x/2 then Real.log p ^ 2 else 0 := by
  let a (p : ℕ) : ℂ :=
    if η*x/4 < (p:ℝ) ∧ (p:ℝ) ≤ η*x/2 then (Real.log p : ℂ) else 0
  let v (p : ℕ) := asL2 (fourier ((2*p:ℕ):ℤ))
  have ho : Orthonormal ℂ v :=
    orthonormal_fourier.comp (fun p : ℕ => ((2*p:ℕ):ℤ)) (by intro i j h; dsimp only at h; omega)
  have he : asL2 (shifts x η) = ∑ p ∈ primesTo x, a p • v p := by
    rw [shifts,map_sum]
    apply sum_congr rfl
    intro p _
    unfold a v
    split <;> simp [tone]
  apply Complex.ofReal_injective
  have hi := ho.inner_sum a a (primesTo x)
  rw [← he,inner_self_eq_norm_sq_to_K] at hi
  rw [Complex.ofReal_pow,Complex.ofReal_sum]
  refine hi.trans ?_
  apply sum_congr rfl
  intro p _
  unfold a
  split
  · rw [Complex.conj_ofReal,Complex.ofReal_pow,sq]
  · simp

theorem shifts_energy (hx : 1 < x)
    (hp : ((primesTo x).card:ℝ) * Real.log x ≤ 2*x) (η : ℝ) :
    ‖asL2 (shifts x η)‖^2 ≤ 2*x * Real.log x := by
  rw [shifts_energy_eq]
  refine (sum_le_card_nsmul _ _ (Real.log x ^ 2) ?_).trans ?_
  · intro p h
    obtain ⟨pp,hu⟩ := (mem_primesTo (show 0 ≤ x by linarith)).mp h
    split
    · exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast pp.one_lt.le))
        (Real.log_le_log (Nat.cast_pos.mpr pp.pos) hu) _
    · exact sq_nonneg _
  rw [nsmul_eq_mul,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp (Real.log_pos hx).le

noncomputable def fixedCutoff (x η : ℝ) := cutoff (shifts x η) (x / Real.log x ^ 4)

theorem fixedCutoff_error (hx : 1 < x) (η : ℝ) :
    ‖shifts x η - fixedCutoff x η * shifts x η‖ ≤ x / Real.log x ^ 4 := by
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  exact cutoff_error (by positivity) _

/-- The cutoff has small L² mass, uniformly in η. -/
theorem fixedCutoff_energy :
    ∀ᶠ x : ℝ in atTop, ∀ η, ‖asL2 (fixedCutoff x η)‖^2 ≤ 8*Real.log x^9 / x := by
  filter_upwards [prime_card_bound,eventually_gt_atTop 1] with x hp hx
  intro η
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  refine (cutoff_energy (by positivity : 0 < x / Real.log x ^ 4) (shifts x η)).trans ?_
  refine (mul_le_mul_of_nonneg_left (shifts_energy hx hp η) (sq_nonneg _)).trans ?_
  exact le_of_eq (by field_simp; ring)

end Multisets.PrimeFourier
