import Multisets.FixedSparse

/-!
# Real projections of the prime tests

After a common phase rotation, taking real parts preserves the size of
the discrepancy and contracts all three costs. The integral costs use
reflection invariance of Haar probability measure.
-/

open Filter Topology Finset AddCircle MeasureTheory
open scoped ComplexConjugate Classical

namespace Multisets.PrimeFourier

variable {S : Finset ℕ} {η x : ℝ} {z : ℂ}

private theorem fourier_reflect (n : ℤ) (t : AddCircle (1:ℝ)) :
    fourier n (-t) = conj (fourier n t) := by
  rw [← fourier_neg,fourier_apply,fourier_apply,neg_smul,smul_neg]

private theorem shifts_even (x η : ℝ) (t : AddCircle (1:ℝ)) :
    ‖shifts x η (-t)‖ = ‖shifts x η t‖ := by
  rw [← Complex.norm_conj (shifts x η t)]
  simp only [shifts_active,ContinuousMap.sum_apply,tone,ContinuousMap.smul_apply,
    smul_eq_mul,fourier_reflect,map_sum,map_mul,Complex.conj_ofReal]

private theorem products_even (w : ℝ → ℝ) (x : ℝ) (t : AddCircle (1:ℝ)) :
    ‖products w x (-t)‖ = ‖products w x t‖ := by
  rw [← Complex.norm_conj (products w x t)]
  simp only [products,ContinuousMap.sum_apply,tone,ContinuousMap.smul_apply,
    smul_eq_mul,fourier_reflect,map_sum,map_mul,Complex.conj_ofReal]

private noncomputable def project (z : ℂ) (c : S → ℂ) (i : S) : ℂ :=
  ↑(z * c i).re

private theorem project_bound (hz : ‖z‖ = 1) (c : S → ℂ) :
    ∑ i, ‖project z c i‖ ≤ ∑ i, ‖c i‖ := by
  apply sum_le_sum
  intro i _
  rw [project,Complex.norm_real,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,hz,one_mul])

private theorem project_poly (hz : ‖z‖ = 1) (c : S → ℂ) (t : AddCircle (1:ℝ)) :
    2 * ‖poly S (project z c) t‖ ≤ ‖poly S c t‖ + ‖poly S c (-t)‖ := by
  have he : (2:ℂ) * poly S (project z c) t = z * poly S c t + conj (z * poly S c (-t)) := by
    simp only [poly,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_sum,
      fourier_reflect,map_sum,map_mul,starRingEnd_self_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← map_mul,← add_mul,Complex.add_conj,
      Complex.ofReal_mul,Complex.ofReal_ofNat,project]
  have h := norm_add_le (z * poly S c t) (conj (z * poly S c (-t)))
  rw [← he,norm_mul,Complex.norm_conj,norm_mul,norm_mul,hz] at h
  simpa using h

private theorem integral_contract {f g : AddCircle (1:ℝ) → ℝ}
    (hi : Integrable f haarAddCircle) (hj : Integrable g haarAddCircle)
    (h : ∀ t, 2 * g t ≤ f t + f (-t)) :
    ∫ t, g t ∂haarAddCircle ≤ ∫ t, f t ∂haarAddCircle := by
  have ht := integral_mono (hj.const_mul 2) (hi.add hi.comp_neg) h
  simp only [Pi.add_apply,integral_const_mul,integral_add hi hi.comp_neg,
    integral_neg_eq_self] at ht
  linarith

private theorem project_energy (hz : ‖z‖ = 1) (c : S → ℂ) (x η : ℝ) :
    ‖asL2 (star (shifts x η) * poly S (project z c))‖ ≤
      ‖asL2 (star (shifts x η) * poly S c)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [l2_integral,l2_integral]
  apply integral_contract
  · exact ((map_continuous _).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((map_continuous _).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro t
  simp only [ContinuousMap.mul_apply,ContinuousMap.star_apply,norm_mul,norm_star,
    shifts_even,mul_pow,← mul_add,← mul_assoc]
  rw [mul_comm (2:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he := pow_le_pow_left₀ (by positivity) (project_poly hz c t) 2
  nlinarith [sq_nonneg (‖poly S c t‖ - ‖poly S c (-t)‖)]

private theorem minor_integrable (A G : Signal) :
    Integrable (fun t => if A t = 0 then (0:ℝ) else ‖G t‖) haarAddCircle := by
  have hm : MeasurableSet {t | A t ≠ 0} :=
    (isClosed_eq (map_continuous A) continuous_const).measurableSet.compl
  have h := ((map_continuous G).norm.integrable_of_hasCompactSupport
    (μ := (@haarAddCircle (1:ℝ) inferInstance)) (HasCompactSupport.of_compactSpace _)).indicator hm
  convert h using 1
  funext t
  by_cases ha : A t = 0 <;> simp [ha,Set.indicator]

private theorem project_minor (hz : ‖z‖ = 1) (c : S → ℂ) (x η : ℝ) (w : ℝ → ℝ) :
    minorCost (shifts x η) (products w x * star (poly S (project z c))) ≤
      minorCost (shifts x η) (products w x * star (poly S c)) := by
  apply integral_contract (minor_integrable _ _) (minor_integrable _ _)
  intro t
  have he : shifts x η (-t) = 0 ↔ shifts x η t = 0 := by
    rw [← norm_eq_zero,shifts_even,norm_eq_zero]
  by_cases ha : shifts x η t = 0
  · simp [he,ha]
  simp only [he,ha,if_false,ContinuousMap.mul_apply,ContinuousMap.star_apply,
    norm_mul,norm_star,products_even,← mul_add]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (project_poly hz c t) (norm_nonneg _)

private theorem align (r : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ (conj z * r).re = ‖r‖ := by
  by_cases hr : r = 0
  · exact ⟨1,by simp,by simp [hr]⟩
  have hn := norm_ne_zero_iff.mpr hr
  refine ⟨r / ↑‖r‖,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self hn]
  rw [map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,Complex.conj_mul',sq,
    mul_div_cancel_right₀ _ (by exact_mod_cast hn),Complex.ofReal_re]

private theorem project_pairing (c : S → ℂ) (d : S → ℝ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖∑ i, conj (c i) * ↑(d i)‖ ≤ ‖∑ i, conj (project z c i) * ↑(d i)‖ := by
  obtain ⟨z,hz,he⟩ := align (∑ i, conj (c i) * ↑(d i))
  refine ⟨z,hz,?_⟩
  rw [← he,mul_sum]
  refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
  rw [Complex.re_sum,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,← map_mul,project,Complex.conj_ofReal]
  simp [Complex.mul_re]

/-- It suffices to check signed real coefficients, with no change in
any of the three constants in the prime test. -/
theorem primeTest_of_real (hη : 0 < η) (hη' : η < 1/2) (hx : 1 < x)
    {b : ℝ} (hb : 0 ≤ b)
    (ht : ∀ u : roughInterior x η → ℝ, PrimeTest hη hη' x b (fun i => ↑(u i))) :
    ∀ c : roughInterior x η → ℂ, PrimeTest hη hη' x b c := by
  intro c
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  let d (i : roughInterior x η) :=
    fixedMass (primeBump hη hη') x η i.val - x * mainTerm hη hη' (i.val / x^2)
  obtain ⟨z,hz,he⟩ := project_pairing c d
  have hu : PrimeTest hη hη' x b (project z c) := ht (fun i => (z * c i).re)
  simp only [PrimeTest,prediction,← Complex.ofReal_sub] at hu ⊢
  refine he.trans (hu.trans (add_le_add (add_le_add ?_ ?_) ?_))
  · exact mul_le_mul_of_nonneg_left (project_minor hz c x η _) (by positivity)
  · exact mul_le_mul_of_nonneg_left (project_energy hz c x η) (by positivity)
  · exact mul_le_mul_of_nonneg_left (project_bound hz c) (by positivity)

end Multisets.PrimeFourier
