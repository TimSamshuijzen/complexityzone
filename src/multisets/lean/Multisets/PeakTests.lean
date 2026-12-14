import Multisets.PeakModel

/-!
# An unconditional test using only energy near the peaks

Write E for the energy norm of the whole test and Eχ for the norm
after cutting off where the prime-shift sum is small. Only Eχ has
to pay the factor 4x log x. The cost of E is bounded independently
of x by the off-peak estimate for the comparison polynomial.
-/

open Filter Topology Finset AddCircle MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Multisets.PrimeFourier

variable {η : ℝ} {S : Finset ℕ}

private theorem dual_pairing (F G : Signal) (c : S → ℂ) :
    ‖∑ i : S, conj (c i) * coeff (F * G) i.val‖ ≤
      ‖asL2 (star F * poly S c)‖ * ‖asL2 G‖ := by
  have he : (∑ i : S, conj (c i) * coeff (F * G) i.val) =
      ⟪asL2 (poly S c),asL2 (F * G)⟫_ℂ := by
    simp only [poly,map_sum,map_smul,sum_inner,inner_smul_left,coeff]
  have hi : ⟪asL2 (poly S c),asL2 (F * G)⟫_ℂ =
      ⟪asL2 (star F * poly S c),asL2 G⟫_ℂ := by
    unfold asL2
    rw [MeasureTheory.ContinuousMap.inner_toLp,MeasureTheory.ContinuousMap.inner_toLp]
    congr 1
    funext t
    simp only [ContinuousMap.mul_apply,ContinuousMap.star_apply,map_mul,
      Complex.star_def,starRingEnd_self_apply]
    ring
  rw [he,hi]
  exact norm_inner_le_norm _ _

private theorem peak_error {A B V χ : Signal} {R K T : ℝ} {D : ℕ → ℂ}
    (hv : ‖asL2 (B-V)‖ ≤ R)
    (hk : ‖asL2 ((1-χ)*V)‖ ≤ K)
    (ht : ∀ m ∈ S, ‖coeff (A*V) m - D m‖ ≤ T) (c : S → ℂ) :
    ‖∑ i : S, conj (c i) * (coeff (A*(χ*B)) i.val - D i.val)‖ ≤
      R * ‖asL2 (star (χ*A) * poly S c)‖ +
      (K * ‖asL2 (star A * poly S c)‖ + T * ∑ i : S, ‖c i‖) := by
  have hm : ‖asL2 (χ*V-V)‖ ≤ K := by
    rw [show χ*V-V = -((1-χ)*V) by ring,map_neg,norm_neg]
    exact hk
  have he : (∑ i : S, conj (c i) * (coeff (A*(χ*B)) i.val - D i.val)) =
      (∑ i : S, conj (c i) * coeff (χ*A*(B-V)) i.val) +
      (∑ i : S, conj (c i) * (coeff (A*(χ*V)) i.val - D i.val)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show χ*A*(B-V) = A*(χ*B) - A*(χ*V) by ring,coeff,coeff,coeff,map_sub,inner_sub_right]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((dual_pairing _ _ _).trans ?_)
    (discrepancy_of_model hm ht c))
  rw [mul_comm R]
  exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)

/-- The cutoff equals zero wherever |A| ≤ x/(2 log⁴ x). No bound
on the energy of the test away from these peaks is required. -/
theorem primeTest_peaks (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ∀ c : roughInterior x η → ℂ,
      let A := shifts x η
      let χ := cutoff A (x / Real.log x ^ 4)
      let P := poly (roughInterior x η) c
      16 * Real.log x ^ 4 * ‖asL2 (star (χ*A) * P)‖ ≤
        3 * ‖asL2 (star A * P)‖ + ∑ i, ‖c i‖ →
      PrimeTest hη hη' x (1/2) c := by
  obtain ⟨C,hC,h⟩ := smoothModel_estimates hη hη'
  obtain ⟨K,hK,hk⟩ := smooth_off_peak hη hη'
  filter_upwards [h,hk,small_constant_eventually C hC,small_constant_eventually K hK,
    product_norm_eventually hη hη',eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop C)]
    with x he hp hc hk' hB hx hl
  intro c A χ P ht
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos hx
  let V := smoothModel x η (mainTerm hη hη')
  let B := products (primeBump hη hη') x
  let E := ‖asL2 (star A * P)‖
  let W := ∑ i, ‖c i‖
  have hw : 0 ≤ W := sum_nonneg fun _ _ => norm_nonneg _
  have hn : 0 ≤ E := norm_nonneg _
  have hv : ‖asL2 (B-V)‖ ≤ 4*x*Real.log x := by
    rw [map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add hB he.1).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hl hx0.le]))
  have hpeak : 4*x*Real.log x * ‖asL2 (star (χ*A) * P)‖ ≤
      x / Real.log x ^ 3 / 4 * (3*E + W) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ x / Real.log x ^ 3 / 4))
    field_simp
    ring
  rw [primeTest_iff]
  apply scalar_necessary_at (cutoff_error (by positivity) A)
  refine (peak_error (χ := χ) hv hp he.2 c).trans ?_
  change 4*x*Real.log x * ‖asL2 (star (χ*A) * P)‖ + (K*E + C*W) ≤
    x / Real.log x ^ 3 * E + (1/2 * (x / Real.log x ^ 3)) * W
  linarith [mul_le_mul_of_nonneg_right hc hw,mul_le_mul_of_nonneg_right hk' hn]

end Multisets.PrimeFourier
