import Multisets.ShiftAverages
import Multisets.SmoothModel

/-!
# A periodic model for the product frequencies

The even modulus is accounted for by the parity of the product.
The remaining moduli are odd and squarefree. For a rough target m,
averaging the model at m - 2a gives the singular series.
-/

open Filter Topology Finset
open scoped Classical

namespace Multisets.PrimeFourier

variable {x η δ : ℝ} {Q m a : ℕ}

noncomputable def densityWeight (Q n : ℕ) : ℝ :=
  if 2 ∣ n then 0 else 2 * ∑ S ∈ levels Q, block S n 0

theorem densityWeight_bound (Q n : ℕ) : |densityWeight Q n| ≤ 2 * Q := by
  rw [densityWeight]
  split
  · rw [abs_zero]; positivity
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans ?_)
  · intro S hs
    exact block_bound (mem_levels.mp hs).1 _ _
  rw [nsmul_eq_mul,mul_one]
  exact_mod_cast card_levels Q

private theorem density_shift (hm : ¬ 2 ∣ m) (ha : 2*a ≤ m) (Q : ℕ) :
    densityWeight Q (m-2*a) = 2 * ∑ S ∈ levels Q, block S m a := by
  have hn : ¬ 2 ∣ m-2*a := fun h =>
    hm (by simpa only [Nat.sub_add_cancel ha] using dvd_add h (dvd_mul_right 2 a))
  rw [densityWeight,if_neg hn]
  congr 1
  apply sum_congr rfl
  intro S _
  apply prod_congr rfl
  intro p _
  simp only [factor,mul_zero,Nat.modEq_zero_iff_dvd,← Nat.modEq_iff_dvd' ha]
  simp only [show 2*a ≡ m [MOD p] ↔ m ≡ 2*a [MOD p] from Nat.ModEq.comm]

noncomputable def densityAverage (x η : ℝ) (Q m : ℕ) :=
  (∑ a ∈ active x η, Real.log a * densityWeight Q (m-2*a)) / x

private theorem expand_average (hx : 0 < x) (hg : 2 ≤ η^2*x)
    (hm : m ∈ roughInterior x η) (h2 : ¬ 2 ∣ m) (Q : ℕ) :
    densityAverage x η Q m = 2 * ∑ S ∈ levels Q, shiftAverage x η 1 m S := by
  have he (a : ℕ) (ha : a ∈ active x η) : Real.log a * densityWeight Q (m-2*a) =
      2 * ∑ S ∈ levels Q, Real.log a * block S m a := by
    have hu := ((mem_primesTo hx.le).mp (mem_filter.mp ha).1).2
    rw [density_shift h2 (rough_gap hx hg hm hu),mul_left_comm,mul_sum]
  rw [densityAverage,sum_congr rfl he,← mul_sum,sum_comm,mul_div_assoc,sum_div]
  simp only [shiftAverage,Nat.ModEq,Nat.mod_one,if_true]

/-- The arithmetic part of the predicted coefficient, including
the logarithmic prime weights in the actual shift interval. -/
theorem densityAverage_error (hx : 0 < x) (hη : 0 < η) (hη' : η < 1/2)
    (hg : 2 ≤ η^2*x) (hQ : 2 ≤ Q) (hsmall : (Q:ℝ) < η*x)
    (hu : IntervalUniform (η/4) (η/2) x Q δ) (hδ : 0 ≤ δ)
    (hm : m ∈ roughInterior x η) :
    |densityAverage x η Q m - η/4 * singularConstant| ≤
      2 * Q^2 * δ + η/4 * (seriesBound / Real.sqrt Q) := by
  have hr (p : ℕ) (pp : p.Prime) (hp : p ≤ Q) : ¬ p ∣ m := by
    intro hd
    exact (not_le_of_gt hsmall) (((mem_filter.mp hm).2.2.2 p pp hd).trans
      (Nat.cast_le.mpr hp))
  have hs (S) (hs : S ∈ levels Q) :
      |shiftAverage x η 1 m S - η/4 * levelMean S| ≤ Q * δ := by
    obtain ⟨hS,hq⟩ := mem_levels.mp hs
    have hc (p) (hp : p ∈ S) : m.Coprime p :=
      ((hS p hp).1.coprime_iff_not_dvd.mpr
        (hr _ (hS p hp).1 ((le_modulus hS hp).trans hq))).symm
    have h := shiftAverage_bound hx hη hη' hu hδ hS hc one_pos (by decide)
      (Nat.coprime_one_right _) (fun _ _ => Nat.coprime_one_left _) (by rwa [one_mul])
    rw [Nat.totient_one,Nat.cast_one,div_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hδ)
  refine (abs_sub_le _ (η/4 * singularSum Q) _).trans (add_le_add ?_ ?_)
  · rw [expand_average hx hg hm (hr 2 Nat.prime_two hQ),singularSum,
      mul_left_comm (η/4),← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
      mul_sum,← sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_card_nsmul _ _ (Q * δ) hs)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [nsmul_eq_mul]
    have hn : ((levels Q).card:ℝ) ≤ Q := by exact_mod_cast card_levels Q
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (by positivity :
      0 ≤ Q * δ)) (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < η/4),abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (singularSum_error (by omega)) (by positivity)

end Multisets.PrimeFourier
