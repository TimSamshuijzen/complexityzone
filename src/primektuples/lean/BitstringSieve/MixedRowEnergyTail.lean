import BitstringSieve.MixedPrivateRow

/-!
Finite steps for ROW_ENERGY_TAIL.md. The arithmetic moment bounds,
exceptional set estimates and asymptotic deductions are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.RowEnergyTail

/-- Subtract equal columns from a squared inner product. -/
theorem distinct_columns {ι : Type*} [DecidableEq ι] (I : Finset ι) (v : ι → ℝ) :
    (∑ y ∈ I, v y)^2 - ∑ y ∈ I, (v y)^2 =
      ∑ y ∈ I, ∑ z ∈ I.erase y, v y * v z := by
  classical
  rw [sq, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun y hy => ?_
  rw [mul_sum, ← add_sum_erase I (fun z => v y * v z) hy, sq]
  ring

/-- In a fourth power, tying two specified private rows gives a nonnegative sum. -/
theorem repeated {ι : Type*} (I : Finset ι) (r : ι → ℝ) :
    (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, r a * r a * r b * r c) =
      (∑ a ∈ I, (r a)^2) * (∑ a ∈ I, r a)^2 := by
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sq, sq, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  ring

/-- Transfer a bound on the centered product to the row energy times the
entry fourth powers. Here F ≤ 2 E + h and d² ≤ 2 R² + b. -/
theorem uncenter {F E h d R b : ℝ} (hf : 0 ≤ F)
    (hF : F ≤ 2*E + h) (hd : d^2 ≤ 2*R^2 + b) :
    F*d^2 ≤ 4*E*R^2 + 2*h*R^2 + b*F := by
  calc
    _ ≤ F*(2*R^2+b) := mul_le_mul_of_nonneg_left hd hf
    _ = F*(2*R^2) + b*F := by ring
    _ ≤ (2*E+h)*(2*R^2) + b*F := by gcongr
    _ = _ := by ring

/-- The selected neighbors may depend on the entire sample. -/
theorem selected {ι : Type*} (I S : Finset ι) (g : ι → ℝ) (h : S ⊆ I) :
    (∑ a ∈ S, g a ^ 2)^2 ≤ (S.card : ℝ) * ∑ a ∈ I, g a ^ 4 := by
  apply (sq_sum_le_card_mul_sum_sq ..).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e (x : ℝ) : (x^2)^2 = x^4 := by ring
  simp only [e]
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

/-- Interpolation with unnormalized weights, for the full and the trimmed row. -/
theorem cubic {ι : Type*} (I : Finset ι) (w d : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) :
    (∑ i ∈ I, w i * d i^3)^2 ≤
      (∑ i ∈ I, w i * d i^2) * ∑ i ∈ I, w i * d i^4 := by
  have h := DirectionLags.weighted I w d (fun i => (d i)^2) hw
  have e (x : ℝ) : x * x^2 = x^3 := by ring
  have f (x : ℝ) : (x^2)^2 = x^4 := by ring
  simpa only [e, f] using h

/-- The mass of a positive tail weighted by a cube costs one inverse cutoff. -/
theorem upper_cut {ι : Type*} (I : Finset ι) (w d : ι → ℝ) (T : ℝ)
    (ht : 0 ≤ T) (hw : ∀ i ∈ I, 0 ≤ w i) :
    T * (∑ i ∈ I with T < d i, w i * d i^3) ≤ ∑ i ∈ I, w i * d i^4 := by
  rw [mul_sum]
  refine le_trans (b := ∑ i ∈ I with T < d i, w i * d i^4) ?_
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ I)
      (fun i hi _ => mul_nonneg (hw i hi) (by positivity)))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hi', h⟩ := mem_filter.mp hi
  have hd := ht.trans h.le
  calc
    _ ≤ d i * (w i * d i^3) := mul_le_mul_of_nonneg_right h.le
      (mul_nonneg (hw i hi') (by positivity))
    _ = _ := by ring

/-- On a row where m selected entries carry a fraction c, bound d³ by
the fourth powers times d. -/
theorem concentrated {c d m F s : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : c*d ≤ s) (hs : s^2 ≤ m*F) : c^2*d^3 ≤ m*(F*d) := by
  have h' : (c*d)^2 ≤ s^2 := by gcongr
  calc
    _ = (c*d)^2*d := by ring
    _ ≤ (m*F)*d := mul_le_mul_of_nonneg_right (h'.trans hs) hd
    _ = _ := by ring

/-- Grid powers, transfer, tail cutoffs, and the final weighted bound. -/
theorem exponents :
    (5:ℚ)*3/4 + 8 = 47/4 ∧
    (7:ℚ) + 2 + 3/4*(9/2-1) < 47/4 ∧
    (2:ℚ) - 9 + 47/4 - 4 = 3/4 ∧
    (2:ℚ) - 9 + 11 - 4 = 0 ∧
    (3:ℚ)/4 - 11/20 = 1/5 ∧
    (7:ℚ)/10 - 1/2 = 1/5 ∧
    -(1:ℚ)/2 + 3/8*(4/5 + 3/4) = 13/160 := by
  norm_num

end BitstringSieve.Mixed.RowEnergyTail
