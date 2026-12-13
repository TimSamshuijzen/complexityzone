import BitstringSieve.MixedAnchorPin

/-!
Finite algebra for SLOPE_SQUARES.md. These results do not assume a
probability law on the samples. The trace and asymptotic bounds
are separate analytic inputs.
-/
open Finset
namespace BitstringSieve.Mixed.SlopeSquares

/-- Two unequal scalars cannot induce the same pair of scaled rows,
even after a swap, when the sum of the two rows is nonzero. -/
theorem row_pair {F : Type*} [Field F] {s t x u : F}
    (h : x + u ≠ 0) (hne : s ≠ t) :
    ¬ ((s*x = t*x ∧ s*u = t*u) ∨ (s*x = t*u ∧ s*u = t*x)) := by
  intro he
  apply hne
  apply mul_right_cancel₀ h
  rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [mul_add, mul_add, ha, hb]
  · rw [mul_add, mul_add, ha, hb, add_comm]

/-- At fixed slopes the four-cycle, including repeated coordinates,
is a sum of squares. Here m is the matrix of products. -/
theorem four_cycle {ι κ : Type*} (I : Finset ι) (J : Finset κ) (m : ι → κ → ℝ) :
    (∑ x ∈ I, ∑ u ∈ I, ∑ y ∈ J, ∑ v ∈ J, m x y * m u y * m x v * m u v) =
    ∑ x ∈ I, ∑ u ∈ I, (∑ y ∈ J, m x y * m u y)^2 := by
  simp only [sq, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ =>
    sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
  ring

/-- Exchange the two scalar sums with a finite family of rectangles. -/
theorem exchange {ι κ : Type*} (S : Finset ι) (R : Finset κ) (h : κ → ι → ℝ) :
    (∑ a ∈ S ×ˢ S, ∑ r ∈ R, h r a.1 * h r a.2) =
    ∑ r ∈ R, (∑ s ∈ S, h r s)^2 := by
  rw [sum_comm]
  exact sum_congr rfl fun r _ => by rw [sum_product, sq, sum_mul_sum]

/-- Enlarge the index set before dropping the degenerate rectangles.
The term d is the sum with a repeated coordinate. Only the full trace
at each scalar pair has to be nonnegative. -/
theorem dominate {ι κ : Type*} (S : Finset ι) (T : Finset (ι × ι)) (R : Finset κ)
    (h : κ → ι → ℝ) (d U : ι × ι → ℝ)
    (hT : T ⊆ S ×ˢ S) (hu : ∀ a ∈ S ×ˢ S, 0 ≤ U a)
    (he : ∀ a ∈ S ×ˢ S, U a = d a + ∑ r ∈ R, h r a.1 * h r a.2) :
    (∑ a ∈ T, U a) ≤ (∑ a ∈ S ×ˢ S, d a) + ∑ r ∈ R, (∑ s ∈ S, h r s)^2 := by
  calc
    _ ≤ ∑ a ∈ S ×ˢ S, U a := sum_le_sum_of_subset_of_nonneg hT fun a ha _ => hu a ha
    _ = _ := by
      rw [← exchange, ← sum_add_distrib]
      exact sum_congr rfl he

/-- Only use the enlarged square to estimate the first moment.
The third moment belongs to the original sample statistic. -/
theorem excess {a c z : ℝ} (hc : 0 ≤ c) (hz : 0 ≤ z) (ha : a ≤ c + z)
    (ha0 : 0 ≤ a) : max (a-c) 0 ≤ z ∧ max (a-c) 0 ≤ a := by
  constructor
  · exact max_le (by linarith) hz
  · exact max_le (by linarith) ha0

/-- Fourth-power form of the two applications of Cauchy. -/
theorem mixed {ι : Type*} (I : Finset ι) (w r b : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    (∑ i ∈ I, w i * (r i * b i))^4 ≤
    (∑ i ∈ I, w i * |r i|) * (∑ i ∈ I, w i * |r i|^3) *
      (∑ i ∈ I, w i * b i^2)^2 := by
  have h := DirectionLags.weighted I w r b hw
  have h' := DirectionLags.first_third I w r hw
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) h 2).trans (by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h' (sq_nonneg _))

/-- The arithmetic exponents for the excess and the overlap estimates. -/
theorem exponents :
    (4:ℚ) + 2 - 7 = -1 ∧
    ((-1:ℚ) + 2*(4/5))/4 = 3/20 ∧
    (3:ℚ)/20 < 1/5 ∧
    (-1:ℚ)/10 + (3/20)/2 = -1/40 ∧
    (-1:ℚ) + 4/5 = -1/5 ∧
    (-1:ℚ) + 2/3 = -1/3 ∧
    (-2:ℚ) + 2*(2/3) = -2/3 ∧
    (-4:ℚ) + 2*(2/3) + 2 = -2/3 ∧
    (1:ℚ)/144 < 1/130 := by
  norm_num

end BitstringSieve.Mixed.SlopeSquares
