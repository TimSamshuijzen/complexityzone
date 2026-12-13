import BitstringSieve.MixedGapCharacterMoment

/-!
See FIXED_TRIANGLES.md. These are finite calculations only. The estimates
over extensions and the stratification and asymptotic arguments are external.
-/
open Finset
namespace BitstringSieve.Mixed.FixedTriangles

/-- Expand the square of a fourth-order correlation and exchange the sums. -/
theorem dual_fourth {ι κ : Type*} (E : Finset ι) (R : Finset κ)
    (b : ι → κ → ℝ) :
    (∑ i ∈ E, ∑ j ∈ E, ∑ k ∈ E, ∑ l ∈ E,
      (∑ x ∈ R, b i x*b j x*b k x*b l x)^2) =
    ∑ x ∈ R, ∑ y ∈ R, (∑ i ∈ E, b i x*b i y)^4 := by
  have move (f : ι → ι → ι → ι → κ → ℝ) :
      (∑ i ∈ E, ∑ j ∈ E, ∑ k ∈ E, ∑ l ∈ E, ∑ x ∈ R, f i j k l x) =
        ∑ x ∈ R, ∑ i ∈ E, ∑ j ∈ E, ∑ k ∈ E, ∑ l ∈ E, f i j k l x := by
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_comm
  simp only [sq, sum_mul_sum]
  rw [move]
  refine sum_congr rfl fun x _ => ?_
  rw [move]
  refine sum_congr rfl fun y _ => ?_
  have expand (f : ι → ℝ) : (∑ i ∈ E, f i)^4 =
      ∑ i ∈ E, ∑ j ∈ E, ∑ k ∈ E, ∑ l ∈ E, f i*f j*f k*f l := by
    simp only [← mul_sum, ← sum_mul]
    ring
  rw [expand]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

/-- A pointwise saving on the singleton part costs only two more powers. -/
theorem fourth_from_second {ι : Type*} (S : Finset ι) (B : ι → ℝ)
    (q : ℝ) (h : ∀ i ∈ S, |B i| ≤ q) :
    (∑ i ∈ S, B i^4) ≤ q^2 * ∑ i ∈ S, B i^2 := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [show B i^4 = |B i|^2 * B i^2 by rw [sq_abs]; ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i hi) 2)
    (sq_nonneg _)

/-- The sparse restriction of the complete fourth moment. -/
theorem restricted_square {ι : Type*} (S : Finset ι) (D : ι → ℝ) :
    (∑ i ∈ S, D i^2)^2 ≤ (S.card : ℝ) * ∑ i ∈ S, D i^4 := by
  simp_rw [show ∀ z : ℝ, z^4 = (z^2)^2 by intro z; ring]
  exact sq_sum_le_card_mul_sum_sq

/-- The gap and the two scalar variables disappear from a cross product. -/
theorem ratio_polynomial {F : Type*} [Field F] (u x y a b r s c d : F) :
    (x+u*y)*(c+u*d)-(r+u*s)*(a+u*b) =
      (x*c-r*a)+u*(x*d+y*c-r*b-s*a)+u^2*(y*d-s*b) := by ring

/-- An independent pair of forms determines the primitive direction. -/
theorem forced_direction {F : Type*} [Field F] (a b c d x y m n p q : F)
    (hd : a*d-b*c ≠ 0) (hx : x ≠ 0)
    (h : x*(a*m+b*n) = y*(c*m+d*n))
    (k : x*(a*p+b*q) = y*(c*p+d*q)) : m*q-n*p = 0 := by
  apply mul_left_cancel₀ (mul_ne_zero hx hd)
  linear_combination (c*p+d*q)*h - (c*m+d*n)*k

/-- A scaled grid match forces both coordinates when the grid is injective. -/
theorem scaled_match {F : Type*} [Field F] (z u x y r s : F)
    (h : z*(x+u*y) = r+u*s) : z*x-r = u*(s-z*y) := by
  linear_combination h

/-- Matching both scalar forms makes the two triangular maps proportional. -/
theorem both_rows {F : Type*} [Field F] (a b c d e f v : F)
    (h : d = v*a) (i : e = v*b) (j : f = v*c) :
    d*c = a*f ∧ e*c = b*f := by
  rw [h,i,j]
  constructor <;> ring

/-- A fixed first cell leaves the remaining product as a bilinear form. -/
theorem anchored_square {ι : Type*} (S : Finset ι) (A : ι → ι → ℝ)
    (r c : ι → ℝ) :
    (∑ x ∈ S, ∑ y ∈ S, r x*A x y*c y)^2 ≤
      (∑ x ∈ S, r x^2) * ∑ x ∈ S, (∑ y ∈ S, A x y*c y)^2 := by
  simpa only [mul_sum, mul_assoc] using
    sum_mul_sq_le_sq_mul_sq S r (fun x => ∑ y ∈ S, A x y*c y)

/-- A second Cauchy step brings in the complete rectangle statistic. -/
theorem row_gram {ι : Type*} (S : Finset ι) (A : ι → ι → ℝ) (c : ι → ℝ) :
    (∑ x ∈ S, (∑ y ∈ S, A x y*c y)^2) =
      ∑ y ∈ S, ∑ z ∈ S, c y*c z*(∑ x ∈ S, A x y*A x z) := by
  simp only [sq, sum_mul_sum]
  conv_rhs => simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
  ring

/-- Removing the constant from each paired factor. -/
theorem paired_product (x y : ℝ) :
    x^2*y^2 = 1+(x^2-1)+(y^2-1)+(x^2-1)*(y^2-1) := by ring

/-- Size of the exact matrix and rectangle diagonal in the ordered convention. -/
theorem main_count (K L M : ℝ) (h : K ≠ 0) :
    4*L*M*(K*(K-1))^2/K^8 = (4/K^4)*(1-1/K)^2*L*M := by
  field_simp
  ring

/-- Exponents for the fourth moment, the primitive box, and the two
possible dimensions of the short row test. -/
theorem costs :
    ((12:ℚ)-4 = 8) ∧ ((8:ℚ)-2 = 6) ∧
    ((8:ℚ)+6)/2-4 = 3 ∧
    ((6:ℚ)-8)/12 = -1/6 ∧ ((4:ℚ)+2-8)/8 = -1/4 := by norm_num

end BitstringSieve.Mixed.FixedTriangles
