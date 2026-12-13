import BitstringSieve.MixedSharedCells

/-!
Finite steps for LARGE_DETERMINANTS.md. The moment input, analytic bounds
for determinant bands and their asymptotic consequences are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.LargeDeterminants

/-- Effect of replacing one endpoint by the representative of its box. -/
theorem move_endpoint (x y X Y r s : ℝ) :
    (x*s-y*r) - (X*s-Y*r) = (x-X)*s-(y-Y)*r := by ring

/-- Keep the same denominator in both factors of the signed sum. -/
theorem signed_moment {ι κ : Type*} (I : Finset ι) (D : Finset κ)
    (M : ι → ι → ℝ) (Z : κ → ι → ℝ) :
    (∑ d ∈ D, ∑ i ∈ I, ∑ j ∈ I, M i j*(Z d i*Z d j)) =
      ∑ i ∈ I, ∑ j ∈ I, M i j*(∑ d ∈ D, Z d i*Z d j) := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_sum]

/-- Pairing a single eigenvector with the determinant mask. -/
theorem eigen_term {ι : Type*} (I : Finset ι)
    (M : ι → ι → ℝ) (v : ι → ℝ) (a : ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, M i j*(a*v i*v j)) =
      a * ∑ i ∈ I, v i*(∑ j ∈ I, M i j*v j) := by
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- Frobenius control for the error in replacing a sharp band mask. -/
theorem mask_error {ι : Type*} (I : Finset ι) (M A G : ι → ι → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, (M i j-A i j)*G i j)^2 ≤
      (∑ i ∈ I, ∑ j ∈ I, (M i j-A i j)^2)*(∑ i ∈ I, ∑ j ∈ I, G i j^2) := by
  simpa only [sum_product] using sum_mul_sq_le_sq_mul_sq (I ×ˢ I)
    (fun z => M z.1 z.2 - A z.1 z.2) (fun z => G z.1 z.2)

/-- A bound for the squared norm of the omitted eigenvalues if each
one is at most the energy divided by the retained count. -/
theorem tail_energy {ι : Type*} (I : Finset ι) (g : ι → ℝ) (r E : ℝ)
    (hp : ∀ i ∈ I, 0 ≤ g i) (hmax : ∀ i ∈ I, r*g i ≤ E)
    (hE : ∑ i ∈ I, g i ≤ E) :
    r*(∑ i ∈ I, g i^2) ≤ E^2 := by
  have he : 0 ≤ E := (sum_nonneg hp).trans hE
  calc
    _ ≤ E * ∑ i ∈ I, g i := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hmax i hi) (hp i hi)
    _ ≤ E^2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hE he

/-- Two independent determinant equations have one common solution. -/
theorem independent_count {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (x y r s a : F) (h : x*s-y*r ≠ 0) :
    (∑ z : F × F, (if -y*z.1+x*z.2 = a then (1:ℝ) else 0)*
      (if -s*z.1+r*z.2 = a then (1:ℝ) else 0)) = 1 := by
  have hd : -y*r-x*(-s) ≠ 0 := by
    rw [show -y*r-x*(-s) = x*s-y*r by ring]
    exact h
  have hh := SharedCells.pair_mean (-y) x (-s) r hd
    (fun t => if t = a then (1:ℝ) else 0) (fun t => if t = a then (1:ℝ) else 0)
  simpa using hh

/-- On one projective line only equal rows can have a common hit
for a specified nonzero determinant. -/
theorem parallel_hit {F : Type*} [Field F] (x y r s u v a : F)
    (ha : a ≠ 0) (h : x*s-y*r = 0)
    (h₁ : x*v-y*u = a) (h₂ : r*v-s*u = a) : x = r ∧ y = s := by
  constructor
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (x-r)*a = 0 by
      linear_combination r*h₁ - x*h₂ - u*h)).resolve_right ha
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (y-s)*a = 0 by
      linear_combination s*h₁ - y*h₂ - v*h)).resolve_right ha

/-- With zero total weight, the Gram matrix q Id + J minus the
projective-line blocks costs at most q times the squared norm. -/
theorem centered_gram {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) (S : Finset κ) (l : ι → κ) (x : ι → ℝ) (q : ℝ)
    (hl : ∀ i ∈ I, l i ∈ S) (hx : ∑ i ∈ I, x i = 0) :
    (∑ i ∈ I, ∑ j ∈ I, ((if j = i then q else 0) + 1 -
         (if l i = l j then 1 else 0))*(x i*x j)) ≤ q * ∑ i ∈ I, x i^2 := by
  have hpos : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, if l i = l j then x i*x j else 0 := by
    rw [← ProductMatrices.slice_square I S l x hl]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hid : (∑ i ∈ I, ∑ j ∈ I, if j = i then q*(x i*x j) else 0)
      = q*∑ i ∈ I, x i^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by simp [hi, sq]
  simp only [sub_mul, add_mul, ite_mul, zero_mul, one_mul, sum_sub_distrib,
    sum_add_distrib, hid]
  rw [← sum_mul_sum, hx]
  linarith

/-- The probability for one nonzero determinant in the full plane
with both zero vectors removed. -/
theorem constant_part (q : ℝ) (hq : 1 < q) :
    (q^2-1)*(q/(q^2-1)) = q := by
  have : q^2-1 ≠ 0 := by nlinarith
  field_simp

theorem exponents :
    (4:ℚ) - 3/2 - 3/4*(7/2) = -1/8 ∧
    (4:ℚ) - 3/2 - 3/4*(10/3) = 0 ∧
    (4:ℚ) - 3/8 - 3/4*(29/6) = 0 ∧
    (2:ℚ)*2/3 - 3/2 = -1/6 ∧
    (1:ℚ)/2 - (3/2)/3 = 0 := by norm_num

end BitstringSieve.Mixed.LargeDeterminants
