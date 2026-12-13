import BitstringSieve.MixedDirectionLags

/-!
Finite steps for LARGE_HEIGHT.md. The estimates for characters, trace
products and averages over the arithmetic family are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.LargeHeight

/-- After Cauchy in the denominator the two numerator copies give three
translates of a single function. -/
theorem three_factors {G : Type*} [CommGroup G] (f : G → ℝ)
    (a b n x y : G) :
    let h := fun g => f (a*g) * f (b*g)
    (f (a/n*x) * f (a/n*y) * f (a/n*(x*y))) *
        (f (b/n*x) * f (b/n*y) * f (b/n*(x*y))) =
      h (x/n) * h (y/n) * h (n*(x/n)*(y/n)) := by
  dsimp only
  have e (a x : G) : a/n*x = a*(x/n) := by simp only [div_eq_mul_inv]; ac_rfl
  have e' : n*(x/n)*(y/n) = x*y/n := by
    simp only [div_eq_mul_inv, mul_left_comm n x, mul_inv_cancel_left, mul_assoc]
  rw [e', e, e, e, e, e, e]
  ring

/-- Group the four corners into a correlation of the multiplicative derivative. -/
theorem derivative {G : Type*} [CommGroup G] (f : G → ℝ) (g x y : G) :
    let h := fun a => f a * f (x*a)
    f g * f (g*x) * f (g*y) * f (g*x*y) = h g * h (g*y) := by
  dsimp only
  rw [mul_comm x g, ← mul_assoc x g y, mul_comm x g]
  ring

/-- The nonprincipal cubic Fourier sum is controlled by a square sum. -/
theorem cubic_bound {ι : Type*} (I : Finset ι) (a b : ι → ℝ) (D : ℝ)
    (ha : ∀ i ∈ I, |a i| ≤ 1) (hb : ∀ i ∈ I, |b i| ≤ D) :
    |∑ i ∈ I, (a i)^3 * b i| ≤ D * ∑ i ∈ I, (a i)^2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul, abs_pow, show (3:ℕ) = 2+1 by decide, pow_succ, sq_abs,
    mul_assoc, mul_comm D]
  have h := mul_le_mul (ha i hi) (hb i hi) (abs_nonneg _) zero_le_one
  rw [one_mul] at h
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- The two short quotient variables in the fourth trace. -/
theorem corners {G : Type*} [CommGroup G] (a b u v w z : G) :
    let base := a*(w/u)
    let x := u/v
    let y := z/w
    base*x = a*(w/v) ∧ base*y = a*(z/u) ∧
    base*x*y = a*(z/v) ∧ (b*(w/u))/base = b/a := by
  dsimp only
  have h (s : G) : w/s * (z/w) = z/s := by
    rw [mul_comm, div_mul_div_cancel]
  exact ⟨by rw [mul_assoc, div_mul_div_cancel], by rw [mul_assoc, h],
    by rw [mul_assoc a (w/u), div_mul_div_cancel, mul_assoc, h],
    by rw [mul_div_mul_right_eq_div]⟩

/-- Four entries of the matrix give a square of row inner products. -/
theorem four_entries {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (M : ι → κ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, (∑ s ∈ J, M i s*M j s)^2) =
      ∑ i ∈ I, ∑ j ∈ I, ∑ s ∈ J, ∑ t ∈ J, M i s*M j s*M i t*M j t := by
  simp only [sq, sum_mul, mul_sum, mul_assoc, mul_comm, mul_left_comm]

/-- Cauchy on the ordered pairs of rows. -/
theorem row_square {ι : Type*} (I : Finset ι) (u : ι → ℝ) (R : ι → ι → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, u i*u j*R i j)^2 ≤
      (∑ i ∈ I, (u i)^2)^2 * ∑ i ∈ I, ∑ j ∈ I, (R i j)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (I ×ˢ I)
      (fun p => u p.1*u p.2) (fun p => R p.1 p.2)
  simp only [sum_product, mul_pow, ← mul_sum, ← sum_mul] at h
  simpa only [sq] using h

/-- The bilinear operator bound in terms of the fourth trace. -/
theorem fourth_trace {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (u : ι → ℝ) (v : κ → ℝ) (M : ι → κ → ℝ) :
    (∑ i ∈ I, u i*∑ j ∈ J, M i j*v j)^4 ≤
      ((∑ i ∈ I, (u i)^2)^2 * ∑ i ∈ I, ∑ j ∈ I, (∑ s ∈ J, M i s*M j s)^2) *
         (∑ j ∈ J, (v j)^2)^2 := by
  have h := DirectionCycles.gram I J M v u
  have e := pow_le_pow_left₀ (sq_nonneg _) h 2
  rw [← pow_mul, mul_pow] at e
  exact e.trans (mul_le_mul_of_nonneg_right
    (row_square I u (fun i j => ∑ s ∈ J, M i s*M j s)) (sq_nonneg _))

/-- The same random coefficient at two independent samples gives a square. -/
theorem two_samples {ι : Type*} (I : Finset ι) (w u : ι → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, w i*w j*|u i*u j|) =
        (∑ i ∈ I, w i*|u i|)^2 := by
  simp only [sq, sum_mul, mul_sum, abs_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- Truncating a scalar fibre controls its square by its absolute mass. -/
theorem truncation {ι : Type*} (I : Finset ι) (u : ι → ℝ)
    (d : ℝ) (hd : 0 ≤ d) :
    (∑ i ∈ I, (if |u i| ≤ d then u i else 0)^2) ≤ d * ∑ i ∈ I, |u i| := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · next hi =>
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg hd (abs_nonneg _)

/-- Probability mass of a large scalar fibre. -/
theorem large_mass {ι : Type*} (I : Finset ι) (w u : ι → ℝ) (d : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    d * (∑ i ∈ I, if d < |u i| then w i else 0) ≤ ∑ i ∈ I, w i*|u i| := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  split
  · next h =>
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h.le (hw i hi)
  · rw [mul_zero]
    exact mul_nonneg (hw i hi) (abs_nonneg _)

/-- The exponents in the fourth trace and in the balanced cutoff. -/
theorem exponents :
    (3:ℚ)/4 - 2/2 = -1/4 ∧ (-1:ℚ)/4/4 = -1/16 ∧
    1-(3:ℚ)/8 = 5/8 ∧ 1/4 + 3/8 + (3:ℚ)/8 = 1 ∧
    -(1:ℚ)/16 + 5/4*(1/36) = -1/36 ∧ -(1:ℚ)/16 + 5/4*(1/20) = 0 := by
  norm_num

end BitstringSieve.Mixed.LargeHeight
