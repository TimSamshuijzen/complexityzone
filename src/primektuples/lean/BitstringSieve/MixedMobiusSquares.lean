import BitstringSieve.MixedCommonHeights
import Mathlib.NumberTheory.ArithmeticFunction

/-!
Finite steps for MOBIUS_SQUARES.md. The analytic input on projections,
multiplicative energy of progressions and asymptotic bounds is external.
-/
open Finset ArithmeticFunction
namespace BitstringSieve.Mixed.MobiusSquares

/-- Each ordered numerator and denominator contributes once precisely
when their gcd is one. This includes the diagonal. -/
theorem gcd_coefficient (m n : ℕ) :
    (∑ d ∈ (Nat.gcd m n).divisors, (μ d : ℤ)) =
      if Nat.Coprime m n then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]

/-- Exchange the divisor sum and the weighted pairs on an arbitrary region. -/
theorem primitive_mask (I : Finset (ℕ × ℕ)) (D : Finset ℕ) (w : ℕ × ℕ → ℝ)
    (h : ∀ z ∈ I, (Nat.gcd z.1 z.2).divisors ⊆ D) :
    (∑ d ∈ D, (μ d : ℝ) *
      ∑ z ∈ I, if d ∈ (Nat.gcd z.1 z.2).divisors then w z else 0) =
      ∑ z ∈ I, if Nat.Coprime z.1 z.2 then w z else 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  simp only [mul_ite, mul_zero, ← sum_filter]
  have hf : D.filter (fun d => d ∈ (Nat.gcd z.1 z.2).divisors) =
      (Nat.gcd z.1 z.2).divisors := by
    ext d
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hd => h z hz hd)
  rw [hf, ← sum_mul, ← Int.cast_sum, gcd_coefficient]
  split <;> simp

/-- The diagonal of the difference of the two squares cancels point by point. -/
theorem diagonal (m : ℕ) (hm : 1 < m) :
    (∑ d ∈ (Nat.gcd m m).divisors, (μ d : ℤ)) = 0 := by
  rw [gcd_coefficient, if_neg]
  simp [Nat.Coprime, Nat.ne_of_gt hm]

/-- Quadratic modulation at level d restores the same phase on each lift. -/
theorem phase_lift {R : Type*} [CommRing R] (d m n : R) :
    d^2 * (m^2-n^2) = (d*m)^2-(d*n)^2 := by ring

/-- Orthogonal characters reduce the mean square to difference fibres. -/
theorem orthogonal_square {ι κ δ : Type*} [DecidableEq δ]
    (I : Finset ι) (D : Finset δ) (T : Finset κ)
    (w : ι → ℝ) (f : ι → δ) (z : κ → δ → ℝ) (N : ℝ)
    (hf : ∀ i ∈ I, f i ∈ D)
    (hz : ∀ a ∈ D, ∀ b ∈ D, (∑ t ∈ T, z t a * z t b) = if a = b then N else 0) :
    (∑ t ∈ T, (∑ i ∈ I, w i*z t (f i))^2) =
      N * ∑ a ∈ D, (∑ i ∈ I.filter (fun i => f i = a), w i)^2 := by
  simp only [sq]
  rw [← CubicLines.matching I I D f f w w hf, mul_sum]
  conv_lhs => simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  simp_rw [mul_mul_mul_comm (w i) _ (w j) _, ← mul_sum]
  rw [hz _ (hf i hi) _ (hf j hj)]
  split <;> ring

/-- Turning a ratio of two shifted reciprocal values into a symmetric
congruence, using the negative of the second shifted argument. -/
theorem shifted_product {F : Type*} [Field F] (x y r a : F)
    (h : (x+r)*y = a*x*(y+r)) :
    (a-1)*x*(-y-r) = r*(x+(-y-r))+r^2 := by
  linear_combination h

/-- After lifting the congruence, a nonzero product admits a divisor count. -/
theorem divisor_product (x y q b c : ℤ) (h : q*x*y+b*(x+y) = c) :
    (q*x+b)*(q*y+b) = q*c+b^2 := by
  rw [← h]
  ring

/-- Interpolate a bound linear in the geometric mean of the set sizes
with a variance bound proportional to its square root. -/
theorem interpolate (t u v s : ℝ) (hu : 0 ≤ u) (hs : 0 ≤ s)
    (h₁ : t ≤ u*s) (h₂ : t^2 ≤ v*s) :
    t^3 ≤ u*v*s^2 := by
  calc
    t^3 = t * t^2 := by ring
    _ ≤ u*s*(v*s) := mul_le_mul h₁ h₂ (sq_nonneg _) (mul_nonneg hu hs)
    _ = _ := by ring

/-- Interpolating a height-restricted first moment with the third. -/
theorem local_square {ι : Type*} (I : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ I, 0 ≤ c i) :
    (∑ i ∈ I, c i^2)^2 ≤ (∑ i ∈ I, c i)*(∑ i ∈ I, c i^3) := by
  have h := sum_mul_sq_le_sq_mul_sq I (fun i => Real.sqrt (c i))
    (fun i => Real.sqrt (c i)*c i)
  have he : ∀ i ∈ I, Real.sqrt (c i)^2 = c i := fun i hi => Real.sq_sqrt (hc i hi)
  simp only [← mul_assoc, ← sq, mul_pow] at h
  have h₁ : (∑ i ∈ I, Real.sqrt (c i)^2*c i) = ∑ i ∈ I, c i^2 :=
    sum_congr rfl fun i hi => by rw [he i hi, sq]
  have h₂ : (∑ i ∈ I, Real.sqrt (c i)^2) = ∑ i ∈ I, c i := sum_congr rfl he
  have h₃ : (∑ i ∈ I, Real.sqrt (c i)^2*c i^2) = ∑ i ∈ I, c i^3 :=
    sum_congr rfl fun i hi => by rw [he i hi]; ring
  rwa [h₁, h₂, h₃] at h

theorem exponents :
    -(8:ℚ)+2/3*(17/6)+(7/2+11)/3 = -23/18 ∧
    -(23:ℚ)/18+5/4 = -1/36 ∧
    -(8:ℚ)+2/3*(17/6)+(4+11)/3 = -10/9 ∧
    -(4:ℚ)+17/18+8/3 = -7/18 ∧
    (-(19:ℚ)/9-7/3)/2 = -20/9 ∧
    (2:ℚ)-20/9 = -2/9 := by norm_num

end BitstringSieve.Mixed.MobiusSquares
