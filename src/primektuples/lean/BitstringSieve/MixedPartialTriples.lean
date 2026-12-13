import BitstringSieve.MixedPrimeCosets

/-!
Finite steps for PARTIAL_TRIPLES.md. The trace bounds, geometric
stratification and rational point counts are outside Lean.
-/
open Finset
open scoped ComplexConjugate
namespace BitstringSieve.Mixed.PartialTriples

/-- The mask on a triple sums to zero even with arbitrary real occupancy weights. -/
theorem orbit_zero (s t u : ℝ) :
    (t+u-2*s)/3 + (u+s-2*t)/3 + (s+t-2*u)/3 = 0 := by ring

/-- A partial orbit has one element of membership s and two of membership 1-s. -/
theorem partial_orbit (a b c s : ℝ) :
    a*((s+(1-s)+(1-s))/3-s) + b*((s+(1-s)+(1-s))/3-(1-s)) +
    c*((s+(1-s)+(1-s))/3-(1-s)) = (1-2*s)/3*(2*a-b-c) := by ring

/-- The cycle of directions is obtained by conjugating a cyclic permutation. -/
theorem conjugate_cycle {ι κ : Type*} (f : ι ≃ κ) (z : Equiv.Perm κ)
    (hz : ∀ a, z (z (z a)) = a) (a : ι) :
    let T := fun u => f.symm (z (f u))
    T (T (T a)) = a := by
  simp [hz]

/-- Pull the projected band off the ratio and onto the trace product. -/
theorem transpose_cycle {ι : Type*} [Fintype ι] (f w : ι → ℝ)
    (T : Equiv.Perm ι) :
    (∑ i, w i*((f (T i)+f (T.symm i)-2*f i)/3)) =
      ∑ i, f i*((w (T i)+w (T.symm i)-2*w i)/3) := by
  have h (U : Equiv.Perm ι) : (∑ i, w i*f (U i)) = ∑ i, f i*w (U.symm i) := by
    conv_rhs => rw [← Equiv.sum_comp U (fun i => f i*w (U.symm i))]
    simp [mul_comm]
  simp only [← mul_div_assoc, mul_sub, mul_add, ← sum_div, sum_sub_distrib,
    sum_add_distrib, h T, h T.symm, Equiv.symm_symm]
  simp only [mul_left_comm _ (2 : ℝ), mul_comm (w _) (f _)]
  ring

/-- Subtracting the direction mean gives the unnormalized covariance. -/
theorem remove_mean {ι : Type*} (I : Finset ι) (f w : ι → ℝ)
    (m a : ℝ) (hm : ∑ i ∈ I, f i = I.card*m) :
    (∑ i ∈ I, w i*f i) =
      (∑ i ∈ I, (w i-a)*(f i-m)) + m*∑ i ∈ I, w i := by
  rw [PrimeCosets.center I w f a m hm]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

/-- Product collisions have the same weighted energy as equal ratios.
The weights on the two lists can be different. -/
theorem ratio_product {G ι κ : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (I : Finset ι) (J : Finset κ) (x : ι → G) (y : κ → G) (u : ι → ℝ) (v : κ → ℝ) :
    (∑ g : G, (∑ z ∈ (I ×ˢ J).filter (fun z => x z.1 / y z.2 = g), u z.1*v z.2)^2) =
     ∑ g : G, (∑ z ∈ (I ×ˢ J).filter (fun z => x z.1 * y z.2 = g), u z.1*v z.2)^2 := by
  have he (f : ι × κ → G) := CubicLines.matching (I ×ˢ J) (I ×ˢ J) (univ : Finset G)
    f f (fun z => u z.1*v z.2) (fun z => u z.1*v z.2) (fun _ _ => mem_univ _)
  simp only [sq]
  rw [← he (fun z => x z.1 / y z.2), ← he (fun z => x z.1 * y z.2)]
  simp only [sum_product, div_eq_div_iff_mul_eq_mul]
  refine sum_congr rfl fun i hi => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => sum_congr rfl fun b hb => ?_
  split <;> ring

/-- The squared norm of weighted product counts, given a divisor bound
on unweighted product fibres. -/
theorem fibre_norm {ι G : Type*} [DecidableEq G] [Fintype G]
    (I : Finset ι) (f : ι → G) (u : ι → ℝ) (M : ℝ)
    (h : ∀ g, ((I.filter (fun i => f i = g)).card : ℝ) ≤ M) :
    (∑ g, (∑ i ∈ I.filter (fun i => f i = g), u i)^2) ≤ M*∑ i ∈ I, u i^2 := by
  calc
    _ ≤ ∑ g, M*∑ i ∈ I.filter (fun i => f i = g), u i^2 := by
      refine sum_le_sum fun g hg => ?_
      have hc := sum_mul_sq_le_sq_mul_sq (I.filter fun i => f i = g) (fun _ => (1:ℝ)) u
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
      exact hc.trans (mul_le_mul_of_nonneg_right (h g) (sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := by
      simp only [← mul_sum, sum_filter]
      rw [sum_comm]
      simp

/-- Parseval for an orthogonal matrix of complex phases in counting measure. -/
theorem phase_square {ι κ : Type*} [DecidableEq ι] (I : Finset ι) (J : Finset κ)
    (a : ι → ℂ) (z : κ → ι → ℂ) (N : ℂ)
    (ho : ∀ i ∈ I, ∀ j ∈ I, (∑ t ∈ J, z t i*conj (z t j)) = if i = j then N else 0) :
    (∑ t ∈ J, (∑ i ∈ I, a i*z t i)*conj (∑ i ∈ I, a i*z t i)) =
      N*∑ i ∈ I, a i*conj (a i) := by
  simp only [map_sum, map_mul, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, sum_eq_single_of_mem i hi]
  · simp only [mul_mul_mul_comm (a i) _ (conj (a i)) _, ← mul_sum, ho i hi i hi, if_true]
    ring
  · intro j hj hji
    simp only [mul_mul_mul_comm (a i) _ (conj (a j)) _, ← mul_sum,
      ho i hi j hj, if_neg (Ne.symm hji), mul_zero]

/-- A nonzero hyperplane level runs over all nonzero levels under dilation. -/
theorem levels {F : Type*} [CommGroup F] [Fintype F] (c : F) (f : F → ℝ) :
    (∑ a, f (c/a)) = ∑ b, f b := by
  let e : Equiv.Perm F :=
    { toFun := fun a => c/a
      invFun := fun a => c/a
      left_inv := fun a => by simp
      right_inv := fun a => by simp }
  exact Equiv.sum_comp e f

/-- The row scaling used in the six private Fourier factors. -/
theorem row_scaling {F : Type*} [Field F] (r u x l y : F) (hr : r ≠ 0) :
    u/r * (r*x+r*l*y) = u*(x+l*y) := by
  field_simp
  ring

/-- The determinant of two cells with the first on a fixed primitive ray. -/
theorem ray_det (a b j x y : ℤ) :
    (j*a)*y-x*(j*b) = j*(a*y-x*b) := by ring

/-- Cost of two endpoints among all the indices on a ray. -/
theorem ray_square {ι : Type*} (I : Finset ι) (w : ι → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, |w i*w j|) ≤ I.card*∑ i ∈ I, w i^2 := by
  have h := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => |w i|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
  simp only [abs_mul, ← mul_sum, ← sum_mul, ← sq]
  exact h

/-- Exponents for the noncentral section, line counts and ray averages. -/
theorem exponents :
    (5:ℚ)+6-5/2 = 17/2 ∧
    (17:ℚ)/2-4 < 5 ∧
    (1:ℚ)/12*2/3 = 1/18 ∧
    (1:ℚ)/6*1/3 = 1/18 ∧
    (2:ℚ)/3*(3+1/18) = 2+1/27 ∧
    (35:ℚ)/9+4-8 = -1/9 ∧
    (5:ℚ)/2*(1+1/6) < 3 ∧
    (5:ℚ)/2*(1+1/12) < 3 ∧
    (3:ℚ)/6 ≤ 1 ∧ (3:ℚ)/12 ≤ 1 := by norm_num

end BitstringSieve.Mixed.PartialTriples
