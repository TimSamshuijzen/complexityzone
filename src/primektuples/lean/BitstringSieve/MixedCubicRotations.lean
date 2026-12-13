import BitstringSieve.MixedSlopeSquares

/-!
Finite algebra for CUBIC_ROTATIONS.md. The arithmetic moment bounds,
projection estimates and their asymptotic consequences are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.CubicRotations

/-- Pair the three masses with the centered occupancy of their orbit. -/
theorem orbit (a b c x y z : ℝ) :
    a*((x+y+z)/3-x) + b*((x+y+z)/3-y) + c*((x+y+z)/3-z) =
    -((a-b)*(x-y)+(b-c)*(y-z)+(c-a)*(z-x))/3 := by ring

/-- The selected member when the other two have the opposite occupancy. -/
theorem odd_member (a b c s : ℝ) :
    a*((s+2*(1-s))/3-s) + (b+c)*((s+2*(1-s))/3-(1-s)) =
      (1-2*s)*(2*a-b-c)/3 := by ring

/-- Degree bounds and Cauchy over a finite bipartite graph. -/
theorem edges {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (w : ι → κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) (d e : ℝ)
    (hw : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ w i j)
    (hr : ∀ i ∈ I, (∑ j ∈ J, w i j) ≤ d)
    (hc : ∀ j ∈ J, (∑ i ∈ I, w i j) ≤ e) :
    (∑ i ∈ I, ∑ j ∈ J, w i j * (u i * v j))^2 ≤
      (d * ∑ i ∈ I, u i ^ 2) * (e * ∑ j ∈ J, v j ^ 2) := by
  have h := DirectionLags.weighted (I ×ˢ J) (fun p => w p.1 p.2)
    (fun p => u p.1) (fun p => v p.2)
    (fun p hp => hw p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2)
  simp only [sum_product] at h
  have h1 : (∑ i ∈ I, ∑ j ∈ J, w i j * u i^2) ≤ d * ∑ i ∈ I, u i^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  have h2 : (∑ i ∈ I, ∑ j ∈ J, w i j * v j^2) ≤ e * ∑ j ∈ J, v j^2 := by
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun j hj => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hc j hj) (sq_nonneg _)
  exact h.trans (mul_le_mul h1 h2
    (sum_nonneg fun i hi => sum_nonneg fun j hj => mul_nonneg (hw i hi j hj) (sq_nonneg _))
    (le_trans (sum_nonneg fun i hi => sum_nonneg fun j hj =>
      mul_nonneg (hw i hi j hj) (sq_nonneg _)) h1))

/-- The large-degree vertex count comes from the same direction. -/
theorem tail_card {ι : Type*} (I : Finset ι) (f : ι → ℝ) (m d : ℝ)
    (hd : 0 ≤ d) (hf : ∀ i ∈ I, m + d ≤ f i) :
    (I.card : ℝ) * d^2 ≤ ∑ i ∈ I, (f i - m)^2 := by
  calc
    _ = ∑ _i ∈ I, d^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i hi => pow_le_pow_left₀ hd
      (by linarith [hf i hi] : d ≤ f i - m) 2

/-- If x and y are upper bounds for the same nonnegative term, their
weighted geometric mean is another bound, with powers cleared. -/
theorem combine {u x y : ℝ} (n : ℕ) (hu : 0 ≤ u) (hx : u ≤ x) (hy : u ≤ y) :
    u^(n+1) ≤ x^n*y := by
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ hu hx n) hy hu (pow_nonneg (hu.trans hx) _)

/-- The finite variance of a sum of indicator weights when the first two
inclusion probabilities are fixed. -/
theorem centered_square {ι : Type*} (I : Finset ι) (u : ι → ℝ) (m : ℝ)
    (h : ∑ i ∈ I, u i = (I.card : ℝ)*m) :
    ∑ i ∈ I, (u i - m)^2 = (∑ i ∈ I, u i^2) - (I.card : ℝ)*m^2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h,
    sum_const, nsmul_eq_mul]
  ring

/-- Interpolation between a degree estimate and the product of the
sizes of both vertex sets. The mixed case uses the maximum degree. -/
theorem interpolation (x y v m : ℚ) :
    (6*((-55:ℚ)/9+v/3+(x+y)/6) + (-4+v-x-y))/7 =
      -122/21+3*v/7 ∧
    (-385:ℚ)/72+v/6+(2+m)/2+(3+m)/6 = -277/72+v/6+2*m/3 := by
  constructor <;> ring

theorem exponents :
    (-8:ℚ) + 17/9 = -55/9 ∧
    (-8:ℚ) + 17/18 + 41/24 = -385/72 ∧
    (-122:ℚ)/21 + (3/7)*(10+7/4*2) = -1/42 ∧
    (-122:ℚ)/21 + (3/7)*(10+7/4*(128/63)) = 0 ∧
    (-122:ℚ)/21 + (3/7)*(9+4*(41/36)) = 0 ∧
    (-122:ℚ)/21 + (3/7)*(10+7/4*(976/315)) = 4/5 ∧
    (-277:ℚ)/72 + (10+7/4*(976/315))/6 + 2*(976/315)/3 = 4/5 - 17/1512 ∧
    2*(4:ℚ)/5 - 976/315 = -472/315 ∧
    (-122:ℚ)/21 + (3/7)*(10+7/4*(101/50)) = -37/4200 ∧
    (37:ℚ)/4200 > 1/144 := by norm_num

end BitstringSieve.Mixed.CubicRotations
