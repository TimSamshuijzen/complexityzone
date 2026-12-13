import BitstringSieve.MixedFourfoldRelations

/-!
Finite steps for ORBIT_NORMS.md. Lattice counting, the input estimates
for averaged masses and the analytic bounds are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.OrbitNorms

/-- If the two neighbors are both absent or both present, this
coefficient selects the distinguished score with its required sign. -/
theorem occupancy (h k : ℝ) : (1-h)*(1-k)-h*k = 1-h-k := by ring

/-- The two neighboring cross-products have a prescribed cubic ratio.
Absorb the sign into the first product. -/
theorem cubic {F : Type*} [Field F] {z a b : F} (hz : z^3 = 1)
    (hne : z ≠ 1) (ha : a = z*b) : a^2+a*b+b^2 = 0 := by
  have h : (z-1)*(z^2+z+1) = 0 := by
    calc
      _ = z^3-1 := by ring
      _ = 0 := sub_eq_zero.mpr hz
  have hz' := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  rw [ha]
  calc
    _ = (z^2+z+1)*b^2 := by ring
    _ = 0 := by rw [hz', zero_mul]

/-- The two integer scales factor out quadratically. -/
theorem scales (x y r s t u e : ℤ) :
    (x*s*(y*t))^2 + e*(x*s*(y*t))*(x*r*(y*u)) + (x*r*(y*u))^2 =
    (x*y)^2*((s*t)^2 + e*(s*t)*(r*u) + (r*u)^2) := by ring

/-- The square controls the absolute value of either coordinate. -/
theorem norm_bounds (a b : ℝ) :
    (a^2+b^2)/2 ≤ a^2+a*b+b^2 ∧ a^2+a*b+b^2 ≤ 3*(a^2+b^2)/2 := by
  constructor <;> nlinarith [sq_nonneg (a+b), sq_nonneg (a-b)]

/-- Bound the squared mass in one fiber by its size and its energy. -/
theorem fiber {ι : Type*} (I : Finset ι) (w : ι → ℝ) :
    (∑ i ∈ I, |w i|)^2 ≤ (I.card : ℝ) * ∑ i ∈ I, w i^2 := by
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs]
    using sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => |w i|)

/-- A rank block is controlled by a preceding block with no smaller
entries. The inequality is stated without division. -/
theorem ranks {ι : Type*} (I J : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (h : ∀ i ∈ I, ∀ j ∈ J, a i ≤ a j) :
    (J.card : ℝ)^2 * (∑ i ∈ I, a i^2) ≤ (I.card : ℝ) * (∑ j ∈ J, a j)^2 := by
  rw [mul_sum]
  calc
    _ ≤ ∑ _i ∈ I, (∑ j ∈ J, a j)^2 := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_pow]
      have h' : (J.card : ℝ)*a i ≤ ∑ j ∈ J, a j := by
        simpa only [sum_const, nsmul_eq_mul] using
          (sum_le_sum (s := J) (f := fun _ => a i) (g := a) (h i hi))
      exact pow_le_pow_left₀ (mul_nonneg (by positivity) (ha i hi)) h' 2
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Subtracting a symmetric neighborhood from the square. -/
theorem far_square {ι : Type*} (I : Finset ι) (w : ι → ℝ) (r : ι → ι → ℝ) :
    (∑ i ∈ I, w i)^2 - (∑ i ∈ I, ∑ j ∈ I, (1-r i j) * (w i*w j)) =
      ∑ i ∈ I, ∑ j ∈ I, r i j * (w i*w j) := by
  simp only [sq, sum_mul_sum, sub_mul, one_mul, sum_sub_distrib]
  ring

/-- Distinguish the two types of scores before pairing. -/
theorem balance (a b c d : ℝ) : (a-b)*(c-d) = a*c+b*d-(a*d+b*c) := by ring

theorem exponents (u : ℚ) :
    2*(-31/12+u)+(4-2*u) = -7/6 ∧
    2*(-277/72+(11+u)/6+2*u/3)+(4-2*u) = -1/36-u/3 ∧
    2*(-122/21+3*(11+u)/7)+5*(4-2*u)/7 = 2/3-4*u/7 ∧
    (3829:ℚ)/2640 - 129/80 = -107/660 ∧
    (2:ℚ)/3 - 4*(3829/2640)/7 = -107/660 ∧
    (-107:ℚ)/660+3/20 = -2/165 ∧
    (-5:ℚ)/21+9/14*(10/27) = 0 := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  norm_num

end BitstringSieve.Mixed.OrbitNorms
