import BitstringSieve.ProfileBias

/-!
See TWO_LARGE_COUNTS.md. A prime has a bounded set of roles in the
divisor sum. After Fourier separation the roles can be summed locally.
-/

open Finset
namespace BitstringSieve.TwoLargeCounts

/-- A sum of products with a function of the aggregate coordinates.
The hypothesis is the finite expansion of that function in characters. -/
theorem roles {P R F M : Type*} [Fintype P] [Fintype R] [Fintype F]
    [DecidableEq P] [AddCommMonoid M] (z : P → R → M)
    (a : P → R → ℂ) (g : M → ℂ) (c : F → ℂ) (χ : F → M → ℂ)
    (he : ∀ x, g x = ∑ t, c t * χ t x)
    (hm : ∀ t (r : P → R), χ t (∑ p, z p (r p)) = ∏ p, χ t (z p (r p))) :
    ∑ r : P → R, (∏ p, a p (r p))*g (∑ p, z p (r p)) =
    ∑ t, c t * ∏ p, ∑ i, a p i * χ t (z p i) := by
  simp_rw [he]
  conv_lhs =>
    arg 2
    ext r
    rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.prod_sum (κ := fun _ : P => R), mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [hm t r, prod_mul_distrib]
  ring

theorem local_bound {R : Type*} [Fintype R] (a b : R → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ = 1) :
    ‖∑ i, a i*b i‖ ≤ (Fintype.card R : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : R, (1:ℝ) := by
      exact sum_le_sum fun i _ => by rw [norm_mul, hb, mul_one]; exact ha i
    _ = _ := by simp

/-- The nonprime terms of the two cutoff weights and the prime
indicator itself can be compared on one and the same interval. -/
theorem difference {p d a b s t : ℝ} :
    (p-d+a)*s - (p-d+b)*t = (p-d)*(s-t) + a*s-b*t := by ring

/-- Subtract either low slice, adding back their intersection once. -/
theorem high_pair {ι : Type*} (I : Finset ι) (f g l r : ι → ℝ) :
    ∑ i ∈ I, ((1-l i)*f i)*((1-r i)*g i) =
      (∑ i ∈ I, f i*g i) - (∑ i ∈ I, (l i*f i)*g i) -
      (∑ i ∈ I, f i*(r i*g i)) + ∑ i ∈ I, (l i*f i)*(r i*g i) := by
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem exponents {a : ℝ} (ha : a ≤ 4/100) :
    a - 1/16 < 0 ∧ 2*a-1/8 < 0 ∧
    a - 1/16 - 15/8 < -15/8 ∧
    2*a - 2 < -7/4 ∧ a - 15/8 < -7/4 := by
  repeat' constructor
  all_goals linarith

end BitstringSieve.TwoLargeCounts
