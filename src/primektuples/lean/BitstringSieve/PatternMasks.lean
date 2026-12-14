import BitstringSieve.Main

/-!
See PATTERN_MASKS.md. Each translate of H gets its own random
binary vector. Its entry probabilities may be changed jointly
without changing any proper marginal. This is a finite model
for a limitation of distribution estimates, not a prime model
axiom or an alternative definition of primality.
-/
open Finset
namespace BitstringSieve.PatternMasks
noncomputable section

/-- Probability of one specified word with a zeros and b ones. -/
def mass (r t : ℝ) (a b : ℕ) :=
  r ^ b * ((1-r)^a + (t-1)*(-r)^a)

variable {r t : ℝ}

theorem all_ones (r t : ℝ) (b : ℕ) : mass r t 0 b = r^b*t := by
  simp [mass]

theorem mass_nonneg (hr : 0 ≤ r) (hr' : r ≤ 1-r) (ht : 0 ≤ t)
    (hb : |t-1| * r ≤ 1-r) (a b : ℕ) : 0 ≤ mass r t a b := by
  cases a with
  | zero => rw [all_ones]; positivity
  | succ a =>
    apply mul_nonneg (pow_nonneg hr _)
    have h : |(t-1)*(-r)^(a+1)| ≤ (1-r)^(a+1) := by
      rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hr, pow_succ, pow_succ,
        mul_comm (r ^ a), ← mul_assoc, mul_comm ((1-r)^a)]
      exact mul_le_mul hb (pow_le_pow_left₀ hr hr' _) (pow_nonneg hr _) (hr.trans hr')
    linarith [(abs_le.mp h).1]

/-- Sum over the zero set among the unrestricted coordinates. -/
theorem subsets {ι : Type*} [DecidableEq ι] (S : Finset ι) (r y : ℝ) (b : ℕ) :
    (∑ U ∈ S.powerset, r^(b+(S.card-U.card))*y^U.card) = r^b*(y+r)^S.card := by
  have he : (∏ _i ∈ S, (y+r)) = (y+r)^S.card := prod_const _
  rw [← he, prod_add, mul_sum]
  refine sum_congr rfl fun U hU => ?_
  rw [prod_const, prod_const, card_sdiff (mem_powerset.mp hU), pow_add]
  ring

/-- Fix b coordinates at one. Summing over any nonempty set
of remaining coordinates removes the dependence on t. -/
theorem marginal {ι : Type*} (S : Finset ι) (hs : S.Nonempty) (r t : ℝ) (b : ℕ) :
    (∑ U ∈ S.powerset, mass r t U.card (b+(S.card-U.card))) = r^b := by
  classical
  unfold mass
  simp_rw [mul_add, mul_left_comm _ (t-1)]
  rw [sum_add_distrib, ← mul_sum, subsets, subsets, sub_add_cancel,
    neg_add_cancel, zero_pow (card_pos.mpr hs).ne']
  simp

theorem normalized {ι : Type*} (S : Finset ι) (hs : S.Nonempty) (r t : ℝ) :
    (∑ U ∈ S.powerset, mass r t U.card (S.card-U.card)) = 1 := by
  simpa using marginal S hs r t 0

/-- Product of the local inclusion probabilities across
independent masks. Only fully occupied translates see t. -/
theorem joint {ι : Type*} (I : Finset ι) (b : ι → ℕ) (k : ℕ) (r t : ℝ) :
    (∏ i ∈ I, r^(b i) * (if b i = k then t else 1)) =
      r^(∑ i ∈ I, b i) * t^(I.filter fun i => b i = k).card := by
  rw [prod_mul_distrib, ← prod_pow_eq_pow_sum, ← prod_filter, prod_const]

end
end BitstringSieve.PatternMasks
