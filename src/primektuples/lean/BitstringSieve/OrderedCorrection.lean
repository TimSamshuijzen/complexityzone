import BitstringSieve.ThreePrimeRegion

/-!
See ORDERED_CORRECTION.md. A local inverse for the truncated divisor
sum, and the exponent and ordering facts used to remove overlaps.
-/
open Nat Finset ArithmeticFunction
namespace BitstringSieve.OrderedCorrection
noncomputable section

/-- Exponents of t, q, and the prime a dividing the upper member. -/
def eligible (x y u : ℝ) : Prop :=
  x + 1/1000 ≤ y ∧ y ≤ 39/100 ∧ y + 1/1000 ≤ u ∧
  2*u+x ≤ 997/1000 ∧ 2*u+y+4*x ≤ 1996/1000 ∧ u+y+5*x ≤ 1997/1000

theorem smaller {x y u z : ℝ} (h : eligible x y u) (hz : z ≤ x) :
    eligible z y u := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  unfold eligible
  repeat' constructor
  all_goals linarith

theorem sizes {x y u : ℝ} (h : eligible x y u) (hl : 499/1000 ≤ x+y) :
    1/10 < x ∧ x < 285/1000 ∧ 1/4 ≤ y ∧ x+y ≤ 5978/10000 ∧
    x+y+u < 999/1000 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  repeat' constructor
  all_goals linarith

theorem inputs {x y u d ε : ℝ} (h : eligible x y u)
    (hd : d ≤ 11/10000) (he : ε ≤ 1/100000) :
    y < u-ε ∧ 2*u+x+2*d < 1-8*ε ∧ 2*u+y+4*x+3*d < 2-15*ε ∧
      u+y+5*x+2*d < 2-15*ε := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  repeat' constructor
  all_goals linarith

/-- No short divisor of a product can use a prime above the cutoff. -/
theorem remove_prime {r s D : ℕ} (hr : r.Prime) (hd : D < r) :
    ThreePrimeRegion.cofactor (r*s) D = ThreePrimeRegion.cofactor s D := by
  have he : (r*s).divisors.filter (fun d => d ≤ D) =
      s.divisors.filter (fun d => d ≤ D) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mul_ne_zero_iff]
    constructor
    · rintro ⟨⟨hf,_,hs⟩,hle⟩
      have hpos := Nat.pos_of_dvd_of_pos hf (Nat.mul_pos hr.pos (Nat.pos_of_ne_zero hs))
      have hc := hr.coprime_iff_not_dvd.mpr (not_dvd_of_pos_of_lt hpos (hle.trans_lt hd))
      exact ⟨⟨hc.symm.dvd_of_dvd_mul_left hf, hs⟩,hle⟩
    · rintro ⟨⟨hf,hs⟩,hle⟩
      exact ⟨⟨dvd_mul_of_dvd_right hf r, hr.ne_zero, hs⟩,hle⟩
  rw [ThreePrimeRegion.cofactor, he, ThreePrimeRegion.cofactor]

/-- Every convolution with k copies of f, whose support starts at D,
vanishes below D^k. -/
theorem support_pow (f b : ArithmeticFunction ℤ) {D : ℕ}
    (hf : ∀ i, i < D → f i = 0) (k n : ℕ) (hn : n < D^k) :
    (b*f^k) n = 0 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    simp [show n = 0 by omega]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ArithmeticFunction.mul_apply]
    apply sum_eq_zero
    intro x hx
    have he := (mem_divisorsAntidiagonal.mp hx).1
    by_cases h : x.2 < D
    · rw [hf _ h, mul_zero]
    have hl : x.1 < D^k := by
      by_contra! h'
      rw [pow_succ, ← he] at hn
      exact (not_le_of_gt hn) (Nat.mul_le_mul h' (le_of_not_gt h))
    rw [ih _ hl, zero_mul]

/-- This is coefficientwise inversion with a finite geometric sum.
It applies to any prescribed weight b at the hypothetical prime. -/
theorem restore (U b : ArithmeticFunction ℤ) {D : ℕ}
    (hf : ∀ i, i < D → (1-U) i = 0) (k n : ℕ) (hn : n < D^k) :
    (b * (∑ i ∈ range k, (1-U)^i) * U) n = b n := by
  have he : (∑ i ∈ range k, (1-U)^i) * U = 1 - (1-U)^k := by
    have h := geom_sum_mul (1-U) k
    linear_combination -h
  rw [mul_assoc, he, mul_sub, mul_one]
  change b n - (b * (1-U)^k) n = b n
  rw [support_pow _ _ hf _ _ hn, sub_zero]

end
end BitstringSieve.OrderedCorrection
