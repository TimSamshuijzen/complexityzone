import Multisets.Basic
import Mathlib.Tactic.Ring

/-!
# Small products of a fixed number of primes

Relative to the all-twos product, the only ratios below 5/2 are 1, 3/2
and 9/4. Multiplication by four keeps the argument in the naturals.
-/

namespace Multisets

theorem product_cases (l : List ℕ) (hl : ∀ q ∈ l, q.Prime) :
    4 * l.prod = 4 * 2 ^ l.length ∨
    4 * l.prod = 6 * 2 ^ l.length ∨
    4 * l.prod = 9 * 2 ^ l.length ∨
    10 * 2 ^ l.length ≤ 4 * l.prod := by
  induction l with
  | nil => exact Or.inl rfl
  | cons q l ih =>
    have hq := hl q List.mem_cons_self
    have h := ih (fun x hx => hl x (List.mem_cons_of_mem q hx))
    rw [List.length_cons, List.prod_cons, pow_succ]
    have cases_q : q = 2 ∨ q = 3 ∨ 5 ≤ q := by
      have := hq.two_le
      have := hq.eq_two_or_odd
      omega
    rcases cases_q with rfl | rfl | hlarge
    · omega
    · omega
    · have := Nat.mul_le_mul_right l.prod hlarge
      omega

variable {r m n : ℕ}

/-- Write the column as `m + 2` and the common factor as `u = p * 2^m`.
Below `5u` only `2u`, `3u` and (if there is room for two threes) `9u/2`
are possible. -/
theorem below_five (hn : InCell r (m + 2) n)
    (hlt : n < 5 * (rowPrime r * 2 ^ m)) :
    n = 2 * (rowPrime r * 2 ^ m) ∨ n = 3 * (rowPrime r * 2 ^ m) ∨
      (0 < m ∧ 2 * n = 9 * (rowPrime r * 2 ^ m)) := by
  obtain ⟨hp, l, hlen, hl, rfl⟩ := inCell_iff.mp hn
  have hsmall : l.prod < 5 * 2 ^ m := by
    apply (Nat.mul_lt_mul_left hp.pos).mp
    rwa [mul_left_comm (rowPrime r) 5]
  have h := product_cases l (fun q hq => (hl q hq).1)
  rw [show l.length = m + 1 by omega, pow_succ] at h
  have cases_l : l.prod = 2 * 2 ^ m ∨ l.prod = 3 * 2 ^ m ∨ 2 * l.prod = 9 * 2 ^ m := by
    omega
  rcases cases_l with h2 | h3 | h9
  · left
    rw [h2, mul_left_comm]
  · right; left
    rw [h3, mul_left_comm]
  · right; right
    constructor
    · by_contra! hz
      rw [show m = 0 by omega, pow_zero] at h9
      omega
    · rw [mul_left_comm 2, h9, mul_left_comm]

/-- Insert one prime `q` after the row prime, filling the other places with twos. -/
theorem single_factor (hr : 1 ≤ r) (m : ℕ) {q : ℕ} (hq : q.Prime) (hle : q ≤ rowPrime r) :
    InCell r (m + 2) (q * (rowPrime r * 2 ^ m)) := by
  apply inCell_iff.mpr
  refine ⟨rowPrime_prime hr, q :: List.replicate m 2, by simp, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hq, hle⟩
    · rw [List.eq_of_mem_replicate hx]
      exact ⟨Nat.prime_two, (rowPrime_prime hr).two_le⟩
  · rw [List.prod_cons, List.prod_replicate, mul_left_comm]

/-- With at least three places, the row prime can be followed by two threes. -/
theorem two_threes (hr : 2 ≤ r) (m : ℕ) :
    InCell r (m + 3) (9 * (rowPrime r * 2 ^ m)) := by
  have hp := rowPrime_prime (show 1 ≤ r by omega)
  have h3 : 3 ≤ rowPrime r := rowPrime_two ▸ rowPrime_mono hr
  apply inCell_iff.mpr
  refine ⟨hp, 3 :: 3 :: List.replicate m 2, by simp, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨Nat.prime_three, h3⟩
    · exact ⟨Nat.prime_three, h3⟩
    · rw [List.eq_of_mem_replicate hx]
      exact ⟨Nat.prime_two, hp.two_le⟩
  · rw [List.prod_cons, List.prod_cons, List.prod_replicate]
    ring

end Multisets
