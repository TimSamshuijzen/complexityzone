import Multisets.Relations
import Mathlib.Tactic.Ring

/-!
# The first entry that can be written as a sum in two ways

The finite list below is proved exhaustive by induction on the factor list.
Both the leastness and the uniqueness of the two pairs hold for unbounded columns.
-/

namespace Multisets

/-- The possible products relative to the all-twos product, multiplied by
16 to keep the arithmetic integral. Only ratios up through 25/4 matter. -/
def smallValues : List ℕ := [16, 24, 36, 40, 54, 56, 60, 81, 84, 88, 90, 100]

private theorem table :
    ∀ i ∈ smallValues, ∀ q ∈ [2, 3, 5, 7, 11], q * i ≤ 200 →
      ∃ j ∈ smallValues, q * i = 2 * j := by decide

private theorem sums :
    ∀ i ∈ smallValues, ∀ j ∈ smallValues, i < j → i + j ∈ smallValues →
      (i = 16 ∧ j = 24) ∨ (i = 16 ∧ j = 40) ∨ (i = 24 ∧ j = 36) ∨
      (i = 24 ∧ j = 60) ∨ (i = 36 ∧ j = 54) ∨
      (i = 16 ∧ j = 84) ∨ (i = 40 ∧ j = 60) := by decide

/-- Adjoining a prime q to a list multiplies its ratio by q/2.
Induction makes the finite table valid for lists of arbitrary length. -/
private theorem short_products (l : List ℕ) (hl : ∀ q ∈ l, q.Prime)
    (h : 16 * l.prod ≤ 100 * 2 ^ l.length) :
    ∃ i ∈ smallValues, 16 * l.prod = i * 2 ^ l.length := by
  induction l with
  | nil => exact ⟨16, by decide, rfl⟩
  | cons q l ih =>
    have hq := hl q List.mem_cons_self
    rw [List.prod_cons, List.length_cons, pow_succ] at h ⊢
    have hle := Nat.mul_le_mul_right l.prod hq.two_le
    obtain ⟨i, hi, he⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem q hx)) (by omega)
    have hscale : 16 * (q * l.prod) = q * i * 2 ^ l.length := by
      rw [mul_left_comm 16, he, mul_assoc]
    have hqi : q * i ≤ 200 := by
      refine Nat.le_of_mul_le_mul_right ?_ (show 0 < (2 : ℕ) ^ l.length from Nat.pow_pos (by decide))
      rw [← hscale]
      omega
    have h16 := (show ∀ x ∈ smallValues, 16 ≤ x by decide) i hi
    have hq12 : q ≤ 12 := by
      have := Nat.mul_le_mul_left q h16
      omega
    have hmem : q ∈ [2, 3, 5, 7, 11] := by
      have h9 : q ≠ 9 := fun h9 => (by decide : ¬ Nat.Prime 9) (h9 ▸ hq)
      have := hq.eq_two_or_odd
      have := hq.two_le
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    obtain ⟨j, hj, hj'⟩ := table i hi q hmem hqi
    refine ⟨j, hj, ?_⟩
    rw [hscale, hj']
    ring

variable {r m n a b : ℕ}

theorem scaled_entry (hn : InCell r (m + 3) n)
    (hle : n ≤ 25 * (rowPrime r * 2 ^ m)) :
    ∃ i ∈ smallValues, 4 * n = i * (rowPrime r * 2 ^ m) := by
  obtain ⟨hp, l, hlen, hl, rfl⟩ := inCell_iff.mp hn
  have hc : l.prod ≤ 25 * 2 ^ m := by
    refine Nat.le_of_mul_le_mul_left ?_ hp.pos
    rwa [mul_left_comm (rowPrime r) 25]
  have hlen' : l.length = m + 2 := by omega
  obtain ⟨i, hi, he⟩ := short_products l (fun q hq => (hl q hq).1) (by
    rw [hlen', pow_succ, pow_succ]
    omega)
  rw [hlen', pow_succ, pow_succ, ← mul_assoc, ← mul_assoc] at he
  have he' : 4 * l.prod = i * 2 ^ m := by omega
  exact ⟨i, hi, by rw [mul_left_comm 4, he', mul_left_comm]⟩

/-- Only seven pairs are possible up to and including the threshold. -/
private def Options (u a b : ℕ) : Prop :=
  (a = 4*u ∧ b = 6*u) ∨ (a = 4*u ∧ b = 10*u) ∨ (a = 6*u ∧ b = 9*u) ∨
  (a = 6*u ∧ b = 15*u) ∨ (a = 9*u ∧ 2*b = 27*u) ∨
  (a = 4*u ∧ b = 21*u) ∨ (a = 10*u ∧ b = 15*u)

private theorem pair_cases (hn : InCell r (m + 3) n)
    (hle : n ≤ 25 * (rowPrime r * 2 ^ m)) (h : SumPair r (m + 3) n a b) :
    Options (rowPrime r * 2 ^ m) a b := by
  obtain ⟨ha, hb, hab, hadd⟩ := h
  obtain ⟨i, hi, ea⟩ := scaled_entry ha (by omega)
  obtain ⟨j, hj, eb⟩ := scaled_entry hb (by omega)
  obtain ⟨k, hk, en⟩ := scaled_entry hn hle
  have hp := (Nat.prime_of_mem_primeFactorsList hn.2.1).pos
  have hu : 0 < rowPrime r * 2 ^ m := Nat.mul_pos hp (Nat.pow_pos (by decide))
  have hij : i < j := Nat.lt_of_mul_lt_mul_right (a := rowPrime r * 2 ^ m) (by omega)
  have he : i + j = k := Nat.mul_right_cancel hu (by rw [add_mul]; omega)
  have hc := sums i hi j hj hij (he.symm ▸ hk)
  unfold Options
  rcases hc with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega

/-- Two chosen primes and m copies of 2 after the largest prime. -/
theorem two_factors (hr : 4 ≤ r) (m : ℕ) {q s : ℕ}
    (hq : q.Prime) (hs : s.Prime) (hq7 : q ≤ 7) (hs7 : s ≤ 7) :
    InCell r (m + 3) ((q * s) * (rowPrime r * 2 ^ m)) := by
  have hp := rowPrime_prime (r := r) (by omega)
  have h7 := seven_le_rowPrime hr
  apply inCell_iff.mpr
  refine ⟨hp, q :: s :: List.replicate m 2, by simp, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨hq, hq7.trans h7⟩
    · exact ⟨hs, hs7.trans h7⟩
    · rw [List.eq_of_mem_replicate hx]
      exact ⟨Nat.prime_two, hp.two_le⟩
  · rw [List.prod_cons, List.prod_cons, List.prod_replicate]
    ring

/-- The first sum with two representations is 25u, for u = p·2^m.
Its only two pairs are (4u,21u) and (10u,15u). -/
theorem first_double_sum (hr : 4 ≤ r) (m : ℕ) :
    let u := rowPrime r * 2 ^ m
    IsLeast {x | DoubleSum r (m + 3) x} (25 * u) ∧
    ∀ a b, SumPair r (m + 3) (25 * u) a b ↔
      (a = 4*u ∧ b = 21*u) ∨ (a = 10*u ∧ b = 15*u) := by
  let u := rowPrime r * 2 ^ m
  have hp := rowPrime_prime (r := r) (by omega)
  have hu : 0 < u := Nat.mul_pos hp.pos (Nat.pow_pos (by decide))
  have h4 : InCell r (m + 3) (4*u) :=
    two_factors hr m Nat.prime_two Nat.prime_two (by decide) (by decide)
  have h10 : InCell r (m + 3) (10*u) :=
    two_factors hr m Nat.prime_two Nat.prime_five (by decide) (by decide)
  have h15 : InCell r (m + 3) (15*u) :=
    two_factors hr m Nat.prime_three Nat.prime_five (by decide) (by decide)
  have h21 : InCell r (m + 3) (21*u) :=
    two_factors hr m Nat.prime_three Nat.prime_seven (by decide) (by decide)
  have h25 : InCell r (m + 3) (25*u) :=
    two_factors hr m Nat.prime_five Nat.prime_five (by decide) (by decide)
  have hleft : SumPair r (m + 3) (25*u) (4*u) (21*u) := ⟨h4, h21, by omega, by omega⟩
  have hright : SumPair r (m + 3) (25*u) (10*u) (15*u) := ⟨h10, h15, by omega, by omega⟩
  refine ⟨⟨⟨h25, 4*u, 21*u, 10*u, 15*u, hleft, hright, by omega⟩, ?_⟩, ?_⟩
  · intro x hx
    by_contra! hlt
    obtain ⟨hm, a, b, c, d, hab, hcd, hac⟩ := hx
    have h₁ : Options u a b := pair_cases hm hlt.le hab
    have h₂ : Options u c d := pair_cases hm hlt.le hcd
    have e₁ := hab.2.2.2
    have e₂ := hcd.2.2.2
    unfold Options at h₁ h₂
    omega
  · intro a b
    constructor
    · intro hab
      have h : Options u a b := pair_cases h25 le_rfl hab
      have e := hab.2.2.2
      unfold Options at h
      omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hleft
      · exact hright

end Multisets
