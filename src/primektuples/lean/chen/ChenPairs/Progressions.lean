import ChenPairs.Weighted

/-! # The unmarked class as a sum over larger moduli -/

open Chen Finset Filter
open scoped Classical

namespace ChenPairs.Sieve

noncomputable section

def unmarked (h x : ℕ) := (regular h x).filter (fun p => marks x (p + h) = ∅)

def moduli (x : ℕ) := (range (x + 1)).filter fun q : ℕ =>
  q.Prime ∧ (x : ℝ) ^ ((1 : ℝ) / 3) < q ∧ q ^ 2 ≤ x

/-- Sifted progression p ≡ -h (mod q), truncated at p+h ≥ q².
No primality requirement is imposed on the quotient. -/
def progression (h x q : ℕ) := (unmarked h x).filter fun p =>
  q ^ 2 ≤ p + h ∧ q ∣ p + h

variable {h x p : ℕ}

theorem unmarked_split (hh : Even h) (x : ℕ) :
    (unmarked h x).card = (pairs h x).card + (balanced h x).card := by
  have hd : Disjoint (pairs h x) (balanced h x) := by
    refine disjoint_left.mpr fun p hp hb => ?_
    exact prime_no_band (mem_filter.mp hp).2 (mem_filter.mp hb).2.2
  rw [← card_union_of_disjoint hd]
  congr 1
  ext p
  simp only [unmarked, pairs, balanced, mem_filter, mem_union, ← card_eq_zero]
  constructor
  · rintro ⟨hp, hz⟩
    by_cases ht : (p + h).Prime
    · exact .inl ⟨hp, ht⟩
    · exact .inr ⟨hp, hz, (unmarked_band_iff hh hp hz).mpr ht⟩
  · rintro (⟨hp, ht⟩ | ⟨hp, hz, _⟩)
    · exact ⟨hp, prime_no_marks hp ht⟩
    · exact ⟨hp, hz⟩

private theorem unique_modulus (h0 : 0 < h) (hh : Even h) (hp : p ∈ balanced h x) :
    ∃ a : ℕ, (moduli x).filter (fun q => q ^ 2 ≤ p + h ∧ q ∣ p + h) = {a} := by
  have hr := (mem_filter.mp hp).1
  obtain ⟨a, b, ha, hb, hab, he, hu⟩ := (balanced_iff h0 hh hr).mp hp
  have hx := (regular_data hr).2.2.2.1
  have hsq : a ^ 2 ≤ p + h := by rw [he, sq]; exact Nat.mul_le_mul_left a hab.le
  have hax : a ≤ x := (Nat.le_of_dvd (by have := (regular_data hr).1.pos; omega : 0 < p + h)
    ⟨b, he⟩).trans hx
  refine ⟨a, ?_⟩
  ext q
  rw [mem_singleton, mem_filter]
  constructor
  · rintro ⟨hm, hq2, hd⟩
    have hq := (mem_filter.mp hm).2.1
    rw [he] at hd hq2
    rcases hq.dvd_mul.mp hd with ha' | hb'
    · exact (Nat.dvd_prime ha).mp ha' |>.resolve_left hq.ne_one
    · have hqb := (Nat.dvd_prime hb).mp hb' |>.resolve_left hq.ne_one
      subst q
      rw [sq] at hq2
      exact ((Nat.mul_lt_mul_of_pos_right hab hb.pos).not_ge hq2).elim
  · rintro rfl
    exact ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hax), ha, hu, hsq.trans hx⟩,
      hsq, b, he⟩

/-- An exact sum with no overcount at the square root. Replacing q² ≤ p+h
by q² ≤ x alone would sometimes count both divisors. -/
theorem balanced_eq_sum (h0 : 0 < h) (hh : Even h) (x : ℕ) :
    (balanced h x).card = ∑ q ∈ moduli x, (progression h x q).card := by
  have he : balanced h x = (unmarked h x).filter fun p => Band x (p + h) := by
    ext p
    simp [balanced, unmarked, and_assoc]
  conv_rhs =>
    unfold progression
    simp only [card_filter]
    rw [sum_comm]
  rw [he, card_filter]
  apply sum_congr rfl
  intro p hp
  rw [← card_filter]
  split <;> rename_i hb
  · have hm : p ∈ balanced h x := he.symm ▸ mem_filter.mpr ⟨hp, hb⟩
    obtain ⟨a, ha⟩ := unique_modulus h0 hh hm
    rw [ha, card_singleton]
  · symm
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hm, hq2, hd⟩ := mem_filter.mp hq
    obtain ⟨hprime, hu, _⟩ := (mem_filter.mp hm).2
    exact hb ⟨q, hprime, hu, hq2, hd⟩

/-- In the absence of infinitely many prime pairs, the unmarked primes
must eventually be covered exactly by these disjoint progressions. -/
theorem eventual_cover_of_finite_pairs (h0 : 0 < h) (hh : Even h)
    (hf : {p : ℕ | p.Prime ∧ (p + h).Prime}.Finite) :
    ∀ᶠ x : ℕ in Filter.atTop, (unmarked h x).card =
      ∑ q ∈ moduli x, (progression h x q).card := by
  filter_upwards [eventually_no_pairs hf] with x hx
  rw [unmarked_split hh, hx, card_empty, zero_add, balanced_eq_sum h0 hh]

end
end ChenPairs.Sieve
