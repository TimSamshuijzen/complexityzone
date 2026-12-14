import Multisets.Relations

/-!
# Column two counts twin primes

Each pair of addends is counted once. Different pairs with the same sum
are different relations. The equivalence at the end does not assume the
twin prime conjecture.
-/

namespace Multisets

/-- The smaller prime in a twin pair. -/
abbrev TwinStart (q : ℕ) : Prop := q.Prime ∧ (q + 2).Prime

/-- Count twin pairs whose larger member is at most p. Nat.count uses a strict bound. -/
def twinCount (p : ℕ) : ℕ := Nat.count TwinStart (p - 1)

variable {r n a b : ℕ}

private theorem column_two (hr : 1 ≤ r) :
    InCell r 2 n ↔ ∃ q, q.Prime ∧ q ≤ rowPrime r ∧ n = rowPrime r * q := by
  rw [inCell_iff]
  constructor
  · rintro ⟨_, l, hl, hf, he⟩
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 by omega)
    have hq := hf q List.mem_cons_self
    exact ⟨q, hq.1, hq.2, by simpa using he⟩
  · rintro ⟨q, hq, hle, rfl⟩
    exact ⟨rowPrime_prime hr, [q], rfl, by simpa using And.intro hq hle, by simp⟩

/-- Dividing out the row prime gives a sum of two primes which is prime.
The smaller summand must be 2, so the remaining two primes are twins. -/
theorem column_two_relation (hr : 1 ≤ r) :
    (a, b) ∈ relations r 2 ↔ ∃ q, TwinStart q ∧ q + 2 ≤ rowPrime r ∧
      a = rowPrime r * 2 ∧ b = rowPrime r * q := by
  have hp := rowPrime_prime hr
  simp only [relations, Finset.mem_filter, Finset.mem_product, mem_cell, column_two hr]
  constructor
  · rintro ⟨⟨⟨x, hx, _, rfl⟩, ⟨y, hy, _, rfl⟩⟩, hlt, z, hz, hzle, he⟩
    have hxy := Nat.lt_of_mul_lt_mul_left hlt
    rw [← mul_add] at he
    have hsum := Nat.mul_left_cancel hp.pos he
    have h2 := hx.two_le
    have ox := hx.eq_two_or_odd
    have oy := hy.eq_two_or_odd
    have oz := hz.eq_two_or_odd
    have ex : x = 2 := by omega
    have ez : y + 2 = z := by omega
    exact ⟨y, ⟨hy, ez.symm ▸ hz⟩, by omega, by rw [ex], rfl⟩
  · rintro ⟨q, ⟨hq, hq2⟩, hle, rfl, rfl⟩
    have hgt : 2 < q := by
      have := hq.two_le
      have hne : q ≠ 2 := by
        rintro rfl
        exact (by decide : ¬ Nat.Prime 4) hq2
      omega
    refine ⟨⟨⟨2, Nat.prime_two, hp.two_le, rfl⟩, ⟨q, hq, by omega, rfl⟩⟩,
      Nat.mul_lt_mul_of_pos_left hgt hp.pos, q + 2, hq2, hle, ?_⟩
    rw [← mul_add, add_comm 2]

/-- Property 4. An exact finite count for every row, including rows one and two. -/
theorem column_two_count (hr : 1 ≤ r) :
    (relations r 2).card = twinCount (rowPrime r) := by
  have he : relations r 2 = ((Finset.range (rowPrime r - 1)).filter TwinStart).image
      (fun q => (rowPrime r * 2, rowPrime r * q)) := by
    ext ⟨a, b⟩
    simp only [column_two_relation hr, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨q, hq, hle, rfl, rfl⟩
      exact ⟨q, ⟨by omega, hq⟩, rfl, rfl⟩
    · rintro ⟨q, ⟨hle, hq⟩, rfl, rfl⟩
      exact ⟨q, hq, by omega, rfl, rfl⟩
  rw [he, twinCount, Nat.count_eq_card_filter_range]
  apply Finset.card_image_of_injective
  intro x y heq
  exact Nat.mul_left_cancel (rowPrime_prime hr).pos (congrArg Prod.snd heq)

/-- The twin prime conjecture is equivalent to unbounded relation counts in column two. -/
theorem infinite_twins_iff :
    (setOf TwinStart).Infinite ↔ ∀ N : ℕ, ∃ r, 1 ≤ r ∧ N < (relations r 2).card := by
  constructor
  · intro h N
    obtain ⟨m, hm⟩ := Nat.surjective_count_of_infinite_setOf h (N + 1)
    have hr : 1 ≤ m + 1 := by omega
    refine ⟨m + 1, hr, ?_⟩
    rw [column_two_count hr, twinCount]
    have hle : m ≤ rowPrime (m + 1) - 1 := by
      rw [rowPrime]
      have := Nat.add_two_le_nth_prime m
      omega
    exact lt_of_lt_of_le (by omega : N < Nat.count TwinStart m)
      (Nat.count_monotone TwinStart hle)
  · intro h hfin
    obtain ⟨r, hr, hlt⟩ := h hfin.toFinset.card
    rw [column_two_count hr, twinCount] at hlt
    exact not_lt_of_ge (Nat.count_le_card hfin _) hlt

end Multisets
