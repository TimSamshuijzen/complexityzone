import Multisets.Products

/-!
# Where the sum of the first two entries occurs

`first_two_sum` gives the exact position of the sum in the full grid.
`first_two` constructs the entries, and `AtRank.unique` identifies them
with any pair occupying positions one and two.
-/

namespace Multisets

variable {r k a b : ℕ}

/-- In row one or column one there is at most one possible product. -/
theorem HasThree.bounds (h : HasThree r k) : 2 ≤ r ∧ 2 ≤ k := by
  obtain ⟨x, y, _, hx, hy, _, hxy, _⟩ := h
  by_contra hsmall
  have fixed (n : ℕ) (hn : InCell r k n) : n = rowPrime r * 2 ^ (k - 1) := by
    obtain ⟨_, l, hlen, hl, rfl⟩ := inCell_iff.mp hn
    have htwos : l = List.replicate l.length 2 := by
      apply List.eq_replicate_of_mem
      intro q hq
      have := List.length_pos_of_mem hq
      have hrow : r ≤ 1 := by omega
      have hle := (hl q hq).2.trans (rowPrime_mono hrow)
      rw [rowPrime_one] at hle
      exact le_antisymm hle (hl q hq).1.two_le
    rw [htwos, List.prod_replicate, show l.length = k - 1 by omega]
  exact hxy.ne ((fixed x hx).trans (fixed y hy).symm)

/-- In column `m + 2`, the first two numbers are exactly `2u` and `3u`,
where `u = p * 2^m` and `p` is the row prime. -/
theorem first_two (hr : 2 ≤ r) (m : ℕ) :
    AtRank r (m + 2) 1 (2 * (rowPrime r * 2 ^ m)) ∧
    AtRank r (m + 2) 2 (3 * (rowPrime r * 2 ^ m)) := by
  have hr' : 1 ≤ r := by omega
  have hp := rowPrime_prime hr'
  have hu := Nat.mul_pos hp.pos (Nat.pow_pos (show 0 < 2 by decide) (n := m))
  have h3 : 3 ≤ rowPrime r := rowPrime_two ▸ rowPrime_mono hr
  have ha : AtRank r (m + 2) 1 (2 * (rowPrime r * 2 ^ m)) := by
    apply AtRank.first (single_factor hr' m Nat.prime_two hp.two_le)
    intro x hx
    by_contra! hlt
    have := below_five hx (by omega)
    omega
  refine ⟨ha, ha.next (single_factor hr' m Nat.prime_three h3) (by omega) ?_⟩
  intro x hx hlt
  have := below_five hx (by omega)
  omega

/-- In row two, the new prime 5 moves the sum to position two of row three. -/
theorem sum_row_two (m : ℕ) :
    AtRank 3 (m + 2) 2 (5 * (rowPrime 2 * 2 ^ m)) := by
  have h := (first_two (r := 3) (by decide) m).2
  rw [rowPrime_three] at h
  rw [rowPrime_two, mul_left_comm 5]
  exact h

/-- In column two there is only one factor besides the row prime. -/
theorem sum_column_two (hr : 3 ≤ r) :
    AtRank r 2 3 (5 * rowPrime r) := by
  have h5 : 5 ≤ rowPrime r := rowPrime_three ▸ rowPrime_mono hr
  have hb := (first_two (r := r) (by omega) 0).2
  have hc := single_factor (r := r) (by omega) 0 Nat.prime_five h5
  simp only [pow_zero, mul_one] at hb hc
  refine hb.next hc (by omega) ?_
  intro x hx hlt
  have h := below_five (m := 0) hx (by simpa using hlt)
  simp only [pow_zero, mul_one] at h
  omega

/-- In every later column the two threes give the sole intervening entry.
With `v = p * 2^m` the first four values are `4v, 6v, 9v, 10v`. -/
theorem third_fourth (hr : 3 ≤ r) (m : ℕ) :
    AtRank r (m + 3) 3 (9 * (rowPrime r * 2 ^ m)) ∧
    AtRank r (m + 3) 4 (5 * (rowPrime r * 2 ^ (m + 1))) := by
  have h5 : 5 ≤ rowPrime r := rowPrime_three ▸ rowPrime_mono hr
  have hr' : 2 ≤ r := by omega
  have hv : 0 < rowPrime r * 2 ^ m := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  have hscale : rowPrime r * 2 ^ (m + 1) = 2 * (rowPrime r * 2 ^ m) := by ring
  have hb := (first_two hr' (m + 1)).2
  have hd := single_factor (r := r) (by omega) (m + 1) Nat.prime_five h5
  rw [hscale] at hb hd ⊢
  have small (x : ℕ) (hx : InCell r (m + 3) x) (hlt : x < 10 * (rowPrime r * 2 ^ m)) :
      x = 4 * (rowPrime r * 2 ^ m) ∨ x = 6 * (rowPrime r * 2 ^ m) ∨
      x = 9 * (rowPrime r * 2 ^ m) := by
    have h := below_five (m := m + 1) hx (by rw [hscale]; omega)
    rw [hscale] at h
    omega
  have hc := hb.next (two_threes hr' m) (by omega) (by
    intro x hx hlt
    have := small x hx (by omega)
    omega)
  refine ⟨hc, hc.next hd (by omega) ?_⟩
  intro x hx hlt
  have := small x hx (by omega)
  omega

/-- Every eligible cell actually has a first and a second entry. -/
theorem first_two_exist (h : HasThree r k) :
    ∃ a b, AtRank r k 1 a ∧ AtRank r k 2 b := by
  obtain ⟨hr, hk⟩ := h.bounds
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  exact ⟨_, _, first_two hr m⟩

/-- **Sum of the first two entries.** In any cell with at least three
entries, the sum stays in the same column. It is second one row down
in row two, third in column two of later rows, and fourth otherwise. -/
theorem first_two_sum (h : HasThree r k) (ha : AtRank r k 1 a) (hb : AtRank r k 2 b) :
    a + b = 5 * (rowPrime r * 2 ^ (k - 2)) ∧
    ((r = 2 ∧ AtRank (r + 1) k 2 (a + b)) ∨
     (3 ≤ r ∧ k = 2 ∧ AtRank r k 3 (a + b)) ∨
     (3 ≤ r ∧ 3 ≤ k ∧ AtRank r k 4 (a + b))) := by
  obtain ⟨hr, hk⟩ := h.bounds
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨h1, h2⟩ := first_two hr m
  have hsum : a + b = 5 * (rowPrime r * 2 ^ m) := by
    rw [ha.unique h1, hb.unique h2]
    ring
  refine ⟨hsum, ?_⟩
  rw [hsum]
  rcases hr.eq_or_lt with rfl | hr'
  · exact Or.inl ⟨rfl, sum_row_two m⟩
  · right
    cases m with
    | zero => exact Or.inl ⟨hr', rfl, by simpa using sum_column_two hr'⟩
    | succ m => exact Or.inr ⟨hr', by omega, (third_fourth hr' m).2⟩

end Multisets
