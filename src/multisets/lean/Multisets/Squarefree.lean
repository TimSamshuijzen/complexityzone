import Multisets.Smooth
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.NumberTheory.Primorial

/-!
# Squarefree numbers

All numbers of a cell together are counted by combinations with repetition.
The squarefree numbers among them are counted by plain combinations: cell
`(r, k)` holds `(r - 1).choose (k - 1)` of them, which is Pascal's triangle
in its usual position. The triangle ends at the diagonal. There the only
squarefree number is the product of the first `r` primes, and past the
diagonal there is none. In every row from the second on, the squarefree
numbers with an even and with an odd number of prime factors balance.
-/

namespace Multisets

variable {r k n : ℕ}

/-- The squarefree numbers of a cell: the squarefree numbers of the rows before, one
column to the left, multiplied by the row prime. -/
theorem squarefree_eq_image (r k : ℕ) :
    (cell (r + 1) (k + 1)).filter Squarefree =
      ((smooth r k).filter Squarefree).image (rowPrime (r + 1) * ·) := by
  have hp := rowPrime_prime (r := r + 1) (by omega)
  ext x
  simp only [Finset.mem_filter, mem_cell, Finset.mem_image, mem_smooth]
  constructor
  · rintro ⟨hx, hsq⟩
    obtain ⟨-, y, hy, rfl⟩ := cell_product.mp hx
    have hd : ¬ rowPrime (r + 1) ∣ y := fun hd =>
      hp.ne_one (Nat.isUnit_iff.mp (hsq _ (mul_dvd_mul_left _ hd)))
    exact ⟨y, ⟨hy.of_not_dvd hd, hsq.squarefree_of_dvd (dvd_mul_left y _)⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hsq⟩, rfl⟩
    have hcop : Nat.Coprime (rowPrime (r + 1)) y :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr (hy.not_dvd (Nat.lt_succ_self r))
    exact ⟨cell_product.mpr ⟨hp, y, hy.mono (rowPrime_mono (Nat.le_succ r)), rfl⟩,
      (Nat.squarefree_mul hcop).mpr ⟨hp.prime.squarefree, hsq⟩⟩

/-- In the rows up to `r`, column `k` holds `r.choose k` squarefree numbers. -/
theorem squarefree_smooth_card (r k : ℕ) :
    ((smooth r k).filter Squarefree).card = r.choose k := by
  induction r generalizing k with
  | zero =>
    cases k with
    | zero => simp [Finset.filter_singleton]
    | succ k => simp
  | succ r ih =>
    cases k with
    | zero => simp [Finset.filter_singleton]
    | succ k =>
      rw [smooth_succ, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (smooth_disjoint (Nat.lt_succ_self r) _ _)),
        squarefree_eq_image, Finset.card_image_of_injective _ (mul_rowPrime_injective (by omega)),
        ih, ih, Nat.choose_succ_succ, add_comm]

/-- The squarefree numbers form Pascal's triangle in its usual position. -/
theorem squarefree_card (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ((cell r k).filter Squarefree).card = (r - 1).choose (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [squarefree_eq_image, Finset.card_image_of_injective _ (mul_rowPrime_injective (by omega)),
    squarefree_smooth_card]
  rfl

/-- Past the diagonal no number is squarefree. -/
theorem not_squarefree (hn : InCell r k n) (hrk : r < k) : ¬ Squarefree n := by
  intro hsq
  have hcard := squarefree_card hn.row_pos hn.col_pos
  rw [Nat.choose_eq_zero_of_lt (by have := hn.row_pos; omega), Finset.card_eq_zero] at hcard
  have hmem : n ∈ (cell r k).filter Squarefree := Finset.mem_filter.mpr ⟨mem_cell.mpr hn, hsq⟩
  rw [hcard] at hmem
  exact Finset.not_mem_empty n hmem

/-- The product of the primes of the first `r` rows. -/
noncomputable def rowPrimorial (r : ℕ) : ℕ := ∏ i ∈ Finset.range r, rowPrime (i + 1)

@[simp] theorem rowPrimorial_zero : rowPrimorial 0 = 1 := by simp [rowPrimorial]

theorem rowPrimorial_succ (r : ℕ) : rowPrimorial (r + 1) = rowPrime (r + 1) * rowPrimorial r := by
  rw [rowPrimorial, Finset.prod_range_succ, mul_comm, rowPrimorial]

theorem rowPrimorial_pos (r : ℕ) : 0 < rowPrimorial r :=
  Finset.prod_pos (fun i _ => (rowPrime_prime (by omega)).pos)

/-- This is the primorial of the row prime. -/
theorem rowPrimorial_eq (r : ℕ) : rowPrimorial r = primorial (rowPrime r) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hset : (Finset.range (rowPrime (r + 1) + 1)).filter Nat.Prime =
        insert (rowPrime (r + 1)) ((Finset.range (rowPrime r + 1)).filter Nat.Prime) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Nat.lt_succ_iff]
      constructor
      · rintro ⟨hle, hq⟩
        rcases hle.eq_or_lt with h | h
        · exact Or.inl h
        · exact Or.inr ⟨row_gap hq h, hq⟩
      · rintro (rfl | ⟨hle, hq⟩)
        · exact ⟨le_rfl, rowPrime_prime (by omega)⟩
        · exact ⟨hle.trans (rowPrime_mono (Nat.le_succ r)), hq⟩
    have hnot : rowPrime (r + 1) ∉ (Finset.range (rowPrime r + 1)).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, not_and]
      exact fun h => absurd h (not_le.mpr (rowPrime_lt_succ r))
    rw [rowPrimorial_succ, ih, primorial, primorial, hset, Finset.prod_insert hnot]

/-- The primorial of a row lies in the rows up to it, in the column of its row number. -/
theorem rowPrimorial_mem (r : ℕ) : rowPrimorial r ∈ (smooth r r).filter Squarefree := by
  induction r with
  | zero => simp [Finset.filter_singleton]
  | succ r ih =>
    have hmem : rowPrimorial (r + 1) ∈ (cell (r + 1) (r + 1)).filter Squarefree := by
      rw [squarefree_eq_image, rowPrimorial_succ]
      exact Finset.mem_image_of_mem _ ih
    rw [smooth_succ, Finset.filter_union]
    exact Finset.mem_union_right _ hmem

/-- The primorial is the only squarefree number in the diagonal cell of its row. -/
theorem squarefree_diagonal (hr : 1 ≤ r) : (cell r r).filter Squarefree = {rowPrimorial r} := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hmem : rowPrimorial (m + 1) ∈ (cell (m + 1) (m + 1)).filter Squarefree := by
    rw [squarefree_eq_image, rowPrimorial_succ]
    exact Finset.mem_image_of_mem _ (rowPrimorial_mem m)
  have hcard := squarefree_card (r := m + 1) (k := m + 1) (by omega) (by omega)
  rw [Nat.choose_self] at hcard
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  rw [ha] at hmem ⊢
  rw [Finset.mem_singleton.mp hmem]

open ArithmeticFunction in
/-- The Möbius function adds up to a signed binomial coefficient over a cell. -/
theorem sum_moebius_cell (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ∑ n ∈ cell r k, μ n = (-1) ^ k * ((r - 1).choose (k - 1) : ℤ) := by
  calc ∑ n ∈ cell r k, μ n
      = ∑ n ∈ cell r k, if Squarefree n then (-1 : ℤ) ^ k else 0 := by
        refine Finset.sum_congr rfl (fun n hn => ?_)
        by_cases hsq : Squarefree n
        · rw [if_pos hsq, moebius_apply_of_squarefree hsq, cardFactors_apply, (mem_cell.mp hn).1]
        · rw [if_neg hsq, moebius_eq_zero_of_not_squarefree hsq]
    _ = ∑ n ∈ (cell r k).filter Squarefree, (-1 : ℤ) ^ k := (Finset.sum_filter _ _).symm
    _ = (-1) ^ k * ((r - 1).choose (k - 1) : ℤ) := by
        rw [Finset.sum_const, squarefree_card hr hk, nsmul_eq_mul, mul_comm]

open ArithmeticFunction in
/-- From row two on, the Möbius function adds up to zero over a row: the squarefree
numbers with an even and with an odd number of prime factors are equally many. -/
theorem sum_moebius_row (hr : 2 ≤ r) :
    ∑ k ∈ Finset.range r, ∑ n ∈ cell r (k + 1), μ n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  have h := Int.alternating_sum_range_choose_of_ne (n := m + 1) (by omega)
  calc ∑ k ∈ Finset.range (m + 2), ∑ n ∈ cell (m + 2) (k + 1), μ n
      = ∑ k ∈ Finset.range (m + 2), -((-1) ^ k * ((m + 1).choose k : ℤ)) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [sum_moebius_cell (by omega) (by omega), pow_succ]
        simp
    _ = 0 := by rw [Finset.sum_neg_distrib, h, neg_zero]

end Multisets
