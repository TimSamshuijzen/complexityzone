import Multisets.Smooth

/-!
# Even and odd numbers, and the multiples of a prime

Pascal's rule can be seen in the numbers themselves. The even numbers of a
cell are the doubles of the cell to its left. There are as many odd numbers
as there are numbers in the same column one row before. The count of the
even numbers does not depend on the prime 2: every prime below the row prime
divides equally many numbers of a cell, and so does the square of the row
prime.
-/

namespace Multisets

variable {r k n q : ℕ}

/-- The multiples of a prime below the row prime are the cell to the left,
multiplied by that prime. -/
theorem filter_dvd_eq_image (hq : q.Prime) (hlt : q < rowPrime r) (k : ℕ) :
    (cell r (k + 1)).filter (q ∣ ·) = (cell r k).image (q * ·) := by
  ext x
  simp only [Finset.mem_filter, mem_cell, Finset.mem_image]
  constructor
  · rintro ⟨hx, hd⟩
    obtain ⟨y, hy, rfl⟩ := hx.remove_smaller hq hlt hd
    exact ⟨y, by simpa using hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy.mul_prime hq hlt.le, dvd_mul_right q y⟩

/-- Every prime below the row prime divides as many numbers of a cell as the
cell to the left holds. -/
theorem card_filter_dvd (hq : q.Prime) (hlt : q < rowPrime r) (k : ℕ) :
    ((cell r (k + 1)).filter (q ∣ ·)).card = (cell r k).card := by
  rw [filter_dvd_eq_image hq hlt,
    Finset.card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel hq.pos h)]

/-- The multiples of the square of the row prime are the cell to the left,
multiplied by the row prime. -/
theorem filter_sq_dvd_eq_image (hr : 1 ≤ r) (k : ℕ) :
    (cell r (k + 1)).filter (rowPrime r ^ 2 ∣ ·) = (cell r k).image (rowPrime r * ·) := by
  have hp := rowPrime_prime hr
  ext x
  simp only [Finset.mem_filter, mem_cell, Finset.mem_image]
  constructor
  · rintro ⟨hx, hd⟩
    obtain ⟨-, y, hy, rfl⟩ := cell_product.mp hx
    have hdy : rowPrime r ∣ y := by
      rw [pow_two] at hd
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos hd
    have hk : 1 ≤ k := by
      obtain ⟨h0, hlen, -⟩ := primeProduct_iff.mp hy
      have hpos := List.length_pos_of_mem ((Nat.mem_primeFactorsList h0).mpr ⟨hp, hdy⟩)
      omega
    obtain ⟨-, z, hz, rfl⟩ := hy.factor hp hdy
    have hcell : InCell r (k - 1 + 1) (rowPrime r * z) := cell_product.mpr ⟨hp, z, hz, rfl⟩
    rw [Nat.sub_add_cancel hk] at hcell
    exact ⟨rowPrime r * z, hcell, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨hy.mul_prime hp le_rfl, ?_⟩
    rw [pow_two]
    exact mul_dvd_mul_left _ hy.rowPrime_dvd

theorem card_filter_sq_dvd (hr : 1 ≤ r) (k : ℕ) :
    ((cell r (k + 1)).filter (rowPrime r ^ 2 ∣ ·)).card = (cell r k).card := by
  rw [filter_sq_dvd_eq_image hr, Finset.card_image_of_injective _ (mul_rowPrime_injective hr)]

/-- In column `k + 1` of row `r`, each prime below the row prime divides `k` out of
every `r + k - 1` numbers, whatever the prime. -/
theorem card_filter_dvd_mul (hr : 1 ≤ r) (hq : q.Prime) (hlt : q < rowPrime r) (k : ℕ) :
    ((cell r (k + 1)).filter (q ∣ ·)).card * (r + k - 1) = k * (cell r (k + 1)).card := by
  rw [card_filter_dvd hq hlt]
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  cases k with
  | zero => simp
  | succ j =>
    have h := Nat.succ_mul_choose_eq (m + j) j
    rw [cell_card_succ, cell_card_succ, show m + 1 + (j + 1) - 1 = (m + j).succ by omega,
      show m + (j + 1) = (m + j).succ by omega, mul_comm, h, mul_comm]

/-- From row two on, the even numbers of a cell are the doubles of the cell to its left. -/
theorem even_eq_image (hr : 2 ≤ r) (k : ℕ) :
    (cell r (k + 1)).filter Even = (cell r k).image (2 * ·) := by
  have h2 : 2 < rowPrime r := by
    have h := rowPrime_strictMono (show 1 < r by omega)
    rwa [rowPrime_one] at h
  rw [← filter_dvd_eq_image Nat.prime_two h2]
  exact Finset.filter_congr (fun x _ => even_iff_two_dvd)

theorem card_even (hr : 2 ≤ r) (k : ℕ) :
    ((cell r (k + 1)).filter Even).card = (cell r k).card := by
  rw [even_eq_image hr, Finset.card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel
    (show 0 < 2 by omega) h)]

/-- There are as many odd numbers in a cell as there are numbers in the same
column one row before. -/
theorem card_odd (r k : ℕ) :
    ((cell (r + 2) (k + 1)).filter Odd).card = (cell (r + 1) (k + 1)).card := by
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
    (s := cell (r + 2) (k + 1)) (p := Even)
  have hodd : (cell (r + 2) (k + 1)).filter Odd = (cell (r + 2) (k + 1)).filter (¬ Even ·) :=
    Finset.filter_congr (fun x _ => Nat.not_even_iff_odd.symm)
  rw [card_even (by omega), cell_card_add] at hsplit
  rw [hodd]
  omega

end Multisets
