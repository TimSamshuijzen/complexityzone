import Multisets.Smooth
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Tactic.Linarith

/-!
# Lines through Pascal's triangle

The populations of the cells are the entries of Pascal's triangle, so the
classical sums over lines of the triangle count numbers of the grid. The
cells on a line `r + k = d + 2` hold a power of two. The cells of a column
up to some row, or of a row up to some column, hold as many numbers as one
cell next to the last one. A rectangle that starts at the corner holds one
number less than a binomial coefficient. Lines that go two rows forward for
each column back hold Fibonacci numbers, and the cells on the diagonal are
multiples of the Catalan numbers.
-/

namespace Multisets

/-- The cells on the line `r + k = d + 2` hold `2 ^ d` numbers together. -/
theorem antidiagonal_card (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), (cell (i + 1) (d - i + 1)).card = 2 ^ d := by
  rw [← Nat.sum_range_choose d]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [cell_card_succ, show i + (d - i) = d by omega, Nat.choose_symm hi']

/-- The cells of a column in the rows up to `r + 1` hold as many numbers as the
cell to the right of the last one. -/
theorem column_card_sum (r k : ℕ) :
    ∑ i ∈ Finset.range (r + 1), (cell (i + 1) (k + 1)).card = (cell (r + 1) (k + 2)).card := by
  induction r with
  | zero => simp [cell_row_one]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    exact (cell_card_pascal (r := r + 1) (k := k + 1) (by omega) (by omega)).symm

/-- The cells of a row in the columns up to `k + 1` hold as many numbers as the
cell behind the last one. -/
theorem row_card_sum (r k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (cell (r + 1) (j + 1)).card = (cell (r + 2) (k + 1)).card := by
  induction k with
  | zero => simp [cell_col_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    exact (Nat.add_comm _ _).trans
      (cell_card_pascal (r := r + 1) (k := k + 1) (by omega) (by omega)).symm

theorem column_card_choose (r k : ℕ) :
    ∑ i ∈ Finset.range r, (cell (i + 1) (k + 1)).card = (r + k).choose (k + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, cell_card_succ, show r + 1 + k = r + k + 1 by omega,
      Nat.choose_succ_succ', add_comm]

/-- The first `r` rows and `k` columns hold `(r + k).choose k - 1` numbers. -/
theorem rectangle_card (r k : ℕ) :
    ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range k, (cell (i + 1) (j + 1)).card + 1 =
      (r + k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    rw [column_card_choose, ← add_assoc r k 1, Nat.choose_succ_succ', ← ih]
    omega

/-- On the lines `r + 2k = m + 3`, two rows forward for each column back, the cells
hold a Fibonacci number together. -/
theorem knight_card (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (cell (m + 1 - 2 * j) (j + 1)).card = Nat.fib (m + 1) := by
  have hswap : ∑ p ∈ Finset.antidiagonal m, p.1.choose p.2 =
      ∑ p ∈ Finset.antidiagonal m, p.2.choose p.1 :=
    Finset.Nat.sum_antidiagonal_swap (f := fun p => p.2.choose p.1)
  rw [Nat.fib_succ_eq_sum_choose, hswap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => b.choose a)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  beta_reduce
  rcases Nat.lt_or_ge m (2 * j) with h | h
  · rw [show m + 1 - 2 * j = 0 by omega, cell_row_zero, Finset.card_empty,
      Nat.choose_eq_zero_of_lt (by omega)]
  · rw [show m + 1 - 2 * j = (m - 2 * j) + 1 by omega, cell_card_succ,
      show m - 2 * j + j = m - j by omega]

/-- The diagonal cells hold the central binomial coefficients: `r + 1` times a
Catalan number. -/
theorem diagonal_card (r : ℕ) : (cell (r + 1) (r + 1)).card = (r + 1) * catalan r := by
  rw [cell_card_succ, succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose,
    two_mul]

/-- A diagonal cell exceeds the cell one row behind and one column to the left by
a Catalan number. -/
theorem diagonal_card_sub (r : ℕ) :
    (cell (r + 1) (r + 1)).card = (cell (r + 2) r).card + catalan r := by
  cases r with
  | zero => simp [cell_col_one]
  | succ j =>
    have ha : (cell (j + 1 + 1) (j + 1 + 1)).card = (2 * (j + 1)).choose (j + 1) := by
      rw [cell_card_succ]
      congr 1
      omega
    have hb : (cell (j + 1 + 2) (j + 1)).card = (2 * (j + 1)).choose j := by
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, cell_card_succ]
      congr 1
      omega
    have h1 := succ_mul_catalan_eq_centralBinom (j + 1)
    have h2 := Nat.choose_succ_right_eq (2 * (j + 1)) j
    rw [Nat.centralBinom_eq_two_mul_choose] at h1
    rw [show 2 * (j + 1) - j = j + 2 by omega] at h2
    rw [ha, hb]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < j + 2 by omega)
    nlinarith [h1, h2]

end Multisets
