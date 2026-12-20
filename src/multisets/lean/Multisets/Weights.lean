import Multisets.Smooth
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

/-!
# Pascal's rule with a weight

Give every number `n` a weight `f n` with `f (a * b) = f a * f b`. The sums
of the weights over the cells then obey Pascal's rule with the weights of
the row primes as coefficients. For `f = 1` this is the rule for the
populations. As a power series in the column, the sums over the rows up to
`r` are an Euler product over the first `r` primes: the factor
`1 / (1 - f p X)` of a prime `p` stands for the numbers `1, p, p², …`.
-/

namespace Multisets

open PowerSeries

variable {R : Type*}

section Semiring

variable [CommSemiring R] (f : ℕ →* R)

/-- Pascal's rule with a weight, for the rows up to `r + 1`. -/
theorem sum_smooth_mul (r k : ℕ) :
    ∑ n ∈ smooth (r + 1) (k + 1), f n =
      ∑ n ∈ smooth r (k + 1), f n + f (rowPrime (r + 1)) * ∑ n ∈ smooth (r + 1) k, f n := by
  rw [sum_smooth_succ, Finset.mul_sum]
  simp only [map_mul]

/-- The weights of a cell add up to the weight of the row prime times the sum over
the rows up to it, one column to the left. -/
theorem sum_cell_mul {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ∑ n ∈ cell r (k + 1), f n = f (rowPrime r) * ∑ n ∈ smooth r k, f n := by
  rw [cell_eq_image hr, Finset.sum_image (fun _ _ _ _ h => mul_rowPrime_injective hr h),
    Finset.mul_sum]
  simp only [map_mul]

/-- Pascal's rule with a weight, for the cells: the cell in front and the cell to
the left, each with the weight of a row prime. -/
theorem sum_cell_pascal {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    f (rowPrime r) * ∑ n ∈ cell (r + 1) (k + 2), f n =
      f (rowPrime (r + 1)) * (∑ n ∈ cell r (k + 2), f n +
        f (rowPrime r) * ∑ n ∈ cell (r + 1) (k + 1), f n) := by
  rw [sum_cell_mul f (r := r + 1) (by omega) (k + 1), sum_cell_mul f hr (k + 1),
    sum_cell_mul f (r := r + 1) (by omega) k, sum_smooth_mul f r k]
  ring

/-- In row one the sums are the powers of the weight of 2. -/
theorem sum_smooth_one (k : ℕ) : ∑ n ∈ smooth 1 k, f n = f 2 ^ k := by
  rw [smooth_one, Finset.sum_singleton, map_pow]

end Semiring

/-- The numbers in the rows up to two, column `k`, add up to `3 ^ (k + 1) - 2 ^ (k + 1)`. -/
theorem sum_smooth_two (k : ℕ) : ∑ n ∈ smooth 2 k, n + 2 ^ (k + 1) = 3 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ∑ n ∈ smooth 2 (k + 1), n =
        ∑ n ∈ smooth 1 (k + 1), n + 3 * ∑ n ∈ smooth 2 k, n := by
      simpa using sum_smooth_mul (MonoidHom.id ℕ) 1 k
    have h2 : ∑ n ∈ smooth 1 (k + 1), n = 2 ^ (k + 1) := by
      simpa using sum_smooth_one (MonoidHom.id ℕ) (k + 1)
    rw [h1, h2, pow_succ 3 (k + 1), pow_succ 2 (k + 1)]
    omega

/-- The numbers of row two, column `k + 1`, add up to `3 ^ (k + 2) - 3 * 2 ^ (k + 1)`. -/
theorem sum_cell_two (k : ℕ) : ∑ n ∈ cell 2 (k + 1), n + 3 * 2 ^ (k + 1) = 3 ^ (k + 2) := by
  have h1 : ∑ n ∈ cell 2 (k + 1), n = 3 * ∑ n ∈ smooth 2 k, n := by
    simpa using sum_cell_mul (MonoidHom.id ℕ) (r := 2) (by omega) k
  have h2 := sum_smooth_two k
  rw [h1, pow_succ 3 (k + 1)]
  omega

section Ring

variable [CommRing R] (f : ℕ →* R)

/-- The sums of the weights over the rows up to `r`, one coefficient for each column. -/
noncomputable def columnSeries (r : ℕ) : R⟦X⟧ := PowerSeries.mk fun k => ∑ n ∈ smooth r k, f n

/-- One more row is one more factor of the Euler product. -/
theorem columnSeries_succ (r : ℕ) :
    columnSeries f (r + 1) * (1 - C R (f (rowPrime (r + 1))) * X) = columnSeries f r := by
  have h : columnSeries f (r + 1) * (1 - C R (f (rowPrime (r + 1))) * X) =
      columnSeries f (r + 1) - C R (f (rowPrime (r + 1))) * (columnSeries f (r + 1) * X) := by
    ring
  rw [h]
  ext k
  rw [map_sub, coeff_C_mul]
  cases k with
  | zero => simp [columnSeries]
  | succ k =>
    rw [coeff_succ_mul_X]
    simp only [columnSeries, coeff_mk]
    rw [sum_smooth_mul f r k]
    ring

/-- The sums over the rows up to `r` are the Euler product over the first `r` primes:
times the product of the factors `1 - f p X` they give 1. -/
theorem columnSeries_mul_prod (r : ℕ) :
    columnSeries f r * ∏ i ∈ Finset.range r, (1 - C R (f (rowPrime (i + 1))) * X) = 1 := by
  induction r with
  | zero =>
    rw [Finset.prod_range_zero, mul_one]
    ext k
    cases k <;> simp [columnSeries]
  | succ r ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, mul_right_comm, columnSeries_succ, ih]

end Ring

end Multisets
