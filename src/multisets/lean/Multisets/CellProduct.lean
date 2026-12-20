import Multisets.Squarefree
import Mathlib.Tactic.Ring

/-!
# The product of a cell

The numbers of a cell have no simple sum, but they do have a simple product:
a power of the row prime times a power of the primorial of the row, with
binomial coefficients as exponents. Every prime below the row prime occurs
equally often. As a consequence the geometric mean of cell `(r, k + 1)` is
the row prime times the primorial to the power `k / r`.
-/

namespace Multisets

variable {r k : ℕ}

/-- In the rows up to `r`, the numbers of a column multiply to a power of the primorial. -/
theorem prod_smooth (r k : ℕ) :
    ∏ n ∈ smooth r k, n = rowPrimorial r ^ (r + k - 1).choose r := by
  induction r generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ r ih =>
    induction k with
    | zero => simp
    | succ k hk =>
      rw [prod_smooth_succ, Finset.prod_mul_distrib, Finset.prod_const, ih, hk, smooth_card,
        Nat.multichoose_eq, rowPrimorial_succ, show r + (k + 1) - 1 = r + k by omega,
        show r + 1 + k - 1 = r + k by omega, show r + 1 + (k + 1) - 1 = r + k + 1 by omega,
        Nat.choose_succ_succ' (r + k) r, ← Nat.choose_symm_add (a := r) (b := k)]
      ring

/-- The numbers of a cell multiply to a power of the row prime times a power of
the primorial. -/
theorem prod_cell (hr : 1 ≤ r) (k : ℕ) :
    ∏ n ∈ cell r (k + 1), n =
      rowPrime r ^ (r + k - 1).choose k * rowPrimorial r ^ (r + k - 1).choose r := by
  rw [cell_eq_image hr, Finset.prod_image (fun _ _ _ _ h => mul_rowPrime_injective hr h),
    Finset.prod_mul_distrib, Finset.prod_const, prod_smooth, smooth_card, Nat.multichoose_eq]

/-- The geometric mean of cell `(r, k + 1)` is the row prime times the primorial to
the power `k / r`, stated without roots. -/
theorem prod_cell_pow (hr : 1 ≤ r) (k : ℕ) :
    (∏ n ∈ cell r (k + 1), n) ^ r =
      (rowPrime r ^ r * rowPrimorial r ^ k) ^ (cell r (k + 1)).card := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have h : (m + k).choose (m + 1) * (m + 1) = k * (m + k).choose k := by
    have h' := Nat.choose_succ_right_eq (m + k) m
    rw [Nat.add_sub_cancel_left, Nat.choose_symm_add] at h'
    rw [h', mul_comm]
  rw [prod_cell (by omega), cell_card_succ, show m + 1 + k - 1 = m + k by omega,
    mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, h, Nat.mul_comm (m + 1)]

end Multisets
