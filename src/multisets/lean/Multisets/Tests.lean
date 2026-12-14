import Multisets.Main
import Multisets.DoubleRank
import Multisets.RowThree
import Multisets.TwinPrimes
import Multisets.Density
import Multisets.DiagonalSteps

/-!
# Examples from the grid

These examples use the same definitions of membership, position and
additive relations as the general theorems.
-/

namespace Multisets.Tests

/-- Row two, column three starts with 12, 18, 27. The sum is second in row three. -/
theorem next_row : AtRank 3 3 2 (12 + 18) := by
  have ha : AtRank 2 3 1 12 := by simpa using (first_two (r := 2) le_rfl 1).1
  have hb : AtRank 2 3 2 18 := by simpa using (first_two (r := 2) le_rfl 1).2
  have hc : InCell 2 3 27 := by simpa using two_threes (r := 2) le_rfl 0
  have h : HasThree 2 3 := ⟨12, 18, 27, ha.1, hb.1, hc, by decide, by decide⟩
  simpa using (first_two_sum h ha hb).2

/-- Row three, column two starts with 10, 15, 25. -/
theorem third : AtRank 3 2 3 (10 + 15) := by
  simpa using sum_column_two (r := 3) le_rfl

/-- Row three, column three starts with 20, 30, 45, 50. -/
theorem fourth : AtRank 3 3 3 45 ∧ AtRank 3 3 4 (20 + 30) := by
  simpa using third_fourth (r := 3) le_rfl 0

/-- The first double sum in row four, column three, is 175 at position eight. -/
theorem first_175 :
    IsLeast {x | DoubleSum 4 3 x} 175 ∧ AtRank 4 3 8 175 ∧
    SumPair 4 3 175 28 147 ∧ SumPair 4 3 175 70 105 := by
  have h := first_double_sum (r := 4) le_rfl 0
  simp at h
  exact ⟨h.1, by simpa using first_double_rank (r := 4) le_rfl 0,
    (h.2 28 147).mpr (by decide), (h.2 70 105).mpr (by decide)⟩

/-- In row five, column five the rank has stabilized at twelve. -/
theorem twelfth_1100 : AtRank 5 5 12 1100 := by
  simpa using first_double_rank (r := 5) (by decide) 2

/-- Both 45 and 50 occur in row three, column three, but only 50 is a sum. -/
theorem row_three_45_50 :
    (¬ ∃ a b, SumPair 3 3 45 a b) ∧ (∃ a b, SumPair 3 3 50 a b) := by
  rw [row_three_iff fourth.1.1, row_three_iff (show InCell 3 3 50 from fourth.2.1)]
  decide

/-- The two pairs of twin primes ending at or below 7 are (3,5) and (5,7). -/
theorem two_twins : (relations 4 2).card = 2 := by
  rw [column_two_count (by decide), rowPrime_four]
  decide

/-- In row four, column five at least ten of the 35 entries are double sums. -/
theorem ten_of_35 :
    (cell 4 5).card = 35 ∧ 10 ≤ (doubleEntries 4 5).card := by
  constructor
  · rw [cell_card (by decide) (by decide)]
    decide
  · have h := double_count_lower (r := 4) le_rfl 3
    rw [cell_card (by decide) (by decide)] at h
    exact h

/-- The row of 7 passes the maximum test, while the row of 11 fails it. -/
theorem largest_343 :
    (∀ a b, SumPair 4 3 343 a b ↔ a = 98 ∧ b = 245) ∧ ¬MaxIsSum 5 3 := by
  constructor
  · intro a b
    have h := largest_pair_iff (a := a) (b := b) (r := 3) (by decide) 1
    norm_num at h
    exact h
  · rw [max_is_sum_iff (r := 5) (by decide) 1, rowPrime_five]
    decide

/-- In the same cell, 175 and 245 both have two pairs, but only one of
the pairs for 175 has its gcd in column two. -/
theorem gcd_175_245 : gcdCount 4 3 175 = 1 ∧ gcdCount 4 3 245 = 2 := by
  have h245 : InCell 4 3 245 := by
    simpa using two_factors (r := 4) le_rfl 0 Nat.prime_five Nat.prime_seven (by decide) le_rfl
  rw [gcdCount_eq_hits first_175.1.1.1, gcdCount_eq_hits h245]
  unfold hits twinEnds
  rw [rowPrime_four]
  decide

/-- The diagonal cell (4,4) has frequencies 4, 12, 4 and mean 1. -/
theorem fourth_diagonal :
    frequency 4 4 0 = 4 ∧ frequency 4 4 1 = 12 ∧ frequency 4 4 2 = 4 ∧ gcdMean 4 4 = 1 := by
  rw [frequency_eq (by decide) (by decide), frequency_eq (by decide) (by decide),
    frequency_eq (by decide) (by decide), diagonal_mean (by decide), rowPrime_four,
    show twinCount 7 = 2 by decide]
  refine ⟨by decide, by decide, by decide, ?_⟩
  norm_num

/-- The step to 7 more than halves the fraction. The step to 11 raises it. -/
theorem diagonal_turn :
    zeroFraction 4 < zeroFraction 3 / 2 ∧ zeroFraction 4 < zeroFraction 5 := by
  constructor
  · apply zeroFraction_drop (r := 3) le_rfl
    rw [show 3 + 1 = 4 by decide, rowPrime_four]
    decide
  · apply zeroFraction_rise (r := 4) le_rfl
    rw [show 4 + 1 = 5 by decide, rowPrime_five]
    decide

end Multisets.Tests
