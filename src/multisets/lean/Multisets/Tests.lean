import Multisets.Main

/-!
# Examples from the grid

These check one instance of each branch, using the same definitions of
membership and rank as the general theorem.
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

end Multisets.Tests
