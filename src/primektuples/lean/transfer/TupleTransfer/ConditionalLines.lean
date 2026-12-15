import TupleTransfer.FixedPower

/-!
# Sharp affine lower bounds for the reciprocal on the positive integers

A cell has mass A and sum M of positive integer observations. Interpolate
at the two integers around M/A. These are aggregate formulas, including
the empty cell, so no lower bound for any individual cell is required.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v y i j n k : ℕ} {A M a b : ℝ}

def lineValue (k : ℕ) (A M : ℝ) :=
  ((2*k+1)*A - M) / ((k:ℝ)*(k+1))

theorem line_minorant (hk : 0 < k) (hn : 0 < n) :
    lineValue k 1 n ≤ 1 / (n:ℝ) := by
  have he : 0 ≤ ((n:ℝ)-k) * (n-(k+1:ℝ)) := by
    rcases le_or_gt n k with h|h
    · have h' : (n:ℝ) ≤ k := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h' : (k:ℝ)+1 ≤ n := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  rw [lineValue,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [he]

def pivot (A M : ℝ) := max 1 ⌊M/A⌋₊

def bestLine (A M : ℝ) := lineValue (pivot A M) A M

theorem pivot_pos (A M : ℝ) : 0 < pivot A M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem pivot_range (ha : 0 < A) (hm : A ≤ M) :
    (pivot A M:ℝ)*A ≤ M ∧ M ≤ ((pivot A M:ℝ)+1)*A := by
  have h : 1 ≤ M/A := (one_le_div ha).mpr hm
  have hp : 1 ≤ ⌊M/A⌋₊ := Nat.le_floor (by simpa using h)
  rw [pivot,max_eq_right hp]
  exact ⟨(le_div_iff₀ ha).mp (Nat.floor_le (zero_le_one.trans h)),
    (div_le_iff₀ ha).mp (Nat.lt_floor_add_one _).le⟩

/-- Among all affine minorants, the pivot gives the largest guarantee. -/
theorem bestLine_optimal (ha : 0 < A) (hm : A ≤ M)
    (hl : ∀ t : ℕ, 0 < t → a + b*t ≤ 1 / (t:ℝ)) :
    a*A + b*M ≤ bestLine A M := by
  let k := pivot A M
  have hk : 0 < k := pivot_pos _ _
  have hw : (k:ℝ)*A ≤ M ∧ M ≤ ((k:ℝ)+1)*A := pivot_range ha hm
  have h₁ := mul_le_mul_of_nonneg_right (hl k hk) (sub_nonneg.mpr hw.2)
  have h₂ := mul_le_mul_of_nonneg_right (hl (k+1) (by omega)) (sub_nonneg.mpr hw.1)
  push_cast at h₂
  change _ ≤ lineValue k A M
  calc
    _ ≤ 1/(k:ℝ) * (((k:ℝ)+1)*A-M) + 1/((k:ℝ)+1)*(M-k*A) := by linarith only [h₁,h₂]
    _ = _ := by unfold lineValue; field_simp; ring

theorem line_le_best (ha : 0 ≤ A) (hm : A ≤ M) (hz : A = 0 → M = 0)
    (hk : 0 < k) : lineValue k A M ≤ bestLine A M := by
  rcases ha.eq_or_lt with h|h
  · simp [← h,hz h.symm,bestLine,lineValue]
  have hl (t : ℕ) (ht : 0 < t) :
      (2*(k:ℝ)+1)/(k*(k+1:ℝ)) + (-1/(k*(k+1:ℝ)))*t ≤ 1/(t:ℝ) := by
    refine le_trans (le_of_eq ?_) (line_minorant hk ht)
    unfold lineValue
    ring
  exact le_trans (le_of_eq (by unfold lineValue; ring)) (bestLine_optimal h hm hl)

theorem bestLine_nn (ha : 0 ≤ A) (hm : A ≤ M) (hz : A = 0 → M = 0) :
    0 ≤ bestLine A M := by
  rcases ha.eq_or_lt with h|h
  · simp [← h,hz h.symm,bestLine,lineValue]
  simpa using bestLine_optimal (a := 0) (b := 0) h hm (fun t _ => by simp)

end
end TupleTransfer.Lower.Collision
