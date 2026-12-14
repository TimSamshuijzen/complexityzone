import Multisets.Relations
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Almost every entry has two representations in a fixed row from four on

Multiplication by 25 embeds a whole cell into the set of double sums two
columns later. The exact ratio of the two populations tends to one.
-/

open Filter Topology

namespace Multisets

variable {r k n : ℕ}

open scoped Classical in
/-- The entries in a cell with at least two distinct pairs of addends there. -/
noncomputable def doubleEntries (r k : ℕ) : Finset ℕ :=
  (cell r k).filter (DoubleSum r k)

@[simp] theorem mem_doubleEntries : n ∈ doubleEntries r k ↔ DoubleSum r k n := by
  classical
  rw [doubleEntries, Finset.mem_filter, mem_cell]
  exact and_iff_right_of_imp (fun h => h.1)

/-- The construction 4 + 21 = 10 + 15 = 25 works with every entry as multiplier. -/
theorem double_of_entry (hr : 4 ≤ r) (hn : InCell r k n) :
    DoubleSum r (k + 2) (25 * n) := by
  have h7 := seven_le_rowPrime hr
  have pair {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hx7 : x ≤ 7) (hy7 : y ≤ 7) :
      InCell r (k + 2) (x * y * n) := by
    rw [mul_assoc]
    exact (hn.mul_prime hy (hy7.trans h7)).mul_prime hx (hx7.trans h7)
  have hn' := hn.pos
  refine ⟨pair Nat.prime_five Nat.prime_five (by decide) (by decide),
    4*n, 21*n, 10*n, 15*n, ?_, ?_, by omega⟩
  · exact ⟨pair Nat.prime_two Nat.prime_two (by decide) (by decide),
      pair Nat.prime_three Nat.prime_seven (by decide) le_rfl, by omega, by omega⟩
  · exact ⟨pair Nat.prime_two Nat.prime_five (by decide) (by decide),
      pair Nat.prime_three Nat.prime_five (by decide) (by decide), by omega, by omega⟩

/-- Every multiple of 25 in the cell comes from the cell two columns earlier. -/
theorem double_of_dvd_twentyfive (hr : 4 ≤ r) (hn : InCell r k n) (hd : 25 ∣ n) :
    DoubleSum r k n := by
  have h5 : 5 < rowPrime r := by
    have h7 := seven_le_rowPrime hr
    omega
  obtain ⟨y, hy, he⟩ := hn.remove_smaller Nat.prime_five h5 (by omega)
  obtain ⟨x, hx, he'⟩ := hy.remove_smaller Nat.prime_five h5 (by omega)
  have hk : 2 ≤ k := by
    obtain ⟨_, l, hl, _⟩ := inCell_iff.mp hy
    omega
  have h := double_of_entry hr hx
  rwa [show k - 1 - 1 + 2 = k by omega, show 25 * x = n by omega] at h

theorem double_count_lower (hr : 4 ≤ r) (k : ℕ) :
    (cell r k).card ≤ (doubleEntries r (k + 2)).card := by
  refine Finset.card_le_card_of_injOn (25 * ·) ?_ ?_
  · exact fun _ hx => mem_doubleEntries.mpr (double_of_entry hr (mem_cell.mp hx))
  · exact fun _ _ _ _ h => Nat.mul_left_cancel (by decide : 0 < 25) h

noncomputable def doubleFraction (r k : ℕ) : ℝ :=
  (doubleEntries r k).card / ((cell r k).card : ℝ)

private theorem cell_pos (hr : 1 ≤ r) (hk : 1 ≤ k) : 0 < ((cell r k).card : ℝ) := by
  rw [Nat.cast_pos, cell_card hr hk]
  exact Nat.choose_pos (by omega)

private theorem successive_ratio (s m : ℕ) :
    ((cell (s + 1) (m + 1)).card : ℝ) / (cell (s + 1) (m + 2)).card =
    ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + s) := by
  apply (div_eq_div_iff (cell_pos (by omega) (by omega)).ne' (by positivity)).mpr
  rw [cell_card (by omega) (by omega), cell_card (by omega) (by omega),
    show s + 1 + (m + 1) - 2 = s + m by omega,
    show s + 1 + (m + 2) - 2 = s + m + 1 by omega,
    show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega,
    ← Nat.cast_add, show m + 1 + s = s + m + 1 by omega]
  exact_mod_cast (by
    rw [mul_comm, mul_comm (m + 1)]
    exact Nat.succ_mul_choose_eq (s + m) m :
    (s + m).choose m * (s + m + 1) = (m + 1) * (s + m + 1).choose (m + 1))

/-- The finite lower bound in column m+3, as a product of consecutive ratios. -/
theorem double_fraction_lower (hr : 4 ≤ r) (m : ℕ) :
    (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + (r - 1 : ℕ))) *
    (((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) + (r - 1 : ℕ))) ≤
      doubleFraction r (m + 3) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← successive_ratio s m, ← successive_ratio s (m + 1)]
  have hp := cell_pos (r := s + 1) (k := m + 2) (by omega) (by omega)
  rw [div_mul_div_comm, mul_comm ((cell (s + 1) (m + 1)).card : ℝ),
    mul_div_mul_left _ _ hp.ne']
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (double_count_lower hr (m + 1)))
    (Nat.cast_nonneg _)

theorem double_fraction_le_one (hr : 1 ≤ r) (hk : 1 ≤ k) :
    doubleFraction r k ≤ 1 := by
  classical
  apply (div_le_one (cell_pos hr hk)).mpr
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))

/-- Property 6. The limit is along all columns, for each fixed row r ≥ 4. -/
theorem double_fraction_tendsto (hr : 4 ≤ r) :
    Tendsto (doubleFraction r) atTop (𝓝 1) := by
  have ht := tendsto_natCast_div_add_atTop (((r - 1 : ℕ) : ℝ))
  have hl := ((tendsto_add_atTop_iff_nat 1).mpr ht).mul
    ((tendsto_add_atTop_iff_nat 2).mpr ht)
  rw [one_mul] at hl
  apply (tendsto_add_atTop_iff_nat 3).mp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (double_fraction_lower hr) (fun m => double_fraction_le_one (by omega) (by omega))

end Multisets
