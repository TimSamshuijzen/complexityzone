import Multisets.Diagonal
import Multisets.Largest

/-!
# Consecutive diagonal cells

A newly completed pair increases the number of marks by exactly one.
Without a new pair the number of marks is constant and each factor in
the product for the zero fraction increases weakly, strictly at index 1.
-/

namespace Multisets

variable {r m t : ℕ}

private theorem twinEnds_step (r : ℕ) :
    twinEnds (r+1) =
      if TwinStart (rowPrime (r+1)-2) then insert (rowPrime (r+1)) (twinEnds r)
      else twinEnds r := by
  have hp := rowPrime_prime (by omega : 1 ≤ r+1)
  have hlt := rowPrime_lt_succ r
  ext q
  by_cases he : q = rowPrime (r+1)
  · subst q
    have hno : rowPrime (r+1) ∉ twinEnds r :=
      fun h => not_lt_of_ge (mem_twinEnds.mp h).2.2 hlt
    rw [mem_twinEnds]
    split
    · next h => exact iff_of_true ⟨hp, h.1, le_rfl⟩ (Finset.mem_insert_self _ _)
    · next h =>
      exact iff_of_false (fun hx => h ⟨hx.2.1, by rwa [Nat.sub_add_cancel hp.two_le]⟩) hno
  · have hh : q ∈ twinEnds (r+1) ↔ q ∈ twinEnds r := by
      rw [mem_twinEnds, mem_twinEnds]
      exact ⟨fun ⟨h, h', le⟩ => ⟨h, h', row_gap h (lt_of_le_of_ne le he)⟩,
        fun ⟨h, h', le⟩ => ⟨h, h', le.trans hlt.le⟩⟩
    split <;> simp [he, hh]

theorem twinCount_step (r : ℕ) :
    twinCount (rowPrime (r+1)) = twinCount (rowPrime r) +
      if TwinStart (rowPrime (r+1)-2) then 1 else 0 := by
  have hno : rowPrime (r+1) ∉ twinEnds r :=
    fun h => not_lt_of_ge (mem_twinEnds.mp h).2.2 (rowPrime_lt_succ r)
  rw [← card_twinEnds, ← card_twinEnds, twinEnds_step r]
  split <;> simp [hno]

private theorem choose_up (n m : ℕ) :
    ((n+1).choose (m+1) : ℝ) = ((n:ℝ)+1) * n.choose m / ((m:ℝ)+1) := by
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast (Nat.succ_mul_choose_eq n m).symm

/-- Adding a free factor and a new mark simultaneously. -/
theorem binomialRatio_next (ht : t ≤ m) :
    binomialRatio (m+1) (t+1) = binomialRatio m t *
      ((2*(m:ℝ)+1-t)/(2*(2*(m:ℝ)+1))) := by
  have hc : (2*(m+1)).choose (m+1) = 2 * (2*m+1).choose (m+1) := by
    have hs : (2*m+1).choose m = (2*m+1).choose (m+1) := by
      rw [← Nat.choose_symm (by omega : m ≤ 2*m+1), show 2*m+1-m = m+1 by omega]
    rw [show 2*(m+1) = 2*m+1+1 by omega, Nat.choose_succ_succ (2*m+1) m,
      Nat.succ_eq_add_one, hs, ← two_mul]
  have hpos : (0:ℝ) < (2*m).choose m := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  unfold binomialRatio
  rw [hc, show 2*(m+1)-(t+1) = (2*m-t)+1 by omega,
    choose_up, Nat.cast_mul, choose_up, Nat.cast_sub (by omega : t ≤ 2*m)]
  push_cast
  field_simp
  ring

private theorem factor_inc {i : ℕ} (hi : i < m) :
    ratioFactor m i ≤ ratioFactor (m+1) i := by
  have h := (Nat.cast_lt.mpr hi : (i:ℝ) < m)
  have := (Nat.cast_nonneg i : (0:ℝ) ≤ i)
  unfold ratioFactor
  push_cast
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem binomialRatio_rise (ht : t ≤ m) (h2 : 2 ≤ t) :
    binomialRatio m t < binomialRatio (m+1) t := by
  rw [binomialRatio_prod ht, binomialRatio_prod (by omega)]
  apply Finset.prod_lt_prod
  · intro i hi
    exact ratioFactor_pos ((Finset.mem_range.mp hi).trans_le ht)
  · intro i hi
    exact factor_inc ((Finset.mem_range.mp hi).trans_le ht)
  · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    have : (2:ℝ) ≤ m := by exact_mod_cast (h2.trans ht)
    unfold ratioFactor
    push_cast
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- The diagonal fraction is always positive at a finite row. -/
theorem zeroFraction_pos (hr : 2 ≤ r) : 0 < zeroFraction r := by
  rw [zeroFraction_eq hr]
  exact binomialRatio_pos (twinCount_le (by omega))

/-- Property 5, exact quotient at each newly completed twin pair. -/
theorem zeroFraction_ratio (hr : 2 ≤ r) (ht : TwinStart (rowPrime (r+1)-2)) :
    zeroFraction (r+1) / zeroFraction r =
      (2*(r:ℝ)-1-twinCount (rowPrime r)) / (2*(2*(r:ℝ)-1)) := by
  apply (div_eq_iff (zeroFraction_pos hr).ne').mpr
  rw [zeroFraction_eq (by omega : 2 ≤ r+1), zeroFraction_eq hr,
    twinCount_step r, if_pos ht,
    show r+1-1 = r-1+1 by omega,
    binomialRatio_next (twinCount_le (by omega)), mul_comm (binomialRatio _ _),
    Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, show 2*((r:ℝ)-1)+1 = 2*r-1 by ring]

private theorem twins_mono : Monotone (fun r => twinCount (rowPrime r)) :=
  fun _ _ h => Nat.count_monotone _ (Nat.sub_le_sub_right (rowPrime_mono h) 1)

/-- From row three onwards each new pair more than halves the fraction. -/
theorem zeroFraction_drop (hr : 3 ≤ r) (ht : TwinStart (rowPrime (r+1)-2)) :
    zeroFraction (r+1) < zeroFraction r / 2 := by
  have hr' : 2 ≤ r := by omega
  have hcount : 0 < twinCount (rowPrime r) :=
    lt_of_lt_of_le (by rw [rowPrime_three]; decide : 0 < twinCount (rowPrime 3)) (twins_mono hr)
  have hc : (0:ℝ) < twinCount (rowPrime r) := Nat.cast_pos.mpr hcount
  have hr3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have h : zeroFraction (r+1) / zeroFraction r < 1 / 2 := by
    rw [zeroFraction_ratio hr' ht, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact lt_of_lt_of_eq ((div_lt_iff₀ (zeroFraction_pos hr')).mp h) (by ring)

/-- From row four onwards the fraction strictly increases at every other step. -/
theorem zeroFraction_rise (hr : 4 ≤ r) (ht : ¬TwinStart (rowPrime (r+1)-2)) :
    zeroFraction r < zeroFraction (r+1) := by
  have hcount : 2 ≤ twinCount (rowPrime r) :=
    le_trans (by rw [rowPrime_four]; decide : 2 ≤ twinCount (rowPrime 4)) (twins_mono hr)
  rw [zeroFraction_eq (by omega : 2 ≤ r+1), zeroFraction_eq (by omega : 2 ≤ r),
    twinCount_step r, if_neg ht, add_zero, show r+1-1 = r-1+1 by omega]
  exact binomialRatio_rise (twinCount_le (by omega)) hcount

/-- The direction of the step detects the twin pair. -/
theorem diagonal_drop_iff (hr : 4 ≤ r) :
    zeroFraction (r+1) < zeroFraction r ↔ TwinStart (rowPrime (r+1)-2) := by
  constructor
  · intro h
    by_contra ht
    exact not_lt_of_ge h.le (zeroFraction_rise hr ht)
  · intro ht
    have := zeroFraction_drop (by omega : 3 ≤ r) ht
    have := zeroFraction_pos (by omega : 2 ≤ r)
    linarith

/-- The direction of a diagonal step and the maximum test in any fixed
column detect exactly the same rows. -/
theorem drop_iff_largest (hr : 4 ≤ r) (k : ℕ) :
    zeroFraction (r+1) < zeroFraction r ↔ MaxIsSum (r+1) (k+2) :=
  (diagonal_drop_iff hr).trans (max_is_sum_iff (by omega) k).symm

theorem infinite_twins_iff_drops :
    (setOf TwinStart).Infinite ↔
      {r | 4 ≤ r ∧ zeroFraction (r+1) < zeroFraction r}.Infinite := by
  rw [infinite_twins_iff_largest 0]
  constructor
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨r, ⟨_, hm⟩, hgt⟩ := h.exists_gt (N+5)
    obtain ⟨i, rfl⟩ : ∃ i, r = i+1 := ⟨r-1, by omega⟩
    have hi : 4 ≤ i := by omega
    exact ⟨i, ⟨hi, (drop_iff_largest hi 0).mpr hm⟩, by omega⟩
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨r, ⟨hr, hd⟩, hgt⟩ := h.exists_gt N
    exact ⟨r+1, ⟨by omega, (drop_iff_largest hr 0).mp hd⟩, by omega⟩

end Multisets
