import Multisets.TwinCounts
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# When the diagonal fraction tends to zero

On the diagonal, m = r - 1 and t is the number of twins through the row prime.
The fraction with no qualifying pair is a ratio of binomial coefficients.
Writing it as a product separates the fixed-t limit from the case t → ∞.
-/

open Filter Topology

namespace Multisets

/-- Proportion of the diagonal cell with no pair having gcd immediately to the left. -/
noncomputable def zeroFraction (r : ℕ) : ℝ :=
  (frequency r r 0 : ℝ) / (cell r r).card

noncomputable def binomialRatio (m t : ℕ) : ℝ :=
  ((2*m-t).choose m : ℝ) / (2*m).choose m

noncomputable def ratioFactor (m i : ℕ) : ℝ :=
  ((m : ℝ) - i) / (2 * m - i)

variable {r m t i : ℕ}

theorem zeroFraction_eq (hr : 2 ≤ r) :
    zeroFraction r = binomialRatio (r-1) (twinCount (rowPrime r)) := by
  rw [zeroFraction, frequency_choose (by omega) hr (Nat.zero_le _),
    cell_card (by omega) (by omega), binomialRatio, show r+r-2 = 2*(r-1) by omega]
  simp

theorem binomialRatio_pos (ht : t ≤ m) : 0 < binomialRatio m t := by
  unfold binomialRatio
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

private theorem binomialRatio_step (hi : i < m) :
    binomialRatio m (i+1) = binomialRatio m i * ratioFactor m i := by
  have he := Nat.choose_mul_succ_eq (2*m-(i+1)) m
  rw [show 2*m-(i+1)+1 = 2*m-i by omega, show 2*m-i-m = m-i by omega] at he
  have hd : (2:ℝ)*m - i ≠ 0 := by
    have := (Nat.cast_lt.mpr hi : (i:ℝ) < m)
    have := (Nat.cast_nonneg i : (0:ℝ) ≤ i)
    linarith
  have hc : ((2*m).choose m : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega : m ≤ 2*m)) : (0:ℝ) < _).ne'
  have he' : ((2*m-(i+1)).choose m : ℝ) * (2*m - (i:ℝ)) =
      ((2*m-i).choose m : ℝ) * (m - (i:ℝ)) := by
    have he' := congrArg (Nat.cast : ℕ → ℝ) he
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : i ≤ 2*m),
      Nat.cast_sub hi.le, Nat.cast_mul, Nat.cast_ofNat] at he'
    exact he'
  unfold binomialRatio ratioFactor
  rw [div_mul_div_comm, div_eq_div_iff hc (mul_ne_zero hc hd)]
  rw [mul_comm _ (2*(m:ℝ) - i), ← mul_assoc, he']

theorem binomialRatio_prod (ht : t ≤ m) :
    binomialRatio m t = ∏ i ∈ Finset.range t, ratioFactor m i := by
  induction t with
  | zero =>
    have hpos := Nat.choose_pos (by omega : m ≤ 2*m)
    simp [binomialRatio, hpos.ne']
  | succ t ih =>
    rw [Finset.prod_range_succ, binomialRatio_step (by omega), ih (by omega)]

theorem ratioFactor_pos (hi : i < m) : 0 < ratioFactor m i := by
  have h := (Nat.cast_lt.mpr hi : (i:ℝ) < m)
  have := (Nat.cast_nonneg i : (0:ℝ) ≤ i)
  exact div_pos (by linarith) (by linarith)

theorem binomialRatio_le_half_pow (ht : t ≤ m) :
    binomialRatio m t ≤ (1/2 : ℝ)^t := by
  rw [binomialRatio_prod ht]
  calc
    _ ≤ ∏ _i ∈ Finset.range t, (1/2 : ℝ) := by
      apply Finset.prod_le_prod
      · intro i hi
        exact (ratioFactor_pos ((Finset.mem_range.mp hi).trans_le ht)).le
      · intro i hi
        have h := (Nat.cast_lt.mpr ((Finset.mem_range.mp hi).trans_le ht) : (i:ℝ) < m)
        have := (Nat.cast_nonneg i : (0:ℝ) ≤ i)
        unfold ratioFactor
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
    _ = _ := by simp

private theorem factor_limit (i : ℕ) :
    Tendsto (fun m => ratioFactor m i) atTop (𝓝 (1/2)) := by
  apply (tendsto_add_atTop_iff_nat i).mp
  refine ((tendsto_natCast_div_add_atTop ((i : ℝ)/2)).div_const 2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [ratioFactor, Nat.cast_add]
  have h : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have := (Nat.cast_nonneg i : (0:ℝ) ≤ i)
  rw [div_div, div_eq_div_iff (by positivity) (by linarith)]
  ring

theorem binomialRatio_limit (t : ℕ) :
    Tendsto (fun m => binomialRatio m t) atTop (𝓝 ((1/2 : ℝ)^t)) := by
  have h := tendsto_finset_prod (f := fun i m => ratioFactor m i)
    (a := fun _ => (1/2 : ℝ)) (Finset.range t) (fun i _ => factor_limit i)
  simp only [Finset.prod_const, Finset.card_range] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop t] with m hm
  exact (binomialRatio_prod hm).symm

theorem twinCount_tendsto (h : (setOf TwinStart).Infinite) :
    Tendsto (fun r => twinCount (rowPrime r)) atTop atTop := by
  apply tendsto_atTop_atTop_of_monotone
  · intro r s hrs
    exact Nat.count_monotone _ (Nat.sub_le_sub_right (rowPrime_mono hrs) 1)
  · intro N
    obtain ⟨r, hr, hlt⟩ := infinite_twins_iff.mp h N
    rw [column_two_count hr] at hlt
    exact ⟨r, hlt.le⟩

/-- If the set is finite, all its elements are eventually below the cutoff. -/
theorem twinCount_eventually (h : (setOf TwinStart).Finite) :
    ∀ᶠ r in atTop, twinCount (rowPrime r) = h.toFinset.card := by
  obtain ⟨B, hB⟩ := h.bddAbove
  filter_upwards [eventually_gt_atTop (B+1)] with r hr
  have hbound : B < rowPrime r - 1 := by
    cases r with
    | zero => omega
    | succ i =>
      have := Nat.add_two_le_nth_prime i
      rw [rowPrime]
      omega
  rw [twinCount, Nat.count_eq_card_filter_range]
  congr 1
  ext q
  rw [Finset.mem_filter, Finset.mem_range, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  exact and_iff_right_of_imp (fun hq => lt_of_le_of_lt (hB hq) hbound)

/-- In the finite case the limit is exactly 2 to the negative number of twin pairs. -/
theorem zeroFraction_finite_limit (h : (setOf TwinStart).Finite) :
    Tendsto zeroFraction atTop (𝓝 ((1/2 : ℝ)^h.toFinset.card)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine (binomialRatio_limit h.toFinset.card).congr' ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (twinCount_eventually h)
  filter_upwards [eventually_gt_atTop N] with m hm
  rw [zeroFraction_eq (by omega : 2 ≤ m+1), hN (m+1) (by omega), Nat.add_sub_cancel]

/-- Property 4. Infinitely many twins iff the fraction of diagonal entries
with zero qualifying representations tends to zero. -/
theorem infinite_twins_iff_zeroFraction :
    (setOf TwinStart).Infinite ↔ Tendsto zeroFraction atTop (𝓝 0) := by
  constructor
  · intro h
    have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).comp (twinCount_tendsto h)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards with r
      change 0 ≤ zeroFraction r
      unfold zeroFraction
      positivity
    · filter_upwards [eventually_ge_atTop 2] with r hr
      rw [zeroFraction_eq hr]
      exact binomialRatio_le_half_pow (twinCount_le (by omega : 1 ≤ r))
  · intro h hfin
    have he := tendsto_nhds_unique (zeroFraction_finite_limit hfin) h
    exact (by positivity : (0:ℝ) < (1/2:ℝ)^hfin.toFinset.card).ne' he

end Multisets
