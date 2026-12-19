import BitstringSieve.Main

/-! # Counting gaps supplied by dilations

Each D up to X/246 produces a gap d = D * (2*j) at most X.
The pair (d,j) recovers D, even if several dilations give the same gap.
-/

open BitstringSieve Finset Filter
open scoped Classical Topology

namespace TupleGaps

/-- Count positive differences up to X that occur infinitely often
between primes. There is no consecutiveness requirement. -/
noncomputable def recurringGaps (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun d => InfinitelyManyPrimeTuples {0, d}

/-- At every finite cutoff one can equivalently count the patterns whose
prime-square windows are nonempty arbitrarily far out. -/
theorem recurringGaps_eq_windows (X : ℕ) :
    recurringGaps X = (Icc 1 X).filter fun d => WindowSupply {0, d} := by
  ext d
  simp only [recurringGaps, mem_filter, windowSupply_iff]

theorem count_of_multiples
    (hm : ∀ {D : ℕ}, 0 < D → ∃ j ∈ Icc 1 123, InfinitelyManyPrimeTuples {0, D * (2 * j)})
    (X : ℕ) : X / 246 ≤ (recurringGaps X).card * 123 := by
  let S := (recurringGaps X) ×ˢ Icc (1 : ℕ) 123
  have hs : Icc 1 (X / 246) ⊆ S.image (fun dj => dj.1 / (2 * dj.2)) := by
    intro D hD
    obtain ⟨hl, hu⟩ := mem_Icc.mp hD
    obtain ⟨j, hj, hp⟩ := hm hl
    have hj' := mem_Icc.mp hj
    have hpos : 0 < 2 * j := by omega
    have hx : D * (2 * j) ≤ X :=
      (Nat.mul_le_mul_left D (show 2 * j ≤ 246 by omega)).trans
        ((Nat.le_div_iff_mul_le (by decide : 0 < 246)).mp hu)
    have hd : D * (2 * j) ∈ recurringGaps X :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hl hpos, hx⟩, hp⟩
    exact mem_image.mpr ⟨(D * (2 * j), j), mem_product.mpr ⟨hd, hj⟩,
      Nat.mul_div_cancel D hpos⟩
  have h := (card_le_card hs).trans card_image_le
  simpa [S, card_product, Nat.card_Icc] using h

/-- The lower natural density uses all positive integers as denominator. -/
theorem density_of_count
    (hc : ∀ X : ℕ, X / 246 ≤ (recurringGaps X).card * 123) :
    1 / 30258 ≤ liminf (fun X : ℕ => ((recurringGaps X).card : ℝ) / X) atTop := by
  let f := fun X : ℕ => ((recurringGaps X).card : ℝ) / X
  have hf : atTop.IsBoundedUnder (· ≤ ·) f := by
    refine ⟨1, eventually_map.mpr ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hx
    have h : (recurringGaps X).card ≤ X := by
      simpa only [recurringGaps, Nat.card_Icc, Nat.add_sub_cancel] using
        (card_le_card (filter_subset (fun d => InfinitelyManyPrimeTuples {0, d}) (Icc 1 X)))
    exact (div_le_one (by exact_mod_cast hx : (0 : ℝ) < X)).mpr (Nat.cast_le.mpr h)
  have ht : Tendsto (fun X : ℕ => 1 / 30258 - 1 / (X : ℝ)) atTop (𝓝 (1 / 30258)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ) / 30258)).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [← ht.liminf_eq]
  refine liminf_le_liminf ?_ ht.isBoundedUnder_ge hf.isCoboundedUnder_flip
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hx
  have he : X ≤ (recurringGaps X).card * 30258 + 245 := by
    have := hc X
    omega
  have he' : (X : ℝ) ≤ ((recurringGaps X).card : ℝ) * 30258 + 245 := by exact_mod_cast he
  have hx' : (0 : ℝ) < X := by exact_mod_cast hx
  change 1 / 30258 - 1 / (X : ℝ) ≤ ((recurringGaps X).card : ℝ) / X
  field_simp
  linarith only [he']

end TupleGaps
