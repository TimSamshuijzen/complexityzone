import Multisets.DiagonalRates

/-!
# The first two possible distances on the diagonal

Count entries by actual representations and prove the limiting dichotomy
from the prime-pair estimate. No infinitude hypothesis enters the rate
for joint failure.
-/

open Filter Topology
open scoped Classical

namespace Multisets

noncomputable def missTwoFraction (r : ℕ) : ℝ :=
  (missTwo r).card / ((cell r r).card : ℝ)

noncomputable def missBothFraction (r : ℕ) : ℝ :=
  (missBoth r).card / ((cell r r).card : ℝ)

noncomputable def conditionalMissFraction (r : ℕ) : ℝ :=
  (missBoth r).card / ((missOne r).card : ℝ)

/-- The minimum distance is one if a pair counted by gcdCount exists. -/
noncomputable def firstDistanceFraction (r : ℕ) : ℝ :=
  ((cell r r).filter (fun n => gcdCount r r n ≠ 0)).card / ((cell r r).card : ℝ)

/-- Minimum distance exactly two, excluding all entries with a closer gcd. -/
noncomputable def secondDistanceFraction (r : ℕ) : ℝ :=
  ((missOne r).filter (TwoColumns r r)).card / ((cell r r).card : ℝ)

private theorem ratio_rate {a b : ℕ → ℕ} (ha : ∀ r, 2 ≤ r → 0 < a r)
    (hb : ∀ r, 2 ≤ r → 0 < b r)
    (hla : Tendsto (fun r => Real.log (a r) / r) atTop (𝓝 0))
    (hlb : Tendsto (fun r => Real.log (b r) / r) atTop (𝓝 (Real.log 4))) :
    QuarterRate (fun r => (a r : ℝ) / b r) := by
  constructor
  · filter_upwards [eventually_ge_atTop 2] with r hr
    exact div_pos (Nat.cast_pos.mpr (ha r hr)) (Nat.cast_pos.mpr (hb r hr))
  have hl := hla.sub hlb
  rw [zero_sub] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with r hr
  rw [Real.log_div (Nat.cast_ne_zero.mpr (ha r hr).ne') (Nat.cast_ne_zero.mpr (hb r hr).ne'),
    sub_div]

private theorem pop_pos (r : ℕ) (hr : 2 ≤ r) : 0 < (cell r r).card := by
  rw [cell_card (by omega) (by omega)]
  exact Nat.choose_pos (by omega)

/-- Theorem 2 of the note, assuming density one of the prime graph. -/
theorem missTwo_rate (h : PairDensity) : QuarterRate missTwoFraction :=
  ratio_rate (a := fun r => (missTwo r).card) (b := fun r => (cell r r).card)
    (fun r hr => (missBoth_pos hr).trans_le (Finset.card_le_card (missBoth_subset r)))
    pop_pos (missTwo_log_limit h) cell_log_limit

theorem missBoth_rate (h : PairDensity) : QuarterRate missBothFraction :=
  ratio_rate (a := fun r => (missBoth r).card) (b := fun r => (cell r r).card)
    (fun _ hr => missBoth_pos hr) pop_pos (missBoth_log_limit h) cell_log_limit

theorem conditionalMiss_rate (h : PairDensity) (ht : SparseTwins) :
    QuarterRate conditionalMissFraction :=
  ratio_rate (a := fun r => (missBoth r).card) (b := fun r => (missOne r).card)
    (fun _ hr => missBoth_pos hr)
    (fun _ hr => (missBoth_pos hr).trans_le (Finset.card_le_card Finset.inter_subset_left))
    (missBoth_log_limit h) (missOne_log_limit ht)

theorem sparseTwins_of_finite (h : (setOf TwinStart).Finite) : SparseTwins := by
  refine (tendsto_const_nhds (x := (h.toFinset.card : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)) |>.congr' ?_
  filter_upwards [twinCount_eventually h] with r hr
  rw [hr]

theorem firstDistance_eq {r : ℕ} (hr : 2 ≤ r) :
    firstDistanceFraction r = 1 - zeroFraction r := by
  have he := Finset.filter_card_add_filter_neg_card_eq_card (s := cell r r)
    (fun n => gcdCount r r n = 0)
  rw [firstDistanceFraction, zeroFraction, frequency, eq_sub_iff_add_eq, ← add_div,
    ← Nat.cast_add, add_comm, he, div_self (Nat.cast_ne_zero.mpr (pop_pos r hr).ne')]

/-- An exact identity, including entries with no representation at any distance. -/
theorem secondDistance_eq (r : ℕ) :
    secondDistanceFraction r = zeroFraction r - missBothFraction r := by
  have he : (missOne r).filter (fun n => ¬TwoColumns r r n) = missBoth r := by
    ext n
    simp only [missBoth, missOne, missTwo, Finset.mem_inter, Finset.mem_filter]
    tauto
  have hc := Finset.filter_card_add_filter_neg_card_eq_card (s := missOne r) (TwoColumns r r)
  rw [he] at hc
  rw [secondDistanceFraction, missBothFraction, eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, hc]
  rfl

theorem firstDistance_finite (h : (setOf TwinStart).Finite) :
    Tendsto firstDistanceFraction atTop (𝓝 (1 - (1/2 : ℝ)^h.toFinset.card)) := by
  refine (tendsto_const_nhds.sub (zeroFraction_finite_limit h)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with r hr using (firstDistance_eq hr).symm

theorem secondDistance_finite (hd : PairDensity) (h : (setOf TwinStart).Finite) :
    Tendsto secondDistanceFraction atTop (𝓝 ((1/2 : ℝ)^h.toFinset.card)) := by
  have hl := (zeroFraction_finite_limit h).sub (missBoth_rate hd).tendsto
  rw [sub_zero] at hl
  exact hl.congr (fun r => (secondDistance_eq r).symm)

theorem infinite_twins_iff_firstDistance :
    (setOf TwinStart).Infinite ↔ Tendsto firstDistanceFraction atTop (𝓝 1) := by
  rw [infinite_twins_iff_zeroFraction]
  constructor
  · intro h
    have hl := (tendsto_const_nhds (x := (1:ℝ))).sub h
    rw [sub_zero] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with r hr using (firstDistance_eq hr).symm
  · intro h
    have hl := (tendsto_const_nhds (x := (1:ℝ))).sub h
    rw [sub_self] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with r hr
    rw [firstDistance_eq hr, sub_sub_cancel]

theorem infinite_twins_iff_secondDistance (hd : PairDensity) :
    (setOf TwinStart).Infinite ↔ Tendsto secondDistanceFraction atTop (𝓝 0) := by
  rw [infinite_twins_iff_zeroFraction]
  constructor
  · intro h
    have hl := h.sub (missBoth_rate hd).tendsto
    rw [sub_zero] at hl
    exact hl.congr (fun r => (secondDistance_eq r).symm)
  · intro h
    have hl := h.add (missBoth_rate hd).tendsto
    rw [add_zero] at hl
    exact hl.congr (fun r => by rw [secondDistance_eq, sub_add_cancel])

end Multisets
