import Multisets.SupportBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Central

/-!
# Exponential rates on the diagonal

The combinatorial input is the finite weighted inequality in SupportBound.
All prime-distribution assumptions are explicit arguments. Logarithms are
natural, and a rate of -log 4 means a fraction of size 4^(-r+o(r)).
-/

open Filter Topology

namespace Multisets

/-- Missing ordered pairs, including the diagonal, have density zero. -/
def PairDensity : Prop :=
  Tendsto (fun r => ((missingPairs r).card : ℝ) / (r : ℝ)^2) atTop (𝓝 0)

/-- Only used for the sharp rate conditional on missing distance one. -/
def SparseTwins : Prop :=
  Tendsto (fun r => (twinCount (rowPrime r) : ℝ) / r) atTop (𝓝 0)

/-- A positive sequence with the indicated exponential decay. -/
def QuarterRate (f : ℕ → ℝ) : Prop :=
  (∀ᶠ r in atTop, 0 < f r) ∧
  Tendsto (fun r => Real.log (f r) / r) atTop (𝓝 (-Real.log 4))

theorem QuarterRate.tendsto {f : ℕ → ℝ} (h : QuarterRate f) : Tendsto f atTop (𝓝 0) := by
  have hn : -Real.log 4 < 0 := neg_neg_of_pos (Real.log_pos (by norm_num))
  have hl := tendsto_natCast_atTop_atTop.atTop_mul_neg hn h.2
  refine (Real.tendsto_exp_atBot.comp hl).congr' ?_
  filter_upwards [h.1, eventually_gt_atTop 0] with r hr hpos
  change Real.exp (r * (Real.log (f r) / r)) = f r
  rw [mul_div_cancel₀ _ (by positivity : (r:ℝ) ≠ 0), Real.exp_log hr]

theorem supportBound_limit (h : PairDensity) :
    Tendsto (fun r => (supportBound r : ℝ) / r) atTop (𝓝 0) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp h
  simp only [Function.comp_def, Real.sqrt_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · filter_upwards with r
    change 0 ≤ (supportBound r : ℝ) / r
    positivity
  filter_upwards with r
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : supportBound r * supportBound r ≤ (missingPairs r).card :=
    Nat.le_sqrt.mp (min_le_right _ _)
  have he' : (supportBound r : ℝ)^2 ≤ (missingPairs r).card := by
    rw [sq]; exact_mod_cast he
  simpa only [Real.sqrt_sq (Nat.cast_nonneg _)] using Real.sqrt_le_sqrt he'

private theorem missTwo_pos {r : ℕ} (hr : 2 ≤ r) : 0 < (missTwo r).card :=
  (missBoth_pos hr).trans_le (Finset.card_le_card (missBoth_subset r))

/-- The number of entries missing distance two grows subexponentially. -/
theorem missTwo_log_limit (h : PairDensity) :
    Tendsto (fun r => Real.log (missTwo r).card / r) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop 2] with r hr
    exact hb.trans_le (div_nonneg (Real.log_nonneg (by exact_mod_cast missTwo_pos hr))
      (Nat.cast_nonneg _))
  intro b hb
  let z := min (b/4) 1
  have hz : 0 < z := by unfold z; positivity
  have hz1 : z ≤ 1 := min_le_right _ _
  have hzb : 2*z < b := by linarith [show z ≤ b/4 from min_le_left _ _]
  have hl := (tendsto_const_nhds (x := 2*z)).sub
    ((supportBound_limit h).mul_const (2 * Real.log z))
  rw [zero_mul, sub_zero] at hl
  filter_upwards [hl.eventually_lt_const hzb, eventually_ge_atTop 3] with r hr hr3
  have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hm : (0:ℝ) < (missTwo r).card := by exact_mod_cast missTwo_pos (r := r) (by omega)
  have hw := Real.log_le_log (by positivity) (missTwo_weighted hr3 hz hz1)
  rw [Real.log_mul hm.ne' (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow] at hw
  push_cast at hw
  have ht := Real.log_le_sub_one_of_pos (show 0 < z+1 by positivity)
  have hu : ((r-1:ℕ) : ℝ) * Real.log (z+1) ≤ r * z :=
    mul_le_mul (by exact_mod_cast Nat.sub_le r 1) (by linarith) (Real.log_nonneg (by linarith)) hr0.le
  refine lt_of_le_of_lt ?_ hr
  rw [div_mul_eq_mul_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ hr0]
  linarith

theorem missBoth_log_limit (h : PairDensity) :
    Tendsto (fun r => Real.log (missBoth r).card / r) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (missTwo_log_limit h) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with r hr
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast missBoth_pos hr)) (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop 2] with r hr
  exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (missBoth_pos hr))
    (Nat.cast_le.mpr (Finset.card_le_card (missBoth_subset r)))) (Nat.cast_nonneg _)

/-- Removing o(r) marks from the available primes preserves the exponential
growth rate of the diagonal population. -/
private theorem population_limit {t : ℕ → ℕ}
    (ht : Tendsto (fun r => (t r : ℝ) / r) atTop (𝓝 0)) :
    Tendsto (fun r => Real.log ((2*(r-1)-t r).choose (r-1)) / r)
      atTop (𝓝 (Real.log 4)) := by
  have hone : Tendsto (fun r : ℕ => (1:ℝ) / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun r : ℕ => ((r-1:ℕ) : ℝ) / r) atTop (𝓝 1) := by
    refine (show Tendsto (fun r : ℕ => 1 - (1:ℝ)/r) atTop (𝓝 1) by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hone).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [Nat.cast_sub hr, Nat.cast_one, sub_div, div_self (by positivity : (r:ℝ) ≠ 0)]
  have he := hm.sub ht
  rw [sub_zero] at he
  have hl : Tendsto (fun r : ℕ => Real.log (r:ℝ) / r) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hb := (he.mul_const (Real.log 4)).sub hl
  rw [one_mul, sub_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds ?_ ?_
  · filter_upwards [he.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
      eventually_ge_atTop 10] with r hlarge hr
    have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    rw [← sub_div, lt_div_iff₀ hr0] at hlarge
    have h4 : 4 ≤ r-1-t r := by
      have hh : (t r : ℝ) + 4 ≤ ((r-1:ℕ):ℝ) := by
        linarith [show (10:ℝ) ≤ r by exact_mod_cast hr]
      have : t r + 4 ≤ r-1 := by exact_mod_cast hh
      omega
    let m := r-1-t r
    have hc : 4^m ≤ r * (2*(r-1)-t r).choose (r-1) := by
      apply (Nat.four_pow_lt_mul_centralBinom m h4).le.trans
      apply Nat.mul_le_mul (by unfold m; omega)
      rw [Nat.centralBinom_eq_two_mul_choose,
        ← Nat.choose_symm (show r-1 ≤ 2*(r-1)-t r by omega),
        show 2*(r-1)-t r-(r-1) = m by unfold m; omega]
      exact Nat.choose_le_choose _ (by unfold m; omega)
    have hc' : (4:ℝ)^m ≤ (r:ℝ) * ((2*(r-1)-t r).choose (r-1) : ℝ) := by exact_mod_cast hc
    have hpos : (0:ℝ) < ((2*(r-1)-t r).choose (r-1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hh := Real.log_le_log (by positivity) hc'
    rw [Real.log_pow, Real.log_mul hr0.ne' hpos.ne'] at hh
    unfold m at hh
    rw [Nat.cast_sub (show t r ≤ r-1 by omega)] at hh
    rw [← sub_div, div_mul_eq_mul_div, ← sub_div, div_le_div_iff_of_pos_right hr0]
    linarith
  · filter_upwards [he.eventually_const_lt (by norm_num : (0:ℝ) < 1),
      eventually_ge_atTop 2] with r hlarge hr
    have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    rw [← sub_div, lt_div_iff₀ hr0, zero_mul] at hlarge
    have hlt : t r < r-1 := by exact_mod_cast (sub_pos.mp hlarge)
    have hc : (2*(r-1)-t r).choose (r-1) ≤ 4^r := by
      rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]
      exact (Nat.choose_le_two_pow _ _ (by omega)).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [div_le_iff₀ hr0, mul_comm (Real.log 4), ← Real.log_pow]
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by exact_mod_cast hc)

theorem cell_log_limit :
    Tendsto (fun r => Real.log (cell r r).card / r) atTop (𝓝 (Real.log 4)) := by
  have ht : Tendsto (fun r : ℕ => ((0:ℕ) : ℝ) / r) atTop (𝓝 0) := by simp
  refine (population_limit (t := fun _ => 0) ht).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  rw [cell_card hr hr, Nat.sub_zero, show r+r-2 = 2*(r-1) by omega]

theorem missOne_log_limit (h : SparseTwins) :
    Tendsto (fun r => Real.log (missOne r).card / r) atTop (𝓝 (Real.log 4)) := by
  refine (population_limit (t := fun r => twinCount (rowPrime r)) h).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with r hr
  change _ = Real.log (frequency r r 0) / r
  rw [frequency_choose (by omega) hr (Nat.zero_le _), show r+r-2 = 2*(r-1) by omega]
  simp

end Multisets
