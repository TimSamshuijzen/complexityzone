import ChenPairs.Quotient

/-! # A uniform upper sieve at the quotient scale

The level is y^0.499, the odd sieve primes end at y^0.2 and the
Rosser parameter tends to 2.495. The shift may depend on y and q.
-/

open Chen Chen.LinearSieve Chen.BombieriVinogradov Finset Filter
open scoped Classical Topology

namespace ChenPairs.Sieve

noncomputable section

private def level := powerSieveCutoff 0.499

private def parameter (y : ℕ) :=
  sieveParameter (level y) ((rowCutoff y : ℝ) + 1)

private theorem level_top : Tendsto level atTop atTop :=
  powerSieveCutoff_tendsto _ (by norm_num)

private theorem cutoff_top : Tendsto rowCutoff atTop atTop :=
  powerSieveCutoff_tendsto _ (by norm_num)

private theorem parameter_limit : Tendsto parameter atTop (𝓝 2.495) := by
  have ht := (log_powerSieveCutoff_div_log_tendsto 0.499 (by norm_num)).div
    (log_powerSieveCutoff_succ_div_log_tendsto (1 / 5) (by norm_num)) (by norm_num)
  rw [show (0.499 : ℝ) / (1 / 5) = 2.495 by norm_num] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with y hy
  have hl := (Real.log_pos (by exact_mod_cast (show 1 < y by omega) : (1 : ℝ) < y)).ne'
  simp only [Pi.div_apply, parameter, sieveParameter, level, rowCutoff]
  field_simp

private theorem product_limit :
    Tendsto (fun y => fullPrimeSieveProduct (rowCutoff y) * Real.log y) atTop
      (𝓝 (10 * Real.exp (-Real.eulerMascheroniConstant) * chenConst 1)) := by
  have ht := (fullPrimeSieveProduct_log_tendsto.comp cutoff_top).div
    (log_powerSieveCutoff_div_log_tendsto (1 / 5) (by norm_num)) (by norm_num)
  rw [show 2 * Real.exp (-Real.eulerMascheroniConstant) * chenConst 1 / (1 / 5) =
    10 * Real.exp (-Real.eulerMascheroniConstant) * chenConst 1 by ring] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ), cutoff_top.eventually (eventually_ge_atTop 2)]
    with y hy hz
  have hl := (Real.log_pos (by exact_mod_cast (show 1 < y by omega) : (1 : ℝ) < y)).ne'
  have hz' := (Real.log_pos (by exact_mod_cast (show 1 < rowCutoff y by omega) :
    (1 : ℝ) < rowCutoff y)).ne'
  change fullPrimeSieveProduct (rowCutoff y) * Real.log (rowCutoff y) /
    (Real.log (rowCutoff y) / Real.log y) = _
  field_simp

private def profile (y : ℕ) :=
  fullPrimeSieveProduct (rowCutoff y) *
    (2 * Real.exp Real.eulerMascheroniConstant / parameter y +
      0.001 * Real.exp Real.eulerMascheroniConstant)

private theorem profile_limit :
    Tendsto (fun y : ℕ => profile y * Real.log y) atTop
      (𝓝 ((4 / 0.499 + 0.01) * chenConst 2)) := by
  have hc : chenConst 1 = chenConst 2 := by
    norm_num [chenConst, Nat.prime_two.primeFactors, filter_singleton]
  have ht := product_limit.mul
    (((tendsto_const_nhds (x := 2 * Real.exp Real.eulerMascheroniConstant)).div
      parameter_limit (by norm_num)).add_const (0.001 * Real.exp Real.eulerMascheroniConstant))
  rw [show 10 * Real.exp (-Real.eulerMascheroniConstant) * chenConst 1 *
      (2 * Real.exp Real.eulerMascheroniConstant / 2.495 +
       0.001 * Real.exp Real.eulerMascheroniConstant) =
      (4 / 0.499 + 0.01) * chenConst 2 by
        rw [Real.exp_neg, hc]
        have := (Real.exp_pos Real.eulerMascheroniConstant).ne'
        field_simp
        ring] at ht
  exact ht.congr (fun y => by dsimp [profile]; ring)

private theorem rosser_upper :
    ∀ᶠ y : ℕ in atTop, rosserEval (rowPrimes y) primeDensity (rowCutoff y + 1) true
      (level y) ≤ profile y := by
  have ht : Tendsto (fun y : ℕ => (level y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp level_top
  filter_upwards [ht.eventually (eventually_rosser_upper_polynomial_calibrated 2 3
    (0.001 * Real.exp Real.eulerMascheroniConstant) (by norm_num) (by norm_num)
    (by norm_num) (by positivity)), cutoff_top.eventually (eventually_ge_atTop 2),
    parameter_limit.eventually (Icc_mem_nhds (by norm_num : (2 : ℝ) < 2.495)
      (by norm_num : (2.495 : ℝ) < 3))] with y he hz hs
  have h := he (rowCutoff y) hz hs.1 hs.2 (rowPrimes y)
    (fun s hp => (rowPrime_data hp).1) (fun s hp => (rowPrime_data hp).2.1)
  rw [sieveProduct_eq_filtered_prod, filter_eq_self.mpr
    (fun s hp => Nat.lt_succ_iff.mpr (rowPrime_data hp).2.2)] at h
  exact h

theorem gap_constant_pos : 0 < chenConst 2 :=
  twinConst_pos.trans_le (twinConst_le_chenConst 2)

private theorem ordinary_bound (C : ℝ) :
    ∀ᶠ y : ℕ in atTop,
      ((y : ℝ) * profile y + C * y / Real.log y ^ 2) / Real.log (countCutoff y) +
        ⌈countCutoff y⌉₊ ≤ 8.05 * mainTerm 2 y := by
  have he : Tendsto (fun y : ℕ => C / Real.log y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht := ((profile_limit.add he).mul log_div_log_countCutoff_tendsto).add
    ceil_countCutoff_normalized_tendsto
  simp only [add_zero, mul_one] at ht
  have hb : (4 / 0.499 + 0.01) * chenConst 2 < 8.05 * chenConst 2 :=
    mul_lt_mul_of_pos_right (by norm_num) gap_constant_pos
  filter_upwards [ht.eventually (gt_mem_nhds hb), eventually_ge_atTop (2 : ℕ),
    eventually_log_countCutoff 0.5 (by norm_num) (by norm_num)] with y h hy hc
  have hy' : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hl := Real.log_pos (by exact_mod_cast (show 1 < y by omega) : (1 : ℝ) < y)
  have hl' := Real.log_pos hc.1
  change (profile y * Real.log y + C / Real.log y) * (Real.log y / Real.log (countCutoff y)) +
    (⌈countCutoff y⌉₊ : ℝ) * Real.log y ^ 2 / y < 8.05 * chenConst 2 at h
  have hn := mul_le_mul_of_nonneg_right h.le (show 0 ≤ (y : ℝ) / Real.log y ^ 2 by positivity)
  unfold mainTerm
  convert hn using 1
  · rfl
  · field_simp
  · ring

/-- Uniform in the shift, including representatives much larger than y.
The only dependence on H in the analytic error is the choice of residues. -/
theorem sifted_upper :
    ∀ᶠ y : ℕ in atTop, ∀ H : ℕ, H.Coprime (∏ s ∈ rowPrimes y, s) →
      ((primeShiftSiftedPrimes H y (rowPrimes y)).card : ℝ) ≤ 8.05 * mainTerm 2 y := by
  obtain ⟨B, C, _, _, he⟩ := thetaStatement_reduced_errors
    (thetaStatement_of_statement bombieriVinogradov) 2 (by norm_num)
  filter_upwards [he, eventually_powerSieveCutoff_le_bv_level 0.499 (by norm_num) B,
    level_top.eventually (eventually_ge_atTop 2), rosser_upper, ordinary_bound C,
    eventually_log_countCutoff 0.5 (by norm_num) (by norm_num)] with y herr hQ hD hR hB hT
  intro H hcop
  have h := (primeShift_rosser_bounds H y (rowPrimes y)
    (fun s hp => (rowPrime_data hp).1) (fun s hp => (rowPrime_data hp).2.1)
    hcop (rowCutoff y + 1) (fun s hp => Nat.lt_succ_iff.mpr (rowPrime_data hp).2.2)
    (level y) (by exact_mod_cast (show 1 < level y by omega)) (level y) le_rfl).2
  have he' := herr (level y) hQ (negativeResidue H)
  rw [Real.rpow_two] at he'
  have hu := h.trans (add_le_add (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg y)) he')
  rw [primeShiftSiftedSum_eq_sum_log] at hu
  let S := primeShiftSiftedPrimes H y (rowPrimes y)
  have hs : (S.filter fun r : ℕ => (r : ℝ) < countCutoff y) ⊆ range ⌈countCutoff y⌉₊ :=
    fun r hr => mem_range.mpr (Nat.lt_ceil.mpr (mem_filter.mp hr).2)
  have hsmall := card_le_card hs
  rw [card_range] at hsmall
  refine (card_le_sum_log_div_log_add_small S (countCutoff y)
    (fun r hr => (mem_filter.mp hr).2.1.pos) hT.1).trans (le_trans ?_ hB)
  exact add_le_add (div_le_div_of_nonneg_right hu (Real.log_pos hT.1).le)
    (Nat.cast_le.mpr hsmall)

end
end ChenPairs.Sieve
