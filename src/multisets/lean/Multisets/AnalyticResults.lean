import Multisets.FixedResidues
import Multisets.FixedArcs

/-!
# Consequences for the diagonal and for the two possible centers

The prime counting and fixed-modulus inputs have proofs. The two
prime-product estimates are still explicit hypotheses where needed.
-/

open Filter Topology Finset

namespace Multisets

/-- All ordered pairs for which neither choice a = s nor a = t works. -/
noncomputable def noCenters (r : ℕ) :=
  (rowPrimes r \ twinEnds r) ×ˢ (rowPrimes r \ twinEnds r)

theorem mem_noCenters {r s t : ℕ} (hs : s ∈ rowPrimes r) (ht : t ∈ rowPrimes r) :
    (s,t) ∈ noCenters r ↔
      (¬ ∃ b ∈ rowPrimes r, ∃ c ∈ rowPrimes r, s*t = 2*s + b*c) ∧
      (¬ ∃ b ∈ rowPrimes r, ∃ c ∈ rowPrimes r, s*t = 2*t + b*c) := by
  rw [center_iff hs ht,mul_comm s t,center_iff ht hs]
  simp [noCenters,hs,ht,and_comm]

/-- The two forbidden-center conditions hold simultaneously for
a proportion tending to one, even without any approximation estimates. -/
theorem noCenters_limit :
    Tendsto (fun r => ((noCenters r).card : ℝ)/(r:ℝ)^2) atTop (𝓝 1) := by
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub sparseTwins).pow 2
  rw [sub_zero,one_pow] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hc : (rowPrimes r \ twinEnds r).card + twinCount (rowPrime r) = r := by
    rw [← card_twinEnds,card_sdiff_add_card_eq_card (twinEnds_subset r),card_rowPrimes hr]
  have he : 1 - (twinCount (rowPrime r) : ℝ) / r =
      ((rowPrimes r \ twinEnds r).card:ℝ) / r := by
    rw [sub_eq_iff_eq_add,← add_div,← Nat.cast_add,hc,div_self (by positivity : (r:ℝ) ≠ 0)]
  rw [he,div_pow,noCenters,card_product,Nat.cast_mul,sq]

theorem density_of_circle (h : CircleEstimates) : PairDensity :=
  pairDensity_of_estimates primeScaling h

theorem density_of_fixed (h : FixedIntervalEstimate) : PairDensity :=
  pairDensity_of_fixed primeScaling h

/-- Failure at distance two, simultaneous failure and conditional failure
all have the same exponential rate under the one graph hypothesis. -/
theorem rates_of_density (h : PairDensity) :
    QuarterRate missTwoFraction ∧ QuarterRate missBothFraction ∧
      QuarterRate conditionalMissFraction :=
  ⟨missTwo_rate h, missBoth_rate h, conditionalMiss_rate h sparseTwins⟩

theorem rates_of_fixed (h : FixedIntervalEstimate) :
    QuarterRate missTwoFraction ∧ QuarterRate missBothFraction ∧
      QuarterRate conditionalMissFraction :=
  rates_of_density (density_of_fixed h)

theorem rates_of_fixed_arcs (h : PrimeFourier.FixedArcBounds) :
    QuarterRate missTwoFraction ∧ QuarterRate missBothFraction ∧
      QuarterRate conditionalMissFraction :=
  rates_of_fixed (PrimeFourier.fixedInterval_of_arcs h)

theorem rates_of_circle (h : CircleEstimates) :
    QuarterRate missTwoFraction ∧ QuarterRate missBothFraction ∧
      QuarterRate conditionalMissFraction :=
  rates_of_density (density_of_circle h)

/-- The particular family cut out by residue classes in §8. -/
theorem obstruction_of_circle (h : CircleEstimates) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r => ((nearWithoutCenter ε r).card : ℝ)/(r:ℝ)^2) atTop (𝓝 (1/4)) :=
  nearWithoutCenter_limit primeScaling h fixedResidues hε

/-- Under the moving estimate, almost all pairs admit a nearby shift
and at the same time admit neither exact center. -/
theorem near_noCenters_limit (h : CircleEstimates) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r => (((noCenters r) \
      uncovered (fun i => CloseShift (rowPrime i) ε) r).card : ℝ)/(r:ℝ)^2)
      atTop (𝓝 1) := by
  have hl := noCenters_limit.sub (closeShift_density primeScaling h hε)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl noCenters_limit ?_ ?_
  · filter_upwards with r
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [sub_le_iff_le_add, ← Nat.cast_add, Nat.cast_le]
    exact (card_sdiff_add_card_inter _ _).ge.trans
      (Nat.add_le_add_left (card_le_card inter_subset_right) _)
  filter_upwards with r
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) (sq_nonneg _)

end Multisets
