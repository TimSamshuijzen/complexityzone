import PowerRange.BandScale

/-! All hypotheses on progression estimates are explicit in this transfer.
The final assembly supplies RootBound from the existing verified input. -/

open BitstringSieve Topology
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

structure RangeConclusions (threshold : ℕ → ℝ) : Prop where
  short_mean : ∀ᶠ N in atTop,
    Sliding.ShortMean N (RootBands.window N ((log N)^2)) ((log N)^2)
  start : ∀ᶠ x in atTop, ∀ H : ℕ, threshold x ≤ H → shortStart x ≤ H
  real_band : ∀ᶠ x in atTop, ∀ H : ℕ, threshold x ≤ H → RealBandBound x H
  above_half : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    (x:ℝ)^(1/2+ε:ℝ) ≤ H → RealBandBound x H
  mean_square : ∀ H : ℕ → ℕ, (∀ᶠ x in atTop, threshold x ≤ H x ∧ H x ≤ x) →
    Tendsto (fun x : ℕ =>
      (∑ h ∈ Icc 1 (H x),
        ((tupleCount {0,h} x:ℝ)*(log x)^2/x - singularSeries {0,h})^2) / (H x:ℝ))
      atTop (𝓝 0)
  relative : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    threshold x ≤ H → H ≤ x →
      (∑ h ∈ evenGaps H, ((tupleCount {0,h} x:ℝ)*(log x)^2/x /
        singularSeries {0,h} - 1)^2) / (#(evenGaps H):ℝ) ≤ C*(log (log x)/log x)^2

abbrev SharpConclusions := RangeConclusions sharpThreshold
abbrev RootConclusions := RangeConclusions rootThreshold

theorem block_conclusions (hr : RootBound) :
    ∃ c : ℝ, 64 ≤ c ∧ RangeConclusions (blockThreshold c) := by
  let _ : Fact RootBound := ⟨hr⟩
  obtain ⟨c,hc,hs⟩ := RootBands.block_start hr
  refine ⟨c,hc,?_⟩
  have hb : ∀ᶠ x in atTop, ∀ H : ℕ, blockThreshold c x ≤ H → RealBandBound x H := by
    filter_upwards [hs,real_band_adaptive] with x hx hf
    exact fun H hh => hf H (hx H hh)
  refine ⟨RootBands.short_mean hr,hs,hb,?_,?_,?_⟩
  · intro ε he
    filter_upwards [hb,RootBands.block_le_iterated c,RootBands.iterated_le_sharp,
      RootBands.sharp_le_root,RootBands.threshold_le_power he] with x hx h0 h1 h2 ht
    exact fun H hh => hx H (h0.trans (h1.trans (h2.trans (ht.trans hh))))
  · intro H hH
    apply mean_square_adaptive
    filter_upwards [hs,hH] with x hx ht
    exact ⟨hx _ ht.1,ht.2⟩
  obtain ⟨C,hC,hc⟩ := relative_rate_adaptive
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,hc] with x hx ht
  exact fun H hh => ht H (hx H hh)

/-- A larger threshold preserves each of the conclusions, including the
uniform relative estimate with the same constant. -/
theorem RangeConclusions.mono {f g : ℕ → ℝ} (h : RangeConclusions f)
    (ht : ∀ᶠ x in atTop, f x ≤ g x) : RangeConclusions g := by
  refine ⟨h.short_mean,?_,?_,h.above_half,?_,?_⟩
  · filter_upwards [ht,h.start] with x hx hs
    exact fun H hh => hs H (hx.trans hh)
  · filter_upwards [ht,h.real_band] with x hx hb
    exact fun H hh => hb H (hx.trans hh)
  · intro H hh
    apply h.mean_square
    filter_upwards [ht,hh] with x hx he
    exact ⟨hx.trans he.1,he.2⟩
  obtain ⟨C,hC,hc⟩ := h.relative
  refine ⟨C,hC,?_⟩
  filter_upwards [ht,hc] with x hx hv
  exact fun H hh => hv H (hx.trans hh)

theorem iterated_conclusions (hr : RootBound) : RangeConclusions iteratedThreshold := by
  let _ : Fact RootBound := ⟨hr⟩
  obtain ⟨c,_,hb⟩ := block_conclusions hr
  exact hb.mono (RootBands.block_le_iterated c)

theorem log19_conclusions (hr : RootBound) :
    RangeConclusions (fun x => √((2*x:ℕ):ℝ) * (log (2*x:ℕ))^19) := by
  let _ : Fact RootBound := ⟨hr⟩
  exact (iterated_conclusions hr).mono RootBands.iterated_le_log19

theorem sharp_conclusions (hr : RootBound) : SharpConclusions := by
  let _ : Fact RootBound := ⟨hr⟩
  exact (log19_conclusions hr).mono RootBands.log19_le_sharp

theorem log21_conclusions (hr : RootBound) :
    RangeConclusions (fun x => √((2*x:ℕ):ℝ) * (log (2*x:ℕ))^21) := by
  let _ : Fact RootBound := ⟨hr⟩
  exact (sharp_conclusions hr).mono RootBands.sharp_le_log21

/-- Recover the earlier cutoff while keeping only one analytic proof. -/
theorem root_conclusions (hr : RootBound) : RootConclusions := by
  let _ : Fact RootBound := ⟨hr⟩
  apply (log21_conclusions hr).mono
  filter_upwards [double_limit.eventually (log_large 1)] with x hx
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 21 ≤ 80)) (by positivity)

end TupleTransfer.MeanSquare

#print axioms TupleTransfer.MeanSquare.RootBands.progression
#print axioms TupleTransfer.MeanSquare.RootBands.BlockData.sharp
#print axioms TupleTransfer.MeanSquare.block_conclusions
#print axioms TupleTransfer.MeanSquare.RootBands.Switch.cancel
#print axioms TupleTransfer.MeanSquare.RootBands.signed_blocks
#print axioms TupleTransfer.MeanSquare.sharp_conclusions

#print axioms TupleTransfer.MeanSquare.root_conclusions
