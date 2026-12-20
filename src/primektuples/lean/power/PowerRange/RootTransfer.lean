import PowerRange.BandScale

/-! All hypotheses on progression estimates are explicit in this transfer.
The final assembly supplies RootBound from the existing verified input. -/

open BitstringSieve Topology
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

structure RootConclusions : Prop where
  short_mean : ∀ᶠ N in atTop,
    Sliding.ShortMean N (RootBands.window N ((log N)^2)) ((log N)^2)
  start : ∀ᶠ x in atTop, ∀ H : ℕ, rootThreshold x ≤ H → shortStart x ≤ H
  real_band : ∀ᶠ x in atTop, ∀ H : ℕ, rootThreshold x ≤ H → RealBandBound x H
  above_half : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    (x:ℝ)^(1/2+ε:ℝ) ≤ H → RealBandBound x H
  mean_square : ∀ H : ℕ → ℕ, (∀ᶠ x in atTop, rootThreshold x ≤ H x ∧ H x ≤ x) →
    Tendsto (fun x : ℕ =>
      (∑ h ∈ Icc 1 (H x),
        ((tupleCount {0,h} x:ℝ)*(log x)^2/x - singularSeries {0,h})^2) / (H x:ℝ))
      atTop (𝓝 0)
  relative : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    rootThreshold x ≤ H → H ≤ x →
      (∑ h ∈ evenGaps H, ((tupleCount {0,h} x:ℝ)*(log x)^2/x /
        singularSeries {0,h} - 1)^2) / (#(evenGaps H):ℝ) ≤ C*(log (log x)/log x)^2

theorem root_conclusions (hr : RootBound) : RootConclusions := by
  let _ : Fact RootBound := ⟨hr⟩
  have hs := RootBands.start hr
  have hb : ∀ᶠ x in atTop, ∀ H : ℕ, rootThreshold x ≤ H → RealBandBound x H := by
    filter_upwards [hs,real_band_adaptive] with x hx hf
    exact fun H hh => hf H (hx H hh)
  refine ⟨RootBands.short_mean hr,hs,hb,?_,?_,?_⟩
  · intro ε he
    filter_upwards [hb,RootBands.threshold_le_power he] with x hx ht
    exact fun H hh => hx H (ht.trans hh)
  · intro H hH
    apply mean_square_adaptive
    filter_upwards [hs,hH] with x hx ht
    exact ⟨hx _ ht.1,ht.2⟩
  obtain ⟨C,hC,hc⟩ := relative_rate_adaptive
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,hc] with x hx ht
  exact fun H hh => ht H (hx H hh)

end TupleTransfer.MeanSquare

#print axioms TupleTransfer.MeanSquare.root_conclusions
