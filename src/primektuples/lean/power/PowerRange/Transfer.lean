import AP.Progression
import MeanSquare.EndpointCancellation

/-! The two parts of the argument meet at an explicit proposition about
the actual mathlib Dirichlet L-functions. No root bound instance is in
scope in the statements below. -/

open BitstringSieve Topology
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

open Sliding

def OnLine : Prop := ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
  0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

theorem root_of_online (h : OnLine) : RootBound :=
  Conjectures.Goldbach.GrhProgressionError h

structure Conclusions : Prop where
  progression : RootBound
  selberg : ∀ᶠ N in atTop, selbergInput N
  short_mean : ∀ᶠ N in atTop, powerMean N
  real_band : ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    16*((log (2*x:ℕ))^2)^16*((2*x:ℕ):ℝ)^(2/3:ℝ) ≤ H → RealBandBound x H
  three_quarters : ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    (x:ℝ)^(3/4:ℝ) ≤ H → RealBandBound x H
  mean_square : ∀ H : ℕ → ℕ, (∀ᶠ x in atTop, gapThreshold x ≤ H x ∧ H x ≤ x) →
    Tendsto (fun x : ℕ =>
      (∑ h ∈ Icc 1 (H x),
        ((tupleCount {0,h} x:ℝ)*(log x)^2/x - singularSeries {0,h})^2) / (H x:ℝ))
      atTop (𝓝 0)
  relative : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ H : ℕ,
    gapThreshold x ≤ H → H ≤ x →
      (∑ h ∈ evenGaps H, ((tupleCount {0,h} x:ℝ)*(log x)^2/x /
        singularSeries {0,h} - 1)^2) / (#(evenGaps H):ℝ) ≤ C*(log (log x)/log x)^2

theorem conclusions_of_online (h : OnLine) : Conclusions := by
  have hr := root_of_online h
  letI : Fact RootBound := ⟨hr⟩
  have hs := selberg_of_root hr
  have hm : ∀ᶠ N in atTop, powerMean N := by
    filter_upwards [power_mean_of_selberg,hs] with N hf hn
    exact hf hn
  refine ⟨hr,hs,hm,?_,?_,mean_square_of_power_mean hm,?_⟩
  · filter_upwards [double_limit.eventually hs,real_band_of_selberg] with x hx hf
    exact hf hx
  · filter_upwards [double_limit.eventually hm,real_band_three_quarters] with x hx hf
    exact hf hx
  obtain ⟨C,hC,hc⟩ := relative_rate_adaptive
  refine ⟨C,hC,?_⟩
  filter_upwards [double_limit.eventually hm,start_of_power_mean,hc] with x hx hf ht
  exact fun H hh => ht H (hf hx H hh)

end TupleTransfer.MeanSquare

#print axioms TupleTransfer.MeanSquare.conclusions_of_online
