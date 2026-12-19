import MeanSquare.FixedBands

/-!
For any fixed A, the range extends down to x/(log x)^A. The same
allowance as for A = 4 works after an A-dependent threshold.
-/

open BitstringSieve Topology
open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

lemma series_rms (H : ℕ) : RMS H series total := by
  have he : RMS H (approx 1) (budget 1) :=
    RMS.sum (family 1) (fun _ ht => main_bound (mem_family.mp ht).1 H)
  have ht := (series_tail H 1).add he
  simpa only [sub_add_cancel] using ht

/-- Sufficient local estimate for unweighted prime pairs. Only small
periodic tests and the centered frequency bands enter the hypotheses. -/
theorem count_of_band :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, H ≤ x → ∀ L : ℝ, (log (2*x:ℕ))^2 ≤ L →
      AccurateAt (2*x) L → BandBound x H L →
        RMS H (fun h => scaled x h - series h) (allowance x) := by
  filter_upwards [unweight_bound,eventually_gt_atTop 0,
    double_limit.eventually (log_large (16002+cap))] with x hu hx hp
  intro H hh L hL ht hb
  let D := log (2*x:ℕ)
  have hc := cap_pos
  change 16002 + cap ≤ D at hp
  change D^2 ≤ L at hL
  have hd : 1 ≤ D := by linarith
  have hd' : 0 < D := by linarith
  have hl := (one_le_pow₀ hd).trans hL
  have he := weighted_of_band hx hh hl ht hb
  have h1 : saving L ≤ 1/D := by
    refine (div_le_div₀ hd'.le hp (by positivity) hL).trans_eq ?_
    field_simp
  have h2 : saving L ≤ seriesLoss x := by
    have h3 : 1/D ≤ 8000/D := by gcongr; norm_num
    have h4 : 0 ≤ 2/D^68 := by positivity
    have h5 := budget_le (cutoff (2*x))
    change saving L ≤ 8000/D+2/D^68+(total-budget (cutoff (2*x)))
    linarith only [h1,h3,h4,h5]
  refine hu H hh (he.weaken h2) ?_
  simpa only [sub_add_cancel] using
    (he.weaken (h1.trans ((div_le_iff₀ hd').mpr (by simpa using hd : (1:ℝ) ≤ 1*D)))).add
      (series_rms H)

/-- Arbitrary fixed logarithmic shortening, simultaneously for all H. -/
theorem count_power (A : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, H ≤ x → (x:ℝ) ≤ H*(log x)^A →
      RMS H (fun h => scaled x h - series h) (allowance x) := by
  filter_upwards [count_of_band,fixed_band_power 2 (by decide) A,
    double_limit.eventually (accurate_power 2),eventually_gt_atTop 0] with x hc hb ht hx
  intro H hh hu
  have hp : 0 < H := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at hu
    exact (not_le_of_gt (by exact_mod_cast hx : (0:ℝ) < x)) hu
  exact hc H hh (scale 2 x) le_rfl ht (hb H hp hu)

theorem mean_square_power (A : ℕ) (H : ℕ → ℕ)
    (hH : ∀ᶠ x in atTop, H x ≤ x ∧ (x:ℝ) ≤ H x * (log x)^A) :
    Tendsto (fun x : ℕ =>
      (∑ h ∈ Icc 1 (H x),
        ((tupleCount {0,h} x:ℝ)*(log x)^2/x - singularSeries {0,h})^2) / (H x:ℝ))
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    (show Tendsto (fun x => allowance x ^ 2) atTop (𝓝 0) by simpa using allowance_limit.pow 2)
  filter_upwards [count_power A,hH,eventually_gt_atTop 0] with x hx hh h
  have hp : (0:ℝ) < H x := by
    by_contra! h0
    have h1 := hh.2
    have hz : (H x:ℝ) = 0 := le_antisymm h0 (by positivity)
    rw [hz,zero_mul] at h1
    exact (not_le_of_gt (by exact_mod_cast h : (0:ℝ) < x)) h1
  exact (div_le_iff₀' hp).mpr (hx _ hh.1 hh.2).le

theorem relative_mean_square_power (A : ℕ) (H : ℕ → ℕ)
    (hH : ∀ᶠ x in atTop, H x ≤ x ∧ (x:ℝ) ≤ H x * (log x)^A) :
    Tendsto (fun x : ℕ =>
      (∑ h ∈ evenGaps (H x), ((tupleCount {0,h} x:ℝ)*(log x)^2/x /
        singularSeries {0,h} - 1)^2) / (#(evenGaps (H x)):ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    (show Tendsto (fun x => 3*(allowance x/series 2)^2) atTop (𝓝 0) by
      simpa using ((allowance_limit.div_const (series 2)).pow 2).const_mul 3)
  filter_upwards [count_power A,hH] with x hx hh
  exact relative_bound (hx _ hh.1 hh.2)

/-- The constant is independent of the log exponent A as well as H. -/
theorem relative_rate_power :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, H ≤ x → (x:ℝ) ≤ H*(log x)^A →
      (∑ h ∈ evenGaps H, ((tupleCount {0,h} x:ℝ)*(log x)^2/x /
        singularSeries {0,h} - 1)^2) / (#(evenGaps H):ℝ) ≤ C*(log (log x)/log x)^2 := by
  obtain ⟨C,hc,ht⟩ := allowance_rate
  have hs := twin_pos
  refine ⟨3*(C/series 2)^2,by positivity,fun A => ?_⟩
  filter_upwards [count_power A,ht] with x hx hu
  intro H hh hl
  have he := hx H hh hl
  apply (relative_bound he).trans
  have hn := he.nn
  calc
    _ ≤ 3*(C*(log (log x)/log x)/series 2)^2 := by gcongr
    _ = _ := by ring

end TupleTransfer.MeanSquare
