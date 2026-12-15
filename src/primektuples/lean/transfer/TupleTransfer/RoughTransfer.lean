import TupleTransfer.Cutoffs

/-!
# Returning from a single incomplete sieve to the fixed tuple

At any depth z = x^(α+o(1)) below √x the normalized excess is at
most a constant times the difference in the two predicted densities.
For α = 1/2 the error tends to zero unconditionally.
-/

open Filter Topology Finset BitstringSieve

namespace TupleTransfer

noncomputable section

def lossCost (H : Finset ℕ) (α : ℝ) :=
  Depth.upperFactor H * (mainTerm H α - prediction H)

def lossBound (H : Finset ℕ) (z : ℕ → ℕ) (x : ℕ) :=
  Depth.upperFactor H * ((x+1:ℝ) * rho H (z x) * scale H.card x -
    (x+1:ℝ) * rho H x.sqrt * scale H.card x) + (width H + 2:ℕ) * scale H.card x

def startBound (k x : ℕ) := ((x.sqrt:ℝ) + 1) * scale k x

variable {α : ℝ} {a : ℕ → ℝ} {z : ℕ → ℕ} {H : Finset ℕ}

theorem scale_nonneg (k x : ℕ) : 0 ≤ scale k x :=
  div_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) (by positivity)

theorem normalized_eq (H : Finset ℕ) (x : ℕ) :
    normalized H x = (tupleCount H x:ℝ) * scale H.card x := by
  rw [normalized,scale,mul_div_assoc]

theorem startBound_limit (k : ℕ) : Tendsto (startBound k) atTop (𝓝 0) := by
  unfold startBound
  simpa only [add_mul,one_mul,add_zero] using
    (sqrt_scale_zero k).add (scale_zero k)

theorem lossBound_limit (H : Finset ℕ) (hz : LogDepth z α) (hα : 0 < α) :
    Tendsto (lossBound H z) atTop (𝓝 (lossCost H α)) := by
  have ht := (((plus_one_density H hz hα).sub
    (plus_one_density H sqrt_depth (by norm_num))).const_mul (Depth.upperFactor H)).add
      ((scale_zero H.card).const_mul ((width H + 2:ℕ):ℝ))
  rw [half_main,mul_zero,add_zero] at ht
  exact ht

theorem rough_comparison (hadm : Admissible H) {x : ℕ} (hx : z x ≤ x.sqrt) :
    -startBound H.card x ≤ scaledRough H z x - normalized H x ∧
    scaledRough H z x - normalized H x ≤ lossBound H z x := by
  rw [scaledRough,normalized_eq,← sub_mul,startBound,← neg_mul]
  have hs : (z x:ℝ) ≤ x.sqrt := by exact_mod_cast hx
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith [small_starts H (z x) x]) (scale_nonneg _ _)
  have he := rough_loss hadm hx (le_refl x.sqrt)
  have hh := large_ends H x
  have h : roughCount H (z x) x - tupleCount H x ≤
      Depth.upperFactor H * (x+1:ℝ) * (rho H (z x) - rho H x.sqrt) + (width H + 2:ℕ) :=
    by linarith only [he,hh]
  refine (mul_le_mul_of_nonneg_right h (scale_nonneg H.card x)).trans_eq ?_
  unfold lossBound
  ring

theorem rough_error_zero (hadm : Admissible H) (hz : LogDepth z (1/2))
    (hu : ∀ᶠ x in atTop, z x ≤ x.sqrt) :
    Tendsto (fun x => scaledRough H z x - normalized H x) atTop (𝓝 0) := by
  have hl := (startBound_limit H.card).neg
  have hh := lossBound_limit H hz (by norm_num)
  rw [neg_zero] at hl
  rw [lossCost,half_main,sub_self,mul_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
    (hu.mono fun _ hx => (rough_comparison hadm hx).1)
    (hu.mono fun _ hx => (rough_comparison hadm hx).2)

theorem hardyLittlewood_iff_rough (hadm : Admissible H) (hz : LogDepth z (1/2))
    (hu : ∀ᶠ x in atTop, z x ≤ x.sqrt) :
    HardyLittlewood H ↔ Tendsto (scaledRough H z) atTop (𝓝 (singularSeries H)) := by
  rw [hardyLittlewood_iff_normalized hadm]
  have he := rough_error_zero hadm hz hu
  constructor
  · intro ht
    simpa only [zero_add,sub_add_cancel] using he.add ht
  intro ht
  simpa only [sub_zero,sub_sub_cancel] using ht.sub he

theorem moving_power_iff (hadm : Admissible H) (ha : Tendsto a atTop (𝓝 (1/2)))
    (hu : ∀ᶠ x in atTop, a x ≤ 1/2) :
    HardyLittlewood H ↔ Tendsto (scaledRough H (powerCut a)) atTop (𝓝 (singularSeries H)) :=
  hardyLittlewood_iff_rough hadm (powerCut_depth ha (by norm_num)) (powerCut_le_sqrt hu)

/-- At any fixed exponent below 1/2 there is an explicit threshold.
To get infinitely many tuples it suffices to beat it infinitely often. -/
theorem infinitelyMany_of_rough (hadm : Admissible H) (hz : LogDepth z α) (hα : 0 < α)
    (hu : ∀ᶠ x in atTop, z x ≤ x.sqrt) {c : ℝ} (hc : lossCost H α < c)
    (hr : ∃ᶠ x in atTop, c ≤ scaledRough H z x) :
    InfinitelyManyPrimeTuples H := by
  by_contra hf
  have ht := (normalized_of_finite hf).add (lossBound_limit H hz hα)
  rw [zero_add] at ht
  obtain ⟨x,hx,hb,hl⟩ := (hr.and_eventually (hu.and (ht.eventually_lt_const hc))).exists
  linarith only [hx,hl,(rough_comparison hadm hb).2]

theorem lossCost_zero (H : Finset ℕ) :
    Tendsto (lossCost H) (𝓝 (1/2)) (𝓝 0) := by
  have h : ContinuousAt (lossCost H) (1/2) := by
    unfold lossCost mainTerm
    fun_prop (disch := norm_num)
  have ht := h.tendsto
  rwa [show lossCost H (1/2) = 0 by rw [lossCost,half_main,sub_self,mul_zero]] at ht

end
end TupleTransfer
