import TupleTransfer.Loss

/-!
# An infinitude test below the full asymptotic scale

A finite set of genuine tuples contributes negligibly even after an
extra logarithmic factor. Thus sufficiently many rough tuples at a
smaller cutoff already imply infinitely many prime tuples. The cutoff
in the example is smaller than the square root by exp(√log x).
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer

noncomputable section

def threshold (H : Finset ℕ) (α : ℝ) :=
  Depth.upperFactor H * H.card * mainTerm H α

variable {α c : ℝ} {z : ℕ → ℕ} {H : Finset ℕ}

theorem infinitelyMany_of_gain_with {K : ℝ} (hk : 0 ≤ K)
    (hK : ∀ᶠ i in atTop, ClassUpperAt H K i)
    (hz : LogDepth z α) (hα : 0 < α)
    (hu : ∀ᶠ x in atTop, z x ≤ x.sqrt) (hc : K * H.card * mainTerm H α < c)
    (hr : ∃ᶠ x in atTop, c ≤ scaledRough H z x * gain (z x) x) :
    InfinitelyManyPrimeTuples H := by
  by_contra hf
  obtain ⟨B,hB⟩ := finite_count_bound hf
  let C := (B:ℝ) + (width H + 2:ℕ)
  have ht := ((plus_one_density H hz hα).const_mul (K * H.card)).add
    ((scale_zero (H.card+1)).const_mul C)
  rw [mul_zero,add_zero] at ht
  have hg := hz.grows hα
  obtain ⟨x,hx,he,hq,hz',hl⟩ := (hr.and_eventually (hu.and
    ((hg.eventually (quantitative_loss_with hk hK)).and
    ((hg.eventually (eventually_gt_atTop 1)).and (ht.eventually_lt_const hc))))).exists
  have hm := mul_le_mul_of_nonneg_right (hq x he) (scale_nonneg H.card x)
  obtain ⟨hp,hg'⟩ := gain_bounds hz' he
  have hC : (tupleCount H x:ℝ) + (width H + 2:ℕ) ≤ C :=
    add_le_add_right (Nat.cast_le.mpr (hB x)) _
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul hC hg' hp.le (by unfold C; positivity))
    (scale_nonneg H.card x)
  rw [scaledRough] at hx
  rw [show scale (H.card+1) x = log x * scale H.card x by
    rw [scale,scale,pow_succ]; ring] at hl
  linarith only [hm,hb,hx,hl]

theorem infinitelyMany_of_gain (hadm : Admissible H) (hz : LogDepth z α) (hα : 0 < α)
    (hu : ∀ᶠ x in atTop, z x ≤ x.sqrt) (hc : threshold H α < c)
    (hr : ∃ᶠ x in atTop, c ≤ scaledRough H z x * gain (z x) x) :
    InfinitelyManyPrimeTuples H :=
  infinitelyMany_of_gain_with (zero_le_one.trans (Depth.upperFactor_ge H))
    (Eventually.of_forall (default_upper hadm)) hz hα hu hc hr

def rootLog (x : ℕ) := √(log x)
def nearExponent (x : ℕ) := 1/2 - 1/rootLog x
def nearRoot (x : ℕ) := powerCut nearExponent x

theorem rootLog_grows : Tendsto rootLog atTop atTop := by
  simpa only [Function.comp_def,← Real.sqrt_eq_rpow,rootLog] using
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp Mertens.log_grows

theorem nearExponent_limit : Tendsto nearExponent atTop (𝓝 (1/2)) := by
  simpa only [nearExponent,sub_zero] using (rootLog_grows.const_div_atTop 1).const_sub (1/2)

theorem nearRoot_depth : LogDepth nearRoot (1/2) :=
  powerCut_depth nearExponent_limit (by norm_num)

theorem nearRoot_le : ∀ᶠ x in atTop, nearRoot x ≤ x.sqrt :=
  powerCut_le_sqrt (a := nearExponent) (Eventually.of_forall fun _ =>
    sub_le_self _ (div_nonneg zero_le_one (Real.sqrt_nonneg _)))

private theorem rounded_log {u : ℝ} (hu : 1 ≤ u) :
    log u - log 2 ≤ log ⌊u⌋₊ ∧ log ⌊u⌋₊ ≤ log u := by
  have hf : (1:ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast (Nat.le_floor (by simpa using hu) : 1 ≤ ⌊u⌋₊)
  have hp : (0:ℝ) < ⌊u⌋₊ := by linarith
  have he := log_le_log (by linarith : 0 < u)
    (show u ≤ 2*(⌊u⌋₊:ℝ) by linarith [Nat.lt_floor_add_one u])
  rw [log_mul (by norm_num) hp.ne'] at he
  exact ⟨by linarith,log_le_log hp (Nat.floor_le (by linarith))⟩

theorem margin_limit :
    Tendsto (fun x : ℕ => margin (nearRoot x) x.sqrt / rootLog x) atTop (𝓝 1) := by
  have he : ∀ᶠ x : ℕ in atTop,
      rootLog x + (4 + 2*Mertens.allowance - log 2) ≤ margin (nearRoot x) x.sqrt ∧
      margin (nearRoot x) x.sqrt ≤ rootLog x + (4 + 2*Mertens.allowance + log 2) := by
    filter_upwards [eventually_gt_atTop 1,rootLog_grows.eventually_gt_atTop 0,
      nearExponent_limit.eventually_const_lt (by norm_num : (0:ℝ) < 1/2)] with x hx hp ha
    have hx' : (1:ℝ) < x := by exact_mod_cast hx
    have hr := rounded_log (Real.one_le_rpow hx'.le ha.le)
    have hs := rounded_log (Real.one_le_rpow hx'.le (by norm_num : (0:ℝ) ≤ 1/2))
    rw [← Real.sqrt_eq_rpow,Real.nat_floor_real_sqrt_eq_nat_sqrt,Real.log_sqrt (by positivity)] at hs
    have ht : nearExponent x * log x = log x / 2 - rootLog x := by
      have hh : rootLog x ^ 2 = log x := Real.sq_sqrt (log_natCast_nonneg x)
      rw [nearExponent]
      field_simp
      linarith
    rw [log_rpow (by positivity),ht] at hr
    unfold margin nearRoot powerCut
    constructor <;> linarith
  have ht (a : ℝ) : Tendsto (fun x => (rootLog x + a) / rootLog x) atTop (𝓝 1) := by
    have hm := (rootLog_grows.const_div_atTop a).const_add 1
    rw [add_zero] at hm
    refine hm.congr' ?_
    filter_upwards [rootLog_grows.eventually_gt_atTop 0] with x hx
    rw [add_div,div_self hx.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ht (4+2*Mertens.allowance-log 2)) (ht (4+2*Mertens.allowance+log 2)) ?_ ?_
  · exact he.mono fun _ h => div_le_div_of_nonneg_right h.1 (Real.sqrt_nonneg _)
  exact he.mono fun _ h => div_le_div_of_nonneg_right h.2 (Real.sqrt_nonneg _)

theorem gain_limit :
    Tendsto (fun x => gain (nearRoot x) x / rootLog x) atTop (𝓝 (1/2)) := by
  have ht := (show Tendsto _ _ _ from nearRoot_depth).div margin_limit one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [rootLog_grows.eventually_gt_atTop 0] with x hx
  have he : rootLog x ^ 2 = log x := Real.sq_sqrt (log_natCast_nonneg x)
  rw [Pi.div_apply,gain,← he,pow_two,← div_div,div_div_div_cancel_right₀ hx.ne',div_right_comm]

/-- A lower bound of order x/(log x)^(k+1/2) for the indicated
incomplete sieve suffices, with a specified constant, along a subsequence. -/
theorem infinitelyMany_of_nearRoot_with {K : ℝ} (hk : 0 ≤ K)
    (hK : ∀ᶠ i in atTop, ClassUpperAt H K i)
    (hc : 2 * (K * H.card * mainTerm H (1/2)) < c)
    (hr : ∃ᶠ x in atTop, c ≤ scaledRough H nearRoot x * rootLog x) :
    InfinitelyManyPrimeTuples H := by
  obtain ⟨b,hb,hb'⟩ := exists_between (show (K * H.card * mainTerm H (1/2)) < c*(1/2) by linarith)
  apply infinitelyMany_of_gain_with hk hK nearRoot_depth (by norm_num) nearRoot_le hb
  have ht := (gain_limit.const_mul c).eventually_const_lt hb'
  refine ((hr.and_eventually (ht.and (gain_limit.eventually_const_lt
    (by norm_num : (0:ℝ) < 1/2)))).and_eventually (rootLog_grows.eventually_gt_atTop 0)).mono ?_
  rintro x ⟨⟨hx,hl,hp⟩,hm⟩
  have h := hl.le.trans (mul_le_mul_of_nonneg_right hx hp.le)
  rwa [mul_assoc,mul_div_cancel₀ _ hm.ne'] at h

theorem infinitelyMany_of_nearRoot (hadm : Admissible H)
    (hc : 2 * threshold H (1/2) < c)
    (hr : ∃ᶠ x in atTop, c ≤ scaledRough H nearRoot x * rootLog x) :
    InfinitelyManyPrimeTuples H :=
  infinitelyMany_of_nearRoot_with (zero_le_one.trans (Depth.upperFactor_ge H))
    (Eventually.of_forall (default_upper hadm)) hc hr

end
end TupleTransfer
