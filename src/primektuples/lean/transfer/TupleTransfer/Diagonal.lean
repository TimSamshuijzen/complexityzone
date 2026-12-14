import TupleTransfer.Patterns

/-!
# One growing cutoff for every fixed pattern

The rate of convergence in a fixed progression need not be uniform in
its modulus. Use finite families of tests to choose a common increasing
ceiling. Every divergent cutoff below that ceiling works. The argument
gives no explicit rate of growth.
-/

open Filter Topology Finset BitstringSieve
open scoped Classical

namespace TupleTransfer

noncomputable section

def calibrated (z x : ℕ) : Prop :=
  z ≤ choices (primorial z) (z+1) x ∧
  (∀ k ∈ range (z+1), Real.log x ^ k / choices (primorial z) (z+1) x < 1 / ((z:ℝ)+1)) ∧
  ∀ H ∈ (range z).powerset,
    |baseline H z (z+1) x - singularPartial H z| < 1 / ((z:ℝ)+1) ∧
    ∀ a ∈ H, |box H a (primorial z) (z+1) x - singularPartial H z| < 1 / ((z:ℝ)+1)

theorem eventually_calibrated (z : ℕ) : ∀ᶠ x in atTop, calibrated z x := by
  have hc : ∀ᶠ x in atTop, z ≤ choices (primorial z) (z+1) x := by
    filter_upwards [eventually_ge_atTop (z*((z+1)*primorial z))] with x hx
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.succ_pos z)
      (primorial_pos z)) |>.mpr hx).trans (Nat.le_succ _)
  have he : (0:ℝ) < 1 / ((z:ℝ)+1) := by positivity
  apply hc.and
  apply Eventually.and
  · apply (eventually_all_finset _).mpr
    intro k _
    have ht : Tendsto (fun x : ℕ => Real.log x ^ k / x) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
        tendsto_natCast_atTop_atTop
    have hq := primorial_pos z
    have hl := ht.div (choices_limit (Nat.succ_pos z) hq) (by positivity)
    rw [zero_div] at hl
    filter_upwards [hl.eventually_lt_const he,eventually_gt_atTop 0] with x hx hx'
    simpa only [Pi.div_apply,div_div_div_cancel_right₀ (by positivity : (x:ℝ) ≠ 0)] using hx
  apply (eventually_all_finset _).mpr
  intro H _
  apply Eventually.and
  · simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp (baseline_fixed H z (Nat.succ_pos z)) _ he
  apply (eventually_all_finset _).mpr
  intro a ha
  simpa only [Real.dist_eq] using
    Metric.tendsto_nhds.mp (box_fixed ha z (Nat.succ_pos z)) _ he

private def goodThrough (x n : ℕ) : Prop := ∀ z ∈ Icc 1 n, ∀ y ≥ x, calibrated z y

private def levels (x : ℕ) := (range (x+1)).filter (goodThrough x)

private theorem levels_nonempty (x : ℕ) : (levels x).Nonempty :=
  ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by simp [goodThrough]⟩⟩

def ceiling (x : ℕ) := (levels x).max' (levels_nonempty x)

theorem ceiling_mono : Monotone ceiling := by
  intro x y hxy
  obtain ⟨h,hc⟩ := mem_filter.mp (max'_mem (levels x) (levels_nonempty x))
  apply le_max'
  apply mem_filter.mpr
  rw [mem_range] at h
  exact ⟨mem_range.mpr (h.trans_le (Nat.succ_le_succ hxy)),
    fun z hz w hw => hc z hz w (hxy.trans hw)⟩

theorem ceiling_grows : Tendsto ceiling atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  have h : ∀ᶠ x in atTop, ∀ z ∈ Icc 1 n, ∀ y ≥ x, calibrated z y := by
    apply (eventually_all_finset _).mpr
    intro z _
    obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_calibrated z)
    filter_upwards [eventually_ge_atTop N] with x hx
    exact fun y hy => hN y (hx.trans hy)
  filter_upwards [h,eventually_ge_atTop n] with x hx hn
  exact le_max' (levels x) n (mem_filter.mpr ⟨mem_range.mpr (by omega),hx⟩)

structure Slow (d : ℕ → ℕ) : Prop where
  grows : Tendsto d atTop atTop
  bounded : ∀ᶠ x in atTop, d x ≤ ceiling x

theorem slow_ceiling : Slow ceiling := ⟨ceiling_grows,Eventually.of_forall fun _ => le_rfl⟩

theorem primorial_grows : Tendsto primorial atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes n
  filter_upwards [eventually_ge_atTop p] with x hx
  exact hp.trans (Nat.le_of_dvd (primorial_pos x) ((prime_dvd_primorial_iff hpr).mpr hx))

variable {d : ℕ → ℕ} {a : ℕ} {H : Finset ℕ}

theorem Slow.calibration (hd : Slow d) : ∀ᶠ x in atTop, calibrated (d x) x := by
  filter_upwards [hd.grows.eventually (eventually_ge_atTop 1),hd.bounded] with x hx hl
  exact (mem_filter.mp (max'_mem (levels x) (levels_nonempty x))).2 (d x)
    (mem_Icc.mpr ⟨hx,hl⟩) x le_rfl

theorem Slow.choices_grow (hd : Slow d) :
    Tendsto (fun x => choices (primorial (d x)) (d x+1) x) atTop atTop :=
  tendsto_atTop_mono' _ (hd.calibration.mono fun _ hx => hx.1) hd.grows

theorem Slow.patterns (hd : Slow d) (H : Finset ℕ) :
    ∀ᶠ x in atTop, H ∈ (range (d x)).powerset ∧ ∀ h ∈ H, h < primorial (d x) := by
  have hf : ∀ᶠ x in atTop, ∀ h ∈ H, h < d x ∧ h < primorial (d x) := by
    apply (eventually_all_finset H).mpr
    intro h _
    exact (hd.grows.eventually (eventually_gt_atTop h)).and
      ((primorial_grows.comp hd.grows).eventually (eventually_gt_atTop h))
  filter_upwards [hf] with x hx
  exact ⟨mem_powerset.mpr (fun h hh => mem_range.mpr (hx h hh).1),
    fun h hh => (hx h hh).2⟩

theorem Slow.radius (hd : Slow d) : Tendsto (fun x => 1 / ((d x:ℝ)+1)) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ 1
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd.grows)).const_div_atTop 1

theorem Slow.small_shifts (hd : Slow d) (H : Finset ℕ) (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ t ∈ shifts H a (primorial (d x)) (d x+1) x, ∀ h : ↥(H.erase a),
      (primorial (d x):ℝ) * t h ≤ ε*x := by
  filter_upwards [hd.radius.eventually_lt_const hε] with x hx
  intro t ht h
  have hb := shift_bound (primorial_pos _) (Nat.succ_pos _) ht h
  calc
    _ ≤ (x:ℝ)/((d x:ℝ)+1) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hb
    _ = 1/((d x:ℝ)+1)*x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hx.le (by positivity)

theorem Slow.log_over_choices (hd : Slow d) (k : ℕ) :
    Tendsto (fun x : ℕ => Real.log x ^ k / choices (primorial (d x)) (d x+1) x)
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ hd.radius
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hl := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ x)
    positivity
  filter_upwards [hd.calibration,hd.grows.eventually (eventually_ge_atTop k)] with x hc hx
  exact (hc.2.1 k (mem_range.mpr (by omega))).le

private theorem calibrated_limit (hd : Slow d) {f : ℕ → ℝ}
    (hf : ∀ᶠ x in atTop, |f x - singularPartial H (d x)| < 1 / ((d x:ℝ)+1)) :
    Tendsto f atTop (𝓝 (singularSeries H)) := by
  have he : Tendsto (fun x => f x - singularPartial H (d x)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (hf.mono fun _ h => h.le)
      hd.radius
  simpa only [Function.comp_apply,zero_add,sub_add_cancel] using
    he.add ((singularPartial_tendsto H).comp hd.grows)

theorem baseline_limit (hd : Slow d) (H : Finset ℕ) :
    Tendsto (fun x => baseline H (d x) (d x+1) x) atTop (𝓝 (singularSeries H)) := by
  apply calibrated_limit hd
  filter_upwards [hd.calibration,hd.patterns H] with x hc hp
  exact (hc.2.2 H hp.1).1

/-- An arithmetic mean of normalized k-tuple counts has the predicted limit.
The cutoff is shared by every fixed H and every choice of anchor. -/
theorem averaged_hardyLittlewood (hd : Slow d) (ha : a ∈ H) :
    Tendsto (fun x => average H a (primorial (d x)) (d x+1) x)
      atTop (𝓝 (singularSeries H)) := by
  apply calibrated_limit hd
  filter_upwards [hd.calibration,hd.patterns H] with x hc hp
  rw [average_eq_box ha hp.2]
  exact (hc.2.2 H hp.1).2 a ha

theorem eventually_admissible (hd : Slow d) (ha : a ∈ H) (hadm : Admissible H) :
    ∀ᶠ x in atTop, ∀ t : Displacement H a,
      (pattern H a (primorial (d x)) t).card = H.card ∧
      Admissible (pattern H a (primorial (d x)) t) := by
  filter_upwards [hd.patterns H,hd.grows.eventually (eventually_ge_atTop H.card)] with x hp hx
  exact fun t => ⟨pattern_card ha hp.2 t,pattern_admissible ha hadm hx hp.2 t⟩

end
end TupleTransfer
