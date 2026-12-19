import ExplicitCutoff.Averages

/-!
# All four tests in the common ceiling

The cell sum and the anchored sum use the same local product. No
union bound over patterns is needed because each estimate is uniform.
-/

open Filter Topology Finset BitstringSieve Real
open scoped Classical

namespace TupleTransfer.Explicit
noncomputable section

variable {x z a : ℕ} {t : ℝ} {H : Finset ℕ}
local instance (z : ℕ) : NeZero (primorial z) := ⟨(primorial_pos z).ne'⟩

private theorem target (H : Finset ℕ) (z : ℕ) :
    (∑ r : ZMod (primorial z), 1/(primorial z:ℝ) * ∏ j ∈ H, localRate r j) =
      singularPartial H z := by
  have hq : (0:ℝ) < primorial z := Nat.cast_pos.mpr (primorial_pos z)
  have hp : (0:ℝ) < (primorial z).totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (primorial_pos z))
  unfold localRate
  rw [← mul_sum,sum_rates,singularPartial,rho_single_eq,rho,div_pow,div_pow]
  field_simp

private theorem cell_target (H : Finset ℕ) (z : ℕ) :
    (∑ _i ∈ range (z+1), ∑ r : ZMod (primorial z),
      1/((z+1:ℕ):ℝ)/(primorial z:ℝ) * ∏ j ∈ H, localRate r j) = singularPartial H z := by
  rw [sum_const,card_range,nsmul_eq_mul,← target,mul_sum]
  apply sum_congr rfl
  intro r _
  rw [← mul_assoc,← mul_div_assoc,mul_one_div_cancel (by positivity)]

private theorem total_error (R : Room x z t) :
    ((z+1:ℕ):ℝ) * ((primorial z:ℝ) * (1/t^10)) < 1 / ((z:ℝ)+1) := by
  have ht := R.tp
  push_cast
  apply lt_of_le_of_lt (show _ ≤ t*(t*(1/t^10)) from
    mul_le_mul R.b_le (mul_le_mul_of_nonneg_right R.q_le (by positivity))
      (by positivity) ht.le)
  apply lt_of_lt_of_le _ (one_div_le_one_div_of_le (by positivity) R.b_le)
  field_simp
  have h1 := R.power (by decide : 1 ≤ 7)
  norm_num at h1
  linarith [R.big]

theorem baseline_error (R : Room x z t) (h : Ready x) (hs : H ⊆ range z) :
    |baseline H z (z+1) x - singularPartial H z| < 1/((z:ℝ)+1) := by
  have hb : (↑(z+1:ℕ):ℝ) ≤ t := by simpa using R.b_le
  rw [baseline,aggregate,← cell_target,← sum_sub_distrib]
  apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _) _
  apply lt_of_le_of_lt _ (total_error R)
  refine (sum_le_card_nsmul (range (z+1)) _ ((primorial z:ℝ)*(1/t^10)) ?_).trans_eq
    (by rw [card_range,nsmul_eq_mul])
  intro i hi
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hu := sum_le_card_nsmul (univ : Finset (ZMod (primorial z))) _ (1/t^10)
    (fun r _ => cell_error R h (Nat.succ_pos z) hb hi r hs)
  simpa only [card_univ,ZMod.card,nsmul_eq_mul] using hu

theorem box_error (R : Room x z t) (h : Ready x) (hs : H ⊆ range z) (ha : a ∈ H) :
    |box H a (primorial z) (z+1) x - singularPartial H z| < 1/((z:ℝ)+1) := by
  have hb : (↑(z+1:ℕ):ℝ) ≤ t := by simpa using R.b_le
  rw [box,← target,← sum_fiberwise (range (x+1)) (fun n : ℕ => (n:ZMod (primorial z))),
    ← sum_sub_distrib]
  apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _) _
  apply lt_of_le_of_lt _ (total_error R)
  apply le_trans _ (le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast Nat.succ_pos z : (1:ℝ) ≤ ↑(z+1:ℕ)))
  have hu := sum_le_card_nsmul (univ : Finset (ZMod (primorial z))) _ (1/t^10)
    (fun r _ => class_error R h (Nat.succ_pos z) hb r hs ha)
  simpa only [card_univ,ZMod.card,nsmul_eq_mul,block] using hu

theorem choice_margin (R : Room x z t) :
    log x ^ z * ((z:ℝ)+1) < choices (primorial z) (z+1) x := by
  have hm := Nat.lt_mul_div_succ x (Nat.mul_pos (Nat.succ_pos z) (primorial_pos z))
  have hu : (x:ℝ) < ((z:ℝ)+1) * primorial z * choices (primorial z) (z+1) x := by
    unfold choices
    exact_mod_cast hm
  have hl := R.lp
  have he : log x ^ z * ((z:ℝ)+1) * (((z:ℝ)+1) * primorial z) ≤ log x ^ (z+4) := by
    have h1 := R.b_le.trans R.t_le_log
    have h2 := R.q_le.trans R.t_le_log
    calc
      _ ≤ log x ^ z * log x * (log x * log x) := by gcongr
      _ = log x ^ (z+3) := by rw [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ hl.le (by omega)
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ ((z:ℝ)+1) * primorial z)
  rw [mul_comm (↑(choices _ _ _):ℝ)]
  exact he.trans_lt (R.length.trans hu)

theorem calibrate (R : Room x z t) (h : Ready x) : calibrated z x := by
  have hc := choice_margin R
  have hm := one_le_pow₀ (n := z) R.lp.le
  have hl : (z:ℝ)+1 < choices (primorial z) (z+1) x :=
    lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) hm) hc
  refine ⟨Nat.cast_le (α := ℝ) |>.mp (by linarith),?_,?_⟩
  · intro k hk
    rw [div_lt_div_iff₀ (by linarith) (by positivity),one_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ R.lp.le (Nat.le_of_lt_succ (mem_range.mp hk))) (by positivity)) hc
  intro H hH
  exact ⟨baseline_error R h (mem_powerset.mp hH),
    fun _ ha => box_error R h (mem_powerset.mp hH) ha⟩

/-- All smaller cutoffs are tested at every later argument. -/
theorem calibrated_through :
    ∀ᶠ x in atTop, ∀ z ∈ Icc 1 (cutoff x), ∀ y ≥ x, calibrated z y := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (rooms.and ready)
  filter_upwards [eventually_ge_atTop N,log_grows.eventually_gt_atTop 1] with x hx hl
  intro z hz y hy
  obtain ⟨hr,hh⟩ := hN y (hx.trans hy)
  obtain ⟨hz,hu⟩ := mem_Icc.mp hz
  exact calibrate (hr z (mem_Icc.mpr ⟨hz,hu.trans (cutoff_mono hl hy)⟩)) hh

theorem slow : Slow cutoff := by
  refine ⟨cutoff_grows,?_⟩
  filter_upwards [calibrated_through,rooms,cutoff_grows.eventually_ge_atTop 1]
    with x h hr hx
  have R := hr (cutoff x) (mem_Icc.mpr ⟨hx,le_rfl⟩)
  exact le_ceiling_of_calibrated (Nat.cast_le (α := ℝ) |>.mp
    (by linarith only [R.b_le,R.lt_x])) h

/-- The arithmetic average of normalized tuple counts with no cutoff hypothesis. -/
theorem averaged {H : Finset ℕ} {a : ℕ} (ha : a ∈ H) :
    Tendsto (fun x => average H a (primorial (cutoff x)) (cutoff x+1) x)
      atTop (𝓝 (singularSeries H)) :=
  averaged_hardyLittlewood slow ha

theorem independent_limit (H : Finset ℕ) :
    Tendsto (fun x => baseline H (cutoff x) (cutoff x+1) x)
      atTop (𝓝 (singularSeries H)) :=
  baseline_limit slow H

end
end TupleTransfer.Explicit
