import TupleTransfer.GapCeiling

/-!
# An upper bound uniform in every positive even gap

The starting point is bounded by x. The other prime may exceed x.
All limiting estimates use only the fixed pattern {0,2}.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.ShortGaps
open Lower Lower.Grid
noncomputable section

def twinScale : ℝ := singularSeries {0,2}

theorem twin_pos : 0 < twinScale := singularSeries_pos twins_admissible

private theorem scale_room : mainTerm {0,2} 1 < 3/8 * twinScale := by
  rw [mainTerm,pair_card (by decide : 0 < 2),div_one,mul_comm (3/8:ℝ)]
  apply mul_lt_mul_of_pos_left _ twin_pos
  rw [exp_neg,inv_pow,← exp_nat_mul]
  have h : 8/3 < exp (↑(2:ℕ) * eulerMascheroniConstant) := by
    refine lt_trans (b := exp 1) (by linarith [exp_one_gt_d9]) ?_
    apply exp_strictMono
    push_cast
    linarith [one_half_lt_eulerMascheroniConstant]
  rw [inv_lt_comm₀ (by positivity) (by norm_num)]
  exact lt_of_eq_of_lt (by norm_num) h

private theorem twin_density :
    ∀ᶠ x : ℕ in atTop, (x+1:ℝ)*rho {0,2} (Nat.sqrt x)*scale 2 x ≤ 1.51*twinScale := by
  have ht := plus_one_density {0,2} sqrt_depth (by norm_num)
  rw [pair_card (by decide : 0 < 2)] at ht
  apply ht.eventually_le_const
  have he : mainTerm {0,2} (1/2) = 4 * mainTerm {0,2} 1 := by
    rw [mainTerm,mainTerm,pair_card (by decide : 0 < 2)]
    ring
  linarith only [he,scale_room,twin_pos]

private theorem length_room (B : ℝ) :
    ∀ᶠ x : ℕ in atTop, B < log (x+1:ℝ) ∧
      4 * slack D * (3/8) * ((x+1:ℝ)*scale 2 x) ≤ 1.51 * (log (x+1:ℝ)-B)^2 := by
  have hu := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1).const_add 1
  have hv := ((Mertens.log_grows.const_div_atTop B).const_sub 1).pow 2
  rw [add_zero] at hu
  rw [sub_zero,one_pow] at hv
  have ht := (hu.const_mul (4 * slack D * (3/8))).eventually_lt (hv.const_mul 1.51)
    (by norm_num [D,slack])
  filter_upwards [ht,Mertens.log_grows.eventually_gt_atTop B,eventually_gt_atTop 1]
    with x h hb hx
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have hl := log_pos hx'
  have he := log_le_log (by linarith : 0 < (x:ℝ)) (by linarith : (x:ℝ) ≤ x+1)
  refine ⟨hb.trans_le he,le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hb.le) (sub_le_sub_right he B) 2) (by norm_num))⟩
  have h' := mul_le_mul_of_nonneg_right h.le (sq_nonneg (log x))
  simp only [Pi.pow_apply] at h'
  rw [mul_assoc (1.51:ℝ),← mul_pow,sub_mul,one_mul,div_mul_cancel₀ _ hl.ne'] at h'
  refine le_trans (le_of_eq ?_) h'
  rw [scale]
  field_simp
  ring

/-- The factor 17 is absolute. The eventual threshold is independent of h. -/
theorem uniform_scaled :
    ∀ᶠ x : ℕ in atTop, ∀ h : ℕ, 0 < h → Even h →
      (tupleCount {0,h} x:ℝ) * scale 2 x ≤ 17 * singularSeries {0,h} := by
  obtain ⟨N,B,hP⟩ := uniform_setup (slack_lt (by decide : 0 < D))
    (by positivity : 0 < (1:ℝ)/↑(10000000000:ℕ)) scale_room
  filter_upwards [twin_density,length_room B,(startBound_limit 2).eventually_le_const
      (show 0 < 0.1*twinScale from mul_pos (by norm_num) twin_pos),
    (cut_grows sqrt_depth (by norm_num)).eventually (eventually_ge_atTop (max N 1)),
    eventually_gt_atTop 1] with x ht hl hs hn hx
  intro h hh he
  obtain ⟨P,hN,hB⟩ := hP h hh he
  let i := Depth.cutoff x.sqrt
  let M := (x+1:ℝ)*scale 2 x
  let Y := 1.51*twinScale*factor h / M
  have hp := log_pos (by exact_mod_cast hx : (1:ℝ) < x)
  have hm : 0 < M := by unfold M scale; positivity
  have hf := zero_lt_one.trans_le (factor_ge h)
  have ht' : Lower.dens {0,2} i * M ≤ 1.51*twinScale := by
    rw [show Lower.dens {0,2} i = rho {0,2} x.sqrt from dens_cut _ _,mul_comm]
    unfold M
    linarith only [ht]
  have hd : Lower.dens {0,h} i ≤ Y := by
    apply (dens_compare hh he (max_le_iff.mp hn).2).2.trans
    rw [le_div_iff₀ hm,mul_right_comm]
    exact mul_le_mul_of_nonneg_right ht' hf.le
  have hu : 4 * slack D * (3/8*twinScale * factor h) ≤ Y * (log (x+1:ℝ)-P.B)^2 := by
    rw [hB]
    unfold Y
    rw [div_mul_eq_mul_div _ M,le_div_iff₀ hm]
    unfold M
    linarith only [mul_le_mul_of_nonneg_right hl.2 (mul_pos twin_pos hf).le]
  have hv := sieve_ceiling P (pair_card hh) (n := i)
    (hN.symm ▸ (max_le_iff.mp hn).1) (x := x) (hB.symm ▸ hl.1) Y hu hd
  have hr : roughCount {0,h} x.sqrt x ≤ 11.07 * ((x+1:ℝ)*Y) := by
    simpa only [roughCount,sifted,i,cutoff_primorial] using hv
  have hh' := mul_le_mul_of_nonneg_right ((small_starts {0,h} x.sqrt x).trans
    (add_le_add_right hr _)) (scale_nonneg 2 x)
  have hy : (x+1:ℝ)*Y*scale 2 x = 1.51*twinScale*factor h := by
    rw [mul_comm _ Y,mul_assoc]
    exact div_mul_cancel₀ _ hm.ne'
  rw [pair_series hh he]
  change _ ≤ 17 * (twinScale * factor h)
  unfold startBound at hs
  linarith only [hy,hs,hh',le_mul_of_one_le_right twin_pos.le (factor_ge h),twin_pos]

/-- The same threshold works even for gaps larger than x. -/
theorem uniform_upper :
    ∀ᶠ x : ℕ in atTop, ∀ h : ℕ, 0 < h → Even h →
      (tupleCount {0,h} x:ℝ) ≤ 17 * singularSeries {0,h} * x / (log x)^2 := by
  filter_upwards [uniform_scaled,eventually_gt_atTop 1] with x hupper hx
  intro h hh he
  have ht := hupper h hh he
  rw [scale,← mul_div_assoc,div_le_iff₀ (by positivity)] at ht
  exact (le_div_iff₀ (sq_pos_of_pos (log_pos (by exact_mod_cast hx)))).mpr ht

end
end TupleTransfer.ShortGaps
