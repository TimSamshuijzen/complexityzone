import TupleTransfer.ProductResidues

/-!
# Frequency mass available within the product bounds
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

theorem power_start (ha : Admissible H) (hk : H.card = 2) :
    Start H startPower (2/25) 45 (9/1000) :=
  have hz : LogDepth startPower (2/25) := atExponent_depth (by norm_num)
  ⟨ha,by omega,by norm_num,by norm_num,by norm_num,by norm_num,hz,
    pair_late_classes ha hk,pair_lower ha hk hz (by norm_num) (by norm_num)⟩

theorem power_mass (ha : Admissible H) (hk : H.card = 2)
    (hb : 2/25 ≤ β) (hb' : β < 1/2) (ha' : a < 2 * log (β / (2/25))) :
    ∀ᶠ x in atTop, atExponent β x ≤ x.sqrt ∧
      a ≤ ∑ i ∈ stages (startPower x) (atExponent β x), freq H i := by
  have s := power_start ha hk
  have hp : 0 < β := lt_of_lt_of_le (by norm_num) hb
  have hz := atExponent_depth hp
  have ht := s.ratio.sub (log_ratio_at ha hz hp)
  have he : mainTerm H (2/25) / prediction H =
      (β / (2/25))^2 * (mainTerm H β / prediction H) := by
    rw [mainTerm,mainTerm,hk]
    field_simp [hp.ne', (prediction_pos ha).ne']
    ring
  have hm := div_pos (main_pos ha hp) (prediction_pos ha)
  rw [he,log_mul (by positivity) hm.ne',add_sub_cancel_right,log_pow,Nat.cast_ofNat] at ht
  have hl := (s.mesh_zero.const_sub 1).mul ht
  rw [sub_zero,one_mul] at hl
  filter_upwards [segments_to s sqrt_depth (Eventually.of_forall fun _ => le_rfl),
    atExponent_order hb,before_near hz hp hb',nearRoot_le,hl.eventually_const_le ha']
    with x seg h₁ h₂ h₃ h₄
  have h := h₂.trans h₃
  refine ⟨h,le_trans ?_ (mesh_log (seg.restrict h₁ h).1)⟩
  simpa only [sub_sub_sub_cancel_right] using h₄

theorem powers_available (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, smallEnd x ≤ thirdEnd x ∧ thirdEnd x ≤ x.sqrt ∧
      (∀ i ∈ stages (startPower x) (smallEnd x), freq H i ≤ 1/200) ∧
      11/25 ≤ ∑ i ∈ stages (startPower x) (smallEnd x), freq H i ∧
      227/100 ≤ ∑ i ∈ stages (startPower x) (thirdEnd x), freq H i := by
  have hh := congrArg log (show (5/4:ℝ)^3 = 2*(125/128) by norm_num)
  rw [log_pow,log_mul (by norm_num) (by norm_num),Nat.cast_ofNat] at hh
  have hlo : (223:ℝ)/1000 < log (5/4) := by
    linarith only [hh,log_two_gt_d9,one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 125/128)]
  have hs : (11:ℝ)/25 < 2*log (1/10 / (2/25)) := by
    rw [show (1:ℝ)/10 / (2/25) = 5/4 by norm_num]
    linarith only [hlo]
  have hw : (227:ℝ)/100 < 2*log (1/4 / (2/25)) := by
    rw [show (1:ℝ)/4 / (2/25) = 2*(5/4)^2 by norm_num,log_mul (by norm_num) (by norm_num),
      log_pow,Nat.cast_ofNat]
    linarith only [hlo,log_two_gt_d9]
  have s := power_start ha hk
  filter_upwards [power_mass ha hk (by norm_num) (by norm_num) hs,
    power_mass ha hk (by norm_num) (by norm_num) hw,
    atExponent_order (by norm_num : (1:ℝ)/10 ≤ 1/4),
    segments_to s sqrt_depth (Eventually.of_forall fun _ => le_rfl),
    s.mesh_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/200)] with x he hl ho seg hm
  refine ⟨ho,hl.1,fun i hi => (seg.freq_le ?_).trans hm,he.2,hl.2⟩
  exact Ico_subset_Ico le_rfl (cutoff_mono he.1) hi

end
end TupleTransfer.Lower.Collision
