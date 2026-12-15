import TupleTransfer.PairRows
import TupleTransfer.Interior

/-!
# An unconditional advance past the last positive grid row

Start just below 60/293. Sum the losses at the next primes using
the progression length through x^(41/200). The initial margin
survives even if every one of those rows costs the full upper bound.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

theorem loss_from_rows (s : Segment H x u y K) (hr : rowBound H x u y c) (hc : 0 ≤ c) :
    roughCount H u x - roughCount H y x ≤
      c * expectedStarts H x u * (log (rho H u) - log (rho H y)) := by
  have hh (i : ℕ) (hi : i ∈ stages u y) :
      deleted H x i ≤ c * expectedStarts H x u * freq H i := by
    have hg := sum_le_sum (s := H) fun h _ => hr i hi h
    rw [← mul_sum,hits_total (s.start.trans (s.primes hi).1) x,sum_const,nsmul_eq_mul] at hg
    rw [s.frequency hi,← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr (prm_pos _))]
    unfold trial at hg
    linarith only [hg]
  have hs := sum_le_sum (s := stages u y) hh
  unfold deleted at hs
  rw [← mul_sum,stages,Depth.telescope (alive H x) (cutoff_mono s.order),alive_cut,alive_cut] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left s.total_freq (mul_nonneg hc s.initial.le))

theorem bridge_supply (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, (49/5000) * expectedStarts H x (bridge x) ≤ roughCount H (bridge x) x := by
  have hz : LogDepth bridge (20477/100000) := atExponent_depth (by norm_num)
  filter_upwards [pair_grid (j := 293) ha hk hz (by norm_num) (by decide)
    (by decide) (by norm_num [Grid.height])] with x hx
  rw [PairTable.at_293] at hx
  exact (mul_le_mul_of_nonneg_right (by norm_num :
    (49:ℝ)/5000 ≤ 1 - (9901069505:ℝ)/10000000000)
    (mul_nonneg (by positivity) (rho_nonneg _ _))).trans hx

theorem bridge_cost (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, 3 * (log (rho H (bridge x)) - log (rho H (extended x))) ≤ 17/2500 := by
  have hz : LogDepth bridge (20477/100000) := atExponent_depth (by norm_num)
  have hy : LogDepth extended (41/200) := atExponent_depth (by norm_num)
  have ht := ((log_ratio_at ha hz (by norm_num)).sub (log_ratio_at ha hy (by norm_num))).const_mul 3
  have he : mainTerm H (20477/100000) / prediction H =
      (20500/20477)^2 * (mainTerm H (41/200) / prediction H) := by
    rw [mainTerm,mainTerm,hk]
    ring
  have hl : 3 * (log (mainTerm H (20477/100000) / prediction H) -
      log (mainTerm H (41/200) / prediction H)) < 17/2500 := by
    have hp := div_pos (main_pos ha (by norm_num : (0:ℝ) < 41/200)) (prediction_pos ha)
    rw [he,log_mul (by norm_num) hp.ne',add_sub_cancel_right,log_pow,Nat.cast_ofNat]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20500/20477)]
  filter_upwards [ht.eventually_le_const hl] with x hx
  rw [sub_sub_sub_cancel_right] at hx
  exact hx

theorem pair_extended (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, (3/1000) * expectedStarts H x (extended x) ≤ roughCount H (extended x) x := by
  have hz : LogDepth bridge (20477/100000) := atExponent_depth (by norm_num)
  have hy : LogDepth extended (41/200) := atExponent_depth (by norm_num)
  have s : Start H bridge (20477/100000) 45 (49/5000) :=
    ⟨ha,by omega,by norm_num,by norm_num,by norm_num,by norm_num,hz,pair_late_classes ha hk,
      bridge_supply ha hk⟩
  filter_upwards [s.segments,s.supply,bridge_rows ha hk,bridge_cost ha hk,
    atExponent_order (by norm_num : (20477:ℝ)/100000 ≤ 41/200),
    before_near hy (by norm_num) (by norm_num)] with x seg hs hr hl hu hv
  change bridge x ≤ extended x at hu
  have hd := loss_from_rows (seg.restrict hu hv).1 hr (by norm_num)
  have hm := mul_le_mul_of_nonneg_right hl seg.initial.le
  have he : expectedStarts H x (extended x) ≤ expectedStarts H x (bridge x) :=
    mul_le_mul_of_nonneg_left (rho_antitone H hu) (by positivity)
  linarith only [hd,hm,hs,he]

theorem extended_start (ha : Admissible H) (hk : H.card = 2) :
    Start H extended (41/200) 45 (3/1000) :=
  ⟨ha,by omega,by norm_num,by norm_num,by norm_num,by norm_num,atExponent_depth (by norm_num),
    pair_late_classes ha hk,pair_extended ha hk⟩

end
end TupleTransfer.Lower.Collision
