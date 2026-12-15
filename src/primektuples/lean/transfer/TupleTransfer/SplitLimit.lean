import TupleTransfer.SplitReference
import TupleTransfer.MomentLimit

/-!
# Deleting every intersection with two primes above the two-fifths power

The early frequency sum tends to log 4. The late sum is eventually
below 0.4465. Even the restricted reference retains a margin of 1.5%.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v y i j n k : ℕ} {A M a b : ℝ}
variable {U V : ℕ → Finset ℕ}

def twoFifths := atExponent (2/5)

theorem split_order : ∀ᶠ x in atTop, fifth x ≤ twoFifths x ∧ twoFifths x ≤ x.sqrt := by
  filter_upwards [atExponent_order (by norm_num : (1:ℝ)/5 ≤ 2/5),
    before_near (z := twoFifths) (atExponent_depth (by norm_num : (0:ℝ) < 2/5))
      (by norm_num) (by norm_num),nearRoot_le] with x h₁ h₂ h₃
  exact ⟨h₁,h₂.trans h₃⟩

theorem early_cost_limit (ha : Admissible H) (hk : H.card = 2) :
    Tendsto (fun x => log (rho H (fifth x)) - log (rho H (twoFifths x)))
      atTop (𝓝 (2*log 2)) := by
  have ht := (pair_start ha hk).ratio.sub
    (log_ratio_at (z := twoFifths) ha (atExponent_depth (by norm_num : (0:ℝ) < 2/5)) (by norm_num))
  have he : mainTerm H (1/5) / prediction H =
      2^2 * (mainTerm H (2/5) / prediction H) := by
    rw [mainTerm,mainTerm,hk]
    ring
  have hp := div_pos (main_pos ha (by norm_num : (0:ℝ) < 2/5)) (prediction_pos ha)
  rw [he,log_mul (by norm_num) hp.ne',add_sub_cancel_right,log_pow,Nat.cast_ofNat] at ht
  simpa only [sub_sub_sub_cancel_right] using ht

theorem late_cost_bound (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x : ℕ in atTop, log (rho H (twoFifths x)) - log (rho H x.sqrt) ≤ 893/2000 := by
  have ht := (cost_limit (pair_start ha hk) sqrt_depth).sub (early_cost_limit ha hk)
  have he : mainTerm H (1/5) = (2 * (5/4))^2 * prediction H := by
    rw [← half_main,mainTerm,mainTerm,hk]
    ring
  have hv : logCost H (1/5) - 2*log 2 < 893/2000 := by
    rw [logCost,he,mul_div_cancel_right₀ _ (prediction_pos ha).ne',log_pow,
      log_mul (by norm_num) (by norm_num),Nat.cast_ofNat]
    have hh := congrArg log (show (5/4:ℝ)^3 = 2*(125/128) by norm_num)
    rw [log_pow,log_mul (by norm_num) (by norm_num),Nat.cast_ofNat] at hh
    linarith only [hh,log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 125/128)]
  filter_upwards [ht.eventually_le_const hv] with x hx
  linarith only [hx]

theorem split_pair_reference (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x : ℕ in atTop, 3/200 ≤
      pairReference (stages (fifth x) (twoFifths x)) (stages (fifth x) x.sqrt) (freq H) := by
  have s := pair_start ha hk
  have ht := early_cost_limit ha hk
  have hl := (s.mesh_zero.const_sub 1).mul ht
  rw [sub_zero,one_mul] at hl
  filter_upwards [segments_to s sqrt_depth (Eventually.of_forall fun _ => le_rfl),
    split_order,s.mesh_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/10000),
    hl.eventually_const_le (show 13862/10000 < 2*log 2 by linarith only [log_two_gt_d9]),
    ht.eventually_le_const (show 2*log 2 < 13863/10000 by linarith only [log_two_lt_d9]),
    late_cost_bound ha hk] with x seg ho hm ha' hb hc
  obtain ⟨se,sl⟩ := seg.restrict ho.1 ho.2
  obtain ⟨he,hd⟩ := stage_union ho.1 ho.2
  rw [he]
  exact split_margin hd (freq_nn H) (fun _ hi => (se.freq_le hi).trans hm)
    (ha'.trans (mesh_log se)) (se.total_freq.trans hb) (sl.total_freq.trans hc)

end
end TupleTransfer.Lower.Collision
