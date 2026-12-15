import TupleTransfer.RatioPrecision

/-!
# Sharp bounds for the difference between the exchange sum and log loss
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

def logLoss (H : Finset ℕ) (x u y : ℕ) (B : ℝ) :=
  log (roughCount H u x + B) - log (roughCount H y x + B)

theorem precise_upper (s : Segment H x u y K) (acc : Accurate H x u y B E) (he : E < B) :
    exchangeSum H x u y B ≤ logLoss H x u y (B-E) := by
  let V := population H x (B-E)
  have hp (i : ℕ) : 0 < V i := pop_pos H x i (sub_pos.mpr he)
  have hv (i : ℕ) (hi : i ∈ stages u y) :
      exchange H x i B ≤ log (V i) - log (V (i+1)) := by
    have hl := one_sub_inv_le_log_of_pos (div_pos (hp i) (hp (i+1)))
    rw [log_div (hp i).ne' (hp (i+1)).ne',inv_div,← div_self (hp i).ne',← sub_div] at hl
    refine le_trans ((le_div_iff₀ (hp i)).mpr ?_) hl
    rw [show V i - V (i+1) = deleted H x i by unfold V population deleted; ring]
    exact acc.upper s hi (acc.nn.trans_lt he)
  have hh := sum_le_sum hv
  rw [stages,Depth.telescope (fun i => log (V i)) (cutoff_mono s.order)] at hh
  unfold V population at hh
  rw [alive_cut,alive_cut] at hh
  exact hh

theorem precise_lower (s : Segment H x u y K) (acc : Accurate H x u y B E) (hp : 0 < B) :
    logLoss H x u y B ≤ exchangeSum H x u y B +
      2 * E / B * (log (rho H u) - log (rho H y)) := by
  have he := acc.nn
  have hn := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he
  have hv (i : ℕ) (hi : i ∈ stages u y) :
      log (population H x B i) - log (population H x B (i+1)) ≤
        exchange H x i B + (2 * E / B) * freq H i := by
    have h₁ := pop_pos H x i hp
    have h₂ := pop_pos H x (i+1) hp
    rw [← log_div h₁.ne' h₂.ne']
    refine (log_le_sub_one_of_pos (div_pos h₁ h₂)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ h₂,add_mul,add_mul,one_mul]
    have hh := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (alive_nn H x (i+1)) :
      B ≤ population H x B (i+1)) (mul_nonneg (div_nonneg hn hp.le) (freq_nn H i))
    rw [mul_right_comm,div_mul_cancel₀ _ hp.ne'] at hh
    have hd := acc.lower s hi hp
    unfold population deleted at *
    linarith only [hh,hd]
  have hh := sum_le_sum hv
  rw [sum_add_distrib,← mul_sum,stages,Depth.telescope (fun i => log (population H x B i))
    (cutoff_mono s.order)] at hh
  unfold population at hh
  rw [alive_cut,alive_cut] at hh
  exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left s.total_freq (div_nonneg hn hp.le)) _)

theorem shifted_loss (he : 0 ≤ E) (hB : E < B) :
    logLoss H x u y (B-E) ≤ logLoss H x u y B + E/(B-E) := by
  have hr : 0 < B-E := sub_pos.mpr hB
  have ha : 0 < roughCount H u x + (B-E) := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hr
  have hb : 0 < roughCount H y x + (B-E) := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hr
  have hc : 0 < roughCount H y x + B := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (he.trans_lt hB)
  have hu := log_le_log ha (add_le_add_left (sub_le_self B he) (roughCount H u x))
  have hd := log_le_sub_one_of_pos (div_pos hc hb)
  rw [log_div hc.ne' hb.ne',← div_self hb.ne',← sub_div,
    show roughCount H y x + B - (roughCount H y x + (B-E)) = E by ring] at hd
  have ht := hd.trans (div_le_div_of_nonneg_left he hr (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  unfold logLoss
  linarith only [hu,ht]

end
end TupleTransfer.Lower.Collision
