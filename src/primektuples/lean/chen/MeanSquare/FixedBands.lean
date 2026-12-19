import MeanSquare.Transition

/-!
Short windows with a fixed model. A finer scale controls the residual
by the uniform estimate. Passing back to the original cutoff uses
cancellation of the extra terms across neighboring frequencies.
-/

open Finset Filter Real
noncomputable section
namespace TupleTransfer.MeanSquare

variable {x H J M : ℕ} {L K : ℝ}

lemma width_lower (x : ℕ) (hh : 0 < H) : 2*x+1 ≤ 16*width x H*H := by
  have hp : 0 < 16*H := by positivity
  have he : (2*x+1)/(16*H) < width x H := Nat.lt_succ_self _
  rw [Nat.div_lt_iff_lt_mul hp] at he
  exact he.le.trans_eq (by ring)

lemma split_power (M x J : ℕ) (L K : ℝ) :
    power M (band J (centered M x weight (residual L))) ≤
      2 * power M (band J (centered M x weight (residual K))) +
      2 * power M (band J (centered M x weight (changeModel L K))) := by
  have he (j : ℕ) : centered M x weight (residual L) j =
      centered M x weight (residual K) j + centered M x weight (changeModel L K) j := by
    unfold centered spectrum residual changeModel
    simp only [ft_sub,corr,mul_sub,sum_sub_distrib,Complex.ofReal_sub]
    ring
  simp only [power,band,he,sum_add_distrib]
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  change ‖band J (centered M x weight (residual K)) i + band J (centered M x weight (changeModel L K)) i‖^2 ≤
    2*‖band J (centered M x weight (residual K)) i‖^2 + 2*‖band J (centered M x weight (changeModel L K)) i‖^2
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith [sq_nonneg (‖band J (centered M x weight (residual K)) i‖ -
      ‖band J (centered M x weight (changeModel L K)) i‖)])

theorem transfer_band (hx : 0 < x) (hh : 0 < H) (hl : 1 ≤ L) (hc : 2*cap+12 ≤ L^3)
    (hk : 2*L ≤ K) (hL : AccurateAt (2*x) L) (hK : AccurateAt (2*x) K)
    (hb : BandBound x H K) : BandBound x H L := by
  let M := 2*x+1
  let J := width x H
  have hj : 0 < J := Nat.succ_pos _
  have hp : 0 < L := by linarith
  have hq : 0 < K := by linarith
  have hm : (M:ℝ) ≤ 16*J*H := by exact_mod_cast width_lower x hh
  have h1 : (8000:ℝ)/K ≤ 4000/L := by
    rw [div_le_div_iff₀ hq hp];linarith
  have ha := cap_pos
  have h2 : (2*cap+12)/L^4 ≤ 1/L := by
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith only [mul_le_mul_of_nonneg_right hc hp.le]
  have ht := transition_power (M:=M) rfl hx hj hl (by linarith : L ≤ K) hL hK
  have hs : power M (band J (centered M x weight (changeModel L K))) ≤
      480 * ((J:ℝ)^2*M*(H*(x*(1/L))^2)) := by
    refine ht.trans ?_
    calc
      _ ≤ 30*(M:ℝ)^2*J*x^2*(1/L)^2 := by gcongr
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right hm
          (show 0 ≤ 30*(M:ℝ)*J*x^2*(1/L)^2 by positivity)]
  have hu : power M (band J (centered M x weight (residual K))) ≤
      (J:ℝ)^2*M*(H*(x*(4000/L))^2) := by
    refine hb.trans ?_
    change (J:ℝ)^2*M*(H*(x*(8000/K))^2) ≤ _
    gcongr
  apply (split_power M x J L K).trans
  change _ ≤ (J:ℝ)^2*M*(H*(x*(8000/L))^2)
  refine (add_le_add (mul_le_mul_of_nonneg_left hu zero_le_two)
    (mul_le_mul_of_nonneg_left hs zero_le_two)).trans ?_
  simp only [div_eq_mul_inv]
  linarith only [show 0 ≤ (J:ℝ)^2*M*H*x^2*(L⁻¹)^2 by positivity]

/-- The residual is fixed before the log shortening A is chosen.
In particular b = 1 is the original model of radius log¹⁶(2x). -/
theorem fixed_band_power (b : ℕ) (hb : 0 < b) (A : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, 0 < H → (x:ℝ) ≤ H*(log x)^A → BandBound x H (scale b x) := by
  let k := b+(A+1)
  have hk : 0 < k := by omega
  filter_upwards [band_power k hk, double_limit.eventually (accurate_power k),
    double_limit.eventually (accurate_power b),log_large 2,
    double_limit.eventually (log_large (2*cap+12)),eventually_gt_atTop 0]
    with x hband hK hL hl hc hx
  intro H hh hH
  let D := log (2*x:ℕ)
  have hg : log x ≤ D := log_le_log (by positivity)
    (by exact_mod_cast (show x ≤ 2*x by omega))
  have hd : 1 ≤ D := by linarith
  have hu : D ≤ scale b x := le_self_pow₀ hd hb.ne'
  have hv := hd.trans hu
  have he : (log x)^A ≤ (scale k x)^4 := by
    apply (pow_le_pow_left₀ (by linarith) hg A).trans
    change D^A ≤ (D^k)^4
    rw [← pow_mul]
    exact pow_le_pow_right₀ hd (by omega)
  apply transfer_band hx hh hv _ _ hL hK (hband H (hH.trans (by gcongr)))
  · exact (hc.trans hu).trans (le_self_pow₀ hv (by decide : 3 ≠ 0))
  change 2*D^b ≤ D^(b+(A+1))
  rw [pow_add,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (hl.trans hg).trans (le_self_pow₀ hd (by omega))

end TupleTransfer.MeanSquare
