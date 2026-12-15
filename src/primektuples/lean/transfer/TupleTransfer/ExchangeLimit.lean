import TupleTransfer.ExchangeError

/-!
# The exchange sum recovers log loss up to o(1)

No positivity assumption on the last survivor count is needed.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

theorem exchange_limit (s : Start H z α K d) :
    Tendsto (fun x => nearExchange H z x -
      logLoss H x (z x) (nearRoot x) (nearBuffer H z x)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let L := |logCost H α|+1
  have hl : 1 ≤ L := le_add_of_nonneg_left (abs_nonneg _)
  have hl' : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨r,hr,hmin⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/2)
    (div_pos hε (show 0 < 2*L by positivity)))
  obtain ⟨hr',he⟩ := lt_min_iff.mp hmin
  have hc : 2*r*L < ε := by linarith only [(lt_div_iff₀ (by positivity : 0 < 2*L)).mp he]
  have hx : 2*r < ε := lt_of_le_of_lt (by nlinarith) hc
  have ht := s.ratio.eventually_le_const
    (show logCost H α < L by unfold L; linarith [le_abs_self (logCost H α)])
  filter_upwards [s.segments,precision_eventually s hr,ht,rootLog_grows.eventually_gt_atTop 0]
    with x seg acc hg hp
  let B := nearBuffer H z x
  have hb : 0 < B := div_pos seg.initial hp
  have hv : r*B < B := mul_lt_of_lt_one_left hb (by linarith)
  have h₁ := precise_lower seg acc hb
  rw [← mul_assoc, mul_div_cancel_right₀ _ hb.ne'] at h₁
  have h₂ := (precise_upper seg acc hv).trans
    (shifted_loss (mul_nonneg hr.le hb.le) hv)
  have h₃ : r*B/(B-r*B) ≤ 2*r := by
    rw [div_le_iff₀ (sub_pos.mpr hv)]
    have hh := mul_le_mul_of_nonneg_right (show r ≤ 1/2 from hr'.le) hb.le
    linarith only [mul_le_mul_of_nonneg_left hh hr.le]
  rw [Real.dist_eq,sub_zero,abs_lt]
  unfold nearExchange
  have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*r by positivity)
  unfold B at *
  constructor
  · linarith only [h₁,hc,hh]
  linarith only [h₂,h₃,hx]

end
end TupleTransfer.Lower.Collision
