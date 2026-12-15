import TupleTransfer.PartnerPrecision
import TupleTransfer.ExchangeCeiling

/-!
# Vanishing relative error at the incomplete cutoff

First choose a fixed sieve with arbitrarily small density. Its
Legendre error is a constant, so it is absorbed by the ratio of
the two buffer sizes as x grows.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

theorem buffer_separation (s : Start H z α K d) :
    Tendsto (fun x => nearBuffer H z x / fullBuffer z x) atTop atTop := by
  have ht := (full_scale s).sub (loglog_small.div_const 2)
  rw [zero_div,sub_zero] at ht
  have hg : Tendsto (fun x => log (nearBuffer H z x / fullBuffer z x)) atTop atTop := by
    refine (ht.pos_mul_atTop s.ap Mertens.log_grows).congr' ?_
    filter_upwards [s.segments,(s.depth.grows s.ap).eventually (eventually_gt_atTop 0),
      Mertens.log_grows.eventually_gt_atTop 0] with x seg hz hx
    have hr : 0 < rootLog x := Real.sqrt_pos.mpr hx
    have hf : 0 < fullBuffer z x := div_pos (by positivity) (Nat.cast_pos.mpr hz)
    change (_ - _ / 2) * log x = _
    rw [nearBuffer,div_right_comm (expectedStarts H x (z x)),log_div (div_pos seg.initial hf).ne' hr.ne',
      rootLog,log_sqrt hx.le,sub_mul,div_mul_cancel₀ _ hx.ne',
      div_right_comm (log (log x)),div_mul_cancel₀ _ hx.ne']
  exact tendsto_atTop_mono (fun x => log_le_self (show 0 ≤ nearBuffer H z x / fullBuffer z x by
    unfold nearBuffer fullBuffer expectedStarts rootLog
    have := rho_nonneg H (z x)
    positivity)) hg

theorem precision_eventually (s : Start H z α K d) (hδ : 0 < δ) :
    ∀ᶠ x in atTop, Accurate H x (z x) (nearRoot x) (nearBuffer H z x)
      (δ * nearBuffer H z x) := by
  have hd := (rho_tendsto_zero (Finset.card_pos.mp s.dim)).comp prm_strictMono.tendsto_atTop
  obtain ⟨w,hw⟩ := (hd.eventually_lt_const (show 0 < δ/5 by positivity)).exists
  have hl := (overhead_limit s).const_add (4 * (legendreTerms H w:ℝ))
  have he := (hl.div_atTop (buffer_separation s)).const_add (5 * rho H (prm w))
  rw [add_zero] at he
  change rho H (prm w) < δ/5 at hw
  filter_upwards [s.segments,(cut_grows s.depth s.ap).eventually (eventually_ge_atTop w),
    (s.depth.grows s.ap).eventually (eventually_ge_atTop 2),buffer_order s,
    he.eventually_le_const (show 5 * rho H (prm w) < δ by linarith)] with x seg hi hu hb h
  have hz : (1:ℝ) ≤ z x := by exact_mod_cast (show 1 ≤ z x by omega)
  have hn : (z x:ℝ) ≤ x+1 := by
    exact_mod_cast (show z x ≤ x+1 from seg.order.trans
      (seg.stop.trans (by nlinarith [Nat.sqrt_le x])))
  have hf : 1 ≤ fullBuffer z x := (one_le_div (zero_lt_one.trans_le hz)).mpr hn
  have hp := zero_lt_one.trans_le (hf.trans hb)
  have ha := local_accuracy seg hu hi (hf.trans hb)
  have hh : localError H x (z x) w (nearBuffer H z x) ≤ δ * nearBuffer H z x := by
    change 5 * rho H (prm w) + (4 * (legendreTerms H w:ℝ) + overhead H x (z x)) /
      (nearBuffer H z x / fullBuffer z x) ≤ δ at h
    rw [div_div_eq_mul_div] at h
    have hh := mul_le_mul_of_nonneg_right h hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hh
    unfold localError
    unfold fullBuffer at hh
    linarith only [hh]
  exact ⟨ha.nn.trans hh,fun i hi h hg => (ha.small i hi h hg).trans hh,
    fun i hi h hg n hn => (ha.same i hi h hg n hn).trans (add_le_add_left hh _),
    fun i hi h hg n hn => (ha.mixed i hi h hg n hn).trans (add_le_add_left hh _)⟩

end
end TupleTransfer.Lower.Collision
