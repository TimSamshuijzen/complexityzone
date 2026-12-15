import TupleTransfer.ExchangeBound

/-!
# A mixed-pair test allowing logarithmic growth

The ratio can be tested using only the two kinds of partners and the
number of first deletions. The final count is not an input.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}

theorem error_limit (s : Start H z α K d) (hy : LogDepth Y (1/2)) :
    Tendsto (fun x => overhead H x (z x) * (log (rho H (z x)) - log (rho H (Y x))))
      atTop (𝓝 ((7 + 2 * (H.card:ℝ)^2 * (1/α)) * logCost H α)) :=
  (((factor_limit s).const_mul (2 * (H.card:ℝ)^2)).const_add 7).mul (cost_limit s hy)

theorem exchange_beats_buffer (s : Start H z α K d) (hy : LogDepth Y (1/2))
    (hs : ∀ᶠ x in atTop, Y x ≤ x.sqrt)
    (ht : Tendsto t atTop atTop)
    (hb : ∀ᶠ x : ℕ in atTop, ((x:ℝ)+1)/z x ≤ b x)
    (hr : Tendsto (fun x => log (expectedStarts H x (z x) / b x) / t x) atTop (𝓝 γ))
    (hc : c < γ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ x in atTop, exchangeSum H x (z x) (Y x) (b x) ≤ c * t x →
      C * b x < roughCount H (Y x) x := by
  let L := (7 + 2 * (H.card:ℝ)^2 * (1/α)) * logCost H α
  let D := C + 1 + (|L|+1)
  have hd : 0 < D := by unfold D; positivity
  have hh := hr.add (ht.const_div_atTop (log d - log D))
  rw [add_zero] at hh
  filter_upwards [segments_to s hy hs,s.supply,ht.eventually_gt_atTop 0,
    (s.depth.grows s.ap).eventually (eventually_ge_atTop 2),hb,
    hh.eventually_const_lt hc,(error_limit s hy).eventually_le_const
      (show L < |L|+1 by linarith [le_abs_self L])] with x seg hu hp hz hb' hv hw
  intro h
  by_contra! hsmall
  have hu' : 0 < z x := by omega
  have hb₀ : 0 < b x := lt_of_lt_of_le (by positivity) hb'
  have he := (mul_le_mul_of_nonneg_right
    (hu.trans (le_add_of_nonneg_right hb₀.le)) (exp_pos _).le).trans (exchange_bound seg hz hb')
  have hg : d * expectedStarts H x (z x) * exp (-exchangeSum H x (z x) (Y x) (b x)) ≤ D*b x := by
    unfold D
    linarith only [he,hsmall,mul_le_mul_of_nonneg_right hw hb₀.le]
  have hl := log_le_log (mul_pos (mul_pos s.dp seg.initial) (exp_pos _)) hg
  rw [log_mul (mul_pos s.dp seg.initial).ne' (exp_pos _).ne',log_mul s.dp.ne' seg.initial.ne',
    log_mul hd.ne' hb₀.ne',log_exp] at hl
  simp only [Pi.add_apply,← add_div,log_div seg.initial.ne' hb₀.ne'] at hv
  linarith only [h,hl,(lt_div_iff₀ hp).mp hv]

def nearExchange (H : Finset ℕ) (z : ℕ → ℕ) (x : ℕ) :=
  exchangeSum H x (z x) (nearRoot x) (nearBuffer H z x)

def fullExchange (H : Finset ℕ) (z : ℕ → ℕ) (x : ℕ) :=
  exchangeSum H x (z x) x.sqrt (fullBuffer z x)

theorem of_near_exchange (s : Start H z α K d) (hc : c < 1/2)
    (he : ∃ᶠ x in atTop, nearExchange H z x ≤ c * log (log x)) :
    InfinitelyManyPrimeTuples H := by
  refine of_near_multiples s fun _ hC => ?_
  have hh := exchange_beats_buffer s nearRoot_depth nearRoot_le
    (tendsto_log_atTop.comp Mertens.log_grows) (buffer_order s) (near_scale s) hc hC
  exact (he.and_eventually hh).mono fun _ hx => hx.2 hx.1

theorem of_full_exchange (s : Start H z α K d) (hc : c < α)
    (he : ∃ᶠ x in atTop, fullExchange H z x ≤ c * log x) :
    InfinitelyManyPrimeTuples H := by
  refine of_full_multiples s fun _ hC => ?_
  have hh := exchange_beats_buffer s sqrt_depth (Eventually.of_forall fun _ => le_rfl)
    Mertens.log_grows (Eventually.of_forall fun _ => le_rfl) (full_scale s) hc hC
  exact (he.and_eventually hh).mono fun _ hx => hx.2 hx.1

theorem twins_of_exchange (hc : c < 1/2)
    (he : ∃ᶠ x in atTop, nearExchange {0,2} fifth x ≤ c * log (log x)) :
    InfinitelyManyPrimeTuples {0,2} :=
  of_near_exchange (pair_start twins_admissible (by decide)) hc he

theorem tuples_of_exchange (ha : Admissible H) (hd : 0 < H.card) (hc : c < 1/2)
    (he : ∃ᶠ x in atTop, nearExchange H (early H) x ≤ c * log (log x)) :
    InfinitelyManyPrimeTuples H :=
  of_near_exchange (general_start ha hd) hc he

end
end TupleTransfer.Lower.Collision
