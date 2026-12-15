import TupleTransfer.ExchangeCeiling

/-!
# An additive saving for pairs

A saving of eight from log √log x suffices at arbitrarily large x.
It yields more than 90 times the buffer at the incomplete cutoff.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}

theorem exp_eight : (2048:ℝ) < exp 8 := by
  rw [← log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2048),
    show (2048:ℝ) = 2^11 by norm_num,log_pow]
  push_cast
  linarith [log_two_lt_d9]

theorem pair_survival_with_error (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, ∀ t : ℝ, t ≤ log (rootLog x) - 8 →
      (roughCount H (fifth x) x + nearBuffer H fifth x) * exp (-t) ≤
        roughCount H (nearRoot x) x + nearBuffer H fifth x +
          overhead H x (fifth x) * nearBuffer H fifth x *
            (log (rho H (fifth x)) - log (rho H (nearRoot x))) +
          expectedStarts H x (fifth x) / 40 * exp (-t) →
      90 * nearBuffer H fifth x < roughCount H (nearRoot x) x := by
  have s := pair_start ha hk
  have ho : 7 + 2 * (H.card:ℝ)^2 * (1/(1/5:ℝ)) < 48 := by rw [hk]; norm_num
  filter_upwards [s.segments,s.supply,
    (s.depth.grows s.ap).eventually (eventually_ge_atTop 2),
    (overhead_limit s).eventually_le_const ho,
    s.ratio.eventually_le_const (pair_cost ha hk),
    rootLog_grows.eventually_gt_atTop 0] with x seg hs hu he hl hr
  intro t hx ht
  let B := nearBuffer H fifth x
  have hp : 0 < B := div_pos seg.initial hr
  have hv : 2048/rootLog x < exp (-t) := by
    refine (div_lt_div_of_pos_right exp_eight hr).trans_le ?_
    rw [show exp 8 / rootLog x = exp (8 - log (rootLog x)) by rw [exp_sub,exp_log hr],exp_le_exp]
    linarith only [hx]
  have hm := mul_lt_mul_of_pos_left hv (mul_pos s.dp seg.initial)
  have hg := mul_le_mul_of_nonneg_right (hs.trans (le_add_of_nonneg_right hp.le))
    (exp_pos (-t)).le
  have hc := mul_le_mul_of_nonneg_left hl
    (mul_nonneg (overhead_nn H x hu) hp.le)
  have hd : (3/25) * expectedStarts H x (fifth x) * (2048/rootLog x) =
      (3/25)*2048*B := by unfold B nearBuffer; ring
  change 90*B < _
  change (3/25) * expectedStarts H x (fifth x) * _ < _ at hm
  rw [hd] at hm
  change _ ≤ roughCount H (nearRoot x) x + B +
    overhead H x (fifth x) * B * (log (rho H (fifth x)) - log (rho H (nearRoot x))) +
      expectedStarts H x (fifth x) / 40 * exp (-t) at ht
  linarith only [hm,hg,ht,hc,mul_le_mul_of_nonneg_right he hp.le,hp]

theorem pair_exchange_survival (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, nearExchange H fifth x ≤ log (rootLog x) - 8 →
      90 * nearBuffer H fifth x < roughCount H (nearRoot x) x := by
  have s := pair_start ha hk
  filter_upwards [s.segments,buffer_order s,(s.depth.grows s.ap).eventually (eventually_ge_atTop 2),
    pair_survival_with_error ha hk] with x seg hb hu he
  intro hx
  exact he _ hx ((exchange_bound seg hu hb).trans (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg seg.initial.le (by norm_num)) (exp_pos _).le)))

theorem pairs_of_buffer (ha : Admissible H) (hk : H.card = 2)
    (he : ∃ᶠ x in atTop, 90 * nearBuffer H fifth x < roughCount H (nearRoot x) x) :
    InfinitelyManyPrimeTuples H := by
  apply (pair_start ha hk).of_floors (pair_gap ha hk)
  refine (he.and_eventually (rootLog_grows.eventually_ge_atTop 2)).mono ?_
  rintro x ⟨hx,ht⟩
  let T := ⌊rootLog x⌋₊
  have hv : rootLog x < (T:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : 0 < (T:ℝ) := by linarith
  have h₀ : 0 < rootLog x := by linarith
  refine ⟨T,Nat.cast_pos.mp hp,Nat.floor_le h₀.le,lt_of_le_of_lt ?_ hx⟩
  rw [cap,nearBuffer,← mul_div_assoc,div_le_div_iff₀ hp h₀]
  have hm : 0 ≤ expectedStarts H x (fifth x) :=
    mul_nonneg (by positivity) (rho_nonneg _ _)
  linarith only [mul_le_mul_of_nonneg_right (show rootLog x ≤ 2*(T:ℝ) by linarith) hm]

theorem pairs_of_saving (ha : Admissible H) (hk : H.card = 2)
    (he : ∃ᶠ x in atTop, nearExchange H fifth x ≤ log (rootLog x) - 8) :
    InfinitelyManyPrimeTuples H := by
  exact pairs_of_buffer ha hk ((he.and_eventually (pair_exchange_survival ha hk)).mono
    fun _ hx => hx.2 hx.1)

theorem twins_of_saving
    (he : ∃ᶠ x in atTop, nearExchange {0,2} fifth x ≤ log (rootLog x) - 8) :
    InfinitelyManyPrimeTuples {0,2} :=
  pairs_of_saving twins_admissible (by decide) he

theorem pair_finite_window (ha : Admissible H) (hk : H.card = 2)
    (hf : ¬InfinitelyManyPrimeTuples H) :
    ∃ C : ℝ, ∀ᶠ x in atTop,
      log (rootLog x) - 8 < nearExchange H fifth x ∧
      nearExchange H fifth x ≤ log (rootLog x) + C := by
  obtain ⟨C,hC⟩ := upper_near (pair_start ha hk)
  have ht := mt (pairs_of_saving ha hk) hf
  rw [not_frequently] at ht
  exact ⟨C,(ht.and hC).mono fun _ hx => ⟨not_le.mp hx.1,hx.2⟩⟩

end
end TupleTransfer.Lower.Collision
