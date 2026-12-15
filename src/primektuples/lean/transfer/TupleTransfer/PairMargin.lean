import TupleTransfer.ExchangeLimit
import TupleTransfer.PairTail

/-!
# Smaller tolerances for the loss and a larger allowance for exceptions
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

theorem pairs_of_thirty (ha : Admissible H) (hk : H.card = 2)
    (he : ∃ᶠ x in atTop, 30 * nearBuffer H fifth x < roughCount H (nearRoot x) x) :
    InfinitelyManyPrimeTuples H := by
  have ht := (plus_one_density H fifth_depth (by norm_num)).const_mul 30
  have hp := prediction_pos ha
  have hm : mainTerm H (1/5) = (25/4) * prediction H := by
    rw [← half_main,mainTerm,mainTerm,hk]
    ring
  have hh : 185 * prediction H < 30 * mainTerm H (1/5) := by rw [hm]; linarith
  apply pairs_of_nearRoot ha hk (show 180 * prediction H < 185 * prediction H by linarith)
  refine (he.and_eventually ((ht.eventually_const_le hh).and
    (rootLog_grows.eventually_gt_atTop 0))).mono ?_
  rintro x ⟨hv,hl,hr⟩
  rw [nearBuffer,← mul_div_assoc,div_lt_iff₀ hr] at hv
  have hg := mul_le_mul_of_nonneg_right hv.le (scale_nonneg H.card x)
  rw [expectedStarts,mul_assoc (30:ℝ)] at hg
  rw [scaledRough,mul_right_comm]
  exact hl.trans hg

theorem pair_cost_sharp (ha : Admissible H) (hk : H.card = 2) :
    logCost H (1/5) < 11/6 := by
  have hm : mainTerm H (1/5) = (25/4) * prediction H := by
    rw [← half_main,mainTerm,mainTerm,hk]
    ring
  rw [logCost,hm,mul_div_cancel_right₀ _ (prediction_pos ha).ne']
  have he : (25/4:ℝ)^3 = (2^4 * (125/128))^2 := by norm_num
  have ht := congrArg log he
  rw [log_pow,log_pow,log_mul (by norm_num) (by norm_num),log_pow] at ht
  push_cast at ht
  linarith [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 125/128)]

theorem log_384 : log 384 < 599/100 := by
  rw [show (384:ℝ) = 2^9 * (3/4) by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
  push_cast
  linarith [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/4)]

theorem pairs_of_six (ha : Admissible H) (hk : H.card = 2)
    (he : ∃ᶠ x in atTop, nearExchange H fifth x ≤ log (rootLog x) - 6) :
    InfinitelyManyPrimeTuples H := by
  have s := pair_start ha hk
  apply pairs_of_thirty ha hk
  have ht := (exchange_limit s).eventually_const_lt (show -(1/100:ℝ) < 0 by norm_num)
  refine (he.and_eventually (ht.and (s.supply.and (s.segments.and
    (rootLog_grows.eventually_gt_atTop 0))))).mono ?_
  rintro x ⟨hx,hh,hs,seg,hr⟩
  let B := nearBuffer H fifth x
  have hp : 0 < B := div_pos seg.initial hr
  have hu : 0 < roughCount H (fifth x) x + B := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hp
  have hv : 0 < roughCount H (nearRoot x) x + B := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hp
  have h₁ : 384 * (roughCount H (fifth x) x + B) <
      rootLog x * (roughCount H (nearRoot x) x + B) := by
    rw [← log_lt_log_iff (by positivity) (mul_pos hr hv),log_mul (by norm_num) hu.ne',
      log_mul hr.ne' hv.ne']
    unfold logLoss at hh
    unfold B
    linarith only [log_384,hx,hh]
  have h₂ : rootLog x * B = expectedStarts H x (fifth x) := mul_div_cancel₀ _ hr.ne'
  change 30*B < _
  apply lt_of_mul_lt_mul_left _ hr.le
  linarith only [h₁,h₂,hs,hp,seg.initial]

theorem twins_of_six
    (he : ∃ᶠ x in atTop, nearExchange {0,2} fifth x ≤ log (rootLog x) - 6) :
    InfinitelyManyPrimeTuples {0,2} :=
  pairs_of_six twins_admissible (by decide) he

end
end TupleTransfer.Lower.Collision
