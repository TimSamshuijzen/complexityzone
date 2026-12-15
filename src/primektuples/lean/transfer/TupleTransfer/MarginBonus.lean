import TupleTransfer.MarginalTest

/-!
# An unconditional improvement when keeping the six-hit count

The excess over the two-count floor is a separate, nonnegative
payment. Even the pooled one-minus-three balance suffices to
lower-bound it, without pairing labels or retaining cell totals.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

def HitMargins.balance (d : HitMargins) := d.oneL+d.oneR-d.threeL-d.threeR

def sweepBalance (x : ℕ) :=
  orientedSum x fun i j => (orientedMargins x i j).balance

def sweepBonus (x : ℕ) :=
  marginalCredit overlapLow x - (tailMixed x/4 + 11/12*marginalSix overlapLow x)

theorem HitMargins.balance_le (d : HitMargins) :
    d.size/4 + 11/12*d.six overlapLow + d.balance/12 ≤ d.credit overlapLow := by
  unfold credit balance overlapLow
  linarith only [le_max_left 0 (d.oneL+d.oneR-d.size),
    le_max_right 0 (d.oneL+(d.size-d.threeR)-d.size),
    le_max_right 0 (d.size-d.threeL+d.oneR-d.size)]

theorem sweep_bonus (hx : 243 ≤ x) : max 0 (sweepBalance x) / 12 ≤ sweepBonus x := by
  have hu := fifth_three hx
  have hl := far_large_explicit hx
  rw [sweepBonus,← max_div_div_right (by norm_num : (0:ℝ) ≤ 12),zero_div]
  refine max_le (sub_nonneg.mpr (aggregate_floor hu hl)) ?_
  rw [le_sub_iff_add_le',← weighted_one hu hl,weighted_oriented hu hl]
  let g := fun i j => (orientedMargins x i j).size/4 +
    11/12*(orientedMargins x i j).six overlapLow + (orientedMargins x i j).balance/12
  refine le_trans (b := orientedSum x g) (le_of_eq ?_)
    (oriented_mono fun i j _ _ _ => (orientedMargins x i j).balance_le)
  simp only [sweepBalance,marginalSix,orientedSum,sum_div,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [g,orientedPay,sum_const,nsmul_eq_mul,mul_one,orientedMargins,sweepMargins]
  ring

theorem credit_with_six (hx : 243 ≤ x) :
    sharedAllowance x + sweepBonus x ≤ weightedMixed x sharedRate := by
  have hu := fifth_three hx
  have hl := far_large_explicit hx
  have he : sharedAllowance x + sweepBonus x =
      marginalCredit overlapLow x + 11/12*(sixMixed x - marginalSix overlapLow x) := by
    unfold sharedAllowance sweepBonus
    ring
  rw [he,sixMixed,weighted_oriented hu hl,weighted_oriented hu hl]
  let g := fun i j => (orientedMargins x i j).credit overlapLow +
    11/12*(orientedPay x i j (fun t => if t = 6 then 1 else 0) -
      (orientedMargins x i j).six overlapLow)
  refine le_trans (b := orientedSum x g) (le_of_eq ?_)
    (oriented_mono fun _ _ hi hj ht => (oriented_credit hu hi hj ht).2.2)
  simp only [marginalCredit,marginalSix,orientedSum,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  dsimp only [g]
  ring

theorem bonus_survival :
    ∀ᶠ x in atTop, 261/10000 * roughCount {0,2} (fifth x) x + sharedAllowance x + sweepBonus x ≤
      roughCount {0,2} x.sqrt x + shortGap {0,2} x (fifth x) x.sqrt (9/10) := by
  filter_upwards [shared_reference_bound,model_ceiling,eventually_ge_atTop 243] with x hb hm hx
  rw [sharedTail] at hb
  linarith only [hb,hm,credit_with_six hx]

end
end TupleTransfer.Lower.Collision
