import TupleTransfer.TailAmounts

/-!
# Signed gap with shared recovery

The short part is unchanged, including every third hit there.
The new tail subtracts the start-wise recovery from exactly the
same tail model. It is not the old signed tail.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

def tailModel (x : ℕ) :=
  ∑ i ∈ band x, ∑ j ∈ tailRow (9/10) x (band x) i,
    roughCount {0,2} (fifth x) x * pairModel {0,2} (fifth x) x.sqrt i j

def sharedTail (x : ℕ) := tailModel x - weightedMixed x sharedRate

theorem model_ceiling :
    ∀ᶠ x in atTop, tailModel x ≤ 33/1250 * roughCount {0,2} (fifth x) x := by
  have hc : -2 * log (2*((9:ℝ)/10)-1) ≤ 447/1000 - 1/2000 := by
    linarith only [log_nine_tenths]
  have he : (1057:ℝ)/4000 * ((447/1000)^2/2) ≤ 33/1250 := by norm_num
  filter_upwards [triangle_cost twins_admissible (by decide) (by norm_num) hc] with x hh
  rw [mul_comm (33/1250:ℝ)]
  simpa only [tailModel,band,pairModel,mul_sum] using mul_le_mul_of_nonneg_left (hh.trans he)
    (show 0 ≤ roughCount {0,2} (fifth x) x from Nat.cast_nonneg _)

theorem shared_tail_bound :
    ∀ᶠ x in atTop, sharedTail x + tailMixed x / 4 + 11/12 * sixMixed x ≤
      33/1250 * roughCount {0,2} (fifth x) x := by
  have hz := fifth_depth.grows (by norm_num)
  filter_upwards [model_ceiling,tail_is_large {0,2} (β := 9/10) (by norm_num),
    hz.eventually (eventually_ge_atTop 3)] with x he hl hu
  rw [sharedTail]
  linarith only [he,shared_lower hu hl]

theorem short_balance (x : ℕ) :
    let u := fifth x
    let y := x.sqrt
    let R := roughCount {0,2} u x
    shortGap {0,2} x u y (9/10) + shortCredit x + tailModel x =
      momentError {0,2} x u y 1 +
        ∑ i ∈ band x, ∑ j ∈ (band x).erase i, R * pairModel {0,2} u y i j := by
  intro u y R
  rw [shortGap,shortCredit,tailModel,add_assoc,add_assoc,← sum_add_distrib,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [shortRows,← add_assoc,← sum_add_distrib,add_comm]
  unfold tailRow
  conv_rhs => rw [← sum_filter_add_sum_filter_not ((band x).erase i)
    (fun j => farAt x i j)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [signed_chosen _ _ _ (mem_of_mem_erase (mem_filter.mp hj).1),sub_add_cancel]

theorem shared_identity (x : ℕ) :
    let u := fifth x
    let y := x.sqrt
    let R := roughCount {0,2} u x
    pairReference (band x) (band x) (freq {0,2}) * R -
      (shortGap {0,2} x u y (9/10) + sharedTail x) =
        R - hitMoment {0,2} x u y 1 + (shortCredit x + weightedMixed x sharedRate) := by
  have hh := short_balance x
  dsimp only at hh ⊢
  rw [moment_error_eq,distinct_one] at hh
  simp only [← mul_sum,pairModel,band] at hh
  rw [pairReference,sharedTail]
  unfold band
  linarith only [hh]

theorem shared_reference_bound :
    ∀ᶠ x in atTop, (21/400) * roughCount {0,2} (fifth x) x ≤
      roughCount {0,2} x.sqrt x + (shortGap {0,2} x (fifth x) x.sqrt (9/10) + sharedTail x) := by
  have hz := fifth_depth.grows (by norm_num)
  filter_upwards [pair_reference twins_admissible (by decide),
    segments_to (pair_start twins_admissible (by decide)) sqrt_depth
      (Eventually.of_forall fun _ => le_rfl),
    tail_is_large {0,2} (β := 9/10) (by norm_num),hz.eventually (eventually_ge_atTop 3),
    eventually_gt_atTop 0] with x he seg hl hu hx
  have hh := shared_identity x
  dsimp only [band] at hh
  rw [full_reference] at hh
  have ht := mul_le_mul_of_nonneg_right he
    (show 0 ≤ roughCount {0,2} (fifth x) x from Nat.cast_nonneg _)
  linarith only [hh,ht,sharing_sieve hx hu seg.order hl]

end
end TupleTransfer.Lower.Collision
