import TupleTransfer.TailMembers

/-!
# Keep the mixed intersections in the signed tail bound

Each ordered mixed occurrence contributes at least 1/12 of
credit beyond x^(9/10). The short-product test can spend this
amount in addition to the earlier margin of 17/1250.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

def tailMixed (x : ℕ) : ℝ :=
  let I := stages (fifth x) x.sqrt
  ∑ i ∈ I, ∑ j ∈ tailRow (9/10) x I i,
    ((mixedStarts x (fifth x) (trial i) (trial j)).card : ℝ)

theorem reflected_tail :
    ∀ᶠ x in atTop, signedTail {0,2} x (fifth x) x.sqrt (9/10) + tailMixed x / 12 ≤
      33/1250 * roughCount {0,2} (fifth x) x := by
  have hz := fifth_depth.grows (by norm_num)
  have hc : -2 * log (2*((9:ℝ)/10)-1) ≤ 447/1000 - 1/2000 := by
    linarith only [log_nine_tenths]
  have he : (1057:ℝ)/4000 * ((447/1000)^2/2) ≤ 33/1250 := by norm_num
  filter_upwards [triangle_cost twins_admissible (by decide) (by norm_num) hc,
    tail_is_large {0,2} (β := 9/10) (by norm_num),hz.eventually (eventually_ge_atTop 3),
    eventually_gt_atTop 0] with x hw hl hu hx
  rw [mul_comm (33/1250:ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw.trans he)
    (show 0 ≤ roughCount {0,2} (fifth x) x from Nat.cast_nonneg _))
  simp only [signedTail,tailMixed,sum_div,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  obtain ⟨hm,ht⟩ := mem_filter.mp hj
  obtain ⟨hne,hj'⟩ := mem_erase.mp hm
  exact tail_credit hx hu hi hj' hne (hl i j ht) ht

theorem resolved_of_reflected
    (hw : ∃ᶠ x in atTop, shortGap {0,2} x (fifth x) x.sqrt (9/10) ≤
      17/1250 * roughCount {0,2} (fifth x) x + tailMixed x / 12) :
    ∃ᶠ x in atTop, resolvedGap {0,2} x (fifth x) x.sqrt ≤ roughCount {0,2} (fifth x) x / 25 := by
  refine (hw.and_eventually reflected_tail).mono fun x h => ?_
  rw [← short_add_tail _ _ _ _ (9/10)]
  linarith only [h.1,h.2]

theorem twins_of_reflected {c : ℝ} (hc : c < 17/1250)
    (h : ∃ᶠ x in atTop, let u := fifth x
      mixedGap {0,2} x u x.sqrt (shortRows (9/10) x u x.sqrt) ≤
        c * roughCount {0,2} u x + tailMixed x / 12) :
    InfinitelyManyPrimeTuples {0,2} := by
  refine (pairs_of_resolved twins_admissible (by decide) (resolved_of_reflected ?_)).infinite
  refine (h.and_eventually (mixed_short twins_admissible (by decide)
    (sub_pos.mpr hc))).mono fun x hx => ?_
  have hb := (abs_le.mp (hx.2 (9/10))).1
  have hh := hx.1
  dsimp only at hh
  linarith only [hb,hh]

end
end TupleTransfer.Lower.Collision
