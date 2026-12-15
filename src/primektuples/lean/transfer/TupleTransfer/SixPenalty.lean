import TupleTransfer.SharedGap

/-!
# An improvement for the original signed tail as well

This uses just the original cubic credit. The second twelfth
is available on every ordered mixed occurrence except at six hits.
No sharing between different pairs is needed here.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

theorem tail_line (hu : 3 ≤ fifth x) (hi : i ∈ band x) (hj : j ∈ band x)
    (hne : j ≠ i) (hl : largeAt x i j) :
    let u := fifth x
    let y := x.sqrt
    signedCell {0,2} x u y i j +
      (∑ n ∈ mixedStarts x u (trial i) (trial j), lineValue 3 1 (hitsAt x n).card) ≤
        roughCount {0,2} u x * pairModel {0,2} u y i j := by
  let u := fifth x
  let y := x.sqrt
  let C := cell {0,2} x u y i j
  have hw : width {0,2} ≤ u := (by decide : width {0,2} ≤ 3).trans hu
  have hc : (∑ n ∈ mixedStarts x u (trial i) (trial j), lineValue 3 1 (hitsAt x n).card) ≤
      cubicCredit {0,2} x u y i j := by
    change _ ≤ lineValue 3 C.card (hitTotal C (hitsAt x))
    rw [← line_sum,← mixed_filter hu hi hj hl]
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro n hn _
    obtain ⟨hl',ha,hb⟩ := mem_filter.mp hn
    have hh : ((hitsAt x n).card:ℝ) ≤ 7 := by
      exact_mod_cast seven_hits (by omega) (by decide) hw (fifth_product x) hl hne hl' ha hb
    norm_num [lineValue]; linarith only [hh]
  have hg : 0 ≤ resolvedLocal {0,2} x u y i j := by
    rw [resolvedLocal]
    split
    · exact gain_nn _ _ _ _ _ _
    · exact le_rfl
  dsimp only
  rw [signedCell]
  linarith only [hc,hg]

theorem cubic_tail :
    ∀ᶠ x in atTop, signedTail {0,2} x (fifth x) x.sqrt (9/10) +
      weightedMixed x (fun t => lineValue 3 1 t) ≤ 33/1250 * roughCount {0,2} (fifth x) x := by
  have hz := fifth_depth.grows (by norm_num)
  filter_upwards [model_ceiling,tail_is_large {0,2} (β := 9/10) (by norm_num),
    hz.eventually (eventually_ge_atTop 3)] with x he hl hu
  refine le_trans ?_ he
  rw [weighted_cells hu hl,signedTail,tailModel,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hm,ht⟩ := mem_filter.mp hj
  obtain ⟨hne,hj'⟩ := mem_erase.mp hm
  exact tail_line hu hi hj' hne (hl i j ht)

theorem second_twelfth :
    ∀ᶠ x in atTop, signedTail {0,2} x (fifth x) x.sqrt (9/10) +
      (2 * tailMixed x - sixMixed x)/12 ≤ 33/1250 * roughCount {0,2} (fifth x) x := by
  have hz := fifth_depth.grows (by norm_num)
  filter_upwards [cubic_tail,tail_is_large {0,2} (β := 9/10) (by norm_num),
    hz.eventually (eventually_ge_atTop 3),eventually_gt_atTop 0] with x he hl hu hx
  refine le_trans (add_le_add le_rfl ?_) he
  rw [← weighted_one hu hl,sixMixed,weightedMixed,weightedMixed,weightedMixed,
    mul_sum,← sum_sub_distrib,sum_div]
  refine sum_le_sum fun n hn => ?_
  rcases (mixedEdges x n).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨ha,hb⟩ := mixed_split hx hu hn h
  have h₆ : (hitsAt x n).card ≤ 6 := by rw [member_sum hu]; omega
  have hd : (2 - (if (hitsAt x n).card = 6 then 1 else 0) : ℝ)/12 ≤
      lineValue 3 1 (hitsAt x n).card := by
    split
    next ht => norm_num [ht,lineValue]
    next ht =>
      have : ((hitsAt x n).card:ℝ) ≤ 5 := by
        exact_mod_cast (show (hitsAt x n).card ≤ 5 by omega)
      norm_num [lineValue]; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (mixedEdges x n).card))
  exact le_of_eq (by ring)

end
end TupleTransfer.Lower.Collision
