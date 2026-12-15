import TupleTransfer.WindowCredit

/-!
# Every mixed start beyond x^(9/10) has at most six hits

Each specified prime is larger than x^(2/5). Three additional
distinct trials would make its member strictly larger than x+2.
Use nonnegativity on the rest of the original cell, keeping the
original rule for the adaptive improvement.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

theorem tail_member (hx : 0 < x) (hu : 3 ≤ fifth x)
    (hi : i ∈ stages (fifth x) x.sqrt) (hj : j ∈ stages (fifth x) x.sqrt)
    (ht : beyond (9/10) x (trial i) (trial j)) :
    x+2 < trial i * extraCost (fifth x) 3 := by
  have hp : twoFifths x < trial i := by
    by_contra! h
    exact (not_le.mpr ht) ((mul_le_mul (Nat.cast_le.mpr h) (Nat.cast_le.mpr (stage_trial hj))
      (by positivity) (by positivity)).trans (product_size x))
  have hr : (x:ℝ)^((2:ℝ)/5) < trial i := Nat.lt_of_floor_lt hp
  have hv : (x:ℝ)^((1:ℝ)/5) < (fifth x:ℝ)+1 := Nat.lt_floor_add_one _
  have hx' : (0:ℝ) < x := by positivity
  have he : (x:ℝ)^((2:ℝ)/5) * ((x:ℝ)^((1:ℝ)/5))^3 = x := by
    rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx']
    norm_num
  have hh : x < trial i * (fifth x+1)^3 := by
    have h := mul_lt_mul_of_pos_right hr (by positivity : 0 < ((x:ℝ)^((1:ℝ)/5))^3)
    rw [he] at h
    exact_mod_cast h.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hv.le 3) (by positivity))
  have := above_sieve hi
  rw [extraCost,if_pos (by decide : 2 ≤ 3),mul_add,mul_one]
  omega

theorem tail_six (hx : 0 < x) (hu : 3 ≤ fifth x)
    (hi : i ∈ stages (fifth x) x.sqrt) (hj : j ∈ stages (fifth x) x.sqrt)
    (ht : beyond (9/10) x (trial i) (trial j))
    (hn : n ∈ mixedStarts x (fifth x) (trial i) (trial j)) :
    (obstructions {0,2} (fifth x) x.sqrt n).card ≤ 6 := by
  have hr : beyond (9/10) x (trial j) (trial i) := by
    rw [beyond,mul_comm]; exact ht
  exact opposite_limit hu hi hj hn (tail_member hx hu hi hj ht) (tail_member hx hu hj hi hr)

theorem tail_credit (hx : 0 < x) (hu : 3 ≤ fifth x)
    (hi : i ∈ stages (fifth x) x.sqrt) (hj : j ∈ stages (fifth x) x.sqrt)
    (hne : j ≠ i) (hl : largeProduct {0,2} x (fifth x) i j)
    (ht : beyond (9/10) x (trial i) (trial j)) :
    let u := fifth x
    let y := x.sqrt
    signedCell {0,2} x u y i j + (mixedStarts x u (trial i) (trial j)).card / (12:ℝ) ≤
      roughCount {0,2} u x * pairModel {0,2} u y i j := by
  let u := fifth x
  let y := x.sqrt
  let U := obstructions {0,2} u y
  let C := cell {0,2} x u y i j
  let S := mixedStarts x u (trial i) (trial j)
  have hs : S ⊆ C := by
    unfold S
    rw [← mixed_eq hu hi hj hl]
    exact filter_subset _ _
  have hw : width {0,2} ≤ u := (by decide : width {0,2} ≤ 3).trans hu
  have hc : (S.card:ℝ)/12 ≤ cubicCredit {0,2} x u y i j := by
    change (S.card:ℝ)/12 ≤ lineValue 3 C.card (hitTotal C U)
    rw [← line_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun n hn _ => ?_))
    · have h (n : ℕ) (hn : n ∈ S) : (1:ℝ)/12 ≤ lineValue 3 1 (U n).card := by
        have hh : ((U n).card:ℝ) ≤ 6 := by exact_mod_cast tail_six hx hu hi hj ht hn
        norm_num [lineValue]; linarith only [hh]
      refine le_trans ?_ (sum_le_sum h)
      rw [sum_const,nsmul_eq_mul]; exact le_of_eq (by ring)
    · obtain ⟨hl',ha,hb⟩ := mem_filter.mp hn
      have hh : ((U n).card:ℝ) ≤ 7 := by
        exact_mod_cast seven_hits (by omega) (by decide) hw (fifth_product x) hl hne hl' ha hb
      norm_num [lineValue]; linarith only [hh]
  have hg : 0 ≤ resolvedLocal {0,2} x u y i j := by
    rw [resolvedLocal]
    split
    · exact gain_nn _ _ _ _ _ _
    · exact le_rfl
  change signedCell {0,2} x u y i j + (S.card:ℝ)/12 ≤ _
  rw [signedCell]
  linarith only [hc,hg]

end
end TupleTransfer.Lower.Collision
