import TupleTransfer.MixedEdges

/-!
# Five and six hits

At five hits a mixed tail pair forces one triple, giving six
ordered pairs where the cubic line is compulsory. At six hits
there are two triples and the star bound gives twenty-four.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

theorem five_pattern (hx : 0 < x) (hu : 3 ≤ fifth x) (hn : n ∈ startsAt x)
    (he : (mixedEdges x n).Nonempty) (ht : (hitsAt x n).card = 5) :
    (mixedEdges x n).card ≤ 4 ∧ 6 ≤ (fixedEdges x (hitsAt x n)).card := by
  obtain ⟨hl,hr⟩ := mixed_split hx hu hn he
  obtain ⟨hp,hq⟩ := start_range hu hn
  have ha := member_sum hu n
  have hd : (onMember x n).card = 3 ∨ (onMember x (n+2)).card = 3 := by omega
  rcases hd with h|h
  · have hb := triple_late hx hu hp (by omega) h.ge
    have hc : (latePart x (onMember x (n+2))).card ≤ 2 :=
      (card_le_card (filter_subset _ _)).trans (by omega)
    refine ⟨(edges_le x n).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hc),?_⟩
    refine three_fixed (fun _ hi _ hj => triple_small hp (by omega) h.ge hi hj) h ?_
    rw [member_union]; exact subset_union_left
  · have hb := triple_late hx hu (by omega : 0 < n+2) (by omega) h.ge
    have hc : (latePart x (onMember x n)).card ≤ 2 :=
      (card_le_card (filter_subset _ _)).trans (by omega)
    refine ⟨(edges_le x n).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hc) hb),?_⟩
    refine three_fixed (fun _ hi _ hj => triple_small (by omega) (by omega) h.ge hi hj) h ?_
    rw [member_union]; exact subset_union_right

theorem six_pattern (hx : 0 < x) (hu : 3 ≤ fifth x) (hn : n ∈ startsAt x)
    (he : (mixedEdges x n).Nonempty) (ht : (hitsAt x n).card = 6) :
    (onMember x n).card = 3 ∧ (onMember x (n+2)).card = 3 ∧
    (mixedEdges x n).card ≤ 2 ∧ 24 ≤ (fixedEdges x (hitsAt x n)).card := by
  obtain ⟨hl,hr⟩ := mixed_split hx hu hn he
  obtain ⟨hp,hq⟩ := start_range hu hn
  have ha := member_sum hu n
  have hA : (onMember x n).card = 3 := by omega
  have hB : (onMember x (n+2)).card = 3 := by omega
  have h₁ := triple_late hx hu hp (by omega) hA.ge
  have h₂ := triple_late hx hu (by omega : 0 < n+2) (by omega) hB.ge
  refine ⟨hA,hB,(edges_le x n).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h₁) h₂),?_⟩
  rw [member_union] at ht ⊢
  exact six_fixed (fun _ hi _ hj => triple_small hp (by omega) hA.ge hi hj)
    (fun _ hi _ hj => triple_small (by omega) (by omega) hB.ge hi hj) hA hB ht

/-- Credit per ordered mixed occurrence after sharing the unused
portion of the cubic line across pairs of the same start. -/
def sharedRate (t : ℕ) : ℝ :=
  if t = 6 then 7/6 else if t ≤ 3 then 1/(t:ℝ) else 1/4

theorem rate_quarter (ht : 0 < t) : (1:ℝ)/4 ≤ sharedRate t := by
  unfold sharedRate
  split
  · norm_num
  split
  next h => exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show t ≤ 4 by omega))
  · exact le_rfl

theorem share_budget (hx : 0 < x) (hu : 3 ≤ fifth x) (hn : n ∈ startsAt x)
    (ht : 0 < (hitsAt x n).card) :
    let t := (hitsAt x n).card
    (mixedEdges x n).card * (sharedRate t - 1/(t:ℝ)) ≤
      (fixedEdges x (hitsAt x n)).card * (1/(t:ℝ) - lineValue 3 1 t) := by
  intro t
  rcases (mixedEdges x n).eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (line_minorant (by decide) ht))
  have hs : t ≤ 6 := by
    obtain ⟨ha,hb⟩ := mixed_split hx hu hn h
    unfold t; rw [member_sum hu]; omega
  by_cases h₆ : t = 6
  · obtain ⟨_,_,hl,hr⟩ := six_pattern hx hu hn h h₆
    have ha : ((mixedEdges x n).card:ℝ) ≤ 2 := by exact_mod_cast hl
    have hb : (24:ℝ) ≤ (fixedEdges x (hitsAt x n)).card := by exact_mod_cast hr
    rw [h₆]; norm_num [sharedRate,lineValue]; linarith only [ha,hb]
  by_cases h₅ : t = 5
  · obtain ⟨hl,hr⟩ := five_pattern hx hu hn h h₅
    have ha : ((mixedEdges x n).card:ℝ) ≤ 4 := by exact_mod_cast hl
    have hb : (6:ℝ) ≤ (fixedEdges x (hitsAt x n)).card := by exact_mod_cast hr
    rw [h₅]; norm_num [sharedRate,lineValue]; linarith only [ha,hb]
  have he : sharedRate t = 1/(t:ℝ) := by
    rcases le_or_gt t 3 with hh|hh
    · simp [sharedRate,h₆,hh]
    · have : t = 4 := by omega
      norm_num [this,sharedRate]
  rw [he,sub_self,mul_zero]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (line_minorant (by decide) ht))

end
end TupleTransfer.Lower.Collision
