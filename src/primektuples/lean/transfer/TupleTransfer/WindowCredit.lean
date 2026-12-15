import TupleTransfer.MemberLimit

/-!
# Both directions for the mixed error

The maximum occupancy limits the credit available in a cell.
A prefix with stronger member restrictions supplies guaranteed
credit through the actual count in a second reflected window.
-/

open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

theorem mixed_two (hne : j ≠ i) (hn : n ∈ mixedTwins x u y i j) :
    2 ≤ (obstructions {0,2} u y n).card := by
  obtain ⟨_,hi,hj⟩ := mem_filter.mp (mem_filter.mp hn).1
  have he : ({j,i} : Finset ℕ) ⊆ obstructions {0,2} u y n := by
    exact insert_subset_iff.mpr ⟨hj,singleton_subset_iff.mpr hi⟩
  simpa [hne] using card_le_card he

theorem credit_cap (P : Prop) [Decidable P] (hne : j ≠ i) :
    chosenCredit P (mixedTwins x u y i j) (obstructions {0,2} u y) ≤
      (mixedTwins x u y i j).card / (2:ℝ) := by
  rw [chosen_sum]
  have hk := chosen_pos P (mixedTwins x u y i j) (obstructions {0,2} u y)
  refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)/2) (fun n hn => ?_)) ?_
  · have hh := mixed_two hne hn
    refine (line_minorant hk (by omega : 0 < (obstructions {0,2} u y n).card)).trans ?_
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hh)
  · rw [sum_const,nsmul_eq_mul]; exact le_of_eq (by ring)

theorem prefix_credit (P : Prop) [Decidable P] (hu : 3 ≤ u) (hx : x ≤ (u+1)^5)
    (hi : i ∈ stages u y) (hj : j ∈ stages u y) (hne : j ≠ i)
    (ht : largeProduct {0,2} x u i j) (hv : v ≤ x)
    (hp : v+2 < trial i * extraCost u k) (hq : v+2 < trial j * extraCost u t) :
    ((7:ℝ)-k-t)/12 * (mixedStarts v u (trial i) (trial j)).card ≤
      chosenCredit P (mixedTwins x u y i j) (obstructions {0,2} u y) := by
  let S := mixedTwins x u y i j
  let T := mixedStarts v u (trial i) (trial j)
  let U := obstructions {0,2} u y
  have hs : T ⊆ S := by unfold S; rw [mixed_eq hu hi hj ht]; exact mixed_subset hv
  have hw : width {0,2} ≤ u := (by decide : width {0,2} ≤ 3).trans hu
  have hb (n : ℕ) (hn : n ∈ S) : (U n).card ≤ 7 := by
    obtain ⟨hl,ha,hb⟩ := mem_filter.mp (mem_filter.mp hn).1
    exact seven_hits (by omega) (by decide) hw hx ht hne hl ha hb
  have he : ∀ n ∈ S, 0 < (U n).card :=
    fun _ hn => lt_of_lt_of_le (by decide : 0 < 2) (mixed_two hne hn)
  have hc : (∑ n ∈ S, lineValue 3 1 (U n).card) ≤ chosenCredit P S U := by
    rw [line_sum,chosenCredit]
    split
    · exact credit_ge he (by decide)
    · exact le_rfl
  refine le_trans ?_ hc
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun n hn _ => ?_))
  · have hf (n : ℕ) (hn : n ∈ T) :
        ((7:ℝ)-k-t)/12 ≤ lineValue 3 1 (U n).card := by
      have hh : ((U n).card:ℝ) ≤ k + (t:ℝ) := by exact_mod_cast opposite_limit hu hi hj hn hp hq
      norm_num [lineValue]; linarith only [hh]
    rw [mul_comm]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hf
  · have hh : ((U n).card:ℝ) ≤ 7 := by exact_mod_cast hb n hn
    norm_num [lineValue]; linarith only [hh]

theorem mixed_sandwich (hu : 3 ≤ u) (hx : x ≤ (u+1)^5)
    (hi : i ∈ stages u y) (hj : j ∈ stages u y) (hne : j ≠ i)
    (ht : largeProduct {0,2} x u i j) (hv : v ≤ x)
    (hp : v+2 < trial i * extraCost u 3) (hq : v+2 < trial j * extraCost u 3) :
    let R := roughCount {0,2} u x * pairModel {0,2} u y i j
    let L := spanSlots x (trial i) (trial j)
    R - rhoTwo u (6*(trial i*trial j)) L / (2:ℝ) ≤ mixedCellError {0,2} x u y i j ∧
    mixedCellError {0,2} x u y i j ≤ R - (mixedStarts v u (trial i) (trial j)).card / (12:ℝ) := by
  intro R L
  let P := resolved {0,2} x u y i j
  have hb := prefix_credit P hu hx hi hj hne ht hv hp hq
  norm_num at hb
  rw [mixedCellError,← mixedTwins]
  constructor
  · exact sub_le_sub_left ((credit_cap P hne).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (mixed_bound hu hi hj hne ht)) (by norm_num))) _
  · exact sub_le_sub_left (by linarith only [hb]) _

end
end TupleTransfer.Lower.Collision
