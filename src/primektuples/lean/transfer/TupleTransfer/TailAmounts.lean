import TupleTransfer.SharedPayments

/-!
# Translating the start-wise amounts back to prime pairs

Weights depend only on the total number of hits. The constant
weight one gives exactly the ordered count in the reflected test.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

theorem mixed_filter (hu : 3 ≤ fifth x) (hi : i ∈ band x) (hj : j ∈ band x)
    (hl : largeAt x i j) :
    (cell {0,2} x (fifth x) x.sqrt i j).filter (oppositeHits (trial i) (trial j)) =
      mixedStarts x (fifth x) (trial i) (trial j) := by
  ext n
  constructor
  · intro hn
    obtain ⟨hc,ho⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp hc).1,ho⟩
  · intro hn
    refine mem_filter.mpr ⟨?_,(mem_filter.mp hn).2⟩
    rw [← mixed_eq hu hi hj hl] at hn
    exact (mem_filter.mp hn).1

theorem weighted_cells (hu : 3 ≤ fifth x) (hl : ∀ i j, farAt x i j → largeAt x i j)
    (f : ℕ → ℝ) :
    weightedMixed x f = ∑ i ∈ band x, ∑ j ∈ tailRow (9/10) x (band x) i,
      ∑ n ∈ mixedStarts x (fifth x) (trial i) (trial j), f (hitsAt x n).card := by
  have hs : ∀ n, hitsAt x n ⊆ band x := fun _ => filter_subset _ _
  let w := fun n e => if farMixed x n e then f (hitsAt x n).card else 0
  have he : weightedMixed x f = ∑ n ∈ startsAt x, ∑ e ∈ (hitsAt x n).offDiag, w n e := by
    simp only [weightedMixed,w,← sum_filter,mixedEdges,sum_const,nsmul_eq_mul]
  rw [he,← start_sum hs]
  refine sum_congr rfl fun i hi => ?_
  rw [tailRow,sum_filter]
  refine sum_congr rfl fun j hj => ?_
  by_cases ht : farAt x i j
  · rw [if_pos ht,← mixed_filter hu hi (mem_of_mem_erase hj) (hl i j ht)]
    simp only [w,farMixed,ht,true_and,sum_filter,cell]
  · rw [if_neg ht]
    simp only [w,farMixed,ht,false_and,if_false,sum_const_zero]

theorem weighted_one (hu : 3 ≤ fifth x) (hl : ∀ i j, farAt x i j → largeAt x i j) :
    weightedMixed x (fun _ => 1) = tailMixed x := by
  rw [weighted_cells hu hl]
  simp only [tailMixed,band,sum_const,nsmul_eq_mul,mul_one]

def sixMixed (x : ℕ) := weightedMixed x (fun t => if t = 6 then 1 else 0)

theorem weighted_compare (f g : ℕ → ℝ) (h : ∀ t, 0 < t → f t ≤ g t) (x : ℕ) :
    weightedMixed x f ≤ weightedMixed x g := by
  refine sum_le_sum fun n hn => ?_
  by_cases ht : 0 < (hitsAt x n).card
  · exact mul_le_mul_of_nonneg_left (h _ ht) (by positivity)
  have he := card_eq_zero.mp (Nat.eq_zero_of_not_pos ht)
  simp [mixedEdges,he]

theorem shared_lower (hu : 3 ≤ fifth x) (hl : ∀ i j, farAt x i j → largeAt x i j) :
    tailMixed x / 4 + 11/12 * sixMixed x ≤ weightedMixed x sharedRate := by
  rw [← weighted_one hu hl,sixMixed,weightedMixed,weightedMixed,weightedMixed,
    sum_div,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  by_cases ht : 0 < (hitsAt x n).card
  · by_cases he : (hitsAt x n).card = 6
    · simp only [he,if_true,sharedRate,↓reduceIte]; exact le_of_eq (by ring)
    rw [if_neg he,mul_zero,mul_zero,add_zero,mul_one]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (rate_quarter ht) (by positivity))
  have he := card_eq_zero.mp (Nat.eq_zero_of_not_pos ht)
  simp [mixedEdges,he]

end
end TupleTransfer.Lower.Collision
