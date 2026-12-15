import TupleTransfer.PairCredits

/-!
# Changing the order of summation

The weight of a start may depend on both trial indices. Each
ordered occurrence is included exactly once on either side.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

theorem ordered_sum (I : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I.erase i, f i j) = ∑ e ∈ I.offDiag, f e.1 e.2 := by
  have he : I.offDiag = (I ×ˢ I).filter (fun e => e.2 ≠ e.1) := by
    ext e
    simp only [mem_offDiag,mem_filter,mem_product]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2.symm⟩,fun h => ⟨h.1.1,h.1.2,h.2.symm⟩⟩
  rw [he,sum_filter,sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  have hh : I.filter (fun j => j ≠ i) = I.erase i := by ext; simp [and_comm]
  rw [hh]

theorem start_sum {U : ℕ → Finset ℕ} (hu : ∀ n, U n ⊆ I) (S : Finset ℕ)
    (w : ℕ → ℕ × ℕ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I.erase i, ∑ n ∈ twoHits S U U i j, w n (i,j)) =
      ∑ n ∈ S, ∑ e ∈ (U n).offDiag, w n e := by
  rw [ordered_sum]
  simp only [twoHits,sum_filter,Prod.mk.eta]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_filter]
  have he : I.offDiag.filter (fun e => e.1 ∈ U n ∧ e.2 ∈ U n) = (U n).offDiag := by
    ext e
    simp only [mem_filter,mem_offDiag]
    exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2.2⟩,fun h =>
      ⟨⟨hu n h.1,hu n h.2.1,h.2.2⟩,h.1,h.2.1⟩⟩
  rw [he]

end
end TupleTransfer.Lower.Collision
