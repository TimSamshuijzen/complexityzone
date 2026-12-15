import TupleTransfer.LargeProducts
import TupleTransfer.SplitLimit

/-!
# A test using fewer intersections

Erase forced products, then split each remaining double intersection
according to the two offsets hit. No triple with two late primes occurs.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v y i j n k : ℕ} {A M a b : ℝ}
variable {U V : ℕ → Finset ℕ}

def retainedCredit (H : Finset ℕ) (x u v y h i j : ℕ) :=
  let U := obstructions H u v
  let C := twoHits (sifted H u x) U (obstructions H u y) i j
  offsetCredit (C.filter fun n => ¬ omitTogether H x u i j n) U h i j

def retainedSum (H : Finset ℕ) (x u v y h : ℕ) :=
  ∑ i ∈ stages u v, ∑ j ∈ (stages u y).erase i, retainedCredit H x u v y h i j

theorem retained_sieve (H : Finset ℕ) (x h : ℕ) (hu : u ≤ v) (hv : v ≤ y) :
    roughCount H u x - hitMoment H x u y 1 + retainedSum H x u v y h ≤ roughCount H y x := by
  let S := sifted H u x
  let U := obstructions H u v
  let V := obstructions H u y
  have hh : S.filter (fun n => V n = ∅) = sifted H y x := by
    ext n
    rw [mem_filter]
    exact ⟨fun h => (no_obstruction h.1).mp h.2, fun hn => by
      have he := sifted_anti H x (hu.trans hv) hn
      exact ⟨he,(no_obstruction he).mpr hn⟩⟩
  rw [first_total,roughCount,roughCount,← hh]
  refine recovery_from_sum (I := stages u v) (J := stages u y)
    (fun _ => filter_subset _ _) (fun _ => filter_subset _ _) (fun n => obs_subset hv n) S ?_
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  let C := twoHits S U V i j
  have hpos : ∀ n ∈ C, 0 < (U n).card := twoHits_pos
  exact (offset_le (S := C.filter fun n => ¬ omitTogether H x u i j n)
    (fun n hn => hpos n (mem_filter.mp hn).1) h i j).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))

theorem retained_cost (H : Finset ℕ) (x h v y : ℕ) (hu : 2 ≤ u) :
    conditioned H x u v y ≤ retainedSum H x u v y h + H.card * ((v:ℝ)*y) := by
  let S := sifted H u x
  let U := obstructions H u v
  let V := obstructions H u y
  have hi (i : ℕ) (_ : i ∈ stages u v) :
      (∑ j ∈ (stages u y).erase i, pairCredit S U V i j) ≤
        (∑ j ∈ (stages u y).erase i, retainedCredit H x u v y h i j) + y * (H.card:ℝ) := by
    have hj (j : ℕ) (hj : j ∈ (stages u y).erase i) :
        pairCredit S U V i j ≤ retainedCredit H x u v y h i j + H.card := by
      have h₀ : twoHits S U V i j ⊆ sifted H u x := filter_subset _ _
      exact (credit_discard (P := omitTogether H x u i j) twoHits_pos h i j).trans
        (add_le_add le_rfl (Nat.cast_le.mpr (omitted_card hu (mem_erase.mp hj).1 h₀)))
    have he := sum_le_sum hj
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at he
    exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((card_le_card (erase_subset _ _)).trans (stages_card u y))) (by positivity)))
  have he := sum_le_sum hi
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at he
  refine he.trans (add_le_add le_rfl ?_)
  rw [mul_comm (H.card:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (stages_card u v)) (by positivity)

def retainedGap (H : Finset ℕ) (x u v y h : ℕ) :=
  conditionedGap H x u v y + conditioned H x u v y - retainedSum H x u v y h

theorem retained_bound (H : Finset ℕ) (x h : ℕ) (hu : u ≤ v) (hv : v ≤ y) :
    pairReference (stages u v) (stages u y) (freq H) * roughCount H u x ≤
      roughCount H y x + retainedGap H x u v y h := by
  unfold retainedGap
  linarith only [gap_identity H x u v y,retained_sieve H x h hu hv]

end
end TupleTransfer.Lower.Collision
