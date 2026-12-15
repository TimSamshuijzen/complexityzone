import TupleTransfer.SameMass

/-!
# Stability under deleting forced products

The decision whether to optimize is made using the original cell.
The optimal line itself may change after the deletion. The cost of
this change is bounded by the number of deleted starts, with no
factor depending on the population of the remaining cell.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

def chosenCredit (P : Prop) [Decidable P] (S : Finset ℕ) (U : ℕ → Finset ℕ) :=
  if P then credit S U else lineValue 3 S.card (hitTotal S U)

def chosenLine (P : Prop) [Decidable P] (S : Finset ℕ) (U : ℕ → Finset ℕ) :=
  if P then pivot S.card (hitTotal S U) else 3

theorem chosen_pos (P : Prop) [Decidable P] (S : Finset ℕ) (U : ℕ → Finset ℕ) :
    0 < chosenLine P S U := by
  unfold chosenLine
  split
  · exact pivot_pos _ _
  · decide

theorem chosen_sum (P : Prop) [Decidable P] (S : Finset ℕ) (U : ℕ → Finset ℕ) :
    chosenCredit P S U = ∑ n ∈ S, lineValue (chosenLine P S U) 1 (U n).card := by
  rw [line_sum,chosenLine,chosenCredit]
  split <;> rfl

theorem chosen_le (P : Prop) [Decidable P] (J : Finset ℕ) (hs : ∀ n ∈ S, 0 < (U n).card) :
    (∑ n ∈ S, lineValue (chosenLine P J U) 1 (U n).card) ≤ chosenCredit P S U := by
  have hp := chosen_pos P J U
  rw [line_sum,chosenCredit]
  split
  · exact credit_ge hs hp
  next h => rw [chosenLine,if_neg h]

theorem bounded_line (hk : 0 < k) (ht : 0 < n) (hu : n ≤ 7) :
    |lineValue k 1 n| ≤ 2 := by
  rw [abs_le]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hu' : (n:ℝ) ≤ 7 := by exact_mod_cast hu
  constructor
  · rw [lineValue,le_div_iff₀ (by positivity)]
    nlinarith
  · exact (line_minorant hk ht).trans ((div_le_self zero_le_one
      (by exact_mod_cast ht : (1:ℝ) ≤ n)).trans (by norm_num))

theorem chosen_change (P : Prop) [Decidable P] (F : ℕ → Prop) [DecidablePred F]
    (hs : ∀ n ∈ S, 0 < (U n).card) (ht : ∀ n ∈ S, F n → (U n).card ≤ 7) :
    |chosenCredit P S U - chosenCredit P (S.filter fun n => ¬ F n) U| ≤
      2 * (S.filter F).card := by
  let T := S.filter fun n => ¬ F n
  have hh (J : Finset ℕ) :
      |(∑ n ∈ S, lineValue (chosenLine P J U) 1 (U n).card) -
       (∑ n ∈ T, lineValue (chosenLine P J U) 1 (U n).card)| ≤ 2 * (S.filter F).card := by
    rw [← sum_filter_add_sum_filter_not S F,add_sub_cancel_right]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have he (n : ℕ) (hn : n ∈ S.filter F) := bounded_line (chosen_pos P J U)
      (hs n (mem_filter.mp hn).1) (ht n (mem_filter.mp hn).1 (mem_filter.mp hn).2)
    simpa only [sum_const,nsmul_eq_mul,mul_comm (2:ℝ)] using sum_le_sum he
  rw [abs_le]
  have hl := (abs_le.mp (hh T)).1
  have hu := (abs_le.mp (hh S)).2
  rw [← chosen_sum] at hl hu
  exact ⟨hl.trans (sub_le_sub (chosen_le P T hs) le_rfl),
    le_trans (sub_le_sub le_rfl (chosen_le P S (fun n hn => hs n (mem_filter.mp hn).1))) hu⟩

def mixedCellError (H : Finset ℕ) (x u y i j : ℕ) :=
  roughCount H u x * pairModel H u y i j -
    chosenCredit (resolved H x u y i j)
      ((cell H x u y i j).filter fun n => ¬ omitTogether H x u i j n) (obstructions H u y)

theorem signed_chosen (H : Finset ℕ) (x i : ℕ) (hj : j ∈ stages u y) :
    signedCell H x u y i j =
      roughCount H u x * pairModel H u y i j -
        chosenCredit (resolved H x u y i j) (cell H x u y i j) (obstructions H u y) := by
  rw [signedCell,chosenCredit,resolvedLocal]
  split
  · rw [localGain,lineGain,baseIndex,if_pos hj,cubicCredit]
    ring
  · rw [sub_zero]; rfl

theorem mixed_change (hk : H.card = 2) (hu : 2 ≤ u) (hw : width H ≤ u)
    (hx : x ≤ (u+1)^5) (hj : j ∈ (stages u y).erase i) :
    |mixedCellError H x u y i j - signedCell H x u y i j| ≤ 2 * sameCount H x u y i j := by
  rw [mixedCellError,signed_chosen H x i (mem_of_mem_erase hj),sub_sub_sub_cancel_left]
  refine chosen_change _ _ twoHits_pos ?_
  intro n hn ht
  obtain ⟨hs,hi,hj'⟩ := mem_filter.mp hn
  exact seven_hits hu hk hw hx ht.1 (mem_erase.mp hj).1 hs hi hj'

end
end TupleTransfer.Lower.Collision
