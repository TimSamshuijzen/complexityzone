import TupleTransfer.Cutoffs

/-!
# A triangle bound for weighted ordered pairs

Number each atom by its inclusive tail mass. A set of atoms whose
tail masses are at most b has mass at most b. Consequently ordered
pairs with the sum of their two ranks at most c have mass at most
c²/2. There is no mesh error in this finite inequality.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

variable {f : ℕ → ℝ} {c : ℝ}

def tailMass (I : Finset ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  ∑ r ∈ I.filter (i ≤ ·), f r

theorem tailMass_nn (hf : ∀ i, 0 ≤ f i) (I : Finset ℕ) (i : ℕ) :
    0 ≤ tailMass I f i := sum_nonneg fun _ _ => hf _

theorem subset_tail (hf : ∀ i, 0 ≤ f i) (hs : J ⊆ I) (hn : J.Nonempty)
    (ht : ∀ i ∈ J, tailMass I f i ≤ b) :
    ∑ i ∈ J, f i ≤ b := by
  refine le_trans ?_ (ht _ (min'_mem _ hn))
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_filter.mpr ⟨hs hi,min'_le _ _ hi⟩) (fun _ _ _ => hf _)

theorem weighted_rank (hf : ∀ i, 0 ≤ f i) (hs : J ⊆ I) :
    (∑ i ∈ J, f i)^2 ≤ 2 * ∑ i ∈ J, f i * tailMass I f i := by
  let g (i j : ℕ) := if i ≤ j then f i * f j else 0
  have hb (i : ℕ) : ∑ j ∈ J, g i j ≤ f i * tailMass I f i := by
    unfold g
    rw [← sum_filter,tailMass,mul_sum]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
      (fun j _ _ => mul_nonneg (hf i) (hf j))
  have hh : (∑ i ∈ J, f i)^2 ≤ ∑ i ∈ J, ∑ j ∈ J, (g i j + g j i) := by
    rw [sq,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    unfold g
    rcases le_total i j with h|h
    · rw [if_pos h]
      exact le_add_of_nonneg_right (by split <;> first | exact mul_nonneg (hf _) (hf _) | exact le_rfl)
    rw [if_pos h,mul_comm (f j)]
    exact le_add_of_nonneg_left (by split <;> first | exact mul_nonneg (hf _) (hf _) | exact le_rfl)
  simp_rw [sum_add_distrib] at hh
  rw [sum_comm (f := fun i j => g j i)] at hh
  rw [two_mul]
  exact hh.trans (add_le_add (sum_le_sum fun i _ => hb i) (sum_le_sum fun i _ => hb i))

theorem triangle_mass (hf : ∀ i, 0 ≤ f i) (I : Finset ℕ) (P : ℕ → Finset ℕ)
    (hs : ∀ i ∈ I, P i ⊆ I)
    (ht : ∀ i ∈ I, ∀ j ∈ P i, tailMass I f i + tailMass I f j ≤ c) :
    (∑ i ∈ I, ∑ j ∈ P i, f i * f j) ≤ c^2/2 := by
  classical
  let T := I.filter fun i => (P i).Nonempty
  have he : (∑ i ∈ I, ∑ j ∈ P i, f i * f j) = ∑ i ∈ T, ∑ j ∈ P i, f i * f j := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have hh : P i = ∅ := not_nonempty_iff_eq_empty.mp (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    rw [hh,sum_empty]
  rw [he]
  have hb (i : ℕ) (hi : i ∈ T) :
      ∑ j ∈ P i, f i * f j ≤ f i * (c-tailMass I f i) := by
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (subset_tail hf (hs i hi) hp
      (fun j hj => by linarith only [ht i hi j hj])) (hf i)
  refine (sum_le_sum hb).trans ?_
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul]
  linarith only [weighted_rank hf (show T ⊆ I from filter_subset _ _),
    sq_nonneg ((∑ i ∈ T, f i)-c)]

end
end TupleTransfer.Lower.Collision
