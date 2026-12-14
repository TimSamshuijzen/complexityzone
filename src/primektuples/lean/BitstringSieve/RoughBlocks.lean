import BitstringSieve.CompositeTuples

/-!
See ROUGH_BLOCKS.md. Each block contains the prime divisors that occur
in that band. Its signed sum is truncated by product, not cardinality.
The terms missed by the product of the sums have a large divisor in
the last occupied band and no factors in any later band.
-/

open Finset
namespace BitstringSieve.RoughBlocks

def block (S : Finset ℕ) (R : ℕ) : ℤ :=
  ∑ U ∈ S.powerset, if (∏ p ∈ U, p) ≤ R then (-1 : ℤ)^U.card else 0

theorem empty {R : ℕ} (h : 1 ≤ R) : block ∅ R = 1 := by
  simp [block, h]

theorem complete {S : Finset ℕ} {R : ℕ} (hne : S.Nonempty)
    (hp : ∀ p ∈ S, 0 < p) (h : (∏ p ∈ S, p) ≤ R) :
    block S R = 0 := by
  have e : block S R = ∑ U ∈ S.powerset, (-1 : ℤ)^U.card := by
    refine sum_congr rfl fun U hU => if_pos ?_
    have hd := prod_dvd_prod_of_subset U S id (mem_powerset.mp hU)
    exact (Nat.le_of_dvd (prod_pos hp) hd).trans h
  obtain ⟨p,hpS⟩ := hne
  rw [e, ← insert_erase hpS, sum_powerset_insert ((by simp : p ∉ S.erase p))]
  apply add_eq_zero_iff_eq_neg.mpr
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun U hU => ?_
  have hpu : p ∉ U := fun hu => (by simp : p ∉ S.erase p) (mem_powerset.mp hU hu)
  rw [card_insert_of_not_mem hpu, pow_succ]
  ring

theorem size (S : Finset ℕ) (R : ℕ) : |block S R| ≤ (2 : ℤ)^S.card := by
  unfold block
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _U ∈ S.powerset, (1 : ℤ) := by
      refine sum_le_sum fun U _ => ?_
      split <;> simp [abs_pow]
    _ = _ := by simp

theorem product_size (J : Finset ℕ) (S : ℕ → Finset ℕ) (R : ℕ → ℕ) :
    |∏ j ∈ J, block (S j) (R j)| ≤ (2 : ℤ)^(∑ j ∈ J, (S j).card) := by
  rw [abs_prod, ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => size _ _)

/-- The last occupied band is the one containing the smallest hits.
Earlier bands may have arbitrary occupancy. -/
theorem last_failure (J : Finset ℕ) (S : ℕ → Finset ℕ) (R Y : ℕ → ℕ)
    (hr : ∀ j ∈ J, 1 ≤ R j)
    (hp : ∀ j ∈ J, ∀ p ∈ S j, 0 < p ∧ p ≤ Y j)
    (h : (∏ j ∈ J, block (S j) (R j)) ≠
      if ∀ j ∈ J, S j = ∅ then 1 else 0) :
    ∃ j ∈ J, (∀ i ∈ J, j < i → S i = ∅) ∧
      ∃ U ⊆ S j, R j < (∏ p ∈ U, p) ∧ (∏ p ∈ U, p) ≤ R j * Y j := by
  classical
  by_cases he : ∀ j ∈ J, S j = ∅
  · rw [if_pos he] at h
    exact False.elim (h (prod_eq_one fun j hj => by rw [he j hj, empty (hr j hj)]))
  rw [if_neg he] at h
  let B := J.filter (fun j => (S j).Nonempty)
  have hn : B.Nonempty := by
    push_neg at he
    obtain ⟨j,hj,hne⟩ := he
    exact ⟨j,mem_filter.mpr ⟨hj,nonempty_iff_ne_empty.mpr hne⟩⟩
  let j := B.max' hn
  have hj : j ∈ B := max'_mem _ _
  obtain ⟨hjJ,hnj⟩ := mem_filter.mp hj
  refine ⟨j,hjJ,?_,?_⟩
  · intro i hi hji
    by_contra hne
    have hiB : i ∈ B := mem_filter.mpr ⟨hi,nonempty_iff_ne_empty.mpr hne⟩
    exact (not_le_of_gt hji) (le_max' _ _ hiB)
  · have hg : R j < ∏ p ∈ S j, p := by
      by_contra! hle
      exact h (prod_eq_zero hjJ (complete hnj (fun p h' => (hp j hjJ p h').1) hle))
    exact CompositeTuples.crossing (S j) id (R j) (Y j) (hr j hjJ)
      (fun p h' => (hp j hjJ p h').2) hg

/-- After replacement by the signed mask, the only losses are
its aggregate discrepancy and the absolute mass of exceptional starts. -/
theorem transfer {ι : Type*} (I : Finset ι) (w u r : ι → ℝ)
    (M A E : ℝ) (ha : |(∑ i ∈ I, w i * u i) - M| ≤ A)
    (he : (∑ i ∈ I, |w i| * |r i - u i|) ≤ E) :
    |(∑ i ∈ I, w i * r i) - M| ≤ E + A := by
  have eq : (∑ i ∈ I, w i * r i) - M =
      (∑ i ∈ I, w i * (r i - u i)) + ((∑ i ∈ I, w i * u i) - M) := by
    simp_rw [mul_sub, sum_sub_distrib]
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ha)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_mul] using he

theorem mixed_margins :
    (1:ℚ) - 534/1000 + 4/1000 < 1/2 ∧
    (5:ℚ)/1000 + 4/1000 < 1/105 ∧
    (5:ℚ)/1000 + 4/1000 + 534/1000 < 1 ∧
    (2:ℚ) * (5/1000) + 534/1000 < 1 := by norm_num

end BitstringSieve.RoughBlocks
