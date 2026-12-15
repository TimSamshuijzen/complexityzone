import TupleTransfer.PairBalance

/-!
# Frequency lower bound with no late-late intersections

For an early first prime, the second is either early (line at 3)
or late (line at 2). In both cases the remaining frequency counts
only early primes. The mesh allowance occurs only in the early pair.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v y i j n k : ℕ} {A M a b : ℝ}
variable {U V : ℕ → Finset ℕ}

variable {K : Finset ℕ} {f : ℕ → ℝ} {μ : ℝ}

theorem benchmark_lower (hf : ∀ i, 0 ≤ f i) (I : Finset ℕ) (i j : ℕ) :
    (if j ∈ I then (5 - ∑ r ∈ I, f r)/12 else (4 - ∑ r ∈ I, f r)/6) ≤
      benchmark I f i j := by
  have he : (∑ r ∈ (I.erase i).erase j, f r) ≤ ∑ r ∈ I, f r :=
    sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans (erase_subset _ _)) fun r _ _ => hf r
  by_cases hj : j ∈ I <;>
    simp only [benchmark,conditionalMean,baseIndex,hj,ite_true,ite_false,lineValue,Nat.cast_ofNat] <;> linarith only [he]

theorem split_reference (hd : Disjoint I K) (hf : ∀ i, 0 ≤ f i)
    (hm : ∀ i ∈ I, f i ≤ μ) (hl : (∑ i ∈ I, f i) ≤ 5) :
    let L := ∑ i ∈ I, f i
    let B := ∑ i ∈ K, f i
    1 - L - B + (5-L)/12 * (L * (L-μ)) + (4-L)/6 * (L*B) ≤
      pairReference I (I ∪ K) f := by
  intro L B
  have h (i : ℕ) (hi : i ∈ I) :
      (5-L)/12 * (f i * (L-μ)) + (4-L)/6 * (f i * B) ≤
        ∑ j ∈ (I ∪ K).erase i, f i * f j * benchmark I f i j := by
    have hu : (I ∪ K).erase i = I.erase i ∪ K := by
      have hn := disjoint_left.mp hd hi
      ext j
      simp only [mem_erase,mem_union]
      by_cases hj : j = i
      · simp [hj,hn]
      simp [hj]
    rw [hu,sum_union (Disjoint.mono_left (erase_subset _ _) hd)]
    refine add_le_add ?_ ?_
    · have he : L-μ ≤ ∑ j ∈ I.erase i, f j := by
        unfold L
        linarith only [sum_erase_add I f hi,hm i hi]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (hf i))
        (div_nonneg (sub_nonneg.mpr hl) (by norm_num : (0:ℝ) ≤ 12))).trans ?_
      rw [mul_sum,mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hb := benchmark_lower hf I i j
      rw [if_pos (mem_of_mem_erase hj)] at hb
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hb (mul_nonneg (hf i) (hf j))
    unfold B
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hb := benchmark_lower hf I i j
    rw [if_neg (disjoint_right.mp hd hj)] at hb
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hb (mul_nonneg (hf i) (hf j))
  have hs := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_mul,← sum_mul] at hs
  rw [pairReference,sum_union hd]
  unfold L B at *
  linarith only [hs]

theorem stage_union (hu : u ≤ v) (hv : v ≤ y) :
    stages u y = stages u v ∪ stages v y ∧ Disjoint (stages u v) (stages v y) := by
  have h₁ := cutoff_mono hu
  have h₂ := cutoff_mono hv
  constructor
  · ext i
    simp only [stages,mem_Ico,mem_union]
    omega
  exact disjoint_left.mpr fun _ h h' => (not_lt.mpr (mem_Ico.mp h').1) (mem_Ico.mp h).2

theorem split_margin (hd : Disjoint I K) (hf : ∀ i, 0 ≤ f i)
    (hm : ∀ i ∈ I, f i ≤ 1/10000) (hl : 13862/10000 ≤ ∑ i ∈ I, f i)
    (hu : (∑ i ∈ I, f i) ≤ 13863/10000) (hb : (∑ i ∈ K, f i) ≤ 893/2000) :
    3/200 ≤ pairReference I (I ∪ K) f := by
  refine le_trans ?_ (split_reference hd hf hm (hu.trans (by norm_num)))
  let L := ∑ i ∈ I, f i
  let B := ∑ i ∈ K, f i
  have hn : 0 ≤ B := sum_nonneg fun i _ => hf i
  have h₁ : (5-13863/10000)/12 * (13862/10000 * (13862/10000-1/10000)) ≤
      (5-L)/12 * (L * (L-1/10000)) := by
    have hp : 0 ≤ L := sum_nonneg fun i _ => hf i
    exact mul_le_mul (by unfold L; linarith only [hu])
      (mul_le_mul hl (sub_le_sub hl le_rfl) (by norm_num) hp) (by norm_num)
      (by unfold L; linarith only [hu])
  have h₂ : (4-13863/10000)/6 * (13862/10000 * B) ≤ (4-L)/6 * (L*B) :=
    mul_le_mul (by unfold L; linarith only [hu])
      (mul_le_mul_of_nonneg_right hl hn) (by positivity) (by unfold L; linarith only [hu])
  unfold L B at *
  linarith only [hu,hb,h₁,h₂]

end
end TupleTransfer.Lower.Collision
