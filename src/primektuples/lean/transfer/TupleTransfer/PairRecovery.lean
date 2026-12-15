import TupleTransfer.PairCredits

/-!
# A lower sieve using an arbitrary subset of anchor primes

When a start has a early hits and t hits in total, there are a(t-1)
eligible ordered pairs. They recover t-1 if a is positive. If no
early prime hits, we simply use the union bound for that start.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v y i j n k : ℕ} {A M a b : ℝ}
variable {U V : ℕ → Finset ℕ}

theorem anchored_sum (hu : ∀ n, U n ⊆ I) (hv : ∀ n, V n ⊆ J)
    (h : ∀ n, U n ⊆ V n) (S : Finset ℕ) (w : ℕ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ J.erase i, ∑ n ∈ twoHits S U V i j, w n) =
      ∑ n ∈ S, (U n).card * (((V n).card:ℝ)-1) * w n := by
  simp only [twoHits,sum_filter]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have hi (i : ℕ) : (∑ j ∈ J.erase i, if i ∈ U n ∧ j ∈ V n then w n else 0) =
      if i ∈ U n then (((V n).card:ℝ)-1) * w n else 0 := by
    by_cases hm : i ∈ U n
    · have hp : 1 ≤ (V n).card := card_pos.mpr ⟨i,h n hm⟩
      have he : (J.erase i).filter (· ∈ V n) = (V n).erase i := by
        ext j
        simp only [mem_filter,mem_erase]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hv n h.2⟩,h.2⟩⟩
      simp only [hm,true_and,ite_true,← sum_filter,he,sum_const,nsmul_eq_mul,
        card_erase_of_mem (h n hm),Nat.cast_sub hp,Nat.cast_one]
    simp [hm]
  have he : I.filter (· ∈ U n) = U n := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => hu n hi)
  simp_rw [hi]
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_assoc]

theorem recovery_from_sum (hu : ∀ n, U n ⊆ I) (hv : ∀ n, V n ⊆ J)
    (h : ∀ n, U n ⊆ V n) (S : Finset ℕ) {C : ℝ}
    (hC : C ≤ ∑ i ∈ I, ∑ j ∈ J.erase i, ∑ n ∈ twoHits S U V i j, 1 / ((U n).card:ℝ)) :
    S.card - hitTotal S V + C ≤
      ((S.filter (fun n => V n = ∅)).card:ℝ) := by
  have hc : C ≤
      ∑ n ∈ S, (U n).card * (((V n).card:ℝ)-1) * (1 / ((U n).card:ℝ)) := by
    rw [← anchored_sum hu hv h]
    exact hC
  have hl (n : ℕ) (_ : n ∈ S) :
      1 - ((V n).card:ℝ) + (U n).card * (((V n).card:ℝ)-1) * (1 / ((U n).card:ℝ)) ≤
        if V n = ∅ then 1 else 0 := by
    by_cases he : U n = ∅
    · by_cases hg : V n = ∅
      · simp [he,hg]
      have hp : (1:ℝ) ≤ (V n).card := by exact_mod_cast
        (show 1 ≤ (V n).card from card_pos.mpr (nonempty_iff_ne_empty.mpr hg))
      simp [he,hg,hp]
    have hp : (0:ℝ) < (U n).card :=
      Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr he))
    have hg : V n ≠ ∅ :=
      nonempty_iff_ne_empty.mp ((nonempty_iff_ne_empty.mpr he).mono (h n))
    rw [if_neg hg,mul_comm (↑(U n).card:ℝ),mul_assoc,mul_one_div,div_self hp.ne']
    linarith
  have hb := sum_le_sum hl
  simp only [sum_add_distrib,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hb
  exact (add_le_add le_rfl hc).trans hb

theorem recovery_bound (hu : ∀ n, U n ⊆ I) (hv : ∀ n, V n ⊆ J)
    (h : ∀ n, U n ⊆ V n) (S : Finset ℕ) :
    S.card - hitTotal S V + credits S I J U V ≤
      ((S.filter (fun n => V n = ∅)).card:ℝ) :=
  recovery_from_sum hu hv h S (sum_le_sum fun _ _ => sum_le_sum fun _ _ => credit_le twoHits_pos)

end
end TupleTransfer.Lower.Collision
