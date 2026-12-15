import TupleTransfer.PairBalance
import TupleTransfer.CubicTest

/-!
# An exact refinement of the cubic with all primes allowed

The fixed line at 3 recovers the cubic exactly. Optimizing separately
at each ordered pair subtracts the sum of the gains from its signed
error. The reference stays unchanged.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v y i j n k : ℕ} {A M a b : ℝ}
variable {U V : ℕ → Finset ℕ}

theorem full_reference (H : Finset ℕ) (u y : ℕ) :
    pairReference (stages u y) (stages u y) (freq H) = cubicReference H u y / 12 := by
  let I := stages u y
  let f := freq H
  have he (i : ℕ) (j : ℕ) (hj : j ∈ I.erase i) :
      f i * f j * benchmark I f i j =
      (5 * (f i * f j) - f i * (f j * (∑ r ∈ (I.erase i).erase j, f r))) / 12 := by
    simp only [benchmark,baseIndex,conditionalMean,if_pos (mem_of_mem_erase hj),lineValue,
      Nat.cast_ofNat]
    ring
  have h := sum_congr (s₁ := I) rfl fun i _ => sum_congr rfl (he i)
  have ex (A : Finset ℕ) (r : ℕ) : distinctMass f (r+1) A =
      ∑ i ∈ A, f i * distinctMass f r (A.erase i) := by rw [distinctMass]
  change pairReference I I f = cubicSum 1 (distinctMass f 1 I)
    (distinctMass f 2 I) (distinctMass f 3 I) / 12
  rw [pairReference,h,cubicSum,ex I 2,ex I 1]
  simp only [ex _ 1,distinct_one,← sum_div,sum_sub_distrib,← mul_sum]
  ring

private theorem fixed_product (t : ℕ) :
    (t:ℝ) * ((t:ℝ)-1) * lineValue 3 1 t =
      (5 * (t.descFactorial 2:ℝ) - t.descFactorial 3) / 12 := by
  match t with
  | 0 | 1 | 2 => norm_num [lineValue,Nat.descFactorial]
  | m+3 =>
    simp only [lineValue,Nat.succ_descFactorial_succ,Nat.descFactorial_zero,
      Nat.cast_mul,Nat.cast_succ,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
    ring

def combinedGain (H : Finset ℕ) (x u y : ℕ) :=
  let I := stages u y
  let U := obstructions H u y
  ∑ i ∈ I, ∑ j ∈ I.erase i, lineGain (twoHits (sifted H u x) U U i j) I U j

theorem combinedGain_nn (H : Finset ℕ) (x u y : ℕ) : 0 ≤ combinedGain H x u y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => gain_nn _ _ _ _ _ _

theorem full_credit (H : Finset ℕ) (x u y : ℕ) :
    conditioned H x u y y - combinedGain H x u y =
      (5 * hitMoment H x u y 2 - hitMoment H x u y 3) / 12 := by
  let I := stages u y
  let U := obstructions H u y
  let S := sifted H u x
  have hs : ∀ n, U n ⊆ I := fun _ => filter_subset _ _
  have he := anchored_sum hs hs (fun _ => Subset.rfl) S (fun n => lineValue 3 1 (U n).card)
  simp_rw [fixed_product] at he
  rw [← sum_div,sum_sub_distrib,← mul_sum] at he
  refine Eq.trans ?_ he
  unfold conditioned credits combinedGain
  dsimp only
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [pairCredit,lineGain,sub_sub_cancel,baseIndex,if_pos (mem_of_mem_erase hj),line_sum]

theorem full_gap (H : Finset ℕ) (x u y : ℕ) :
    conditionedGap H x u y y = cubicGap H x u y - combinedGain H x u y := by
  have hb := gap_identity H x u y y
  rw [full_reference,cubicReference,cubicSum] at hb
  simp only [cubicGap,moment_error_eq]
  linarith only [hb,full_credit H x u y]

theorem pair_adaptive_test (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x : ℕ in atTop, cubicGap H x (fifth x) x.sqrt ≤
      roughCount H (fifth x) x / 25 + combinedGain H x (fifth x) x.sqrt →
      roughCount H (fifth x) x / 80 ≤ roughCount H x.sqrt x := by
  filter_upwards [pair_reference ha hk,segments_to (pair_start ha hk) sqrt_depth
    (Eventually.of_forall fun _ => le_rfl)] with x he seg
  have hb := conditioned_bound H x seg.order le_rfl
  rw [full_reference,full_gap] at hb
  have ht := mul_le_mul_of_nonneg_right he
    (show 0 ≤ roughCount H (fifth x) x from Nat.cast_nonneg _)
  intro hg
  linarith only [hb,ht,hg]

end
end TupleTransfer.Lower.Collision
