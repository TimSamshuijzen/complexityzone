import TupleTransfer.OrientedCredit
import TupleTransfer.TailAmounts

/-!
# Aggregate bounds from the two sweeps

The outer sum follows the existing ordered-pair convention. Within
each summand the two opposite orientations partition the mixed cell.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

def orientedSum (x : ℕ) (g : ℕ → ℕ → ℝ) :=
  ∑ i ∈ band x, ∑ j ∈ tailRow (9/10) x (band x) i, (g i j + g j i)

theorem oriented_mono {f g : ℕ → ℕ → ℝ}
    (h : ∀ i j, i ∈ band x → j ∈ band x → farAt x i j → f i j ≤ g i j) :
    orientedSum x f ≤ orientedSum x g := by
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  obtain ⟨he,ht⟩ := mem_filter.mp hj
  have hh := mem_of_mem_erase he
  exact add_le_add (h i j hi hh ht) (h j i hh hi (far_swap ht))

theorem weighted_oriented (hu : 3 ≤ fifth x) (hl : ∀ i j, farAt x i j → largeAt x i j)
    (f : ℕ → ℝ) :
    weightedMixed x f = orientedSum x (fun i j => orientedPay x i j f) := by
  rw [weighted_cells hu hl,orientedSum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
  have he : mixedStarts x (fifth x) (trial i) (trial j) = oriented x i j ∪ oriented x j i := by
    ext n
    simp only [mixedStarts,oriented,startsAt,mem_union,mem_filter,oppositeHits,and_or_left]
    tauto
  have hd : Disjoint (oriented x i j) (oriented x j i) := by
    refine disjoint_left.mpr fun n hn hn' => ?_
    have := above_sieve hi
    exact one_member (by omega : 2 < trial i) (mem_filter.mp hn).2.1 (mem_filter.mp hn').2.2
  rw [he,sum_union hd]
  rfl

def marginalSix (f : ℝ → ℝ → ℝ → ℝ) (x : ℕ) :=
  orientedSum x fun i j => (orientedMargins x i j).six f

def marginalCredit (f : ℝ → ℝ → ℝ → ℝ) (x : ℕ) :=
  orientedSum x fun i j => (orientedMargins x i j).credit f

theorem aggregate_six (hu : 3 ≤ fifth x) (hl : ∀ i j, farAt x i j → largeAt x i j) :
    marginalSix overlapLow x ≤ sixMixed x ∧ sixMixed x ≤ marginalSix overlapHigh x := by
  rw [sixMixed,weighted_oriented hu hl]
  exact ⟨oriented_mono fun _ _ hi hj ht => (oriented_six hu hi hj ht).1,
    oriented_mono fun _ _ hi hj ht => (oriented_six hu hi hj ht).2⟩

theorem aggregate_credit (hu : 3 ≤ fifth x) (hl : ∀ i j, farAt x i j → largeAt x i j) :
    marginalCredit overlapLow x ≤ weightedMixed x sharedRate ∧
    weightedMixed x sharedRate ≤ marginalCredit overlapHigh x := by
  rw [weighted_oriented hu hl]
  exact ⟨oriented_mono fun _ _ hi hj ht => (oriented_credit hu hi hj ht).1,
    oriented_mono fun _ _ hi hj ht => (oriented_credit hu hi hj ht).2.1⟩

theorem aggregate_floor (hu : 3 ≤ fifth x) (hl : ∀ i j, farAt x i j → largeAt x i j) :
    tailMixed x/4 + 11/12*marginalSix overlapLow x ≤ marginalCredit overlapLow x := by
  rw [← weighted_one hu hl,weighted_oriented hu hl]
  let g := fun i j => (orientedMargins x i j).size/4 + 11/12*(orientedMargins x i j).six overlapLow
  refine le_trans (b := orientedSum x g) (le_of_eq ?_)
    (oriented_mono fun i j _ _ _ => (orientedMargins x i j).floor_le)
  simp only [marginalSix,orientedSum,sum_div,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [g,orientedPay,sum_const,nsmul_eq_mul,mul_one,orientedMargins,sweepMargins]
  ring

theorem fifth_three (hx : 243 ≤ x) : 3 ≤ fifth x := by
  have he : ((x:ℝ)^((1:ℝ)/5))^5 = x := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  apply Nat.le_floor
  by_contra! h
  have hh := pow_lt_pow_left₀ h (by positivity) (by decide : (5:ℕ) ≠ 0)
  rw [he] at hh
  exact (not_le.mpr hh) (by norm_num; exact_mod_cast hx)

theorem far_large_explicit (hx : 243 ≤ x) (i j : ℕ) (ht : farAt x i j) :
    largeAt x i j := by
  have hx' : (243:ℝ) ≤ x := by exact_mod_cast hx
  have hp : (0:ℝ) < x := by linarith
  have hv : (x:ℝ)^((1:ℝ)/5) < (fifth x:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : (3:ℝ) ≤ (fifth x:ℝ) := by exact_mod_cast fifth_three hx
  have he : ((x:ℝ)^((1:ℝ)/10))^2 = (x:ℝ)^((1:ℝ)/5) := by
    rw [← Real.rpow_mul_natCast hp.le]; norm_num
  have hh : (3:ℝ)/2 ≤ (x:ℝ)^((1:ℝ)/10) := by
    have hl : (fifth x:ℝ) ≤ (x:ℝ)^((1:ℝ)/5) := Nat.floor_le (by positivity)
    have hpos : 0 ≤ (x:ℝ)^((1:ℝ)/10) := by positivity
    nlinarith only [he,hu,hl,hpos]
  have hw : (x:ℝ)^((9:ℝ)/10) * (x:ℝ)^((1:ℝ)/5) = x * (x:ℝ)^((1:ℝ)/10) := by
    rw [← Real.rpow_add hp,show (9:ℝ)/10+1/5 = 1+1/10 by norm_num,Real.rpow_add hp,Real.rpow_one]
  have h : (x:ℝ)+2 < (trial i:ℝ)*trial j*((fifth x:ℝ)+1) := by
    refine lt_trans (b := (x:ℝ)^((9:ℝ)/10) * (x:ℝ)^((1:ℝ)/5)) ?_
      (mul_lt_mul_of_pos_right ht (by positivity) |>.trans_le
        (mul_le_mul_of_nonneg_left hv.le (by positivity)))
    rw [hw]
    nlinarith only [hx',mul_le_mul_of_nonneg_left hh hp.le]
  apply large_iff.mpr
  exact_mod_cast h

theorem marginal_bounds (hx : 243 ≤ x) :
      (marginalSix overlapLow x ≤ sixMixed x ∧ sixMixed x ≤ marginalSix overlapHigh x) ∧
      (marginalCredit overlapLow x ≤ weightedMixed x sharedRate ∧
        weightedMixed x sharedRate ≤ marginalCredit overlapHigh x) ∧
      tailMixed x/4 + 11/12*marginalSix overlapLow x ≤ marginalCredit overlapLow x := by
  have hu := fifth_three hx
  have hl := far_large_explicit hx
  exact ⟨aggregate_six hu hl,aggregate_credit hu hl,aggregate_floor hu hl⟩

end
end TupleTransfer.Lower.Collision
