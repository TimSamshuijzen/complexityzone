import TupleTransfer.MarkCriterion

/-!
# Marginal bounds in each orientation

The two divisibility conditions pick the initial population. After that,
the sweeps on each side never need to be matched start by start.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

def oriented (x i j : ℕ) :=
  (startsAt x).filter fun n => trial i ∣ n ∧ trial j ∣ n+2

def orientedMargins (x i j : ℕ) :=
  sweepMargins x (trial i) (trial j) (oriented x i j)

theorem oriented_members (hu : 3 ≤ fifth x) (hi : i ∈ band x) (hj : j ∈ band x)
    (ht : farAt x i j) (hn : n ∈ oriented x i j) :
    MarkedMember x i n ∧ MarkedMember x j (n+2) := by
  obtain ⟨hs,hp,hq⟩ := mem_filter.mp hn
  obtain ⟨hl,hr⟩ := start_range hu hs
  have hc := (mem_filter.mp hs).2
  exact ⟨⟨hu,hi,far_left hj ht,hl,by omega,by simpa using hc 0 (by simp),hp⟩,
    ⟨hu,hj,far_left hi (far_swap ht),by omega,by omega,hc 2 (by simp),hq⟩⟩

theorem member_sweeps (H : ∀ n ∈ A, MarkedMember x i (n+h)) :
    oneSweep x (trial i) h A = tally A (fun n => (onMember x (n+h)).card = 1) ∧
    threeSweep x (trial i) h A = tally A (fun n => (onMember x (n+h)).card = 3) := by
  have hm := fun n hn => (H n hn).not_one
  have hb := fun n hn => (H n hn).bound
  have hp : 0 < trial i := (prm_succ_prime i).pos
  rw [oneSweep_eq hp hm hb,threeSweep_eq hp hm hb]
  constructor
  · exact sum_congr rfl fun n hn => if_congr (H n hn).one_iff.symm rfl rfl
  · exact sum_congr rfl fun n hn => if_congr (H n hn).three_iff.symm rfl rfl

theorem margins_eq (hu : 3 ≤ fifth x) (hi : i ∈ band x) (hj : j ∈ band x)
    (ht : farAt x i j) :
    orientedMargins x i j = labelMargins (oriented x i j)
      (fun n => (onMember x n).card) (fun n => (onMember x (n+2)).card) := by
  have H := fun n hn => oriented_members hu hi hj ht (n := n) hn
  have hl := member_sweeps (h := 0) fun n hn => (H n hn).1
  have hr := member_sweeps (h := 2) fun n hn => (H n hn).2
  rw [orientedMargins,sweepMargins,hl.1,hl.2,hr.1,hr.2]
  rfl

theorem rectangle_rate (ha : 1 ≤ a ∧ a ≤ 3) (hb : 1 ≤ b ∧ b ≤ 3) :
    sharedRate (a+b) = rectanglePay a b := by
  obtain ⟨_,_⟩ := ha
  obtain ⟨_,_⟩ := hb
  interval_cases a <;> interval_cases b <;> norm_num [sharedRate,rectanglePay]

def orientedPay (x i j : ℕ) (f : ℕ → ℝ) :=
  ∑ n ∈ oriented x i j, f (hitsAt x n).card

theorem oriented_six_eq (hu : 3 ≤ fifth x) (hi : i ∈ band x) (hj : j ∈ band x)
    (ht : farAt x i j) :
    orientedPay x i j (fun t => if t = 6 then 1 else 0) =
      tally (oriented x i j) (fun n => (onMember x n).card = 3 ∧ (onMember x (n+2)).card = 3) := by
  refine sum_congr rfl fun n hn => if_congr ?_ rfl rfl
  obtain ⟨hl,hr⟩ := oriented_members hu hi hj ht hn
  have := hl.hit_range
  have := hr.hit_range
  rw [member_sum hu]
  omega

theorem oriented_credit (hu : 3 ≤ fifth x) (hi : i ∈ band x) (hj : j ∈ band x)
    (ht : farAt x i j) :
    (orientedMargins x i j).credit overlapLow ≤ orientedPay x i j sharedRate ∧
    orientedPay x i j sharedRate ≤ (orientedMargins x i j).credit overlapHigh ∧
    (orientedMargins x i j).credit overlapLow +
      11/12*(orientedPay x i j (fun t => if t = 6 then 1 else 0) -
        (orientedMargins x i j).six overlapLow) ≤ orientedPay x i j sharedRate := by
  have he : orientedPay x i j sharedRate =
      ∑ n ∈ oriented x i j, rectanglePay (onMember x n).card (onMember x (n+2)).card := by
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hl,hr⟩ := oriented_members hu hi hj ht hn
    rw [member_sum hu]
    exact rectangle_rate hl.hit_range hr.hit_range
  rw [he,oriented_six_eq hu hi hj ht,margins_eq hu hi hj ht]
  exact rectangle_bounds _ _ _

theorem oriented_six (hu : 3 ≤ fifth x) (hi : i ∈ band x) (hj : j ∈ band x)
    (ht : farAt x i j) :
    (orientedMargins x i j).six overlapLow ≤ orientedPay x i j (fun t => if t = 6 then 1 else 0) ∧
    orientedPay x i j (fun t => if t = 6 then 1 else 0) ≤ (orientedMargins x i j).six overlapHigh := by
  rw [oriented_six_eq hu hi hj ht,margins_eq hu hi hj ht]
  exact overlap_bounds _ _ _

end
end TupleTransfer.Lower.Collision
