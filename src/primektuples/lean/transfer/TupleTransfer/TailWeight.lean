import TupleTransfer.Segment

/-!
# Unconditional bounds for exceptional deletions

At an exceptional prime the residual count has already fallen below
C/A. Include the last possible jump, then telescope the count clipped
at that height. This bounds all exceptional deletions together.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y i : ℕ} {A K : ℝ}

def excessive (H : Finset ℕ) (x : ℕ) (A : ℝ) (i : ℕ) : Prop :=
  (1 + A * freq H i) * alive H x (i+1) < alive H x i

open scoped Classical in
def lostAt (H : Finset ℕ) (x : ℕ) (A : ℝ) (i : ℕ) :=
  if excessive H x A i then deleted H x i else 0

def lostMass (H : Finset ℕ) (x u y : ℕ) (A : ℝ) :=
  ∑ i ∈ stages u y, lostAt H x A i

def weightedMass (H : Finset ℕ) (x u y : ℕ) (A : ℝ) :=
  ∑ i ∈ stages u y, charge H x A i * alive H x (i+1)

theorem excessive_iff : excessive H x A i ↔
    A * freq H i * alive H x (i+1) < deleted H x i := by
  rw [excessive,deleted,add_mul,one_mul,lt_sub_iff_add_lt',add_comm]

theorem Segment.after_lt (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hA : 0 < A) (he : excessive H x A i) :
    alive H x (i+1) < K * expectedStarts H x u / A := by
  have hh := (excessive_iff.mp he).trans_le (s.drop_le hi)
  rw [lt_div_iff₀ hA]
  apply lt_of_mul_lt_mul_right _ (s.freq_pos hi).le
  linarith only [hh]

theorem Segment.before_le (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hA : 0 < A) (he : excessive H x A i) :
    alive H x i ≤ K * expectedStarts H x u * (1/A + H.card/(u+1:ℝ)) := by
  have hh := (s.drop_le hi).trans (mul_le_mul_of_nonneg_left (s.freq_le hi)
    (mul_pos s.kp s.initial).le)
  rw [deleted] at hh
  rw [mul_add,mul_one_div]
  linarith only [hh,s.after_lt hi hA he]

theorem Segment.lost_le (s : Segment H x u y K) (hA : 0 < A) :
    lostMass H x u y A ≤ K * expectedStarts H x u * (1/A + H.card/(u+1:ℝ)) := by
  let B := K * expectedStarts H x u * (1/A + H.card/(u+1:ℝ))
  have hk := s.kp
  have h0 := s.initial
  have hb : 0 ≤ B := by unfold B; positivity
  have h (i : ℕ) (hi : i ∈ stages u y) : lostAt H x A i ≤
      min (alive H x i) B - min (alive H x (i+1)) B := by
    have hm := alive_anti H x (Nat.le_succ i)
    unfold lostAt
    split
    · rename_i he
      have hh : alive H x i ≤ B := s.before_le hi hA he
      rw [min_eq_left hh,min_eq_left (hm.trans hh),deleted]
    exact sub_nonneg.mpr (min_le_min_right _ hm)
  refine (sum_le_sum h).trans ?_
  rw [stages,Depth.telescope (fun i => min (alive H x i) B) (cutoff_mono s.order)]
  exact (sub_le_self _ (le_min (alive_nn _ _ _) hb)).trans (min_le_right _ _)

theorem Segment.weighted_le_lost (s : Segment H x u y K) (A : ℝ) :
    A * H.card * weightedMass H x u y A ≤ lostMass H x u y A := by
  rw [weightedMass,mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases he : excessive H x A i
  · rw [lostAt,if_pos he,charge,if_neg (not_le.mpr he)]
    have hh := excessive_iff.mp he
    rw [s.frequency hi] at hh
    exact (le_of_eq (by ring)).trans hh.le
  rw [lostAt,if_neg he,charge,if_pos (le_of_not_gt he),zero_mul,mul_zero]

theorem Segment.weighted_le (s : Segment H x u y K) (hA : 0 < A) :
    A^2 * H.card * weightedMass H x u y A ≤
      K * expectedStarts H x u * (1 + A * H.card / (u+1:ℝ)) := by
  have hh := mul_le_mul_of_nonneg_left ((s.weighted_le_lost A).trans (s.lost_le hA)) hA.le
  rw [mul_left_comm A (K * _),mul_add,mul_one_div,div_self hA.ne',← mul_div_assoc] at hh
  linarith only [hh]

end
end TupleTransfer.Lower
