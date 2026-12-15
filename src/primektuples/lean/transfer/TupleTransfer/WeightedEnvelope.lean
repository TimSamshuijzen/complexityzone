import TupleTransfer.WeightedBudget

/-!
# An unconditional bound with no externally chosen floors

The observed final fraction, the mesh and the square root of the
weighted tail give a floor that always meets all three conditions.
Taking the positive part prevents cancellation between levels.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y i : ℕ} {K d A B b : ℝ}

def finalFraction (H : Finset ℕ) (x u y : ℕ) :=
  (roughCount H y x : ℝ) / expectedStarts H x u

def barrier (H : Finset ℕ) (x u y : ℕ) (K A : ℝ) :=
  max (finalFraction H x u y) (max (2 * K * mesh H u) (√(2 * K * tailRatio H x u y A)))

def depthGain (d b : ℝ) := max 0 (log d - log b - 1)

theorem Segment.barrier_pos (s : Segment H x u y K) (A : ℝ) :
    0 < barrier H x u y K A := by
  have hp := s.kp
  have hf : 0 < mesh H u := div_pos (Nat.cast_pos.mpr s.dim) (by positivity)
  exact lt_max_of_lt_right (lt_max_of_lt_left (by positivity))

theorem Segment.gain_le (s : Segment H x u y K) (hd : 0 < d)
    (hs : d * expectedStarts H x u ≤ roughCount H u x) (A : ℝ) :
    depthGain d (barrier H x u y K A) ≤ ordinarySum H x u y A := by
  refine max_le (ordinarySum_nn _ _ _ _ _) (s.pay_floor hd hs (s.barrier_pos A)
    ((le_max_left _ _).trans (le_max_right _ _)) ?_ ?_)
  · exact (div_le_iff₀ s.initial).mp (show finalFraction H x u y ≤ barrier H x u y K A
      from le_max_left _ _)
  exact (Real.sqrt_le_iff.mp
    (show √(2 * K * tailRatio H x u y A) ≤ barrier H x u y K A from
      (le_max_right _ _).trans (le_max_right _ _))).2

theorem Segment.weighted_envelope (s : Segment H x u y K) (hd : 0 < d)
    (hs : d * expectedStarts H x u ≤ roughCount H u x)
    {a : ℕ → ℝ} (g : Thresholds a) {N T : ℕ} (hnt : N ≤ T) :
    ∑ j ∈ Ico N T, gapWeight a j * depthGain d (barrier H x u y K (a j)) ≤
      log (rho H u) - log (rho H y) :=
  (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (s.gain_le hd hs _) (g.weight_nn j))).trans
    (s.ordinary_budget g hnt)

end
end TupleTransfer.Lower
