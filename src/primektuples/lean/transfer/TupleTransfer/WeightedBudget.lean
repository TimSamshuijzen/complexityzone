import TupleTransfer.WeightedStep
import TupleTransfer.WeightedGrid

/-!
# A finite budget for all weighted floors together

At every threshold the survivors, the mesh or the weighted tail must
cover a floor determined by the ordinary logarithmic loss. The sum of
these ordinary losses with reciprocal gaps as weights has a fixed bound.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y i : ℕ} {K d A B b : ℝ}

variable {a : ℕ → ℝ} {N T : ℕ}

theorem ordinary_spec (H : Finset ℕ) (x i : ℕ) (hA : 0 < A) :
    ordinary H x A i ≤ A * freq H i ∧
    (ordinary H x A i = 0 ∨ ordinary H x A i = deleted H x i / alive H x (i+1)) :=
  relative_spec (alive_nn H x (i+1)) (freq_nn _ _) hA

theorem Segment.ordinary_budget (s : Segment H x u y K) (g : Thresholds a) (hnt : N ≤ T) :
    ∑ j ∈ Ico N T, gapWeight a j * ordinarySum H x u y (a j) ≤
      log (rho H u) - log (rho H y) := by
  simp only [ordinarySum,mul_sum]
  rw [sum_comm]
  exact (sum_le_sum (fun i _ => g.budget N T hnt
    (div_nonneg (deleted_nn H x i) (alive_nn H x (i+1))) (freq_nn H i)
    (fun j => ordinary H x (a j) i) (fun j => ordinary_spec H x i (g.pos j)))).trans s.total_freq

/-- At a prescribed floor, a small weighted mass forces a large ordinary cost
if the final population lies below the floor. -/
theorem Segment.pay_floor (s : Segment H x u y K) (hd : 0 < d)
    (hs : d * expectedStarts H x u ≤ roughCount H u x)
    (hb : 0 < b) (hj : 2 * K * mesh H u ≤ b)
    (hy : (roughCount H y x : ℝ) ≤ b * expectedStarts H x u)
    (hw : 2 * K * tailRatio H x u y A ≤ b^2) :
    log d - log b - 1 ≤ ordinarySum H x u y A := by
  have hg := s.weighted_log hb hj A
  dsimp only at hg
  rw [max_eq_right hy] at hg
  have hl := le_of_mul_le_mul_left ((hg.trans hw).trans_eq (mul_one _).symm)
    (sq_pos_of_pos hb)
  have he := log_le_log (mul_pos hd s.initial) (hs.trans (le_max_left _
    (b * expectedStarts H x u)))
  rw [log_mul hd.ne' s.initial.ne'] at he
  rw [log_mul hb.ne' s.initial.ne'] at hl
  linarith only [he,hl]

theorem Segment.floors_budget (s : Segment H x u y K) (hd : 0 < d)
    (hs : d * expectedStarts H x u ≤ roughCount H u x)
    (g : Thresholds a) (hnt : N ≤ T) (b : ℕ → ℝ)
    (hf : ∀ j ∈ Ico N T, 0 < b j ∧ 2 * K * mesh H u ≤ b j ∧
      (roughCount H y x : ℝ) ≤ b j * expectedStarts H x u ∧
      2 * K * tailRatio H x u y (a j) ≤ b j ^ 2) :
    ∑ j ∈ Ico N T, gapWeight a j * (log d - log (b j) - 1) ≤
      log (rho H u) - log (rho H y) := by
  refine le_trans (sum_le_sum ?_) (s.ordinary_budget g hnt)
  intro j hj
  obtain ⟨hp,hm,hy,hw⟩ := hf j hj
  exact mul_le_mul_of_nonneg_left (s.pay_floor hd hs hp hm hy hw) (g.weight_nn j)

end
end TupleTransfer.Lower
