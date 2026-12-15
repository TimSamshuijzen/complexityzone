import TupleTransfer.Cutoffs

/-!
# Summing relative losses over increasing positive thresholds

At one prime let h be the relative loss and f the full-period
frequency. The cost h is paid only when h ≤ A f. With weight
1/A - 1/A' it is covered by the drop in min(f, h/A).
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y i : ℕ} {K d A B b : ℝ}

structure Thresholds (a : ℕ → ℝ) : Prop where
  pos : ∀ j, 0 < a j
  step : ∀ j, a j ≤ a (j+1)

def gapWeight (a : ℕ → ℝ) (j : ℕ) := 1 / a j - 1 / a (j+1)

variable {a : ℕ → ℝ} {j : ℕ}

theorem Thresholds.weight_nn (g : Thresholds a) (j : ℕ) : 0 ≤ gapWeight a j :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (g.pos j) (g.step j))

theorem Thresholds.payment (g : Thresholds a) {h f t : ℝ} (hh : 0 ≤ h)
    (hf : t ≤ a j * f) (he : t = 0 ∨ t = h) :
    gapWeight a j * t ≤ min f (h / a j) - min f (h / a (j+1)) := by
  rcases he with he | he
  · rw [he,mul_zero]
    exact sub_nonneg.mpr (min_le_min_left _ (div_le_div_of_nonneg_left hh (g.pos j) (g.step j)))
  have hp : h / a j ≤ f := (div_le_iff₀ (g.pos j)).mpr (by linarith only [hf,he])
  rw [min_eq_right hp,he,gapWeight,mul_comm,mul_sub,mul_one_div,mul_one_div]
  exact sub_le_sub_left (min_le_right _ _) _

theorem Thresholds.budget (g : Thresholds a) (N T : ℕ) (hnt : N ≤ T)
    {h f : ℝ} (hh : 0 ≤ h) (hf : 0 ≤ f) (t : ℕ → ℝ)
    (he : ∀ j, t j ≤ a j * f ∧ (t j = 0 ∨ t j = h)) :
    ∑ j ∈ Ico N T, gapWeight a j * t j ≤ f := by
  have hp (j : ℕ) (_ : j ∈ Ico N T) :=
    g.payment hh (he j).1 (he j).2
  refine (sum_le_sum hp).trans ?_
  have hs := Finset.sum_Ico_sub (fun j => -min f (h / a j)) hnt
  simp only [neg_sub_neg] at hs
  rw [hs]
  exact (sub_le_self _ (le_min hf (div_nonneg hh (g.pos _).le))).trans (min_le_left _ _)

def dyadic (j : ℕ) : ℝ := 2^j

theorem dyadic_grid : Thresholds dyadic := by
  constructor
  · intro j
    unfold dyadic
    positivity
  intro j
  unfold dyadic
  rw [pow_succ]
  linarith [pow_pos (by norm_num : (0:ℝ) < 2) j]

theorem dyadic_weight (j : ℕ) : gapWeight dyadic j = 1 / (2 * dyadic j) := by
  have hp := dyadic_grid.pos j
  rw [gapWeight,show dyadic (j+1) = dyadic j * 2 from pow_succ _ _]
  field_simp
  ring

end
end TupleTransfer.Lower
