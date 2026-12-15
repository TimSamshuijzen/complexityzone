import TupleTransfer.WeightedSeries

/-!
# Sharpness for real survivor counts

This is a scalar comparison model, not an integer sieve. Use the same
prime frequencies, and impose an absolute drop of at most f in units
of the predicted starting count. While r exceeds exp(-q j), forbid
exceptionality at 2^j. At each step take the smallest legal new count.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Model

noncomputable section

variable {q : ℕ → ℝ} {J : Finset ℕ} {j : ℕ} {r f d : ℝ}

def constraint (q : ℕ → ℝ) (r f : ℝ) (j : ℕ) :=
  if exp (-q j) < r then r / (1 + dyadic j * f) else 0

def choices (J : Finset ℕ) (q : ℕ → ℝ) (r f : ℝ) :=
  insert 0 (insert (r-f) (J.image (constraint q r f)))

theorem choices_nonempty (J : Finset ℕ) (q : ℕ → ℝ) (r f : ℝ) :
    (choices J q r f).Nonempty :=
  ⟨0,mem_insert_self _ _⟩

def step (J : Finset ℕ) (q : ℕ → ℝ) (r f : ℝ) :=
  (choices J q r f).max' (choices_nonempty J q r f)

theorem step_nn (J : Finset ℕ) (q : ℕ → ℝ) (r f : ℝ) : 0 ≤ step J q r f :=
  le_max' _ _ (mem_insert_self _ _)

theorem drop (J : Finset ℕ) (q : ℕ → ℝ) (r f : ℝ) : r - step J q r f ≤ f := by
  rw [sub_le_comm]
  exact le_max' _ _ (mem_insert_of_mem (mem_insert_self _ _))

theorem step_le (J : Finset ℕ) (q : ℕ → ℝ) (hr : 0 ≤ r) (hf : 0 ≤ f) :
    step J q r f ≤ r := by
  apply max'_le
  intro t ht
  simp only [choices,mem_insert,mem_image] at ht
  rcases ht with rfl | rfl | ⟨j,_,rfl⟩
  · exact hr
  · exact sub_le_self _ hf
  unfold constraint
  split
  · exact div_le_self hr (le_add_of_nonneg_right (mul_nonneg (dyadic_grid.pos j).le hf))
  exact hr

theorem guarded (hj : j ∈ J) (hf : 0 ≤ f) (hr : exp (-q j) < r) :
    r ≤ (1 + dyadic j * f) * step J q r f := by
  have hh : constraint q r f j ≤ step J q r f :=
    le_max' _ _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hj)))
  rw [constraint,if_pos hr,div_le_iff₀ (by have := dyadic_grid.pos j; positivity),mul_comm] at hh
  exact hh

def base (q : ℕ → ℝ) (j : ℕ) := exp (-q j) / 2

def work (q : ℕ → ℝ) (j : ℕ) (r : ℝ) :=
  (2 / dyadic j) * (log (max r (base q j)) - log (base q j))

theorem base_pos (q : ℕ → ℝ) (j : ℕ) : 0 < base q j := half_pos (exp_pos _)

theorem work_nn (q : ℕ → ℝ) (j : ℕ) (r : ℝ) : 0 ≤ work q j r :=
  mul_nonneg (div_nonneg (by norm_num) (dyadic_grid.pos j).le)
    (sub_nonneg.mpr (log_le_log (base_pos q j) (le_max_right _ _)))

theorem work_mono (q : ℕ → ℝ) (j : ℕ) : Monotone (work q j) := by
  intro a b hab
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    (log_le_log ((base_pos q j).trans_le (le_max_right a _)) (max_le_max hab le_rfl)) _)
    (div_nonneg (by norm_num) (dyadic_grid.pos j).le)

theorem work_cost (hq : 0 ≤ q j) (hr : r ≤ 1) :
    work q j r ≤ 2 * (q j + 1) / dyadic j := by
  have hb : base q j ≤ 1 := by
    have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq)
    unfold base
    linarith
  have hl := log_le_log ((base_pos q j).trans_le (le_max_right r _)) (max_le hr hb)
  rw [log_one] at hl
  have he : log (base q j) = -q j - log 2 := by
    rw [base,log_div (exp_pos _).ne' (by norm_num),log_exp]
  rw [work,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
    (div_nonneg (by norm_num) (dyadic_grid.pos j).le)

end
end TupleTransfer.Lower.Model
