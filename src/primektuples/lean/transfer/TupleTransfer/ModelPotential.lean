import TupleTransfer.ModelStep

/-!
# The cost of reaching zero in the comparison model

As long as the new count is positive, either the linear part pays f
or some active logarithmic constraint pays it. This is the converse
calculation to the weighted logarithmic bound for the actual sieve.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Model

noncomputable section

variable {q : ℕ → ℝ} {J : Finset ℕ} {j : ℕ} {r f d : ℝ}

theorem active_work (hf : 0 ≤ f) (hm : dyadic j * f ≤ 1) (hr : exp (-q j) < r)
    {t : ℝ} (he : r / (1 + dyadic j * f) = t) :
    f ≤ work q j r - work q j t := by
  have ha := dyadic_grid.pos j
  have hv := mul_nonneg ha.le hf
  have hp : 0 < 1 + dyadic j * f := by linarith
  have ht : base q j ≤ t := by
    rw [← he,le_div_iff₀ hp,base]
    have hl := mul_le_mul_of_nonneg_left (show 1 + dyadic j * f ≤ 2 by linarith)
      (exp_pos (-q j)).le
    linarith only [hl,hr]
  have ht' : 0 < t := (base_pos q j).trans_le ht
  have he' : r = (1 + dyadic j * f) * t := by
    rw [mul_comm]
    exact (div_eq_iff hp.ne').mp he
  have ho : t ≤ r := by nlinarith only [he',mul_nonneg hv ht'.le]
  have hh : dyadic j * f = r / t - 1 := by rw [he',mul_div_cancel_right₀ _ ht'.ne',add_sub_cancel_left]
  have hl := level_log ht' ho hv hh.le
  have hg := mul_le_mul_of_nonneg_right (show 1 + dyadic j * f ≤ 2 by linarith)
    (sub_nonneg.mpr (log_le_log ht' ho))
  rw [work,work,max_eq_left (ht.trans ho),max_eq_left ht,← mul_sub,div_mul_eq_mul_div,
    le_div_iff₀ ha]
  linarith only [hl,hg]

def potential (J : Finset ℕ) (q : ℕ → ℝ) (r : ℝ) :=
  r + ∑ j ∈ J, work q j r

theorem potential_nn (J : Finset ℕ) (q : ℕ → ℝ) (hr : 0 ≤ r) :
    0 ≤ potential J q r := add_nonneg hr (sum_nonneg (fun _ _ => work_nn _ _ _))

theorem potential_le (hq : ∀ j ∈ J, 0 ≤ q j) (hr : r ≤ 1) :
    potential J q r ≤ r + ∑ j ∈ J, 2 * (q j + 1) / dyadic j :=
  add_le_add_left (sum_le_sum (fun j hj => work_cost (hq j hj) hr)) _

theorem step_pays (hr : 0 ≤ r) (hf : 0 ≤ f)
    (hm : ∀ j ∈ J, dyadic j * f ≤ 1) (hs : 0 < step J q r f) :
    f ≤ potential J q r - potential J q (step J q r f) := by
  let t := step J q r f
  have ht : t ≤ r := step_le _ _ hr hf
  have hw (j : ℕ) (_ : j ∈ J) : 0 ≤ work q j r - work q j t :=
    sub_nonneg.mpr (work_mono q j ht)
  have he : t ∈ choices J q r f := max'_mem _ _
  change f ≤ potential J q r - potential J q t
  rw [potential,potential,add_sub_add_comm,← sum_sub_distrib]
  simp only [choices,mem_insert,mem_image] at he
  rcases he with he | he | ⟨j,hj,he⟩
  · exact (hs.ne' he).elim
  · exact le_add_of_le_of_nonneg (by linarith only [he]) (sum_nonneg hw)
  unfold constraint at he
  split at he
  · rename_i h
    exact le_add_of_nonneg_of_le (sub_nonneg.mpr ht)
      ((active_work hf (hm j hj) h he).trans (single_le_sum hw hj))
  exact (hs.ne he).elim

end
end TupleTransfer.Lower.Model
