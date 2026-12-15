import TupleTransfer.Cutoffs

/-!
# Logarithmic loss from a second moment of first deletions

Use both endpoint populations in the denominator. The diagonal
then costs a telescoping difference of reciprocals, even on a
step which removes the last survivor.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}

theorem log_jump {a b : ℝ} (hb : 0 < b) (ha : b ≤ a) :
    (log a - log b)^2 ≤ (a-b)^2 / (a*b) := by
  have hp := hb.trans_le ha
  let t := (log a - log b) / 2
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (log_le_log hb ha)) (by norm_num)
  have hl : 2*t ≤ exp t - exp (-t) := by
    have hh := Real.self_le_sinh_iff.mpr ht
    rw [sinh_eq] at hh
    linarith
  have hh := pow_le_pow_left₀ (by linarith : 0 ≤ 2*t) hl 2
  have he : exp t * exp t = a/b := by
    rw [← exp_add,show t+t = log a - log b by unfold t; ring,exp_sub,exp_log hp,exp_log hb]
  have hf : exp (-t) * exp (-t) = b/a := by
    rw [← exp_add,show -t+-t = log b - log a by unfold t; ring,exp_sub,exp_log hb,exp_log hp]
  have hg : exp t * exp (-t) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  have hu : (exp t - exp (-t))^2 = a/b + b/a - 2 := by linarith only [he,hf,hg]
  rw [show log a - log b = 2*t by unfold t; ring]
  refine hh.trans_eq (hu.trans ?_)
  field_simp
  ring

theorem weighted_sq {I : Finset ℕ} {v f w : ℕ → ℝ}
    (hf : ∀ i ∈ I, 0 < f i) (hw : ∀ i ∈ I, (v i)^2 ≤ f i * w i) :
    (∑ i ∈ I, v i)^2 ≤ (∑ i ∈ I, f i) * ∑ i ∈ I, w i := by
  have ht (i : ℕ) (hi : i ∈ I) : √(f i) * (v i / √(f i)) = v i :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hf i hi)).ne'
  have hu := sum_mul_sq_le_sq_mul_sq I (fun i => √(f i)) (fun i => v i / √(f i))
  rw [sum_congr rfl ht,sum_congr rfl
    (show ∀ i ∈ I, √(f i) ^ 2 = f i from fun i hi => Real.sq_sqrt (hf i hi).le)] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (sum_nonneg fun i hi => (hf i hi).le))
  intro i hi
  rw [div_pow,Real.sq_sqrt (hf i hi).le,div_le_iff₀ (hf i hi),mul_comm]
  exact hw i hi

end
end TupleTransfer.Lower.Collision
