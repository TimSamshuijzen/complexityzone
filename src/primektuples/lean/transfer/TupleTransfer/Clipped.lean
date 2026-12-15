import TupleTransfer.TailWeight

/-!
# Counting integer levels of exceptionality

Clip counts from below at B. For each prime the number of integer
thresholds crossed times ν/p rounds the relative loss up by at most ν/p.
At the floor C/T the first T levels already suffice.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y i T : ℕ} {A K B : ℝ}

def ratioAt (H : Finset ℕ) (x : ℕ) (B : ℝ) (i : ℕ) :=
  max (alive H x i) B / max (alive H x (i+1)) B - 1

def clippedCharge (H : Finset ℕ) (x : ℕ) (B A : ℝ) (i : ℕ) :=
  if A * freq H i < ratioAt H x B i then 1 / (prm (i+1):ℝ) else 0

def clippedMass (H : Finset ℕ) (x u y : ℕ) (B A : ℝ) :=
  ∑ i ∈ stages u y, clippedCharge H x B A i

def profile (H : Finset ℕ) (x u y : ℕ) (B : ℝ) (T : ℕ) :=
  H.card * ∑ j ∈ range T, clippedMass H x u y B j

theorem clip_le (H : Finset ℕ) (x u y : ℕ) (hB : 0 < B) (hA : 0 ≤ A) :
    clippedMass H x u y B A ≤ exceptionalMass H x u y A := by
  refine sum_le_sum (fun i _ => ?_)
  rw [clippedCharge]
  split
  · rename_i h
    have hf := mul_nonneg hA (freq_nn H i)
    rw [ratioAt,lt_sub_iff_add_lt,lt_div_iff₀ (hB.trans_le (le_max_right _ _))] at h
    have hv := le_mul_of_one_le_left (hB.le.trans (le_max_right (alive H x (i+1)) B))
      (show 1 ≤ A * freq H i + 1 by linarith)
    have hm := (le_max_right _ _).trans hv
    have he := (lt_max_iff.mp h).resolve_right (not_lt.mpr hm)
    rw [charge,if_neg]
    rw [add_comm]
    exact not_le.mpr ((mul_le_mul_of_nonneg_left (le_max_left _ B) (by linarith)).trans_lt he)
  exact charge_nn _ _ _ _

theorem Segment.mass_le (s : Segment H x u y K) (A : ℝ) :
    H.card * exceptionalMass H x u y A ≤ log (rho H u) - log (rho H y) := by
  rw [exceptionalMass,mul_sum]
  refine le_trans (sum_le_sum ?_) s.total_freq
  intro i hi
  rw [charge]
  split
  · rw [mul_zero]; exact freq_nn _ _
  rw [s.frequency hi,mul_one_div]

theorem ratio_nn (H : Finset ℕ) (x i : ℕ) (hB : 0 < B) : 0 ≤ ratioAt H x B i :=
  sub_nonneg.mpr ((one_le_div (hB.trans_le (le_max_right _ _))).mpr
    (max_le_max (alive_anti H x (Nat.le_succ i)) le_rfl))

theorem Segment.ratio_cap (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hB : 0 < B) (hT : K * expectedStarts H x u ≤ T * B) :
    ratioAt H x B i ≤ T * freq H i := by
  let V := max (alive H x (i+1)) B
  have hv : 0 < V := hB.trans_le (le_max_right _ _)
  rw [ratioAt,sub_le_iff_le_add,div_le_iff₀ hv,add_mul,one_mul]
  have ht := mul_le_mul_of_nonneg_left (show B ≤ V from le_max_right _ _)
    (mul_nonneg (Nat.cast_nonneg T) (freq_nn H i))
  have hg := (s.drop_le hi).trans (mul_le_mul_of_nonneg_right hT (freq_nn _ _))
  have hs : deleted H x i ≤ T * freq H i * V := hg.trans (by rwa [mul_right_comm])
  rw [deleted] at hs
  refine max_le ?_ ((le_max_right _ _).trans (le_add_of_nonneg_left
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (freq_nn _ _)) hv.le)))
  exact (sub_le_iff_le_add.mp hs).trans (add_le_add_left (le_max_left _ B) _)

theorem Segment.rounding (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hB : 0 < B) (T : ℕ) :
    min (T * freq H i) (ratioAt H x B i) ≤
      H.card * (∑ j ∈ range T, clippedCharge H x B j i) ∧
    H.card * (∑ j ∈ range T, clippedCharge H x B j i) ≤ ratioAt H x B i + freq H i := by
  induction T with
  | zero => simp [min_eq_left (ratio_nn H x i hB),add_nonneg (ratio_nn H x i hB) (freq_nn H i)]
  | succ T ih =>
    rw [Finset.sum_range_succ]
    by_cases h : (T:ℝ) * freq H i < ratioAt H x B i
    · have he (j : ℕ) (hj : j ∈ range (T+1)) : clippedCharge H x B j i = 1/(prm (i+1):ℝ) := by
        have hg : (j:ℝ) ≤ T := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hj))
        exact if_pos ((mul_le_mul_of_nonneg_right hg (freq_nn H i)).trans_lt h)
      rw [← Finset.sum_range_succ,sum_congr rfl he,sum_const,card_range,nsmul_eq_mul]
      have heq : H.card * (↑(T+1:ℕ) * (1/(prm (i+1):ℝ))) = ↑(T+1:ℕ) * freq H i := by
        rw [s.frequency hi]; ring
      rw [heq,Nat.cast_succ]
      exact ⟨min_le_left _ _,by linarith⟩
    rw [show clippedCharge H x B T i = 0 from if_neg h,add_zero]
    rw [min_eq_right (le_of_not_gt h)] at ih
    exact ⟨(min_le_right _ _).trans ih.1,ih.2⟩

theorem Segment.log_step (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hB : 0 < B) (hT : K * expectedStarts H x u ≤ T * B) :
    log (max (alive H x i) B) - log (max (alive H x (i+1)) B) ≤
      H.card * ∑ j ∈ range T, clippedCharge H x B j i := by
  have hh := (s.rounding hi hB T).1
  rw [min_eq_right (s.ratio_cap hi hB hT)] at hh
  have hp := hB.trans_le (le_max_right (alive H x i) B)
  have hv := hB.trans_le (le_max_right (alive H x (i+1)) B)
  rw [← log_div hp.ne' hv.ne']
  exact (log_le_sub_one_of_pos (div_pos hp hv)).trans hh

theorem Segment.log_bound (s : Segment H x u y K) (hB : 0 < B)
    (hT : K * expectedStarts H x u ≤ T * B) :
    log (max (roughCount H u x) B) - log (max (roughCount H y x) B) ≤
      profile H x u y B T := by
  have hh := sum_le_sum (s := stages u y) (fun i hi => s.log_step hi hB hT)
  rw [← mul_sum,sum_comm,stages,Depth.telescope (fun i => log (max (alive H x i) B))
    (cutoff_mono s.order),alive_cut,alive_cut] at hh
  exact hh

end
end TupleTransfer.Lower
