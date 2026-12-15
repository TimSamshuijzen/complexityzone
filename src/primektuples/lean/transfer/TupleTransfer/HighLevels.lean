import TupleTransfer.Clipped

/-!
# Upper bounds at large thresholds

Use the logarithm of the survivor count clipped at both ends. Only
counts in a short band can contribute to the high thresholds.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y i T : ℕ} {A K B : ℝ}

def cap (H : Finset ℕ) (x u : ℕ) (K : ℝ) (T : ℕ) :=
  K * expectedStarts H x u / T

def mesh (H : Finset ℕ) (u : ℕ) := (H.card:ℝ) / (u+1:ℝ)

theorem mesh_nn (H : Finset ℕ) (u : ℕ) : 0 ≤ mesh H u := by unfold mesh; positivity

theorem Segment.cap_pos (s : Segment H x u y K) (hT : 0 < T) :
    0 < cap H x u K T :=
  div_pos (mul_pos s.kp s.initial) (Nat.cast_pos.mpr hT)

theorem cap_eq (H : Finset ℕ) (x u : ℕ) (K : ℝ) (hT : 0 < T) :
    K * expectedStarts H x u = T * cap H x u K T :=
  (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hT.ne')).symm

theorem log_lower {a b : ℝ} (hb : 0 < b) (h : b ≤ a) :
    a/b-1 ≤ (1+(a/b-1))*(log a - log b) := by
  have ha := hb.trans_le h
  have ht := one_sub_inv_le_log_of_pos (div_pos ha hb)
  rw [← log_div ha.ne' hb.ne',add_sub_cancel]
  have hx := mul_le_mul_of_nonneg_left ht (div_pos ha hb).le
  rwa [mul_sub,mul_one,mul_inv_cancel₀ (div_pos ha hb).ne'] at hx

theorem level_log {a b r : ℝ} (hb : 0 < b) (h : b ≤ a) (hr' : 0 ≤ r) (hr : r ≤ a/b - 1) :
    r ≤ (1+r)*(log a - log b) := by
  have ha := hb.trans_le h
  by_cases hh : log a - log b ≤ 1
  · have hl := log_lower hb h
    linarith only [hl,mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hh)]
  nlinarith

theorem Segment.high_step (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hB : 0 < B) (hA : 0 < A) {U : ℝ} (hU : B ≤ U)
    (hmax : K * expectedStarts H x u * (1/A + mesh H u) ≤ U) :
    A * H.card * clippedCharge H x B A i ≤ (1 + A * mesh H u) *
      (log (min (max (alive H x i) B) U) - log (min (max (alive H x (i+1)) B) U)) := by
  let V := max (alive H x (i+1)) B
  let W := max (alive H x i) B
  have hv : 0 < V := hB.trans_le (le_max_right _ _)
  have hw : V ≤ W := max_le_max (alive_anti H x (Nat.le_succ i)) le_rfl
  have hm := mesh_nn H u
  rw [clippedCharge]
  split
  · rename_i h
    have hh : (1 + A * freq H i) * V < W := by
      rw [add_comm,← lt_div_iff₀ hv]
      exact lt_sub_iff_add_lt.mp h
    have h₁ : B ≤ (1 + A * freq H i) * V :=
      (le_max_right _ _).trans (le_mul_of_one_le_left hv.le
        (le_add_of_nonneg_right (mul_nonneg hA.le (freq_nn _ _))))
    have h₂ : (1 + A * freq H i) * V < alive H x i :=
      (lt_max_iff.mp hh).resolve_right (not_lt.mpr h₁)
    have he : excessive H x A i := (mul_le_mul_of_nonneg_left
      (show alive H x (i+1) ≤ V from le_max_left _ B)
      (add_nonneg zero_le_one (mul_nonneg hA.le (freq_nn _ _)))).trans_lt h₂
    have ht : W ≤ U := max_le ((s.before_le hi hA he).trans hmax) hU
    rw [min_eq_left ht,min_eq_left (hw.trans ht),mul_assoc,mul_one_div,← s.frequency hi]
    refine (level_log hv hw (mul_nonneg hA.le (freq_nn H i)) h.le).trans ?_
    exact mul_le_mul_of_nonneg_right
      (add_le_add_left (mul_le_mul_of_nonneg_left (s.freq_le hi) hA.le) _)
      (sub_nonneg.mpr (log_le_log hv hw))
  rw [mul_zero]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (log_le_log
    (lt_min hv (hB.trans_le hU)) (min_le_min_right _ hw)))

theorem Segment.high_level (s : Segment H x u y K) (hT : 0 < T)
    (hA : 0 < A) (ha : A ≤ T) :
    A * H.card * clippedMass H x u y (cap H x u K T) A ≤
    (1 + A * mesh H u) * log (T * (1/A + mesh H u)) := by
  let B := cap H x u K T
  let U := K * expectedStarts H x u * (1/A + mesh H u)
  have hb : 0 < B := s.cap_pos hT
  have he : U / B = T * (1/A + mesh H u) := by
    unfold U
    rw [cap_eq H x u K hT]
    change (T:ℝ) * B * _ / B = _
    field_simp
    ring
  have hu : B ≤ U := by
    rw [← one_le_div hb,he,mul_add,mul_one_div]
    exact (one_le_div hA |>.mpr ha).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (mesh_nn _ _)))
  have hh := sum_le_sum (s := stages u y) (fun i hi => s.high_step hi hb hA hu le_rfl)
  rw [← mul_sum,← mul_sum,stages,Depth.telescope
    (fun i => log (min (max (alive H x i) B) U)) (cutoff_mono s.order)] at hh
  refine hh.trans ?_
  rw [← he,log_div (hb.trans_le hu).ne' hb.ne']
  have hm := mesh_nn H u
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (log_le_log (lt_min (hb.trans_le (le_max_right _ _)) (hb.trans_le hu)) (min_le_right _ _))
    (log_le_log hb (le_min (le_max_right _ _) hu))) (by positivity)

end
end TupleTransfer.Lower
