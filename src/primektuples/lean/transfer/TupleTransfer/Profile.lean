import TupleTransfer.HighLevels

/-!
# Two-sided comparison for the sum over levels

The upper error includes the rounding of the number of levels at
each step and the difference between log(1+t) and t.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y j T : ℕ} {K d : ℝ}

def floorProfile (H : Finset ℕ) (x u y : ℕ) (K : ℝ) (T : ℕ) :=
  profile H x u y (cap H x u K T) T

def depletion (H : Finset ℕ) (x u y : ℕ) (B : ℝ) :=
  log (max (roughCount H u x) B) - log (max (roughCount H y x) B)

theorem Segment.profile_lower (s : Segment H x u y K) (hT : 0 < T) :
    depletion H x u y (cap H x u K T) ≤ floorProfile H x u y K T :=
  s.log_bound (s.cap_pos hT) (cap_eq H x u K hT).le

theorem Segment.profile_upper (s : Segment H x u y K) (hT : 0 < T) :
    floorProfile H x u y K T ≤
    (1 + T * mesh H u) * depletion H x u y (cap H x u K T) +
      (log (rho H u) - log (rho H y)) := by
  let B := cap H x u K T
  have hb : 0 < B := s.cap_pos hT
  let V (i : ℕ) := log (max (alive H x i) B)
  have he (i : ℕ) (hi : i ∈ stages u y) :
      H.card * (∑ j ∈ range T, clippedCharge H x B j i) ≤
      (1 + T * mesh H u) * (V i - V (i+1)) + freq H i := by
    refine (s.rounding hi hb T).2.trans (add_le_add_right ?_ _)
    have hv := hb.trans_le (le_max_right (alive H x (i+1)) B)
    have hw := max_le_max (alive_anti H x (Nat.le_succ i)) (le_refl B)
    have hh := (s.ratio_cap hi hb (cap_eq H x u K hT).le).trans
      (mul_le_mul_of_nonneg_left (s.freq_le hi) (Nat.cast_nonneg T))
    exact (log_lower hv hw).trans (mul_le_mul_of_nonneg_right (add_le_add_left hh _)
      (sub_nonneg.mpr (log_le_log hv hw)))
  have ht := sum_le_sum he
  rw [← mul_sum,sum_comm,sum_add_distrib,← mul_sum] at ht
  refine ht.trans (add_le_add ?_ s.total_freq)
  rw [stages,Depth.telescope V (cutoff_mono s.order)]
  simp only [V,alive_cut,B,depletion,le_refl]

theorem Segment.floor_beaten (s : Segment H x u y K) (hT : 0 < T)
    (hd : 0 < d) (hs : d * expectedStarts H x u ≤ roughCount H u x)
    (h : floorProfile H x u y K T < log ((T:ℝ)*d/K)) :
    cap H x u K T < roughCount H y x := by
  by_contra! h'
  have hl := (s.profile_lower hT).trans_lt h
  rw [depletion,max_eq_right h',← log_div
    (lt_of_lt_of_le (s.cap_pos hT) (le_max_right _ _)).ne' (s.cap_pos hT).ne'] at hl
  have ht := Nat.cast_pos (α := ℝ) |>.mpr hT
  have hk := s.kp
  have hv := s.initial
  have hdiv := (log_lt_log_iff (div_pos ((s.cap_pos hT).trans_le (le_max_right _ _))
    (s.cap_pos hT)) (by positivity)).mp hl
  rw [div_lt_iff₀ (s.cap_pos hT)] at hdiv
  have hm := (hs.trans (le_max_left _ _)).trans_lt hdiv
  unfold cap at hm
  field_simp at hm
  rw [lt_div_iff₀ (mul_pos hk ht)] at hm
  linarith

theorem Segment.high_automatic (s : Segment H x u y K) (hT : 0 < T)
    (hf : T * mesh H u ≤ 1/100) (hj : 2*T ≤ 5*j) (hj' : j ≤ T) :
    (j:ℝ) * H.card * clippedMass H x u y (cap H x u K T) j ≤ 19/20 := by
  have hp : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hle : (j:ℝ) ≤ T := by exact_mod_cast hj'
  refine (s.high_level hT hp hle).trans ?_
  have h₁ := (mul_le_mul_of_nonneg_right hle (mesh_nn H u)).trans hf
  have h₂ : (T:ℝ)/j ≤ 5/2 := by
    rw [div_le_div_iff₀ hp (by norm_num)]
    have : 2*(T:ℝ) ≤ 5*j := by exact_mod_cast hj
    linarith
  have h₃ : log ((T:ℝ) * (1/j + mesh H u)) ≤ 93/100 := by
    rw [mul_add,mul_one_div]
    have hm := mesh_nn H u
    refine (log_le_log (by positivity) (show (T:ℝ)/j + T * mesh H u ≤ 251/100 by linarith)).trans ?_
    have he := log_le_sub_one_of_pos (show (0:ℝ) < 251/100 / exp 1 by positivity)
    rw [log_div (by norm_num) (exp_pos _).ne',log_exp] at he
    have hu : 251/100 / exp 1 ≤ 93/100 := by
      rw [div_le_iff₀ (exp_pos _)]
      linarith [exp_one_gt_d9]
    linarith
  have hm := mesh_nn H u
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans (by linarith)

end
end TupleTransfer.Lower
