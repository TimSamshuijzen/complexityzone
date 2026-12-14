import Multisets.RationalTransfer

/-!
# A finite mean-square bound for a union of rational arcs

Multiplication by the length-H progression sum is large on the
associated arc. Orthogonality then recovers the sum of squares of
the moving progression sums of the coefficients, including the two
boundary regions.
-/

open Filter Topology Finset AddCircle MeasureTheory
open scoped Classical

namespace Multisets.PrimeFourier

variable {x : ℝ} {Q H d : ℕ}

noncomputable def progressionWindow (d H : ℕ) : Signal :=
  ∑ j ∈ range H, tone 1 (2*d*j)

private theorem phase_bound (d j : ℕ) (t : AddCircle (1:ℝ)) :
    ‖1 - tone 1 (2*d*j) t‖ ≤ j * ‖difference d t‖ := by
  simp only [tone,Complex.ofReal_one,one_smul]
  induction j with
  | zero => simp [fourier_zero]
  | succ j ih =>
    rw [Nat.mul_succ,Nat.cast_add,fourier_add,Nat.cast_succ,add_mul,one_mul]
    let a := fourier ((2*d*j:ℕ):ℤ) t
    let b := fourier ((2*d:ℕ):ℤ) t
    have ha : ‖a‖ = 1 := by unfold a; rw [fourier_apply,Circle.norm_coe]
    change ‖1 - a*b‖ ≤ _
    rw [show (1:ℂ)-a*b = (1-a) + a*(1-b) by ring]
    refine (norm_add_le _ _).trans (add_le_add ih ?_)
    rw [norm_mul,ha,one_mul]
    exact le_rfl

theorem progressionWindow_lower (hx : 0 < x) (hQ : 0 < Q) (hh : 4 * (H:ℝ) * Q ≤ x)
    {t : AddCircle (1:ℝ)} (ht : x / Q * ‖difference d t‖ < 2) :
    (H:ℝ)/2 ≤ ‖progressionWindow d H t‖ := by
  have hc : (H:ℝ) * ‖difference d t‖ ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at ht
    apply le_of_mul_le_mul_left _ hx
    linarith [mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg (α := ℝ) H)]
  have he : ‖(H:ℂ) - progressionWindow d H t‖ ≤ (H:ℝ)/2 := by
    have he' : (H:ℂ) = ∑ _j ∈ range H, (1:ℂ) := by simp
    rw [he',progressionWindow,ContinuousMap.sum_apply,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (1/2) ?_).trans ?_)
    · intro j hj
      exact (phase_bound d j t).trans ((mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (mem_range.mp hj).le) (norm_nonneg _)).trans hc)
    rw [nsmul_eq_mul,card_range]
    exact le_of_eq (by ring)
  have hn := (norm_sub_norm_le _ _).trans he
  rw [Complex.norm_natCast] at hn
  linarith

/-- Each point in the union needs just one witness d. Overlaps need
no separate treatment. -/
theorem rational_integral_bound (hx : 0 < x) (hQ : 0 < Q) (hh : 4 * (H:ℝ) * Q ≤ x)
    (F : Signal) :
    ((H:ℝ)/2)^2 * (∫ t in majorSet x Q, ‖F t‖^2 ∂haarAddCircle) ≤
      ∑ d ∈ Icc 1 Q, ‖asL2 (progressionWindow d H * F)‖^2 := by
  have hm := (majorSet_open x Q).measurableSet
  let g (d : ℕ) (t : AddCircle (1:ℝ)) := ‖(progressionWindow d H * F) t‖^2
  have hi (d : ℕ) (_ : d ∈ Icc 1 Q) : Integrable (g d) haarAddCircle :=
    ((map_continuous (progressionWindow d H * F)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [l2_integral]
  rw [← integral_finset_sum _ hi,← integral_indicator hm,← integral_const_mul]
  refine integral_mono ?_ (integrable_finset_sum _ hi) ?_
  · exact ((((map_continuous F).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hm).const_mul _
  intro t
  dsimp only
  by_cases ht : t ∈ majorSet x Q
  · rw [Set.indicator_of_mem ht]
    obtain ⟨d,hd,he⟩ := ht
    refine le_trans ?_ (single_le_sum (f := fun i => g i t)
      (fun _ _ => sq_nonneg _) hd)
    dsimp only [g]
    rw [ContinuousMap.mul_apply,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (progressionWindow_lower hx hQ hh he) 2) (sq_nonneg _)
  simp only [Set.indicator,ht,if_false,mul_zero]
  exact sum_nonneg fun _ _ => sq_nonneg _

/-- Zero extension is explicit, including when n is smaller than the shift. -/
noncomputable def progressionSum (f : ℕ → ℝ) (N d H n : ℕ) : ℝ :=
  ∑ j ∈ range H, if 2*d*j ≤ n ∧ n-2*d*j < N then f (n-2*d*j) else 0

private theorem packet_move (f : ℕ → ℝ) (N k R : ℕ) (hk : k ≤ R) :
    tone 1 k * packet f N =
      packet (fun n => if k ≤ n ∧ n-k < N then f (n-k) else 0) (N+R) := by
  rw [packet,packet,show N+R = k+(N+(R-k)) by omega,sum_range_add,mul_sum]
  have hz : (∑ n ∈ range k, tone (if k ≤ n ∧ n-k < N then f (n-k) else 0) n) = 0 := by
    apply sum_eq_zero
    intro n hn
    ext1 t
    simp [tone,not_le.mpr (mem_range.mp hn)]
  rw [hz,zero_add,sum_range_add]
  simp only [Nat.le_add_right,true_and,Nat.add_sub_cancel_left]
  have hz' : (∑ n ∈ range (R-k), tone (if N+n < N then f (N+n) else 0) (k+(N+n))) = 0 := by
    apply sum_eq_zero
    intro n _
    ext1 t
    simp [tone]
  rw [hz',add_zero]
  apply sum_congr rfl
  intro n hn
  rw [tone_mul,one_mul,if_pos (mem_range.mp hn)]

theorem progression_energy (f : ℕ → ℝ) (N d H : ℕ) :
    ‖asL2 (progressionWindow d H * packet f N)‖^2 =
      ∑ n ∈ range (N+2*d*H), (progressionSum f N d H n)^2 := by
  rw [← packet_energy,progressionWindow,sum_mul]
  have he (j : ℕ) (hj : j ∈ range H) := packet_move f N (2*d*j) (2*d*H)
    (Nat.mul_le_mul_left _ (mem_range.mp hj).le)
  rw [sum_congr rfl he]
  unfold packet
  rw [sum_comm]
  apply congrArg (fun F : Signal => ‖asL2 F‖^2)
  apply sum_congr rfl
  intro n _
  ext1 t
  simp only [tone,progressionSum,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,Complex.ofReal_sum,sum_mul]

end Multisets.PrimeFourier
