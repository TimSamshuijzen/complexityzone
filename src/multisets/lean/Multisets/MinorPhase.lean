import Multisets.PrimeFourier

/-!
# Optimizing one minor-arc test

For continuous A and G the supremum of Re ∫ W A G over continuous W
with ‖WA‖∞ ≤ U equals U ∫ 1_{A≠0} |G|. Regularized conjugate phases
give the lower bound without any assumption on the zeros of A.
-/

open Filter Topology MeasureTheory AddCircle
open scoped ComplexConjugate Classical

namespace Multisets.PrimeFourier

noncomputable def minorCost (A G : Signal) : ℝ :=
  ∫ t, if A t = 0 then 0 else ‖G t‖ ∂haarAddCircle

variable {U : ℝ} {A G W : Signal}

private noncomputable def phase (A G : Signal) (U d : ℝ) (hd : 0 < d) : Signal :=
  ⟨fun t => (U:ℂ) * conj (A t * G t) / ↑(max d (‖A t‖ * ‖A t * G t‖)),
   by
     apply Continuous.div
     · exact continuous_const.mul (((map_continuous A).mul (map_continuous G)).star)
     · fun_prop
     · intro t
       exact Complex.ofReal_ne_zero.mpr (hd.trans_le (le_max_left _ _)).ne'⟩

private theorem phase_bound (hu : 0 ≤ U) (A G : Signal) (d : ℝ) (hd : 0 < d) :
    ‖phase A G U d hd * A‖ ≤ U := by
  apply (ContinuousMap.norm_le _ hu).mpr
  intro t
  have hp := hd.trans_le (le_max_left d (‖A t‖ * ‖A t * G t‖))
  simp only [ContinuousMap.mul_apply,phase,ContinuousMap.coe_mk,norm_mul,norm_div,
    RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
  rw [norm_mul] at hp
  rw [abs_of_pos hp,div_mul_eq_mul_div,div_le_iff₀ hp]
  rw [mul_assoc,mul_comm (‖A t‖ * ‖G t‖)]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hu

private theorem phase_value (A G : Signal) (U d : ℝ) (hd : 0 < d)
    (t : AddCircle (1:ℝ)) :
    phase A G U d hd t * A t * G t =
      ↑(U * ‖A t * G t‖^2 / max d (‖A t‖ * ‖A t * G t‖)) := by
  rw [mul_assoc]
  simp only [phase,ContinuousMap.coe_mk,Complex.ofReal_div,Complex.ofReal_mul,
    div_mul_eq_mul_div, mul_assoc]
  rw [mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq]

private theorem phase_limit (A G : Signal) (hu : 0 ≤ U) :
    Tendsto (fun n : ℕ =>
      (∫ t, phase A G U (1/((n:ℝ)+1)) (by positivity) t * A t * G t ∂haarAddCircle).re)
      atTop (𝓝 (U * minorCost A G)) := by
  let d (n : ℕ) := 1/((n:ℝ)+1)
  have hd (n) : 0 < d n := by unfold d; positivity
  let F (n : ℕ) (t : AddCircle (1:ℝ)) := phase A G U (d n) (hd n) t * A t * G t
  let g (t : AddCircle (1:ℝ)) := if A t = 0 then (0:ℝ) else ‖G t‖
  have hlim (t) : Tendsto (fun n => F n t) atTop (𝓝 (↑(U*g t) : ℂ)) := by
    by_cases ha : A t = 0
    · simp [F,g,ha]
    by_cases hg : G t = 0
    · simp [F,g,hg]
    have ha' := norm_pos_iff.mpr ha
    have hg' := norm_pos_iff.mpr hg
    have hp : 0 < ‖A t‖ * ‖A t * G t‖ := by rw [norm_mul]; positivity
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hp] with n hn
    unfold F g
    rw [phase_value,max_eq_right hn.le,if_neg ha,norm_mul]
    congr 1
    field_simp
    ring
  have hbound (n t) : ‖F n t‖ ≤ U * ‖G t‖ := by
    unfold F
    rw [norm_mul]
    have ht := ((phase A G U (d n) (hd n) * A).norm_coe_le_norm t).trans
      (phase_bound hu _ _ _ _)
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have he := tendsto_integral_of_dominated_convergence (μ := (@haarAddCircle (1:ℝ) inferInstance))
    (F := F) (fun t => U * ‖G t‖)
    (fun n => (show Continuous (F n) by unfold F; fun_prop).aestronglyMeasurable)
    ((continuous_const.mul (map_continuous G).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun n => Eventually.of_forall (hbound n)) (Eventually.of_forall hlim)
  rw [integral_complex_ofReal,integral_const_mul] at he
  exact Complex.continuous_re.continuousAt.tendsto.comp he

theorem minor_attainment (A G : Signal) (hu : 0 ≤ U) {r : ℝ}
    (hr : r < U * minorCost A G) :
    ∃ W : Signal, ‖W*A‖ ≤ U ∧ r < (∫ t, W t * A t * G t ∂haarAddCircle).re := by
  obtain ⟨n,hn⟩ := ((phase_limit A G hu).eventually_const_lt hr).exists
  exact ⟨_,phase_bound hu A G (1/((n:ℝ)+1)) (by positivity),hn⟩

theorem minor_upper (hw : ‖W*A‖ ≤ U) (G : Signal) :
    ‖∫ t, W t * A t * G t ∂haarAddCircle‖ ≤ U * minorCost A G := by
  let g (t : AddCircle (1:ℝ)) := if A t = 0 then (0:ℝ) else ‖G t‖
  have hi : Integrable g (@haarAddCircle (1:ℝ) inferInstance) := by
    have hm : MeasurableSet {t | A t ≠ 0} :=
      (isClosed_eq (map_continuous A) continuous_const).measurableSet.compl
    have h := ((map_continuous G).norm.integrable_of_hasCompactSupport
      (μ := (@haarAddCircle (1:ℝ) inferInstance)) (HasCompactSupport.of_compactSpace _)).indicator hm
    convert h using 1
    funext t
    by_cases ha : A t = 0 <;> simp [ha,g,Set.indicator]
  unfold minorCost
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hi.const_mul U)
  filter_upwards with t
  change ‖W t * A t * G t‖ ≤ U * g t
  by_cases ha : A t = 0
  · simp [ha,g]
  rw [norm_mul,show g t = ‖G t‖ by simp [g,ha]]
  exact mul_le_mul_of_nonneg_right (((W*A).norm_coe_le_norm t).trans hw) (norm_nonneg _)

end Multisets.PrimeFourier
