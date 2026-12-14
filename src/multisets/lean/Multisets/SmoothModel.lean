import Multisets.SampledProfile
import Multisets.FixedWeights

/-!
# A comparison polynomial for all rough coefficients

Normalize the sampled main term by the actual mass of the prime interval.
Only a lower bound for that mass is needed. The uniform coefficient
error is bounded independently of x, while the L² norm is O_η(x).
-/

open Filter Topology Finset AddCircle

namespace Multisets.PrimeFourier

variable {η x C : ℝ} {M : ℝ → ℝ}

noncomputable def shiftMass (x η : ℝ) : ℝ := ∑ a ∈ active x η, Real.log a

noncomputable def smoothModel (x η : ℝ) (M : ℝ → ℝ) : Signal :=
  ((x / shiftMass x η : ℝ) : ℂ) • sampled x M

theorem shiftMass_lower (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, η/8*x < shiftMass x η := by
  filter_upwards [(active_mass hη hη').eventually_const_lt (show η/8 < η/4 by linarith),
    eventually_gt_atTop 0] with x h hx
  exact (lt_div_iff₀ hx).mp h

theorem smoothModel_norm (hx : 1 < x) (hη : 0 < η)
    (hs : η/8*x < shiftMass x η) (hC : 0 ≤ C)
    (hm : ∀ y ∈ Set.Icc (0:ℝ) 1, ‖M y‖ ≤ C) :
    ‖asL2 (smoothModel x η M)‖ ≤ (16*C/η)*x := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < shiftMass x η := lt_trans (by positivity) hs
  rw [smoothModel,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have he : x / shiftMass x η ≤ 8 / η := by
    rw [div_le_div_iff₀ hs0 hη]
    linarith
  exact (mul_le_mul he (sampled_norm hx hC hm) (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))

/-- The gap m ≥ 2a holds throughout the rough interior once η²x ≥ 2. -/
theorem rough_gap (hx : 0 < x) (hg : 2 ≤ η^2*x)
    {m a : ℕ} (hm : m ∈ roughInterior x η) (ha : (a:ℝ) ≤ x) : 2*a ≤ m := by
  classical
  have hu := (le_div_iff₀ (by positivity : 0 < x^2)).mp (mem_filter.mp hm).2.1
  have he := mul_le_mul_of_nonneg_right hg hx.le
  exact_mod_cast (show 2*(a:ℝ) ≤ m by linarith)

theorem smoothModel_coeff (hx : 0 < x) (hg : 2 ≤ η^2*x)
    (hs : 0 < shiftMass x η) (hC : 0 ≤ C)
    (hM : ∀ y z : ℝ, ‖M y - M z‖ ≤ C * ‖y-z‖)
    {m : ℕ} (hm : m ∈ roughInterior x η) :
    ‖coeff (shifts x η * smoothModel x η M) m - ↑(x * M (m / x^2))‖ ≤ 2*C := by
  classical
  let y := M (m/x^2)
  have hu := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm).1)
  have he : (↑(x * M (m/x^2)) : ℂ) =
      ↑(x / shiftMass x η) * ∑ a ∈ active x η, ↑(Real.log a * y) := by
    rw [← Complex.ofReal_sum,← Complex.ofReal_mul,← sum_mul]
    change _ = ((x / shiftMass x η * (shiftMass x η * y) : ℝ) : ℂ)
    rw [← mul_assoc,div_mul_cancel₀ _ hs.ne']
  rw [he,smoothModel,mul_smul_comm,coeff,map_smul,inner_smul_right,← mul_sub,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  change x / shiftMass x η * ‖coeff (shifts x η * sampled x M) m - _‖ ≤ _
  rw [shifts_active,sum_mul,coeff_sum,← sum_sub_distrib]
  calc
    _ ≤ x / shiftMass x η * ∑ a ∈ active x η, Real.log a * (2*C/x) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
      obtain ⟨pp,hp⟩ := (mem_primesTo hx.le).mp (mem_filter.mp ha).1
      have hl := rough_gap hx hg hm hp
      have hlog := Real.log_nonneg (by exact_mod_cast pp.one_lt.le : (1:ℝ) ≤ a)
      rw [sampled_shift x M hl hu,← Complex.ofReal_sub,Complex.norm_real,
        ← mul_sub,norm_mul,Real.norm_of_nonneg hlog]
      exact mul_le_mul_of_nonneg_left (sample_difference hx hC hM hl hp) hlog
    _ = _ := by
      rw [← sum_mul]
      change x / shiftMass x η * (shiftMass x η * _) = _
      rw [← mul_assoc,div_mul_cancel₀ _ hs.ne',mul_div_cancel₀ _ hx.ne']

theorem mainTerm_regular (hη : 0 < η) (hη' : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ (∀ y ∈ Set.Icc (0:ℝ) 1, ‖mainTerm hη hη' y‖ ≤ C) ∧
      ∀ y z, ‖mainTerm hη hη' y - mainTerm hη hη' z‖ ≤ C * ‖y-z‖ := by
  obtain ⟨K,hK,hb⟩ := productProfile_bounded hη hη'
  obtain ⟨D,hD,hd⟩ := productProfile_lipschitz hη hη'
  let a := η/4 * singularConstant
  refine ⟨1 + ‖a‖ * (K+D),by positivity,?_,?_⟩
  · intro y hy
    rw [mainTerm,norm_mul]
    refine (mul_le_mul_of_nonneg_left (hb y hy) (norm_nonneg a)).trans ?_
    nlinarith [mul_nonneg (norm_nonneg a) hD]
  intro y z
  rw [mainTerm,mainTerm,← mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left (hd y z) (norm_nonneg a)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  nlinarith [mul_nonneg (norm_nonneg a) hK]

/-- Simultaneous comparison at every rough index, with no restriction
on their number, spacing or test phases. -/
theorem smoothModel_estimates (hη : 0 < η) (hη' : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop,
      let V := smoothModel x η (mainTerm hη hη')
      ‖asL2 V‖ ≤ C*x ∧ ∀ m ∈ roughInterior x η,
        ‖coeff (shifts x η * V) m - prediction hη hη' x m‖ ≤ C := by
  obtain ⟨K,hK,hb,hl⟩ := mainTerm_regular hη hη'
  refine ⟨16*K/η + 2*K,by positivity,?_⟩
  filter_upwards [shiftMass_lower hη hη',eventually_gt_atTop 1,
    eventually_ge_atTop (2/η^2)] with x hs hx hg
  have hx0 : 0 < x := by linarith
  have hg' : 2 ≤ η^2*x := by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hg
  have hs0 : 0 < shiftMass x η := lt_trans (by positivity) hs
  refine ⟨(smoothModel_norm hx hη hs hK.le hb).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hx0.le),?_⟩
  exact fun m hm => (smoothModel_coeff hx0 hg' hs0 hK.le hl hm).trans
    (le_add_of_nonneg_left (by positivity))

end Multisets.PrimeFourier
