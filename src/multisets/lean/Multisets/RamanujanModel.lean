import Multisets.DensityWeight

/-!
# An explicit finite major-arc model

The coefficients consist of the archimedean product profile times the
truncated odd squarefree expansion and the parity factor. The model
does not use the target coefficients or the actual shift masses.
-/

open Filter Topology Finset
open scoped Classical

namespace Multisets.PrimeFourier

variable {x η C : ℝ} {M : ℝ → ℝ} {m a Q : ℕ}

noncomputable def ramanujanModel (x : ℝ) (Q : ℕ) (M : ℝ → ℝ) : Signal :=
  ∑ n ∈ range (⌊x^2⌋₊+1), tone (densityWeight Q n * M (n/x^2)) n

private theorem ramanujan_shift (x : ℝ) (Q : ℕ) (M : ℝ → ℝ)
    (hl : 2*a ≤ m) (hu : m ≤ ⌊x^2⌋₊) :
    coeff (tone (Real.log a) (2*a) * ramanujanModel x Q M) m =
      ↑(Real.log a * (densityWeight Q (m-2*a) * M (((m-2*a:ℕ):ℝ) / x^2))) := by
  rw [ramanujanModel,mul_sum,coeff_sum,sum_eq_single_of_mem (m-2*a) (mem_range.mpr (by omega))]
  · rw [tone_mul,coeff_tone,if_pos (by omega)]
  · intro n _ hn
    rw [tone_mul,coeff_tone,if_neg (by omega)]

/-- Freezing the smooth weight in the shift sum has cost O(Q).
There is no distribution hypothesis in this bound. -/
theorem freeze_profile (hx : 0 < x) (hg : 2 ≤ η^2*x)
    (hs : shiftMass x η ≤ 2*x) (hC : 0 ≤ C)
    (hM : ∀ y z : ℝ, ‖M y - M z‖ ≤ C * ‖y-z‖)
    (hm : m ∈ roughInterior x η) (Q : ℕ) :
    ‖coeff (shifts x η * ramanujanModel x Q M) m -
      ↑(x * densityAverage x η Q m * M (m/x^2))‖ ≤ 8 * Q * C := by
  have hu := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm).1)
  have he : x * densityAverage x η Q m * M (m/x^2) =
      ∑ a ∈ active x η, Real.log a * (densityWeight Q (m-2*a) * M (m/x^2)) := by
    rw [densityAverage,mul_div_cancel₀ _ hx.ne',sum_mul]
    simp only [mul_assoc]
  rw [he,Complex.ofReal_sum,shifts_active,sum_mul,coeff_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ active x η, Real.log a * (2 * Q * (2*C/x)) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
      obtain ⟨pp,hp⟩ := (mem_primesTo hx.le).mp (mem_filter.mp ha).1
      have hl := rough_gap hx hg hm hp
      have hlog := Real.log_nonneg (by exact_mod_cast pp.one_lt.le : (1:ℝ) ≤ a)
      rw [ramanujan_shift x Q M hl hu,← Complex.ofReal_sub,Complex.norm_real,
        ← mul_sub,← mul_sub,norm_mul,norm_mul,Real.norm_of_nonneg hlog,
        Real.norm_eq_abs (densityWeight _ _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (densityWeight_bound _ _)
        (sample_difference hx hC hM hl hp) (norm_nonneg _) (by positivity)) hlog
    _ ≤ 2*x * (2 * Q * (2*C/x)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by field_simp; ring

/-- Uniform error on every rough index, keeping the progression
error, truncation tail and displacement of the profile separate. -/
theorem ramanujan_error (hη : 0 < η) (hη' : η < 1/2) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ x in atTop,
      ∀ (Q : ℕ) (δ : ℝ), 2 ≤ Q → (Q:ℝ) < η*x → 0 ≤ δ →
      IntervalUniform (η/4) (η/2) x Q δ →
      ∀ m ∈ roughInterior x η,
        ‖coeff (shifts x η * ramanujanModel x Q (productProfile hη hη')) m -
          prediction hη hη' x m‖ ≤
        8 * Q * C + x * (2 * Q^2 * δ + η/4 * (seriesBound / Real.sqrt Q)) * D := by
  obtain ⟨C,hC,hM⟩ := productProfile_lipschitz hη hη'
  obtain ⟨D,hD,hb⟩ := productProfile_bounded hη hη'
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2/η^2),
    (active_mass hη hη').eventually_lt_const (show η/4 < 2 by linarith)] with x hx hg hs
  have hg' : 2 ≤ η^2*x := by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hg
  have hs' : shiftMass x η ≤ 2*x := ((div_lt_iff₀ hx).mp hs).le
  intro Q δ hQ hsmall hδ hu m hm
  let M := productProfile hη hη'
  have hy : (m:ℝ) / x^2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (mem_filter.mp hm).2.2.1.trans (by nlinarith)⟩
  have ha := densityAverage_error hx hη hη' hg' hQ hsmall hu hδ hm
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (↑(x * densityAverage x η Q m * M (m/x^2)) : ℂ) _).trans
    (add_le_add (freeze_profile hx hg' hs' hC hM hm Q) ?_)
  unfold M
  rw [prediction,mainTerm,← Complex.ofReal_sub,Complex.norm_real,
    ← mul_assoc x (η/4*singularConstant),← sub_mul,← mul_sub,norm_mul,norm_mul,
    Real.norm_of_nonneg hx.le]
  rw [Real.norm_eq_abs (densityAverage x η Q m - η/4*singularConstant)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha hx.le)
    (hb _ hy) (norm_nonneg _) (mul_nonneg hx.le ((abs_nonneg _).trans ha))

end Multisets.PrimeFourier
