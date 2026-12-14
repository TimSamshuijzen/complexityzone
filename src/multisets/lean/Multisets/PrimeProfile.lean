import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The positive main term in the prime-product estimates

The Euler product is bounded below by the telescoping product over
all integers ≥ 3. A compactly supported smooth weight gives an explicit
uniform lower bound on the multiplicative convolution in §2.
-/

open Filter Topology Finset MeasureTheory
open scoped ContDiff

namespace Multisets

/-- Twice the product over odd primes up to N+2, with one trivial
factor inserted for each composite integer in that interval. -/
noncomputable def singularPartial (N : ℕ) : ℝ :=
  2 * ∏ n ∈ range N, if (n+3).Prime then 1 - 1 / ((n:ℝ)+2)^2 else 1

private theorem singular_step (n : ℕ) :
    singularPartial (n+1) =
      singularPartial n * (if (n+3).Prime then 1 - 1/((n:ℝ)+2)^2 else 1) := by
  rw [singularPartial,singularPartial,prod_range_succ,mul_assoc]

theorem singularPartial_bound (n : ℕ) : ((n:ℝ)+2)/(n+1) ≤ singularPartial n := by
  induction n with
  | zero => norm_num [singularPartial]
  | succ n ih =>
    rw [singular_step,Nat.cast_succ]
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have ht : 0 ≤ 1 - 1/((n:ℝ)+2)^2 := sub_nonneg.mpr
      ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
    calc
      _ = ((n:ℝ)+2)/(n+1) * (1 - 1/((n:ℝ)+2)^2) := by field_simp; ring
      _ ≤ _ := by
        refine mul_le_mul ih ?_ ht ((by positivity : 0 ≤ ((n:ℝ)+2)/(n+1)).trans ih)
        split
        · exact le_rfl
        · exact sub_le_self _ (by positivity)

private theorem partial_one (n : ℕ) : 1 ≤ singularPartial n :=
  le_trans ((one_le_div (by positivity)).mpr (by linarith)) (singularPartial_bound n)

noncomputable def singularConstant : ℝ := ⨅ n, singularPartial n

theorem singular_limit : Tendsto singularPartial atTop (𝓝 singularConstant) := by
  refine tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => ?_)
    ⟨1,by rintro _ ⟨n,rfl⟩; exact partial_one n⟩
  rw [singular_step]
  apply mul_le_of_le_one_right (zero_le_one.trans (partial_one n))
  split
  · exact sub_le_self _ (by positivity)
  · exact le_rfl

theorem singular_lower : 1 ≤ singularConstant := le_ciInf partial_one

variable {η : ℝ}

/-- Weight equal to one on [η/2,1-η/2] and zero outside [η/4,1-η/4]. -/
noncomputable def primeBump (hη : 0 < η) (hη' : η < 1/2) : ContDiffBump (1/2 : ℝ) :=
  ⟨1/2-η/2,1/2-η/4,by linarith,by linarith⟩

theorem primeBump_support (hη : 0 < η) (hη' : η < 1/2) :
    Function.support (primeBump hη hη' : ℝ → ℝ) ⊆ Set.Icc (η/4) (1-η/4) := by
  rw [ContDiffBump.support_eq]
  intro t ht
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at ht
  change -(1/2-η/4) < t-1/2 ∧ t-1/2 < 1/2-η/4 at ht
  constructor <;> linarith

theorem primeBump_one (hη : 0 < η) (hη' : η < 1/2) {v : ℝ}
    (hv : v ∈ Set.Icc (η/2) (1-η/2)) : primeBump hη hη' v = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
  change -(1/2-η/2) ≤ v-1/2 ∧ v-1/2 ≤ 1/2-η/2
  constructor <;> linarith [hv.1,hv.2]

/-- The integral W in §2. The support of the first factor lies in the
integration interval, which stays away from zero. -/
noncomputable def productProfile (hη : 0 < η) (hη' : η < 1/2) (y : ℝ) :=
  ∫ v in Set.Icc (η/4) (1-η/4), primeBump hη hη' v * primeBump hη hη' (y/v) / v

theorem productProfile_lower (hη : 0 < η) (hη' : η < 1/2) {y : ℝ}
    (hy : y ∈ Set.Icc (η^2) ((1-η)^2)) :
    η/2 ≤ productProfile hη hη' y := by
  let w := primeBump hη hη'
  let r := Real.sqrt y
  let J := Set.Icc r (r+η/2)
  let K := Set.Icc (η/4) (1-η/4)
  let f (v : ℝ) := w v * w (y/v) / v
  have hy0 := (sq_nonneg η).trans hy.1
  have hr : r^2 = y := Real.sq_sqrt hy0
  have hr₁ : η ≤ r := (Real.le_sqrt hη.le hy0).mpr hy.1
  have hr₂ : r ≤ 1-η := Real.sqrt_le_iff.mpr ⟨by linarith,hy.2⟩
  have hsub : J ⊆ K := Set.Icc_subset_Icc (by linarith) (by linarith)
  have hv : ∀ v ∈ K, 0 < v := fun v h => lt_of_lt_of_le (by positivity) h.1
  have hi : IntegrableOn f K := by
    have hc : ContinuousOn f K :=
      (w.continuous.continuousOn.mul
        (w.continuous.comp_continuousOn (continuousOn_const.div continuousOn_id
          (fun v h => (hv v h).ne')))).div continuousOn_id (fun v h => (hv v h).ne')
    exact hc.integrableOn_Icc
  have hpos : 0 ≤ᶠ[ae (volume.restrict K)] f := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a := η/4) (b := 1-η/4))] with v h
    exact div_nonneg (mul_nonneg w.nonneg w.nonneg) (hv v h).le
  calc
    _ = ∫ _ in J, (1:ℝ) := by
      rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul,mul_one,add_sub_cancel_left,
        max_eq_left (by positivity)]
    _ ≤ ∫ v in J, f v := by
      apply setIntegral_mono_on (continuousOn_const.integrableOn_Icc)
        (hi.mono_set hsub) measurableSet_Icc
      intro v h
      obtain ⟨h₁,h₂⟩ : r ≤ v ∧ v ≤ r+η/2 := h
      have hv0 := hv v (hsub ⟨h₁,h₂⟩)
      have ha : w v = 1 := primeBump_one hη hη' ⟨by linarith,by linarith⟩
      have hb : w (y/v) = 1 := by
        apply primeBump_one
        constructor
        · rw [le_div_iff₀ hv0,← hr]
          nlinarith [mul_le_mul_of_nonneg_left h₂ hη.le,
            mul_le_mul_of_nonneg_right hr₁ hη.le]
        · rw [div_le_iff₀ hv0,← hr,sq]
          exact mul_le_mul (by linarith : r ≤ 1-η/2) h₁ (by linarith) (by linarith)
      rw [show f v = w v * w (y/v) / v from rfl,ha,hb,one_mul,one_le_div hv0]
      linarith
    _ ≤ _ := setIntegral_mono_set hi hpos (Eventually.of_forall hsub)

end Multisets
