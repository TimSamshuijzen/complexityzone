import Multisets.SievedTests
import Multisets.RealTests
import Multisets.LocalTests

/-!
# The unresolved range of RemainingTests

Normalize the signed real coefficients by their ℓ¹ norm. The upper
threshold can be chosen arbitrarily small relative to log⁵ x. The
lower threshold depends also on the integral cost of the test. Only
tests whose translates cover many frequencies remain.
-/

open Filter Topology Finset AddCircle MeasureTheory
open scoped ComplexConjugate Classical

namespace Multisets.PrimeFourier

variable {S : Finset ℕ} {η x ε : ℝ}

private theorem poly_scale (z : ℂ) (c : S → ℂ) :
    poly S (fun i => z * c i) = z • poly S c := by
  simp only [poly,Finset.smul_sum,mul_smul]

private theorem energy_scale (A : Signal) (z : ℂ) (c : S → ℂ) :
    ‖asL2 (star A * poly S (fun i => z * c i))‖ =
      ‖z‖ * ‖asL2 (star A * poly S c)‖ := by
  rw [poly_scale,mul_smul_comm,map_smul,norm_smul]

private theorem cost_scale (A B : Signal) (z : ℂ) (c : S → ℂ) :
    minorCost A (B * star (poly S (fun i => z * c i))) =
      ‖z‖ * minorCost A (B * star (poly S c)) := by
  rw [poly_scale,minorCost,minorCost,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ha : A t = 0
  · simp [ha]
  simp only [ha,if_false,ContinuousMap.mul_apply,ContinuousMap.star_apply,
    ContinuousMap.smul_apply,smul_eq_mul,norm_mul,norm_star]
  ring

private theorem scale_test (hη : 0 < η) (hη' : η < 1/2) (c : roughInterior x η → ℂ)
    {z : ℂ} (hz : z ≠ 0) (ht : PrimeTest hη hη' x (1/2) (fun i => z * c i)) :
    PrimeTest hη hη' x (1/2) c := by
  simp only [PrimeTest,cost_scale,energy_scale,map_mul,mul_assoc,← mul_sum,
    norm_mul,Complex.norm_conj] at ht
  simp only [PrimeTest]
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.mpr hz)
  convert ht using 1
  ring

/-- Only signed real tests of unit ℓ¹ norm in this range are needed.
The statement quantifies over every sufficiently large x for each η. -/
def MiddleTests (ε : ℝ) : Prop :=
  ∀ (η : ℝ) (hη : 0 < η) (hη' : η < 1/2), ∀ᶠ x in atTop,
    ∀ u : roughInterior x η → ℝ, (∑ i, |u i|) = 1 →
      let P := poly (roughInterior x η) (fun i => ↑(u i))
      let E := ‖asL2 (star (shifts x η) * P)‖
      let J := minorCost (shifts x η) (products (primeBump hη hη') x * star P)
      x^2 < 9 * Real.log x ^ 10 * (touched x η (indices (fun i : roughInterior x η =>
        (u i:ℂ)))).card →
      J + Real.log x / 4 < 4 * Real.log x ^ 5 * E →
      E < ε * Real.log x ^ 5 → PrimeTest hη hη' x (1/2) (fun i => ↑(u i))

private theorem all_of_middle (hε : 0 < ε) (h : MiddleTests ε) (hη : 0 < η)
    (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ∀ c, PrimeTest hη hη' x (1/2) c := by
  filter_upwards [h η hη hη',primeTest_mixed hη hη',primeTest_sieved hη hη' hε,
    primeTest_local hη hη',eventually_gt_atTop 1] with x ht hm hs hloc hx
  have hn : ∀ u : roughInterior x η → ℝ, (∑ i, |u i|) = 1 →
      PrimeTest hη hη' x (1/2) (fun i => ↑(u i)) := by
    intro u hu
    let c : roughInterior x η → ℂ := fun i => ↑(u i)
    have hw : (∑ i, ‖c i‖) = 1 := by simpa only [c,Complex.norm_real,Real.norm_eq_abs] using hu
    specialize hm c
    specialize hs c
    dsimp only at hm
    rw [hw,mul_one] at hm hs
    by_cases htest : PrimeTest hη hη' x (1/2) c
    · exact htest
    exact ht u hu (lt_of_not_ge (mt (hloc c) htest))
      (lt_of_not_ge (mt hm htest)) (lt_of_not_ge (mt hs htest))
  apply primeTest_of_real hη hη' hx (by norm_num)
  intro u
  let W := ∑ i, |u i|
  have hW : 0 ≤ W := sum_nonneg fun _ _ => abs_nonneg _
  rcases hW.eq_or_lt with he | hp
  · have hu : ∀ i, u i = 0 := by
      intro i
      apply abs_eq_zero.mp
      exact le_antisymm ((single_le_sum (f := fun j => |u j|)
        (fun _ _ => abs_nonneg _) (mem_univ i)).trans he.ge) (abs_nonneg _)
    apply hs
    simp [hu]
  have hw : (∑ i, |W⁻¹ * u i|) = 1 := by
    simp only [abs_mul,abs_of_pos (inv_pos.mpr hp),← mul_sum]
    exact inv_mul_cancel₀ hp.ne'
  apply scale_test hη hη' _ (z := ↑(W⁻¹)) (by exact_mod_cast (inv_pos.mpr hp).ne')
  simpa only [Complex.ofReal_mul] using hn (fun i => W⁻¹ * u i) hw

/-- This is an equivalence with the original statement, for every
fixed positive ε. Neither direction assumes any estimate on arcs. -/
theorem remainingTests_iff_middle (hε : 0 < ε) : RemainingTests ↔ MiddleTests ε := by
  constructor
  · intro h η hη hη'
    filter_upwards [h η hη hη',primeTest_sieved hη hη' (by norm_num : (0:ℝ) < 5)]
      with x ht hs
    intro u _ _ _ _ _ _ _
    exact (lt_or_ge _ _).elim (ht (fun i => ↑(u i))) (hs (fun i => ↑(u i)))
  · intro h η hη hη'
    filter_upwards [all_of_middle hε h hη hη'] with x hx
    exact fun c _ => hx c

theorem rates_of_middle (hε : 0 < ε) (h : MiddleTests ε) :
    QuarterRate missTwoFraction ∧ QuarterRate missBothFraction ∧
      QuarterRate conditionalMissFraction :=
  rates_of_remaining ((remainingTests_iff_middle hε).mpr h)

end Multisets.PrimeFourier
