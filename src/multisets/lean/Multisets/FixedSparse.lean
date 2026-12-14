import Multisets.FixedScalar
import Multisets.FixedOverlap
import Multisets.AnalyticResults

/-!
# An unconditional range of the fixed-arc bounds

The Hilbert-space term alone suffices when the shift energy is large
relative to the sum of the absolute coefficients. This gives simultaneous
exact interpolation on any sufficiently small set of separated indices.
The final reduction isolates the remaining tests on the full rough set.
-/

open Filter Topology Finset AddCircle
open scoped InnerProductSpace ComplexConjugate

namespace Multisets.PrimeFourier

variable {η x : ℝ} {S : Finset ℕ} {c : S → ℂ}

theorem minorCost_nonneg (A G : Signal) : 0 ≤ minorCost A G := by
  apply MeasureTheory.integral_nonneg
  intro t
  dsimp only [Pi.zero_apply]
  split
  · exact le_rfl
  · exact norm_nonneg _

/-- The size condition uses the actual coefficients, so a long tail of
tiny coefficients is permitted. -/
def Concentrated (x η : ℝ) (c : S → ℂ) : Prop :=
  400 * Real.log x ^ 9 * (∑ i, ‖c i‖)^2 ≤ η*x * ∑ i, ‖c i‖^2

theorem concentrated_of_card (hx : 1 < x)
    (hk : 400 * Real.log x ^ 9 * S.card ≤ η*x) (c : S → ℂ) :
    Concentrated x η c := by
  have hl := Real.log_pos hx
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : S => (1:ℝ)) (fun i => ‖c i‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_coe] at h
  unfold Concentrated
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (sum_nonneg fun _ _ => sq_nonneg _)

theorem large_energy_of_compatible (hx : 1 < x)
    (ha : η/16*x*Real.log x ≤ ‖asL2 (shifts x η)‖^2)
    (hh : Compatible x η c) (hk : Concentrated x η c) :
    5 * Real.log x^5 * (∑ i, ‖c i‖) ≤ ‖asL2 (star (shifts x η) * poly S c)‖ := by
  have hl := Real.log_pos hx
  apply le_of_sq_le_sq _ (norm_nonneg _)
  refine le_trans ?_ (compatible_energy (by linarith : 0 < x) hh)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (sum_nonneg fun _ _ => sq_nonneg _))
  calc
    _ = (400 * Real.log x ^ 9 * (∑ i, ‖c i‖)^2) * (Real.log x/16) := by ring
    _ ≤ (η*x * ∑ i, ‖c i‖^2) * (Real.log x/16) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by ring

/-- An unconditional test estimate for the actual count. The entire
error fits inside the L² budget, with zero pointwise tolerance. -/
theorem large_energy_test (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ∀ (S : Finset ℕ) (c : S → ℂ),
      5 * Real.log x^5 * (∑ i, ‖c i‖) ≤ ‖asL2 (star (shifts x η) * poly S c)‖ →
      ‖∑ i : S, conj (c i) * (coeff (shifts x η * products (primeBump hη hη') x) i.val -
        prediction hη hη' x i.val)‖ ≤
        x / Real.log x ^ 3 * ‖asL2 (star (shifts x η) * poly S c)‖ := by
  filter_upwards [discrepancy_uniform hη hη',eventually_gt_atTop 1] with x he hx
  intro S c hc
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ (∑ i, ‖c i‖) * (5*x * Real.log x^2) := by
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      rw [norm_mul,RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (he i.val) (norm_nonneg _)
    _ = x / Real.log x ^ 3 * (5 * Real.log x^5 * (∑ i, ‖c i‖)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

/-- The three bounds simultaneously on separated sets of at most
ηx / (400 log⁹ x) frequencies. The coefficient equation is exact and
the set may be chosen after x. -/
theorem fixedArcBounds_separated (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ∀ S : Finset ℕ, Separated x η S →
      400 * Real.log x ^ 9 * S.card ≤ η*x → ∃ χ V : Signal,
        ‖shifts x η - χ * shifts x η‖ ≤ x / Real.log x ^ 4 ∧
        ‖asL2 (χ * products (primeBump hη hη') x - V)‖^2 ≤ x^2 / Real.log x ^ 6 ∧
        ∀ m ∈ S, coeff (shifts x η * V) m = prediction hη hη' x m := by
  filter_upwards [large_energy_test hη hη',shifts_energy_lower hη hη',
    eventually_gt_atTop 1] with x he ha hx
  intro S hs hk
  let A := shifts x η
  let B := products (primeBump hη hη') x
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hd : DiscrepancyBound A B S (prediction hη hη' x) (x / Real.log x ^ 3) 0 := by
    intro c
    rw [zero_mul,add_zero]
    exact he S c (large_energy_of_compatible hx ha (hs.compatible c)
      (concentrated_of_card hx hk c))
  obtain ⟨d,hb,hm⟩ := model_of_discrepancy (by positivity) le_rfl hd
  refine ⟨1,B - star A * poly S d,?_,?_,?_⟩
  · rw [one_mul,sub_self,norm_zero]; positivity
  · rw [one_mul,show products (primeBump hη hη') x = B from rfl,sub_sub_cancel]
    simpa only [div_pow,← pow_mul] using pow_le_pow_left₀ (norm_nonneg _) hb 2
  · intro m h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (hm m h))

/-- The arithmetic inequality is unconditional throughout this range.
The test can have any sign or phase if the corresponding translates
are disjoint. Nonnegative coefficients need no separation. -/
theorem primeTest_concentrated (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ∀ c : roughInterior x η → ℂ,
      Compatible x η c → Concentrated x η c → PrimeTest hη hη' x 0 c := by
  filter_upwards [large_energy_test hη hη',shifts_energy_lower hη hη',
    eventually_gt_atTop 1] with x he ha hx
  intro c hh hk
  rw [primeTest_iff]
  unfold ScalarBound
  rw [zero_mul,zero_mul,add_zero]
  refine (he _ c (large_energy_of_compatible hx ha hh hk)).trans (le_add_of_nonneg_left ?_)
  have hx0 : 0 < x := by linarith
  apply mul_nonneg (by positivity)
  exact minorCost_nonneg _ _

/-- Any unresolved test must have small energy relative to its ℓ¹ norm. -/
def RemainingTests : Prop :=
  ∀ (η : ℝ) (hη : 0 < η) (hη' : η < 1/2), ∀ᶠ x in atTop,
    ∀ c : roughInterior x η → ℂ,
      ‖asL2 (star (shifts x η) * poly (roughInterior x η) c)‖ <
        5 * Real.log x^5 * (∑ i, ‖c i‖) → PrimeTest hη hη' x (1/2) c

theorem fixedArcBounds_of_remaining (h : RemainingTests) : FixedArcBounds := by
  apply fixedArcBounds_of_primeTest (b := 1/2) (by norm_num) (by norm_num)
  intro η hη hη'
  filter_upwards [h η hη hη',large_energy_test hη hη',eventually_gt_atTop 1]
    with x ht he hx
  intro c
  rcases lt_or_ge ‖asL2 (star (shifts x η) * poly (roughInterior x η) c)‖
      (5 * Real.log x^5 * (∑ i, ‖c i‖)) with hc | hc
  · exact ht c hc
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  rw [primeTest_iff]
  unfold ScalarBound
  refine (he _ c hc).trans ((le_add_of_nonneg_left ?_).trans (le_add_of_nonneg_right ?_))
  · apply mul_nonneg (by positivity)
    exact minorCost_nonneg _ _
  · positivity

theorem rates_of_remaining (h : RemainingTests) :
    QuarterRate missTwoFraction ∧ QuarterRate missBothFraction ∧
      QuarterRate conditionalMissFraction :=
  rates_of_fixed_arcs (fixedArcBounds_of_remaining h)

end Multisets.PrimeFourier
