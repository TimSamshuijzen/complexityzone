import Multisets.SmoothModel
import Multisets.FixedSparse

/-!
# Low-energy tests for the fixed prime interval

The sampled model represents the main term up to a bounded error.
Cauchy–Schwarz against the actual product sum then treats arbitrary
complex phases in the low-energy regime, even on the full rough set.
-/

open Filter Topology Finset
open scoped ComplexConjugate

namespace Multisets.PrimeFourier

variable {η x : ℝ}

private theorem product_norm_eventually (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ‖asL2 (products (primeBump hη hη') x)‖ ≤ 3*x*Real.log x := by
  filter_upwards [prime_card_bound,eventually_gt_atTop 1] with x hp hx
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hw (v) : |primeBump hη hη' v| ≤ 1 := by
    rw [abs_of_nonneg (primeBump hη hη').nonneg]
    exact (primeBump hη hη').le_one
  apply le_of_sq_le_sq _ (by positivity)
  refine (products_energy_sharp hx hw hp).trans ?_
  nlinarith [sq_nonneg (x*Real.log x)]

/-- A bound for the full discrepancy with absolute coefficient error
O_η(1). The coefficient of the L² term is larger than in PrimeTest. -/
theorem smooth_discrepancy (hη : 0 < η) (hη' : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop,
      DiscrepancyBound (shifts x η) (products (primeBump hη hη') x)
        (roughInterior x η) (prediction hη hη' x) (4*x*Real.log x) C := by
  obtain ⟨C,hC,h⟩ := smoothModel_estimates hη hη'
  refine ⟨C,hC,?_⟩
  filter_upwards [h,product_norm_eventually hη hη',eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop C)] with x he hp hx hl
  refine discrepancy_of_model ?_ he.2
  rw [map_sub]
  exact (norm_sub_le _ _).trans ((add_le_add hp he.1).trans
    (by nlinarith [mul_le_mul_of_nonneg_right hl hx.le]))

theorem small_constant_eventually (C : ℝ) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, C ≤ x / Real.log x ^ 3 / 4 := by
  filter_upwards [(logPower_limit 3 (by norm_num : (0:ℝ) < 1)).eventually_lt_const
    (by positivity : 0 < 1 / (4*C)),eventually_gt_atTop 1] with x he hx
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  rw [Real.rpow_one,div_lt_div_iff₀ hx0 (by positivity)] at he
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  linarith

/-- The integral cost can compensate for some energy even when the
coefficient tolerance alone would not suffice. -/
theorem primeTest_mixed (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ∀ c : roughInterior x η → ℂ,
      let P := poly (roughInterior x η) c
      4 * Real.log x ^ 5 * ‖asL2 (star (shifts x η) * P)‖ ≤
        minorCost (shifts x η) (products (primeBump hη hη') x * star P) +
          Real.log x / 4 * (∑ i, ‖c i‖) → PrimeTest hη hη' x (1/2) c := by
  obtain ⟨C,hC,h⟩ := smooth_discrepancy hη hη'
  filter_upwards [h,small_constant_eventually C hC,eventually_gt_atTop 1] with x he hc hx
  intro c P hl
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos hx
  let E := ‖asL2 (star (shifts x η) * P)‖
  let W := ∑ i, ‖c i‖
  let J := minorCost (shifts x η) (products (primeBump hη hη') x * star P)
  have hw : 0 ≤ W := sum_nonneg fun _ _ => norm_nonneg _
  have hb : 4*x*Real.log x * E ≤ x / Real.log x ^ 4 * J + x / Real.log x ^ 3 / 4 * W := by
    calc
      _ = x / Real.log x ^ 4 * (4 * Real.log x ^ 5 * E) := by field_simp; ring
      _ ≤ x / Real.log x ^ 4 * (J + Real.log x / 4 * W) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by field_simp; ring
  rw [primeTest_iff]
  unfold ScalarBound
  refine (he c).trans ((add_le_add hb (mul_le_mul_of_nonneg_right hc hw)).trans ?_)
  have hn : 0 ≤ x / Real.log x ^ 3 * E := mul_nonneg (by positivity) (norm_nonneg _)
  change _ ≤ x / Real.log x ^ 4 * J + x / Real.log x ^ 3 * E +
    (1/2 * (x / Real.log x ^ 3)) * W
  linarith

/-- This covers the opposite end of the range from large_energy_test.
No support, sign, spacing or compatibility condition is imposed. -/
theorem primeTest_low_energy (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ∀ c : roughInterior x η → ℂ,
      16 * Real.log x ^ 4 * ‖asL2 (star (shifts x η) * poly (roughInterior x η) c)‖ ≤
        ∑ i, ‖c i‖ → PrimeTest hη hη' x (1/2) c := by
  filter_upwards [primeTest_mixed hη hη',eventually_gt_atTop 1] with x he hx
  intro c hl
  apply he c
  refine le_trans ?_ (le_add_of_nonneg_left (minorCost_nonneg _ _))
  have h := mul_le_mul_of_nonneg_left hl (by have := Real.log_pos hx; positivity : 0 ≤ Real.log x/4)
  linarith

end Multisets.PrimeFourier
