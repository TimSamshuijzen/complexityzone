import Multisets.ModelLocalization
import Multisets.ModelAccuracy
import Multisets.MiddleTests

/-!
# From prime estimates on rational arcs to MiddleTests

These bounds use the original sums of primes and the explicit
squarefree expansion. No test coefficients or optimized models
occur in the arithmetic hypotheses.
-/

open Filter Topology Finset AddCircle MeasureTheory
open scoped Classical

namespace Multisets.PrimeFourier

variable {x η : ℝ} {Q : ℕ}

def majorSet (x : ℝ) (Q : ℕ) : Set (AddCircle (1:ℝ)) :=
  {t | ∃ d ∈ Icc 1 Q, x / Q * ‖difference d t‖ < 2}

theorem majorSet_open (x : ℝ) (Q : ℕ) : IsOpen (majorSet x Q) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro t ⟨d,hd,ht⟩
  refine ⟨{s | x / Q * ‖difference d s‖ < 2},fun s hs => ⟨d,hd,hs⟩,?_,ht⟩
  exact isOpen_lt (continuous_const.mul (map_continuous _).norm) continuous_const

theorem majorSet_energy (x : ℝ) (Q : ℕ) (F : Signal) :
    ‖asL2 ((1 - minorMask x Q) * F)‖^2 ≤
      ∫ t in majorSet x Q, ‖F t‖^2 ∂haarAddCircle := by
  have hm := (majorSet_open x Q).measurableSet
  rw [l2_integral,← integral_indicator hm]
  apply integral_mono
  · exact ((map_continuous _).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (((map_continuous F).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hm
  intro t
  dsimp only
  rw [ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,norm_mul]
  by_cases ht : t ∈ majorSet x Q
  · rw [Set.indicator_of_mem ht]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (minorMask_compl _ _ _)) 2
  have he : minorMask x Q t = 1 :=
    minorMask_one fun d hd => le_of_not_gt fun h => ht ⟨d,hd,h⟩
  simp [he,Set.indicator,ht]

/-- A pointwise minor-arc bound for the sum over a. -/
def ShiftMinor (x η : ℝ) (Q : ℕ) : Prop :=
  ∀ t : AddCircle (1:ℝ), (∀ d ∈ Icc 1 Q, 1 < x / Q * ‖difference d t‖) →
    ‖shifts x η t‖ ≤ x / Real.log x ^ 4

/-- A local mean square for the product of two primes. -/
def ProductMajor (hη : 0 < η) (hη' : η < 1/2) (x : ℝ) (Q : ℕ) : Prop :=
  (∫ t in majorSet x Q,
    ‖products (primeBump hη hη') x t -
      ramanujanModel x Q (productProfile hη hη') t‖^2 ∂haarAddCircle) ≤
    (x / Real.log x ^ 3 / 2)^2

theorem shift_mask_bound (hx : 0 < x) (h : ShiftMinor x η Q) :
    ‖shifts x η - (1 - minorMask x Q) * shifts x η‖ ≤ x / Real.log x ^ 4 := by
  rw [sub_mul,one_mul,sub_sub_cancel]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  rw [ContinuousMap.mul_apply,norm_mul]
  by_cases ht : minorMask x Q t = 0
  · rw [ht,norm_zero,zero_mul]; positivity
  refine (mul_le_of_le_one_left (norm_nonneg _) (minorMask_norm _ _ _)).trans (h t ?_)
  intro d hd
  exact lt_of_not_ge fun hle => ht (minorMask_zero hd hle)

theorem product_mask_bound (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ∀ Q : ℕ, (Q:ℝ)^2 ≤ x → ProductMajor hη hη' x Q →
    ‖asL2 ((1 - minorMask x Q) * products (primeBump hη hη') x -
      ramanujanModel x Q (productProfile hη hη'))‖ ≤ x / Real.log x ^ 3 := by
  filter_upwards [leakage_small hη hη',eventually_gt_atTop 1] with x he hx
  intro Q hQ hm
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  let V := ramanujanModel x Q (productProfile hη hη')
  let B := products (primeBump hη hη') x
  have h : ‖asL2 ((1-minorMask x Q) * (B-V))‖ ≤ x / Real.log x ^ 3 / 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (majorSet_energy _ _ _).trans ?_
    simpa only [ProductMajor,ContinuousMap.sub_apply,B,V] using hm
  rw [show (1-minorMask x Q) * B - V =
    (1-minorMask x Q) * (B-V) - minorMask x Q * V by ring,map_sub]
  exact (norm_sub_le _ _).trans ((add_le_add h (he _ hQ)).trans (le_of_eq (by ring)))

/-- The arithmetic inputs suffice for every complex test at once,
including the entire middle range. -/
theorem primeTest_of_rational_arcs (hη : 0 < η) (hη' : η < 1/2) :
    ∀ᶠ x in atTop, ∀ Q : ℕ, Real.log x ^ 8 ≤ Q → (Q:ℝ)^2 ≤ x →
      IntervalUniform (η/4) (η/2) x Q (1 / (Q:ℝ)^3) →
      ShiftMinor x η Q → ProductMajor hη hη' x Q →
      ∀ c, PrimeTest hη hη' x (1/2) c := by
  filter_upwards [ramanujan_log hη hη',product_mask_bound hη hη',
    eventually_gt_atTop 0] with x hc hp hx
  intro Q hl hq hu hm hb c
  rw [primeTest_iff]
  exact scalar_necessary (shift_mask_bound hx hm)
    (discrepancy_of_model (hp Q hq hb) (hc Q hl hq hu)) c

/-- No condition on ε is needed, since the argument handles all tests. -/
theorem middleTests_of_rational_arcs
    (h : ∀ (η : ℝ) (hη : 0 < η) (hη' : η < 1/2), ∀ᶠ x in atTop,
      ∃ Q : ℕ, Real.log x ^ 8 ≤ Q ∧ (Q:ℝ)^2 ≤ x ∧
        IntervalUniform (η/4) (η/2) x Q (1 / (Q:ℝ)^3) ∧
        ShiftMinor x η Q ∧ ProductMajor hη hη' x Q) (ε : ℝ) :
    MiddleTests ε := by
  intro η hη hη'
  filter_upwards [h η hη hη',primeTest_of_rational_arcs hη hη'] with x hQ he
  obtain ⟨Q,hl,hq,hu,hm,hb⟩ := hQ
  intro u _ _ _ _ _ _ _
  exact he Q hl hq hu hm hb _

end Multisets.PrimeFourier
