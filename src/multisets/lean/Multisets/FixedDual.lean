import Multisets.FixedCutoff
import Multisets.CoefficientTest

/-!
# An exact dual criterion for the fixed major arcs

For a fixed cutoff, the question of finding V is a finite-dimensional
problem. Test the discrepancies against every polynomial P with the
allowed frequencies. The cost is R times the L² norm of conjugate(A) P,
plus T times the sum of the absolute values of its coefficients.
-/

open Filter Topology Finset AddCircle MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Multisets.PrimeFourier

variable {A B χ V : Signal} {R T x η : ℝ} {S : Finset ℕ} {D : ℕ → ℂ}

/-- Test polynomials supported on exactly the allowed set of indices,
with zero coefficients permitted. -/
noncomputable def poly (S : Finset ℕ) (c : S → ℂ) : Signal :=
  ∑ i : S, c i • fourier (i.val:ℤ)

private noncomputable def row (A : Signal) (m : ℕ) : Signal :=
  star A * fourier (m:ℤ)

private theorem row_apply (A F : Signal) (m : ℕ) :
    ⟪asL2 (row A m), asL2 F⟫_ℂ = coeff (A * F) m := by
  unfold coeff asL2
  rw [MeasureTheory.ContinuousMap.inner_toLp,MeasureTheory.ContinuousMap.inner_toLp]
  congr 1
  funext t
  simp only [row,ContinuousMap.mul_apply,ContinuousMap.star_apply,map_mul,
    Complex.star_def,starRingEnd_self_apply]
  ring

private theorem poly_row (A : Signal) (S : Finset ℕ) (c : S → ℂ) :
    star A * poly S c = ∑ i : S, c i • row A i.val := by
  simp only [poly,row,mul_sum,mul_smul_comm]

/-- Every variable here is fixed except for the finitely many test
coefficients. The two error budgets can be chosen independently. -/
def DiscrepancyBound (A F : Signal) (S : Finset ℕ) (D : ℕ → ℂ) (R T : ℝ) : Prop :=
  ∀ c : S → ℂ,
    ‖∑ i : S, conj (c i) * (coeff (A * F) i.val - D i.val)‖ ≤
      R * ‖asL2 (star A * poly S c)‖ + T * ∑ i : S, ‖c i‖

private theorem tests_iff (A F : Signal) (S : Finset ℕ) (D : ℕ → ℂ) (R T : ℝ) :
    DiscrepancyBound A F S D R T ↔
      CoefficientTest.Tests (fun i : S => asL2 (row A i.val))
        (fun i : S => coeff (A * F) i.val - D i.val) R T := by
  simp only [DiscrepancyBound,poly_row,map_sum,map_smul,CoefficientTest.Tests]

private theorem residual (A F G : Signal) (d : ℂ) (m : ℕ) :
    coeff (A*F) m - d - ⟪asL2 (row A m),asL2 G⟫_ℂ = coeff (A*(F-G)) m - d := by
  rw [row_apply,mul_sub,coeff,coeff,coeff,map_sub,inner_sub_right]
  ring

/-- Necessity, by testing the error in the original approximation. -/
theorem discrepancy_of_model {F : Signal} (hv : ‖asL2 (F-V)‖ ≤ R)
    (hm : ∀ m ∈ S, ‖coeff (A*V) m - D m‖ ≤ T) :
    DiscrepancyBound A F S D R T := by
  rw [tests_iff]
  apply CoefficientTest.necessary _ hv
  intro i
  rw [residual,sub_sub_cancel]
  exact hm i.val i.property

/-- Sufficiency, with the correction in a specified finite span.
In particular, the witness V is continuous. -/
theorem model_of_discrepancy {F : Signal} (hr : 0 ≤ R) (ht : 0 ≤ T)
    (h : DiscrepancyBound A F S D R T) :
    ∃ c : S → ℂ, ‖asL2 (star A * poly S c)‖ ≤ R ∧
      ∀ m ∈ S, ‖coeff (A * (F - star A * poly S c)) m - D m‖ ≤ T := by
  rw [tests_iff] at h
  obtain ⟨c,hc,he⟩ := CoefficientTest.sufficient hr ht h
  have heq : asL2 (star A * poly S c) = ∑ i : S, c i • asL2 (row A i.val) := by
    rw [poly_row,map_sum]
    simp only [map_smul]
  refine ⟨c,heq.symm ▸ hc,?_⟩
  intro m hm
  have h' := he ⟨m,hm⟩
  rw [← heq,residual] at h'
  exact h'

/-- The same error threshold occurs twice in the fixed problem.
This equivalence preserves both constants, including equality cases. -/
theorem model_iff_discrepancy (hx : 1 < x) (A F : Signal) (S : Finset ℕ) (D : ℕ → ℂ) :
    (∃ V : Signal, ‖asL2 (F-V)‖^2 ≤ x^2 / Real.log x ^ 6 ∧
      ∀ m ∈ S, ‖coeff (A * V) m - D m‖ ≤ x / Real.log x ^ 3) ↔
    DiscrepancyBound A F S D (x / Real.log x ^ 3) (x / Real.log x ^ 3) := by
  have hx0 : 0 < x := by linarith
  have hl := Real.log_pos hx
  have hr : 0 ≤ x / Real.log x ^ 3 := by positivity
  have he (G : Signal) : ‖asL2 G‖^2 ≤ x^2 / Real.log x ^ 6 ↔
      ‖asL2 G‖ ≤ x / Real.log x ^ 3 := by
    rw [show 6 = 3*2 by rfl, pow_mul, ← div_pow, sq_le_sq₀ (norm_nonneg _) hr]
  constructor
  · rintro ⟨V,hv,hm⟩
    exact discrepancy_of_model ((he _).mp hv) hm
  · intro h
    obtain ⟨c,hc,hm⟩ := model_of_discrepancy hr hr h
    exact ⟨F - star A * poly S c,(he _).mpr (by rwa [sub_sub_cancel]),hm⟩

noncomputable def prediction (hη : 0 < η) (hη' : η < 1/2) (x : ℝ) (m : ℕ) : ℂ :=
  ↑(x * mainTerm hη hη' (m / x^2))

/-- The discrepancy for a specified cutoff. No model function is
quantified over here. -/
def FixedTests (hη : 0 < η) (hη' : η < 1/2) (x : ℝ) (χ : Signal) : Prop :=
  DiscrepancyBound (shifts x η) (χ * products (primeBump hη hη') x)
    (roughInterior x η) (prediction hη hη' x) (x / Real.log x ^ 3) (x / Real.log x ^ 3)

theorem fixedArcBounds_iff :
    FixedArcBounds ↔ ∀ (η : ℝ) (hη : 0 < η) (hη' : η < 1/2),
      ∀ᶠ x : ℝ in atTop, ∃ χ : Signal,
        ‖shifts x η - χ * shifts x η‖ ≤ x / Real.log x ^ 4 ∧ FixedTests hη hη' x χ := by
  constructor
  · intro h η hη hη'
    filter_upwards [h η hη hη',eventually_gt_atTop 1] with x hex hx
    obtain ⟨χ,V,hχ,hv,hm⟩ := hex
    exact ⟨χ,hχ,(model_iff_discrepancy hx _ _ _ _).mp ⟨V,hv,hm⟩⟩
  · intro h η hη hη'
    filter_upwards [h η hη hη',eventually_gt_atTop 1] with x hex hx
    obtain ⟨χ,hχ,ht⟩ := hex
    obtain ⟨V,hv,hm⟩ := (model_iff_discrepancy hx _ _ _ _).mpr ht
    exact ⟨χ,V,hχ,hv,hm⟩

/-- A sufficient inequality for the explicit cutoff. This choice of
cutoff is an additional restriction on the witnesses of FixedArcBounds. -/
theorem fixedArcBounds_of_tests (h : ∀ (η : ℝ) (hη : 0 < η) (hη' : η < 1/2),
    ∀ᶠ x : ℝ in atTop, FixedTests hη hη' x (fixedCutoff x η)) : FixedArcBounds := by
  rw [fixedArcBounds_iff]
  intro η hη hη'
  filter_upwards [h η hη hη',eventually_gt_atTop 1] with x ht hx
  exact ⟨fixedCutoff x η,fixedCutoff_error hx η,ht⟩

set_option maxHeartbeats 650000 in
/-- It suffices to find a cutoff for each individual test, with slack
in the pointwise tolerance. The conclusion uses one common cutoff. -/
theorem simultaneous_cutoff {U t : ℝ} (hr : 0 ≤ R) (ht : 0 ≤ t) (hlt : t < T)
    (h : ∀ c : S → ℂ, ∃ W : Signal, ‖W*A‖ ≤ U ∧
      (∑ i : S, conj (c i) * (coeff (A*B) i.val - D i.val -
        coeff (W*A*B) i.val)).re ≤
        R * ‖asL2 (star A * poly S c)‖ + t * ∑ i : S, ‖c i‖) :
    ∃ χ : Signal, ‖A - χ * A‖ ≤ U ∧ DiscrepancyBound A (χ*B) S D R T := by
  let L : Signal →ₗ[ℂ] Signal :=
    { toFun := fun W => W*A
      map_add' := by intros; simp [add_mul]
      map_smul' := by intros; simp [smul_mul_assoc] }
  let M : Signal →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun W i => coeff (W*A*B) i.val
      map_add' := by intros; ext1 i; simp [add_mul,coeff,inner_add_right]
      map_smul' := by intros; ext1 i; simp [smul_mul_assoc,coeff,inner_smul_right] }
  let K := M '' (L ⁻¹' (Metric.closedBall 0 U))
  have hk : Convex ℝ K :=
    ((convex_closedBall _ _).linear_preimage L).linear_image (M.restrictScalars ℝ)
  let v (i : S) := asL2 (row A i.val)
  let e (i : S) := coeff (A*B) i.val - D i.val
  have he (c : S → ℂ) : ∃ d ∈ K,
      (∑ i, conj (c i) * (e i - d i)).re ≤ R * ‖∑ i, c i • v i‖ + t * ∑ i, ‖c i‖ := by
    obtain ⟨W,hw,hh⟩ := h c
    refine ⟨M W,⟨W,?_,rfl⟩,?_⟩
    · rw [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right]
      exact hw
    · simp only [poly_row,map_sum,map_smul] at hh
      exact hh
  obtain ⟨_,⟨W,hw,rfl⟩,hh⟩ := CoefficientTest.simultaneous hk hr ht hlt he
  refine ⟨1-W,?_,?_⟩
  · rw [show A - (1-W)*A = W*A by ring]
    rw [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right] at hw
    exact hw
  rw [tests_iff]
  have hid : (fun i : S => coeff (A*((1-W)*B)) i.val - D i.val) = e - M W := by
    funext i
    change _ = coeff (A*B) i.val - D i.val - coeff (W*A*B) i.val
    rw [show A*((1-W)*B) = A*B - W*A*B by ring, coeff,coeff,coeff,map_sub,inner_sub_right]
    ring
  rw [hid]
  exact hh

end Multisets.PrimeFourier
