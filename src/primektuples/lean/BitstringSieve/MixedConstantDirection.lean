import BitstringSieve.MixedLargeDeterminants

/-!
See CONSTANT_DIRECTION.md. Finite reductions only. The estimates for
trace functions, stratification and asymptotic bounds are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.ConstantDirection

/-- Either private pair of slopes determines the two free scalars. -/
theorem recover_second {F : Type*} [Field F] (a b s t : F) (hb : b ≠ 0) :
    (a*s+b*t-a*s)/b = t := by
  field_simp

/-- The selected partner is a linear combination of the first two outputs. -/
theorem selected_partner {F : Type*} [Field F] (m n v : F)
    (h2 : (2 : F) ≠ 0) (h5 : (5 : F) ≠ 0) :
    v*(m+7*n) = 1/2*(v*(2*m)) + 7/5*(v*(5*n)) := by
  field_simp
  ring

/-- Shifting the two additive frequencies in the three-factor identity. -/
theorem three_phases {F : Type*} [Field F] (a b s t u h k : F) :
    (h-a*u)*s+(k-b*u)*t+u*(a*s+b*t) = h*s+k*t := by ring

/-- Dual expression for the complete second moment in the two shapes. -/
theorem shape_exchange {ι κ : Type*} (X : Finset ι) (D : Finset κ)
    (b : κ → ι → ℝ) :
    (∑ x ∈ X, ∑ y ∈ X, (∑ e ∈ D, b e x*b e y)^2) =
      ∑ e ∈ D, ∑ f ∈ D, (∑ x ∈ X, b e x*b f x)^2 :=
  SharedCells.covariance_duality X D (fun x e => b e x)

/-- A many-to-one parametrization of nonnegative weights. -/
theorem lift_sum {ι κ : Type*} [DecidableEq κ] (I : Finset ι) (D : Finset κ)
    (f : ι → κ) (w : κ → ℝ) (M : ℕ)
    (hf : ∀ i ∈ I, f i ∈ D) (hw : ∀ d ∈ D, 0 ≤ w d)
    (hm : ∀ d ∈ D, (I.filter fun i => f i = d).card ≤ M) :
    (∑ i ∈ I, w (f i)) ≤ M*∑ d ∈ D, w d := by
  calc
    _ = ∑ d ∈ D, ∑ i ∈ I, if f i = d then w d else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      simp [hf i hi]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm d hd) (hw d hd)

/-- Parseval for a real orthonormal change of basis, used with the same
basis at every dilation. -/
theorem orthogonal_sum {ι κ : Type*} [DecidableEq ι] (I : Finset ι) (D : Finset κ)
    (v : κ → ι → ℝ) (z : ι → ℝ)
    (hv : ∀ i ∈ I, ∀ j ∈ I, (∑ k ∈ D, v k i * v k j) = if i = j then 1 else 0) :
    (∑ k ∈ D, (∑ i ∈ I, v k i*z i)^2) = ∑ i ∈ I, z i^2 := by
  rw [GapCharacterMoment.gram_expansion I D (fun i k => v k i*z i)]
  refine sum_congr rfl fun i hi => ?_
  calc
    _ = ∑ j ∈ I, (if i = j then (1:ℝ) else 0)*(z i*z j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [← hv i hi j hj, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      ring
    _ = z i^2 := by simp [ite_mul, hi, sq]

/-- At the distinguished dilation the left and right projections coincide. -/
theorem modal_identity {ι κ : Type*} (I : Finset ι) (D : Finset κ)
    (A : ι → κ → ℝ) (w : ι → ℝ) (v : κ → ℝ) (s : ℝ)
    (hs : ∀ j ∈ D, ∑ i ∈ I, w i*A i j = s*v j) :
    (∑ i ∈ I, w i*(∑ j ∈ D, A i j))^2 = s^2*(∑ j ∈ D, v j)^2 := by
  simp_rw [mul_sum]
  rw [sum_comm, ← mul_pow, mul_sum]
  exact congrArg (fun x : ℝ => x^2) (sum_congr rfl hs)

/-- Each spectral term may use its own selection of harmonics. -/
theorem sparse_harmonics {ι κ : Type*} (I : Finset ι) (D : Finset κ)
    (J : ι → Finset κ) (z : ι → κ → ℂ) (M : ℕ)
    (hj : ∀ i ∈ I, J i ⊆ D) (hm : ∀ i ∈ I, (J i).card ≤ M) :
    (∑ i ∈ I, ‖∑ j ∈ J i, z i j‖^2) ≤
      M * ∑ i ∈ I, ∑ j ∈ D, ‖z i j‖^2 := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h := norm_sum_le (J i) (z i)
  calc
    _ ≤ (∑ j ∈ J i, ‖z i j‖)^2 := by gcongr
    _ ≤ ((J i).card : ℝ) * ∑ j ∈ J i, ‖z i j‖^2 := sq_sum_le_card_mul_sum_sq ..
    _ ≤ _ := by
      apply mul_le_mul (by exact_mod_cast hm i hi)
      · exact sum_le_sum_of_subset_of_nonneg (hj i hi) (fun _ _ _ => sq_nonneg _)
      · positivity
      · positivity

/-- Counting small eigenvalues, small squared overlaps, and modes that
do not rise far above their average under dilation. -/
theorem alignment_budget {ι : Type*} (I : Finset ι) (g a d : ι → ℝ)
    (L U R : ℝ) (hL : 0 ≤ L) (hU : 0 ≤ U) (hR : 0 ≤ R)
    (hg : ∀ i ∈ I, 0 ≤ g i) (ha : ∀ i ∈ I, 0 ≤ a i) (hd : ∀ i ∈ I, 0 ≤ d i)
    (h : ∀ i ∈ I, g i ≤ L ∨ a i ≤ U ∨ a i*g i ≤ R*d i) :
    (∑ i ∈ I, a i*g i) ≤ L*(∑ i ∈ I, a i) +
      U*(∑ i ∈ I, g i) + R*(∑ i ∈ I, d i) := by
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have h₁ := mul_nonneg hL (ha i hi)
  have h₂ := mul_nonneg hU (hg i hi)
  have h₃ := mul_nonneg hR (hd i hi)
  rcases h i hi with hl | hu | hr
  · linarith [mul_le_mul_of_nonneg_right hl (ha i hi)]
  · linarith [mul_le_mul_of_nonneg_right hu (hg i hi)]
  · linarith

theorem exponents :
    (8:ℚ) - 12 + 6 - 4 = -2 ∧
    (8:ℚ) - 12 + 8 - 1 - 4 = -1 ∧
    (4:ℚ) - 5 = -1 ∧
    (4:ℚ) - 3/2 - 5/2 = 0 := by norm_num

end BitstringSieve.Mixed.ConstantDirection
