import BitstringSieve.MixedLevelTranslates

/-!
Finite steps of QUARTIC_MONODROMY.md. The geometric inputs, including
the trace formula and the monodromy computation, are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.QuarticMonodromy

/-- A collision by reversing three signs lies over the remaining corner. -/
theorem triple_flip {F : Type*} [Field F] (a b c d : F) (h2 : (2 : F) ≠ 0)
    (h : a+b+c+d = a-b-c-d) : (a+b+c+d)^2 = a^2 := by
  have he : a+b+c+d = a := by
    apply mul_left_cancel₀ h2
    linear_combination h
  rw [he]

/-- Two distinct values supplied by the same pair of roots use both signs. -/
theorem both_signs {F : Type*} [Field F] (x y c d : F) (hd : c ≠ d)
    (hc : c = (x+y)^2 ∨ c = (x-y)^2)
    (he : d = (x+y)^2 ∨ d = (x-y)^2) :
    c+d = 2*(x^2+y^2) := by
  rcases hc with h | h <;> rcases he with k | k
  · exact (hd (h.trans k.symm)).elim
  · rw [h, k]; ring
  · rw [h, k]; ring
  · exact (hd (h.trans k.symm)).elim

/-- If every sign class had a partner, the pair sums for two
different choices of roots would contradict distinctness. -/
theorem all_double_impossible {F : Type*} [Field F] (a b c d : F)
    (h3 : (3 : F) ≠ 0) (hd : b ≠ c)
    (hs : c+d = 2*(a+b)) (ht : b+d = 2*(a+c)) : False := by
  apply hd
  apply mul_left_cancel₀ h3
  linear_combination -hs + ht

/-- The nonpositive weights of the twisted product, including the two
scalar corrections in the transform. Here x is the reciprocal field size. -/
theorem low_weights (x a : ℚ) :
    -(2+3*x+x^2)+x^2-(a-3)*x = -(2+a*x) := by ring

/-- The untwisted mass determines the contribution at infinity. -/
theorem infinity_trace (x a z : ℚ) (h : -(2+a*x)-z = -5-x-a*x) :
    z = 3+x := by linarith

/-- Finite Fourier uncertainty in the form needed after Parseval.
The pointwise bound on a Fourier coefficient comes from Cauchy. -/
theorem sparse_transform {ι : Type*} (I : Finset ι) (f : ι → ℝ)
    (q n E : ℝ) (he : 0 ≤ E) (hq : I.card*n < q)
    (hf : ∀ i ∈ I, f i^2 ≤ n*E) (hp : ∑ i ∈ I, f i^2 = q*E) : E = 0 := by
  by_contra hn
  have h := sum_le_sum hf
  rw [hp, sum_const, nsmul_eq_mul, ← mul_assoc] at h
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right hq (lt_of_le_of_ne he (Ne.symm hn)))

/-- Once the invariant dimensions are known there is no Swan conductor left. -/
theorem swan_budget (s m n : ℕ) (hn : m+2*n = 8)
    (he : (6-4)+(6-4)+m+2*n+s = 2*6) : s = 0 := by omega

/-- Invariant lines of weights 0, -1, -2 correspond respectively to
blocks of sizes 1, 2, 3. Count the dimensions left for other eigenvalues. -/
theorem exhausted (a b c t : ℕ) (h : a+2*b+3*c+t = 6)
    (hw : (a = 2 ∧ b = 2 ∧ c = 0) ∨ (a = 3 ∧ b = 0 ∧ c = 1)) :
    t = 0 := by omega

/-- Expand the fourth power before taking complete averages. -/
theorem difference_fourth (x y : ℝ) :
    (x-y)^4 = x^4+y^4+6*x^2*y^2-4*(x^3*y+x*y^3) := by ring

/-- The matrix of a block covariance. -/
noncomputable def kernel {ι : Type*} [DecidableEq ι] (H : ℝ) (i j : ι) : ℝ :=
  (if i = j then 1/H else 0) - 1/H^2

theorem block_covariance {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (x y : ι → ℝ) (H : ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, kernel H i j*x i*y j) =
      (∑ i ∈ I, x i*y i)/H - (∑ i ∈ I, x i)/H*((∑ j ∈ I, y j)/H) := by
  calc
    _ = ∑ i ∈ I, (x i*y i/H - x i*(∑ j ∈ I, y j)/H^2) := by
      refine sum_congr rfl fun i hi => ?_
      simp only [kernel, sub_mul, sum_sub_distrib, ite_mul, zero_mul,
        sum_ite_eq, if_pos hi, ← mul_sum]
      ring
    _ = _ := by
      rw [sum_sub_distrib, ← sum_div, ← sum_div, ← sum_mul]
      ring

/-- Squared Frobenius norm giving the leading second moment. -/
theorem kernel_energy {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (H : ℝ) (hc : (I.card : ℝ) = H) (hp : 0 < H) :
    (∑ i ∈ I, ∑ j ∈ I, kernel H i j ^ 2) = (H-1)/H^2 := by
  have ht (i j : ι) : kernel H i j ^ 2 =
      (if i = j then 1/H^2-2/H^3 else 0) + 1/H^4 := by
    unfold kernel
    split <;> ring
  calc
    _ = ∑ _i ∈ I, (1/H^2-2/H^3+H*(1/H^4)) := by
      refine sum_congr rfl fun i hi => ?_
      simp only [ht, sum_add_distrib, sum_ite_eq, if_pos hi, sum_const, nsmul_eq_mul, hc]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, hc]
      field_simp
      ring

/-- Cost of summing a uniform error over the block. -/
theorem kernel_mass {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (H : ℝ) (hc : (I.card : ℝ) = H) (hp : 0 < H) :
    (∑ i ∈ I, ∑ j ∈ I, |kernel H i j|) ≤ 2 := by
  calc
    _ ≤ ∑ _i ∈ I, (1/H + H*(1/H^2)) := by
      refine sum_le_sum fun i hi => ?_
      calc
        _ ≤ ∑ j ∈ I, ((if i = j then 1/H else 0) + 1/H^2) := by
          refine sum_le_sum fun j _ => ?_
          unfold kernel
          apply (abs_sub _ _).trans
          rw [abs_of_nonneg (by split <;> positivity), abs_of_nonneg (by positivity)]
        _ = _ := by
          rw [sum_add_distrib, sum_ite_eq, if_pos hi, sum_const, nsmul_eq_mul, hc]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, hc]
      field_simp
      ring

/-- Pass a uniform estimate on pairs of matrix entries to the quadratic form. -/
theorem covariance_error {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (w : ι → ℝ) (M : ι → ι → ℝ) (ε : ℝ)
    (he : ∀ i ∈ I, ∀ j ∈ I, |M i j - (if i = j then 1 else 0)| ≤ ε) :
    |(∑ i ∈ I, ∑ j ∈ I, w i*w j*M i j) - ∑ i ∈ I, w i^2| ≤
      (∑ i ∈ I, |w i|)^2 * ε := by
  have diag : ∑ i ∈ I, w i^2 =
      ∑ i ∈ I, ∑ j ∈ I, w i*w j*(if i = j then 1 else 0) := by
    refine sum_congr rfl fun i hi => ?_
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, if_pos hi, sq]
  rw [diag, ← sum_sub_distrib, sq, sum_mul_sum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [← mul_sub, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (he i hi j hj) (by positivity)

end BitstringSieve.Mixed.QuarticMonodromy
