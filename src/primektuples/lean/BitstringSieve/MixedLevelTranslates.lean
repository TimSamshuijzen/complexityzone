import BitstringSieve.MixedQuarticFibres

/-!
See LEVEL_TRANSLATES.md. Finite parts of the ambiguity and averaging
arguments. The exponential sum estimates are outside Lean.
-/
open Finset
open scoped RealInnerProductSpace
namespace BitstringSieve.Mixed.LevelTranslates

/-- Unequal reciprocal frequencies after a linear modulation. -/
theorem inverse_shift {F : Type*} [Field F] (a b x y h s : F)
    (hx : x ≠ 0) (hy : y ≠ 0) (hs : s ≠ 0)
    (he : h*a/x - h*b/y = s) :
    x*y = h/s*(a*y-b*x) := by
  field_simp at he ⊢
  linear_combination -he

/-- The nonzero right hand side is factored over the integers. -/
theorem lift_product (q x y a b r m : ℤ)
    (he : q*x*y-r*(a*y-b*x) = m) :
    (q*x-r*a)*(q*y+r*b) = q*m-r^2*a*b := by linear_combination q*he

/-- The frequency blocks have lengths L, M and weight caps x, y. -/
theorem block_cap (L M x y a b J : ℝ)
    (hl : 0 ≤ L) (hm : 0 ≤ M) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (ax : a*x ≤ 1) (by' : b*y ≤ 1) (lx : L*x ≤ J) (my : M*y ≤ J) :
    x^2*y^2*L*M*(a*M+b*L) ≤ 2*J^3 := by
  have he : a*x*(M*y) + b*y*(L*x) ≤ 2*J := by
    have hu := mul_le_mul ax my (by positivity) zero_le_one
    have hv := mul_le_mul by' lx (by positivity) zero_le_one
    linarith
  calc
    _ = (L*x*(M*y))*(a*x*(M*y) + b*y*(L*x)) := by ring
    _ ≤ J*J*(2*J) := mul_le_mul (mul_le_mul lx my (by positivity) hJ) he
      (by positivity) (by positivity)
    _ = _ := by ring

/-- Lifting equal frequencies in a short box. -/
theorem equal_frequencies (a b x y p : ℤ)
    (hd : p ∣ b*x-a*y) (hlt : |b*x-a*y| < p) : b*x = a*y := by
  by_contra h
  have hp := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr h))
    ((dvd_abs _ _).mpr hd)
  omega

/-- Translation of a quadratic phase has a nonzero linear term
when the quadratic coefficient and the shift are both nonzero. -/
theorem phase_shift {F : Type*} [Field F] (a b t r : F)
    (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (ht : t ≠ 0) :
    a*(r+t)^2+b*(r+t)-(a*r^2+b*r) = 2*a*t*r + (a*t^2+b*t) ∧
    2*a*t ≠ 0 := by
  exact ⟨by ring, mul_ne_zero (mul_ne_zero h2 ha) ht⟩

/-- All translated copies have norm at most one. A common upper bound
on their off-diagonal inner products controls the full sum. -/
theorem gram {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Finset ι) (v : ι → E) (ρ : ℝ) (hr : 0 ≤ ρ)
    (hd : ∀ i ∈ I, ‖v i‖ ≤ 1)
    (ho : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪v i, v j⟫ ≤ ρ) :
    ‖∑ i ∈ I, v i‖^2 ≤ (I.card : ℝ) + I.card^2*ρ := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  calc
    _ ≤ ∑ i ∈ I, (1+(I.card : ℝ)*ρ) := by
      refine sum_le_sum fun i hi => ?_
      rw [inner_sum]
      calc
        _ ≤ ∑ j ∈ I, ((if i = j then (1:ℝ) else 0)+ρ) := by
          refine sum_le_sum fun j hj => ?_
          split
          · next he =>
              subst j
              rw [real_inner_self_eq_norm_sq]
              nlinarith [hd i hi, norm_nonneg (v i)]
          · next he => simpa only [zero_add] using ho i hi j hj he
        _ = _ := by rw [sum_add_distrib, sum_ite_eq, if_pos hi, sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      ring

/-- Cauchy with arbitrary signs on the translated weights. -/
theorem test_sum {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Finset ι) (v : ι → E) (u : E) (ρ : ℝ) (hr : 0 ≤ ρ)
    (hd : ∀ i ∈ I, ‖v i‖ ≤ 1)
    (ho : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪v i, v j⟫ ≤ ρ) :
    (∑ i ∈ I, ⟪u, v i⟫)^2 ≤ ‖u‖^2*((I.card : ℝ)+I.card^2*ρ) := by
  rw [← inner_sum]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u (∑ i ∈ I, v i)) 2
  rw [sq_abs, mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (gram I v ρ hr hd ho) (sq_nonneg _))

/-- The identity used for two successive block lengths. -/
theorem doubling {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v w z : E) (ht : ⟪u, w⟫ = ⟪z, v⟫) :
    ⟪u, v⟫ - ⟪u, (2:ℝ)⁻¹ • (v+w)⟫ = ⟪u-z, v⟫/2 := by
  rw [real_inner_smul_right, inner_add_right, inner_sub_left, ht]
  ring

/-- Cost of the two ends of a block. -/
theorem edge_cost {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ‖x-y‖^2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

/-- Sum the errors at dyadic scales with r equal to sqrt 2. -/
theorem telescope (x : ℕ → ℝ) (u v r : ℝ) (hv : 0 ≤ v) (hr : 4/3 ≤ r)
    (hd : ∀ i, |x i-x (i+1)| ≤ u+v*r^i) (n : ℕ) :
    |x 0-x n| ≤ n*u+3*v*r^n := by
  induction n with
  | zero =>
    simp
    linarith
  | succ n ih =>
    have h := abs_sub_le (x 0) (x n) (x (n+1))
    rw [pow_succ, Nat.cast_succ]
    have hn : 0 ≤ r := by linarith
    linarith [hd n, mul_le_mul_of_nonneg_left hr (show 0 ≤ v*r^n by positivity)]

/-- Removing the blockwise constant component preserves the covariance
of the two residuals up to the covariance of the two projections. -/
theorem split_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v a b : E) (hu : ⟪u-a,b⟫ = 0) (hv : ⟪a,v-b⟫ = 0) :
    ⟪u,v⟫ = ⟪u-a,v-b⟫ + ⟪a,b⟫ := by
  rw [inner_sub_left] at hu
  rw [inner_sub_right] at hv
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hv]
  linarith

/-- Bound fourth powers on a set by a pointwise square bound and the energy. -/
theorem fourth_sum {ι : Type*} (I : Finset ι) (x : ι → ℝ) (b : ℝ)
    (hx : ∀ i ∈ I, x i^2 ≤ b) :
    (∑ i ∈ I, x i^4) ≤ b*∑ i ∈ I, x i^2 := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  exact le_trans (le_of_eq (show x i^4 = x i^2*x i^2 by ring))
    (mul_le_mul_of_nonneg_right (hx i hi) (sq_nonneg _))

/-- The diagonal energy and off-diagonal supremum give a bound for
the full fourth moment of the ambiguity function. -/
theorem ambiguity_budget {ι : Type*} (I : Finset ι) (x : ι → ℝ)
    (diag : ι → Prop) [DecidablePred diag] (s d t : ℝ)
    (hd : ∀ i ∈ I, diag i → x i^2 ≤ 1) (hs : 0 ≤ s)
    (ho : ∀ i ∈ I, ¬ diag i → x i^2 ≤ s)
    (he : (∑ i ∈ I with diag i, x i^2) ≤ d)
    (ht : (∑ i ∈ I, x i^2) ≤ t) :
    (∑ i ∈ I, x i^4) ≤ d+s*t := by
  have hh := fourth_sum (I.filter diag) x 1 fun i hi =>
    hd i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have hl := fourth_sum (I.filter (fun i => ¬ diag i)) x s fun i hi =>
    ho i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have hu : (∑ i ∈ I with ¬ diag i, x i^2) ≤ t :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => sq_nonneg (x i))) ht
  rw [← sum_filter_add_sum_filter_not I diag]
  rw [one_mul] at hh
  exact add_le_add (hh.trans he) (hl.trans (mul_le_mul_of_nonneg_left hu hs))

end BitstringSieve.Mixed.LevelTranslates
