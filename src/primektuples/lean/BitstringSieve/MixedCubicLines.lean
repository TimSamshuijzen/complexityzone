import BitstringSieve.MixedDenominatorTwists

/-!
Finite steps of CUBIC_LINES.md. The trace estimates, geometry of numbers
and asymptotic bounds are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.CubicLines

/-- The completed denominator gives a quadratic polynomial in t. -/
theorem quadratic_input {F : Type*} [Field F] (c d e a x y : F)
    (hd : d ≠ 0) (he : e ≠ 0) (ha : a ≠ 0) :
    let t := e/(a^2*d);
    -(c/((a^2*d)^2*e))*x + c/((a^2*d)*e^2)*y =
      c/e^3 * (t*y-t^2*x) := by
  dsimp only
  field_simp
  ring

/-- Proportional cell polynomials have a common second root. -/
theorem common_root {F : Type*} [Field F] (s t x y X Y : F)
    (hs : s ≠ 0) (hx : s*x = t*X) (hy : s*y = t*Y) :
    x*Y = y*X := by
  apply mul_left_cancel₀ hs
  rw [← mul_assoc, ← mul_assoc, hx, hy]
  ring

/-- A collision at two independent forms fixes a primitive direction. -/
theorem internal_direction {F : Type*} [Field F] (a b c d x y m n p q : F)
    (hd : a*d-b*c ≠ 0) (hx : x ≠ 0)
    (h : x*(a*m+b*n) = y*(c*m+d*n))
    (k : x*(a*p+b*q) = y*(c*p+d*q)) : m*q-n*p = 0 :=
  FixedTriangles.forced_direction a b c d x y m n p q hd hx h k

/-- The factor cost and the number of short lifts compensate. -/
theorem height_balance (N H : ℝ) (hh : 0 < H) (hn : H ≤ N) :
    H * (N/H+1) ≤ 2*N := by
  rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hh), mul_one]
  linarith

/-- Exchange the two shapes and the completed parameter. -/
theorem anchored_square {ι κ : Type*} (I : Finset ι) (D : Finset κ)
    (w : ι → κ → ℝ) :
    (∑ t ∈ D, (∑ i ∈ I, w i t)^2) =
      ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ D, w i t*w j t :=
  GapCharacterMoment.gram_expansion I D w

/-- Paying separately for the diagonal and the pairs with a singleton. -/
theorem anchored_cost {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (C : ι → ι → ℝ) (A B : ℝ) (hb : 0 ≤ B)
    (hr : ∀ i ∈ I, C i i ≤ A)
    (hc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → C i j ≤ B) :
    (∑ i ∈ I, ∑ j ∈ I, C i j) ≤ (I.card : ℝ) * (A+I.card*B) := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  calc
    _ ≤ ∑ j ∈ I, ((if j = i then A else 0)+B) := by
      refine sum_le_sum fun j hj => ?_
      by_cases h : j = i
      · subst j
        simpa using (hr i hi).trans (le_add_of_nonneg_right hb)
      · simpa [h] using hc i hi j hj (Ne.symm h)
    _ = _ := by simp [sum_add_distrib, hi, nsmul_eq_mul]

/-- Group all signed sums by their input tuples before taking absolute values. -/
theorem label_energy {ι κ : Type*} [DecidableEq κ]
    (I : Finset ι) (D : Finset κ) (f : ι → κ) (w : ι → ℝ) (M : ℕ)
    (hf : ∀ i ∈ I, f i ∈ D) (hm : ∀ d ∈ D, (I.filter fun i => f i = d).card ≤ M) :
    (∑ d ∈ D, (∑ i ∈ I.filter (fun i => f i = d), w i)^2) ≤
      M * ∑ i ∈ I, w i^2 := by
  calc
    _ ≤ ∑ d ∈ D, (M : ℝ) * ∑ i ∈ I.filter (fun i => f i = d), w i^2 := by
      refine sum_le_sum fun d hd => ?_
      exact (sq_sum_le_card_mul_sum_sq ..).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hm d hd) (by positivity))
    _ = _ := by
      rw [← mul_sum]
      congr 1
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      simp [hf i hi]

/-- The signed mass on any prescribed collection of simultaneous hits. -/
theorem matching {ι κ δ : Type*} [DecidableEq δ] (I : Finset ι) (J : Finset κ)
    (D : Finset δ) (f : ι → δ) (g : κ → δ) (x : ι → ℝ) (y : κ → ℝ)
    (hf : ∀ i ∈ I, f i ∈ D) :
    (∑ i ∈ I, ∑ j ∈ J, if f i = g j then x i*y j else 0) =
      ∑ d ∈ D, (∑ i ∈ I.filter (fun i => f i = d), x i) *
        (∑ j ∈ J.filter (fun j => g j = d), y j) := by
  conv_rhs =>
    simp only [sum_filter, sum_mul_sum]
    rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, if_pos (hf i hi)]
  by_cases hh : f i = g j
  · simp [hh]
  · simp [hh, Ne.symm hh]

/-- Inclusion-exclusion for the no-collision indicator. -/
theorem disjoint_expansion {ι : Type*} (I : Finset ι) (h : ι → ℝ) :
    (∏ i ∈ I, (1-h i)) =
      ∑ S ∈ I.powerset, (-1 : ℝ)^S.card * ∏ i ∈ S, h i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [prod_insert hi, ih, sum_powerset_insert hi, sub_mul, one_mul,
        sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun S hS => ?_
    have ha : i ∉ S := fun hmem => hi (mem_powerset.mp hS hmem)
    rw [card_insert_of_not_mem ha, pow_succ, prod_insert ha]
    ring

/-- Combining the discarded part of an amplitude with its signed square. -/
theorem square_error {ι : Type*} (I : Finset ι) (x h : ι → ℝ) :
    (∑ i ∈ I, (x i+h i)^2) - ∑ i ∈ I, x i^2 =
      2*(∑ i ∈ I, x i*h i) + ∑ i ∈ I, h i^2 := by
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Weighted Cauchy with row and column degree bounds for a ratio test.
The arrays can be the absolute masses of two different input tuples. -/
theorem incidence_bound {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (w : ι → κ → ℝ) (x : ι → ℝ) (y : κ → ℝ) (R S : ℝ)
    (hw : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ w i j)
    (hr : ∀ i ∈ I, ∑ j ∈ J, w i j ≤ R)
    (hs : ∀ j ∈ J, ∑ i ∈ I, w i j ≤ S) :
    (∑ i ∈ I, ∑ j ∈ J, w i j*x i*y j)^2 ≤
      (R*∑ i ∈ I, x i^2)*(S*∑ j ∈ J, y j^2) := by
  let a := fun z : ι × κ => Real.sqrt (w z.1 z.2)*x z.1
  let b := fun z : ι × κ => Real.sqrt (w z.1 z.2)*y z.2
  have ha : (∑ z ∈ I ×ˢ J, (a z)^2) ≤ R * ∑ i ∈ I, x i^2 := by
    rw [sum_product, mul_sum]
    refine sum_le_sum fun i hi => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _))
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    simp only [a, mul_pow, Real.sq_sqrt (hw i hi j hj), le_refl]
  have hb : (∑ z ∈ I ×ˢ J, (b z)^2) ≤ S * ∑ j ∈ J, y j^2 := by
    rw [sum_product, sum_comm, mul_sum]
    refine sum_le_sum fun j hj => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (hs j hj) (sq_nonneg _))
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    simp only [b, mul_pow, Real.sq_sqrt (hw i hi j hj), le_refl]
  have he : (∑ i ∈ I, ∑ j ∈ J, w i j*x i*y j) =
      ∑ z ∈ I ×ˢ J, a z*b z := by
    rw [sum_product]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    change _ = (Real.sqrt (w i j)*x i)*(Real.sqrt (w i j)*y j)
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw i hi j hj), mul_assoc]
  rw [he]
  exact (sum_mul_sq_le_sq_mul_sq _ a b).trans
    (mul_le_mul ha hb (by positivity) (le_trans (by positivity) ha))

/-- Dividing the input values by the three scalar forms gives differences
of vertex labels. This clears denominators in a cycle relation. -/
theorem cycle_identity {F : Type*} [Field F] (s t r a b c : F)
    (hs : s ≠ 0) (ht : t ≠ 0) (hr : r ≠ 0)
    (h : a/s + b/t + c/r = 0) : a*t*r + b*s*r + c*s*t = 0 := by
  field_simp at h
  linear_combination h

theorem exponents :
    (12:ℚ) - 2 - 2 - 8 = 0 ∧
    (3:ℚ) + 4 - 8 = -1 ∧
    (2:ℚ) - 6/5 = 4/5 ∧
    (4:ℚ)/10 - 1 = -3/5 := by norm_num

end BitstringSieve.Mixed.CubicLines
