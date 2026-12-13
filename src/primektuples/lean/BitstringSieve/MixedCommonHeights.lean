import BitstringSieve.MixedCubicLines

/-!
Finite steps of COMMON_HEIGHTS.md. Geometric estimates, lattice and
divisor counts and the asymptotic argument are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.CommonHeights

/-- At fixed distinct columns a match of both intercept sets pins down
the direction, up to exchanging the columns. -/
theorem intercepts {F : Type*} [Field F] (u v y Y : F)
    (hy : y ≠ Y) (h : (u*y = v*y ∧ u*Y = v*Y) ∨ (u*y = v*Y ∧ u*Y = v*y)) :
    u = v ∨ u = -v := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · left
    apply mul_right_cancel₀ (sub_ne_zero.mpr hy)
    linear_combination h₁-h₂
  · right
    apply mul_right_cancel₀ (sub_ne_zero.mpr hy)
    linear_combination h₁-h₂

/-- Six independent private row sums in the exchanged square. -/
theorem private_rows {F : Type*} [Fintype F] (w : Fin 6 → F → ℝ) :
    (∑ x : Fin 6 → F, ∏ i, w i (x i)) = ∏ i, ∑ z : F, w i z := by
  classical
  exact (Fintype.prod_sum w).symm

/-- Two anchored sixth moments suffice for the third moment of a product. -/
theorem cubic_product (x y : ℝ) :
    2*|x*y|^3 ≤ x^6+y^6 := by
  rw [← abs_pow]
  rcases le_total 0 ((x*y)^3) with h | h
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg (x^3-y^3)]
  · rw [abs_of_nonpos h]
    nlinarith [sq_nonneg (x^3+y^3)]

/-- There is at most one projection direction for different first coordinates. -/
theorem projection {F : Type*} [Field F] (x y X Y t : F) (hx : x ≠ X) :
    y-t*x = Y-t*X ↔ t = (y-Y)/(x-X) := by
  rw [eq_div_iff (sub_ne_zero.mpr hx)]
  constructor <;> intro h <;> linear_combination -h

/-- Expansion of the variance of a weighted parallel projection.
The hypothesis counts the directions of coincidence for each point pair. -/
theorem projection_square {ι κ δ : Type*} [DecidableEq ι] [DecidableEq δ]
    (I : Finset ι) (D : Finset κ) (S : Finset δ) (w : ι → ℝ)
    (f : κ → ι → δ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hf : ∀ t ∈ D, ∀ i ∈ I, f t i ∈ S)
    (hm : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      (D.filter fun t => f t i = f t j).card ≤ 1) :
    (∑ t ∈ D, ∑ z ∈ S, (∑ i ∈ I.filter (fun i => f t i = z), w i)^2) ≤
      (∑ i ∈ I, w i)^2 + (D.card : ℝ)*(∑ i ∈ I, w i^2) := by
  calc
    _ = ∑ t ∈ D, ∑ i ∈ I, ∑ j ∈ I, if f t i = f t j then w i*w j else 0 := by
      refine sum_congr rfl fun t ht => ?_
      simp only [sq]
      exact (CubicLines.matching I I S (f t) (f t) w w (hf t ht)).symm
    _ ≤ _ := by
      rw [sum_comm, sq, sum_mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      rw [sum_comm]
      calc
        _ ≤ ∑ j ∈ I, (w i*w j + if j = i then (D.card : ℝ)*w i^2 else 0) := by
          refine sum_le_sum fun j hj => ?_
          by_cases h : j = i
          · subst j
            simp only [if_true, sum_const, nsmul_eq_mul, sq]
            exact le_add_of_nonneg_left (mul_nonneg (hw i hi) (hw i hi))
          · rw [if_neg h, add_zero, ← sum_filter, sum_const, nsmul_eq_mul]
            have hcard : ((D.filter fun t => f t i = f t j).card : ℝ) ≤ 1 :=
              by exact_mod_cast hm i hi j hj (Ne.symm h)
            simpa using mul_le_mul_of_nonneg_right hcard (mul_nonneg (hw i hi) (hw j hj))
        _ = _ := by simp [sum_add_distrib, hi]

/-- Passing from the second moment to a centered sum of squares. -/
theorem centering {ι : Type*} (I : Finset ι) (v : ι → ℝ) (m : ℝ)
    (hm : ∑ i ∈ I, v i = I.card*m) :
    (∑ i ∈ I, (v i-m)^2) = (∑ i ∈ I, v i^2) - I.card*m^2 := by
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    hm, sum_const, nsmul_eq_mul]
  ring

/-- A row of mass at most M and deviation bounded by B. -/
theorem deviation_cube {ι : Type*} (I : Finset ι) (w v : ι → ℝ) (M B : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hm : ∀ i ∈ I, w i ≤ M)
    (hb : ∀ i ∈ I, |v i| ≤ B) :
    (∑ i ∈ I, w i*|v i|^3) ≤ M*B*∑ i ∈ I, v i^2 := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [pow_succ, sq_abs, mul_comm (v i^2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hm i hi) (hb i hi) (abs_nonneg _) ((hw i hi).trans (hm i hi))) (sq_nonneg _)

/-- Pairing through a relation is controlled by its two degree functions. -/
theorem degree_sum {ι : Type*} (I : Finset ι) (w : ι → ℝ) (M : ι → ι → ℝ)
    (hm : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ M i j) :
    2*(∑ i ∈ I, ∑ j ∈ I, M i j*|w i*w j|) ≤
      ∑ i ∈ I, (∑ j ∈ I, (M i j + M j i)) * w i^2 := by
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (M i j*w i^2 + M i j*w j^2) := by
      simp only [mul_sum]
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      rw [abs_mul]
      have h := mul_nonneg (hm i hi j hj) (sq_nonneg (|w i|-|w j|))
      rw [sub_sq, sq_abs, sq_abs] at h
      linarith
    _ = _ := by
      simp only [sum_mul, sum_add_distrib, add_mul]
      congr 1
      exact sum_comm

/-- Scaled Young inequality for the degree error against the third moment. -/
theorem weighted_cube (a x y : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3*a^2*x^2*y ≤ 2*a^3*x^3+y^3 := by
  have h := mul_nonneg (sq_nonneg (a*x-y)) (show 0 ≤ 2*a*x+y by positivity)
  linarith

/-- Product collisions on one ray are controlled by the two ratio energies.
The maps may have repetitions, as happens after grouping cells by direction. -/
theorem mixed_energy {G ι κ : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (I : Finset ι) (J : Finset κ) (u : ι → G) (a : κ → G) :
    (∑ x ∈ I ×ˢ I, ∑ y ∈ J ×ˢ J,
        if u x.1 * a y.2 = a y.1 * u x.2 then (1:ℝ) else 0)^2 ≤
      (∑ g : G, (∑ _x ∈ (I ×ˢ I).filter (fun x => u x.1 / u x.2 = g), (1:ℝ))^2) *
      (∑ g : G, (∑ _y ∈ (J ×ˢ J).filter (fun y => a y.1 / a y.2 = g), (1:ℝ))^2) := by
  have h := CubicLines.matching (I ×ˢ I) (J ×ˢ J) (univ : Finset G)
    (fun x => u x.1 / u x.2) (fun y => a y.1 / a y.2)
    (fun _ => 1) (fun _ => 1) (fun _ _ => mem_univ _)
  simp only [one_mul, div_eq_div_iff_mul_eq_mul] at h
  rw [h]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- Powers for the six-moment estimate and the two terms in the height bound. -/
theorem exponents :
    (5:ℚ)/6*7 = 35/6 ∧
    2+(5:ℚ)/6*(11/2-1) ≤ 35/6 ∧
    (7:ℚ)+35/6-14-4 = -31/6 ∧
    -(31:ℚ)/6 + 2 = -19/6 ∧
    (6:ℚ)-19/6 = 17/6 ∧
    (2:ℚ)/3*(17/6)+(1:ℚ)/3*(25/2)-8 = -35/18 ∧
    -(19:ℚ)/9+2*(19/18) = 0 ∧
    -(35:ℚ)/18+5/3*(19/18) = -5/27 ∧
    (2:ℚ)/3*(17/6)+(1:ℚ)/3*14-8 = -13/9 ∧
    -(13:ℚ)/9+5/6*(26/15) = 0 := by norm_num

end BitstringSieve.Mixed.CommonHeights
