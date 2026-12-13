import BitstringSieve.MixedQuarticMonodromy

/-!
Finite algebra for RECTANGLE_OVERLAPS.md. The complete correlation
estimates and exceptional-set counts are inputs outside Lean.
-/
open Finset
open scoped RealInnerProductSpace
namespace BitstringSieve.Mixed.RectangleOverlaps

/-- Opposite pairs would contradict two nonzero side differences.
Apply this with the reciprocals of the four signed roots. -/
theorem cubes {F : Type*} [Field F] (a b c d : F) (h3 : (3 : F) ≠ 0)
    (hab : a+b ≠ 0) (hac : a+c ≠ 0) (had : a+d ≠ 0)
    (hs : a+b+c+d = 0) : a^3+b^3+c^3+d^3 ≠ 0 := by
  intro hc
  have he : 3*(a+b)*(a+c)*(a+d) = 0 := by
    linear_combination hc + (2*a^2-b^2-c^2-d^2+a*b+a*c+a*d+b*c+b*d+c*d)*hs
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h3 hab) hac) had he

/-- The coefficient of the square of a common column shift. -/
theorem second_shift {F : Type*} [Field F] (a b c d y z h : F) :
    (y-h)^2*(a^3+c^3)+(z-h)^2*(b^3+d^3) =
      y^2*(a^3+c^3)+z^2*(b^3+d^3) -
      2*h*(y*(a^3+c^3)+z*(b^3+d^3)) + h^2*(a^3+b^3+c^3+d^3) := by
  ring

/-- Two remaining radicals on the proportionality locus have opposite
nonzero squares, so no choice of their signs gives zero sum. -/
theorem opposite_squares {F : Type*} [Field F] (a b : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (he : a^2 = -b^2) : a+b ≠ 0 := by
  intro h
  have hz : 2*a^2 = 0 := by linear_combination he + (a-b)*h
  exact mul_ne_zero h2 (pow_ne_zero _ ha) hz

/-- Absolute row sums bound a symmetric quadratic form. -/
theorem schur {ι : Type*} (I : Finset ι) (G : ι → ι → ℝ) (w : ι → ℝ) (B : ℝ)
    (hs : ∀ i j, G i j = G j i) (hb : ∀ i ∈ I, ∑ j ∈ I, |G i j| ≤ B) :
    (∑ i ∈ I, ∑ j ∈ I, w i*w j*G i j) ≤ B*∑ i ∈ I, w i^2 := by
  have h : (∑ i ∈ I, ∑ j ∈ I, w i^2*|G i j|) ≤ B*∑ i ∈ I, w i^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hb i hi) (sq_nonneg _)
  have ht : (∑ i ∈ I, ∑ j ∈ I, w j^2*|G i j|) ≤ B*∑ i ∈ I, w i^2 := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) h
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  have hp : (∑ i ∈ I, ∑ j ∈ I, w i*w j*G i j) * 2 ≤
      (∑ i ∈ I, ∑ j ∈ I, w i^2*|G i j|) + ∑ i ∈ I, ∑ j ∈ I, w j^2*|G i j| := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rcases le_total 0 (G i j) with hg | hg
    · rw [abs_of_nonneg hg]
      nlinarith [mul_nonneg (sq_nonneg (w i-w j)) hg]
    · rw [abs_of_nonpos hg]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (w i+w j)) hg]
  linarith

/-- Weighted synthesis from the Gram row bound. -/
theorem synthesis {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Finset ι) (v : ι → E) (w : ι → ℝ) (B : ℝ)
    (hb : ∀ i ∈ I, ∑ j ∈ I, |⟪v i,v j⟫| ≤ B) :
    ‖∑ i ∈ I, w i • v i‖^2 ≤ B*∑ i ∈ I, w i^2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine le_trans (le_of_eq ?_) (schur I (fun i j => ⟪v i,v j⟫) w B
    (fun i j => real_inner_comm _ _) hb)
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- Dual inequality for the signed rectangle means. -/
theorem bessel {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Finset ι) (v : ι → E) (u : E) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ i ∈ I, ∑ j ∈ I, |⟪v i,v j⟫| ≤ B) :
    (∑ i ∈ I, ⟪u,v i⟫^2) ≤ B*‖u‖^2 := by
  let w := fun i => ⟪u,v i⟫
  let z := ∑ i ∈ I, w i • v i
  have he : ⟪u,z⟫ = ∑ i ∈ I, w i^2 := by
    unfold z
    rw [inner_sum]
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_right, sq]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u z) 2
  rw [sq_abs, he, mul_pow] at hh
  have hs : ‖z‖^2 ≤ B*∑ i ∈ I, w i^2 := synthesis I v w B hb
  by_cases hp : (∑ i ∈ I, w i^2) = 0
  · change (∑ i ∈ I, w i^2) ≤ _
    rw [hp]
    positivity
  · have ht := hh.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg ‖u‖))
    have hj : 0 < ∑ i ∈ I, w i^2 :=
      lt_of_le_of_ne (sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hp)
    apply le_of_mul_le_mul_right _ hj
    change (∑ i ∈ I, w i^2)*(∑ i ∈ I, w i^2) ≤ _
    nlinarith

/-- For a fixed row the internal sum is a sum of squares with the
repeated columns removed. -/
theorem remove_diagonal {ι : Type*} [DecidableEq ι] (I : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I.erase i, a i*a j) =
      (∑ i ∈ I, a i)^2 - ∑ i ∈ I, a i^2 := by
  rw [sq, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← add_sum_erase I (fun j => a i*a j) hi, sq]
  ring

/-- Multiplication by the maximal row sum controls the sum of its squares. -/
theorem row_squares {ι : Type*} (I : Finset ι) (q : ι → ℝ) (U : ℝ)
    (hn : ∀ i ∈ I, 0 ≤ q i) (hb : ∀ i ∈ I, q i ≤ U) :
    (∑ i ∈ I, q i^2) ≤ U * ∑ i ∈ I, q i := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hb i hi) (hn i hi)

/-- Relate the row contraction to the global matrix energy. -/
theorem row_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (L : E →L[ℝ] E) (U B : ℝ)
    (hv : ‖v‖^2 ≤ U) (hl : ‖L‖ ≤ B) :
    ⟪v,L v⟫ ≤ U*B := by
  calc
    _ ≤ ‖v‖*‖L v‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖v‖*(‖L‖*‖v‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
    _ = ‖v‖^2*‖L‖ := by ring
    _ ≤ _ := mul_le_mul hv hl (norm_nonneg _) (le_trans (sq_nonneg _) hv)

/-- A pair of rectangles can share zero, one or two coordinates on one side. -/
theorem one_side (n : ℕ) (h : n ≤ 2) (t : ℝ) :
    (1+t)^n = 1+n*t+(n.choose 2 : ℝ)*t^2 := by
  interval_cases n <;> norm_num [Nat.choose]
  ring

/-- Product of the two incidence polynomials, with the constant term removed. -/
theorem incidence (r c t : ℝ) :
    (1+r*t+r*(r-1)/2*t^2)*(1+c*t+c*(c-1)/2*t^2)-1 =
    (r+c)*t+(r*(r-1)/2+c*(c-1)/2+r*c)*t^2+
      (r*(r-1)/2*c+c*(c-1)/2*r)*t^3+
      r*(r-1)/2*(c*(c-1)/2)*t^4 := by ring

/-- Substitution of -1 extracts the signed sum over pairs with any overlap. -/
theorem common_part (a b c d : ℝ) :
    - (a*(-1)+b*(-1)^2+c*(-1)^3+d*(-1)^4) = a-b+c-d := by ring

/-- The inclusion factor from two normalized masks sharing k positions. -/
theorem joint_weight (θ : ℝ) (h : 0 < θ) (k : ℕ) (hk : k ≤ 4) :
    θ^(8-k)/(θ^4)^2 = (1+(1/θ-1))^k := by
  interval_cases k <;> field_simp <;> ring

/-- Group the pair sum by a common subset of row and column labels. -/
theorem incidence_sum {ι κ : Type*} (I : Finset ι) (D : Finset κ)
    (w : ι → ℝ) (a : κ → ι → ℝ) (t : κ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, w i*w j*∑ b ∈ D, t b*a b i*a b j) =
    ∑ b ∈ D, t b*(∑ i ∈ I, w i*a b i)^2 := by
  simp only [mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sq, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- An inclusion numerator is a sum of squares plus a bounded correction. -/
theorem row_error {ι : Type*} (I : Finset ι) (q e : ι → ℝ) (U V : ℝ)
    (hn : ∀ i ∈ I, 0 ≤ q i) (hb : ∀ i ∈ I, q i ≤ U)
    (he : ∀ i ∈ I, |e i| ≤ V) :
    (∑ i ∈ I, (q i-e i)^2) ≤ 2*U*(∑ i ∈ I, q i)+2*I.card*V^2 := by
  calc
    _ ≤ ∑ i ∈ I, (2*q i^2+2*V^2) := by
      refine sum_le_sum fun i hi => ?_
      have h := pow_le_pow_left₀ (abs_nonneg _) (he i hi) 2
      rw [sq_abs] at h
      nlinarith [sq_nonneg (q i+e i)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      linarith [row_squares I q U hn hb]

/-- Combine the four contributions for a grid with expected side L.
Use x = sqrt K / L. -/
theorem thinning_cost (x : ℝ) (h : 0 ≤ x) :
    x+x^2+x^3+x^4 ≤ 2*(x+x^2+x^4) := by
  nlinarith [sq_nonneg (x-x^2), sq_nonneg x, sq_nonneg (x^2)]

end BitstringSieve.Mixed.RectangleOverlaps
