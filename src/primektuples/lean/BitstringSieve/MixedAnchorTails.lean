import BitstringSieve.MixedLargeHeight

/-!
Finite identities and inequalities for ANCHOR_TAILS.md.
The trace estimates and asymptotic distribution arguments are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.AnchorTails

/-- For a fixed private corner, exactly two strips, each missing that
corner, contribute the single-side covariance. -/
theorem shared_side {ι : Type*} [DecidableEq ι] (I : Finset ι)
    {x y : ι} (hx : x ∈ I) (hy : y ∈ I) (v : ℝ) :
    (∑ i ∈ I, ∑ j ∈ I,
      if (i = x ∧ j ≠ y) ∨ (i ≠ x ∧ j = y) then v else 0) =
      2 * ((I.card : ℝ) - 1) * v := by
  have eq (i j : ι) :
      (if (i = x ∧ j ≠ y) ∨ (i ≠ x ∧ j = y) then v else 0) =
        (if i = x then v else 0) + (if j = y then v else 0) -
          (if i = x then (if j = y then 2*v else 0) else 0) := by
    by_cases h : i = x <;> by_cases k : j = y <;> simp [h,k]
    ring
  simp_rw [eq, sum_sub_distrib, sum_add_distrib]
  rw [sum_comm (f := fun i j => if i = x then v else 0)]
  simp [hx, hy, sum_ite_irrel]
  ring

/-- After putting the three covariance terms over K⁴ the degree-three
terms cancel from the squared error of the side approximation. -/
theorem side_remainder (K v : ℝ) :
    2*(K-1)^2*(K-2)*v - 2*(2*(K-1)^2*K*v) + 2*(K-1)*K^2*v =
      -2*(K-1)*(K-2)*v := by
  ring

/-- Subtract exactly the row and column of the first private corner. -/
theorem disjoint {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) (J : Finset κ) (u : ι → κ → ℝ)
    {x : ι} {y : κ} (hx : x ∈ I) (hy : y ∈ J) :
    (∑ i ∈ I.erase x, ∑ j ∈ J.erase y, u i j) =
      (∑ i ∈ I, ∑ j ∈ J, u i j) - (∑ j ∈ J, u x j) -
        (∑ i ∈ I, u i y) + u x y := by
  rw [sum_erase_eq_sub hx, sum_erase_eq_sub hy]
  simp_rw [sum_erase_eq_sub hy, sum_sub_distrib]
  ring

/-- The inner products removed by the row and column exclusions. -/
theorem overlap {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) (J : Finset κ) (u v : ι → κ → ℝ) :
    (∑ x ∈ I, ∑ y ∈ J, u x y * ∑ i ∈ I.erase x, ∑ j ∈ J.erase y, v i j) =
      (∑ x ∈ I, ∑ y ∈ J, u x y) * (∑ i ∈ I, ∑ j ∈ J, v i j)
      - (∑ x ∈ I, (∑ y ∈ J, u x y) * (∑ j ∈ J, v x j))
      - (∑ y ∈ J, (∑ x ∈ I, u x y) * (∑ i ∈ I, v i y))
      + ∑ x ∈ I, ∑ y ∈ J, u x y * v x y := by
  conv_rhs =>
    arg 1
    arg 2
    simp only [sum_mul]
    rw [sum_comm]
  simp only [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [disjoint I J v hx hy]
  ring

/-- A strip inner product is controlled by its two energies. -/
theorem strip_product {ι : Type*} (I : Finset ι) (u v : ι → ℝ)
    {H G : ℝ} (hu : ∑ i ∈ I, u i ^ 2 ≤ H) (hv : ∑ i ∈ I, v i ^ 2 ≤ G) :
    (∑ i ∈ I, u i * v i)^2 ≤ H * G := by
  exact (sum_mul_sq_le_sq_mul_sq I u v).trans
    (mul_le_mul hu hv (by positivity) (le_trans (by positivity) hu))

/-- Control the second moment of strip energy by strip fourth moments. -/
theorem strip_fourth {ι : Type*} (I : Finset ι) (u : ι → ℝ) :
    (∑ i ∈ I, u i ^ 2)^2 ≤ (I.card : ℝ) * ∑ i ∈ I, u i ^ 4 := by
  have e : (∑ i ∈ I, u i ^ 2)^2 ≤ (I.card : ℝ) * ∑ i ∈ I, (u i ^ 2)^2 :=
    sq_sum_le_card_mul_sum_sq ..
  simpa only [← pow_mul] using e

/-- Any selected strips can account for only a limited share of a large sum. -/
theorem selected {ι : Type*} (I J : Finset ι) (u : ι → ℝ)
    (h : J ⊆ I) (L : ℝ) (hL : L^2 * (∑ i ∈ I, u i^2) ≤ (∑ i ∈ I, u i)^2) :
    L^2 * (∑ i ∈ J, u i)^2 ≤ (J.card : ℝ) * (∑ i ∈ I, u i)^2 := by
  have e : (∑ i ∈ J, u i^2) ≤ ∑ i ∈ I, u i^2 :=
    sum_le_sum_of_subset_of_nonneg h (fun i _ _ => sq_nonneg _)
  have g : (∑ i ∈ J, u i)^2 ≤ (J.card : ℝ) * ∑ i ∈ J, u i^2 :=
    sq_sum_le_card_mul_sum_sq ..
  have f := g.trans
    (mul_le_mul_of_nonneg_left e (by positivity))
  apply (mul_le_mul_of_nonneg_left f (sq_nonneg L)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hL (by positivity)

/-- A large ratio forces a positive disjoint contribution when L² > 2. -/
theorem reinforcement (u R C D L : ℝ) (hd : 0 ≤ D)
    (hr : L^2 * R ≤ u^2) (hc : L^2 * C ≤ u^2) :
    (L^2 - 2) * u^2 ≤ L^2 * (u^2 - R - C + D) := by
  nlinarith [mul_nonneg (sq_nonneg L) hd]

/-- The difference between the clean anchor and its product approximation. -/
theorem defect (w u v o c : ℝ) :
    |w * (u*v - o - c) - w*u*v| ≤ |w| * (|o| + |c|) := by
  rw [show w * (u*v - o - c) - w*u*v = -(w*(o+c)) by ring, abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_add_le ..) (abs_nonneg _)

/-- A relative error strictly below one fixes the sign. -/
theorem same_sign (a b : ℝ) (h : |a-b| < |a|) : 0 < a*b := by
  have e := pow_lt_pow_left₀ h (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs, sq_abs] at e
  nlinarith [sq_nonneg b]

/-- The failure of a relative error cutoff gives a truncated second moment. -/
theorem failed_cut (a err L : ℝ) (he : |a| ≤ L*|err|) :
    a^2 ≤ L^2 * err^2 := by
  simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2

/-- Distribution function and absolute tail from a fourth-over-third moment,
using a cube root supplied for each nonnegative magnitude. -/
theorem tail {ι : Type*} (I : Finset ι) (w u : ι → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (hw : ∀ i ∈ I, 0 ≤ w i) :
    t^4 * (∑ i ∈ I, if t < u i then w i else 0) ≤
      t * (∑ i ∈ I, if t < u i then w i * u i^3 else 0) ∧
    t * (∑ i ∈ I, if t < u i then w i * u i^3 else 0) ≤
      ∑ i ∈ I, w i * u i^4 := by
  simp only [mul_sum]
  constructor
  · refine sum_le_sum fun i hi => ?_
    split
    · next h =>
        have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h.le 3)
          (mul_nonneg ht (hw i hi))
        linarith
    · simp
  · refine sum_le_sum fun i hi => ?_
    split
    · next h =>
        have e := mul_le_mul_of_nonneg_right h.le (mul_nonneg (hw i hi)
          (pow_nonneg (ht.trans h.le) 3))
        linarith
    · rw [mul_zero]
      exact mul_nonneg (hw i hi) (by positivity)

/-- The cutoff exponents for the marginal tail and the signed estimates. -/
theorem exponents :
    ((4:ℚ)/3 - 8/3)/144 = -1/108 ∧ ((4:ℚ)/3 - 8*4/3)/144 = -7/108 ∧
    -(1:ℚ)/8 + (31/3 + 2/3 + 8*3/4)/144 = -1/144 ∧
    ((8:ℚ) + 4/3 - 31/3)/144 = -1/144 ∧
    -(1:ℚ)/8 + (5/8)*(17/90) = -1/144 ∧
    ((8:ℚ) - 9)/144 = -1/144 := by
  norm_num

end BitstringSieve.Mixed.AnchorTails
