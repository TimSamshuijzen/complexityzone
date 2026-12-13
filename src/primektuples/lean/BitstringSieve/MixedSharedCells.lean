import BitstringSieve.MixedFixedTriangles

/-!
See SHARED_CELLS.md. The complete trace estimate and the fourth
moment for parallel pairs used in that note are outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.SharedCells

/-- Two distinct vertices on a side give one edge. The two sides of a
rectangle are represented by their counts of common rows and columns. -/
theorem one_cell (r c : ℕ) (hr : r ≤ 2) (hc : c ≤ 2) :
    (r : ℤ)*c - 2*((if r = 2 then (c : ℤ) else 0) +
      (if c = 2 then (r : ℤ) else 0)) + (if r = 2 ∧ c = 2 then 4 else 0) =
      if r = 1 ∧ c = 1 then 1 else 0 := by
  interval_cases r <;> interval_cases c <;> decide

/-- Passing from shared labels to an inner product of arrays. -/
theorem incidence_product {ι κ : Type*} (R : Finset ι) (V : Finset κ)
    (b c : ι → ℝ) (M : ι → κ → ℝ) :
    (∑ z ∈ V, (∑ i ∈ R, b i*M i z)*(∑ j ∈ R, c j*M j z)) =
    ∑ i ∈ R, ∑ j ∈ R, b i*c j*(∑ z ∈ V, M i z*M j z) := by
  simp only [sum_mul_sum]
  conv_rhs => simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
  ring

/-- The passage from short scalar covariances to anchor energies. -/
theorem covariance_duality {ι κ : Type*} (R : Finset ι) (S : Finset κ)
    (H : ι → κ → ℝ) :
    (∑ i ∈ R, ∑ j ∈ R, (∑ u ∈ S, H i u*H j u)^2) =
      ∑ u ∈ S, ∑ v ∈ S, (∑ i ∈ R, H i u*H i v)^2 := by
  simp only [sq, sum_mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- Squared bilinear form bounded by the squared Frobenius norm. -/
theorem quadratic_bound {ι : Type*} (V : Finset ι) (U : ι → ι → ℝ) (x : ι → ℝ) :
    (∑ i ∈ V, ∑ j ∈ V, U i j*(x i*x j))^2 ≤
      (∑ i ∈ V, ∑ j ∈ V, U i j^2)*(∑ i ∈ V, x i^2)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (V ×ˢ V) (fun z => U z.1 z.2)
    (fun z => x z.1*x z.2)
  simpa only [sum_product, mul_pow, ← mul_sum, ← sum_mul, ← sq] using h

/-- The two evaluations of the random second row form a bijection. -/
def rowPair {F : Type*} [Field F] (m n r s : F) (h : m*s-n*r ≠ 0) :
    (F × F) ≃ (F × F) where
  toFun z := (m*z.1+n*z.2, r*z.1+s*z.2)
  invFun z := ((s*z.1-n*z.2)/(m*s-n*r), (m*z.2-r*z.1)/(m*s-n*r))
  left_inv := by
    rintro ⟨b,c⟩
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  right_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> dsimp <;> field_simp <;> ring

/-- No mixed covariance for two different field directions. -/
theorem pair_mean {F : Type*} [Field F] [Fintype F] (m n r s : F)
    (h : m*s-n*r ≠ 0) (f g : F → ℝ) :
    (∑ z : F × F, f (m*z.1+n*z.2)*g (r*z.1+s*z.2)) =
      (∑ x : F, f x)*(∑ y : F, g y) := by
  calc
    _ = ∑ z : F × F, f z.1*g z.2 :=
      Fintype.sum_equiv (rowPair m n r s h) _ _ (fun z => rfl)
    _ = _ := by rw [Fintype.sum_prod_type, sum_mul_sum]

/-- Cauchy in each packet of coincident directions. -/
theorem packet_bound {ι κ : Type*} [DecidableEq κ] (I : Finset ι)
    (S : Finset κ) (l : ι → κ) (w : ι → ℝ) (B : ℕ)
    (h : ∀ a ∈ S, (I.filter fun i => l i = a).card ≤ B)
    (hs : ∀ i ∈ I, l i ∈ S) :
    (∑ a ∈ S, (∑ i ∈ I, if l i = a then w i else 0)^2) ≤
      B * ∑ i ∈ I, w i^2 := by
  calc
    _ ≤ ∑ a ∈ S, (B : ℝ) * ∑ i ∈ I, if l i = a then w i^2 else 0 := by
      refine sum_le_sum fun a ha => ?_
      rw [← sum_filter, ← sum_filter]
      refine (sq_sum_le_card_mul_sum_sq ..).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h a ha) (by positivity)
    _ = _ := by
      rw [← mul_sum, sum_comm]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      simp [hs i hi]

/-- After centering only equal-direction packets survive. -/
theorem packet_variance {ι κ τ : Type*} [DecidableEq κ] (I : Finset ι)
    (S : Finset κ) (Z : Finset τ) (l : ι → κ) (w : ι → τ → ℝ) (B : ℕ)
    (h : ∀ a ∈ S, (I.filter fun i => l i = a).card ≤ B)
    (hs : ∀ i ∈ I, l i ∈ S)
    (ho : ∀ i ∈ I, ∀ j ∈ I, l i ≠ l j → (∑ z ∈ Z, w i z*w j z) = 0) :
    (∑ z ∈ Z, (∑ i ∈ I, w i z)^2) ≤
      B * ∑ z ∈ Z, ∑ i ∈ I, w i z^2 := by
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum (s := Z) fun z _ =>
    packet_bound I S l (fun i => w i z) B h hs)
  simp_rw [ProductMatrices.slice_square I S l _ hs]
  rw [GapCharacterMoment.gram_expansion]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  by_cases e : l i = l j
  · simp [e]
  · simp [e, ho i hi j hj e]

/-- On the line with slope d, a centered function of b + r*c
averages to zero unless the slope is r. The common first
coordinate of the primitive pair is absorbed into f. -/
theorem line_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (b c r d : F) (f : F → ℝ) (hf : ∑ x, f x = 0) :
    (∑ x : F, f ((b - d*x) + r*(c+x))) =
      if r = d then (Fintype.card F : ℝ) * f (b+r*c) else 0 := by
  by_cases h : r = d
  · subst d
    simp [show ∀ x : F, b - r*x + r*(c+x) = b+r*c from fun x => by ring]
  · rw [if_neg h, ← hf]
    have hn : r-d ≠ 0 := sub_ne_zero.mpr h
    let e : F ≃ F := {
      toFun := fun x => (b - d*x) + r*(c+x)
      invFun := fun y => (y - (b+r*c))/(r-d)
      left_inv := by intro x; field_simp; ring
      right_inv := by intro x; field_simp; ring }
    exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Summing the line means recovers the value at the prescribed
row. The line with c fixed has zero mean for every summand. -/
theorem pencil_sum {ι F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (I : Finset ι) (b c : F) (r : ι → F) (f : ι → F → ℝ)
    (hf : ∀ i ∈ I, ∑ x, f i x = 0) :
    (∑ d : F, ∑ x : F, ∑ i ∈ I, f i ((b-d*x) + r i*(c+x))) =
      (Fintype.card F : ℝ) * ∑ i ∈ I, f i (b+r i*c) := by
  conv_lhs =>
    arg 2
    ext d
    rw [sum_comm]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [line_sum b c (r i) _ (f i) (hf i hi)]
  simp

/-- The contribution per pair has the factor 16 in the normalized sum. -/
theorem pair_weight (K : ℝ) (h : 0 < K) :
    (4/K^4)^2 = (16/(K^2)^2)*(1/K^2)^2 := by
  field_simp
  ring

/-- The exponents in orders of K for the covariance, bias and variance. -/
theorem shared_exponents :
    ((5:ℚ)/4-2)/2 = -3/8 ∧
    ((5:ℚ)/4-2-3/8)/2 = -9/16 ∧
    ((5:ℚ)/4-3/16)-4 = -47/16 ∧
    (8:ℚ)-47/16 = 81/16 := by norm_num

end BitstringSieve.Mixed.SharedCells
