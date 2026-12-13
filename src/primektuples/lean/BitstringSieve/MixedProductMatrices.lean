import BitstringSieve.MixedRectangleOverlaps

/-!
Finite parts of PRODUCT_MATRICES.md. The note uses stratification and
trace estimates outside Lean.
-/
open Finset
namespace BitstringSieve.Mixed.ProductMatrices

/-- Two independent samples on the same rectangle give a square. -/
theorem independent_product {ι κ : Type*} (I : Finset ι) (S : Finset κ)
    (w : κ → ℝ) (B : κ → ι → ℝ) :
    (∑ z ∈ S, ∑ t ∈ S, w z*w t*∑ i ∈ I, B z i*B t i) =
      ∑ i ∈ I, (∑ z ∈ S, w z*B z i)^2 := by
  simp only [mul_sum]
  conv_lhs =>
    arg 2
    ext z
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun t _ => ?_
  ring

/-- Fix the first edge of a four-edge graph. The three remaining edges
have at most four incidences outside the first edge, and every outside
vertex occurs at least twice. One further edge covers all of them. -/
theorem two_edge_cover {ι : Type*} [DecidableEq ι] (V : Finset ι)
    (A : Fin 3 → Finset ι) (hs : ∀ i, A i ⊆ V)
    (hcount : ∑ i, (A i).card ≤ 4)
    (hdeg : ∀ x ∈ V, 2 ≤ ∑ i, if x ∈ A i then 1 else (0 : ℕ)) :
    ∃ i, A i = V := by
  have he : (∑ x ∈ V, ∑ i, if x ∈ A i then 1 else (0 : ℕ)) =
      ∑ i, (A i).card := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have hf : V.filter (fun x => x ∈ A i) = A i := by
      ext x
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun h => hs i h
    rw [← sum_filter, hf]
    simp
  have h := sum_le_sum hdeg
  rw [he, sum_const, smul_eq_mul] at h
  by_contra! hne
  have lt (i) : (A i).card < V.card :=
    card_lt_card (show A i ⊂ V from ⟨hs i, fun h => hne i (Subset.antisymm (hs i) h)⟩)
  have a := lt 0
  have b := lt 1
  have c := lt 2
  rw [Fin.sum_univ_three] at h hcount
  omega

/-- Nonnegative moments bound the cost of the exceptional sets after
restricting each independent coordinate to a short interval. -/
theorem stratum_cost (K : ℝ) (h : 0 < K) (m j : ℕ) :
    K^(2*(m+j)) / K^(2*j) = K^(2*m) := by
  rw [Nat.mul_add, pow_add, mul_div_cancel_right₀ _ (by positivity)]

/-- The extension-field exponents with two copies of the second moment. -/
theorem fourth_budget (m : ℕ) :
    4*m-2*m = 2*m ∧ 4*m ≤ 2*m+2*m := by omega

/-- Use a moment on any subset without incurring a second sampling loss. -/
theorem eighth_subset {ι : Type*} (I : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ I, |f i|)^8 ≤ (I.card : ℝ)^7 * ∑ i ∈ I, f i^8 := by
  have h := pow_sum_le_card_mul_sum_pow (s := I) (f := fun i => |f i|)
    (fun i _ => abs_nonneg _) 7
  simpa [Even.pow_abs (by decide : Even 8)] using h

/-- Use a moment on any subset without incurring a second sampling loss. -/
theorem sixth_subset {ι : Type*} (I : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ I, |f i|)^6 ≤ (I.card : ℝ)^5 * ∑ i ∈ I, f i^6 := by
  have h := pow_sum_le_card_mul_sum_pow (s := I) (f := fun i => |f i|)
    (fun i _ => abs_nonneg _) 5
  simpa [Even.pow_abs (by decide : Even 6)] using h

/-- A nonzero field coefficient multiplies the two scalar variables. -/
theorem scalar_orbit {F : Type*} [Field F] (u v t : F) :
    u*(t*v) = v*(t*u) := by ring

/-- Relations for varying the first and second denominators. -/
theorem denominator_orbits {F : Type*} [Field F] (u v t : F) :
    (t^2*u)*v^2 = u*(t*v)^2 ∧ (t^2*v)*u^2 = v*(t*u)^2 := by
  constructor <;> ring

/-- All rectangles within one slice carry the same scalar normalization. -/
theorem slice_square {ι κ : Type*} [DecidableEq κ] (S : Finset ι)
    (labels : Finset κ) (l : ι → κ) (b : ι → ℝ)
    (hl : ∀ z ∈ S, l z ∈ labels) :
    (∑ a ∈ labels, (∑ z ∈ S, if l z = a then b z else 0)^2) =
      ∑ z ∈ S, ∑ t ∈ S, if l z = l t then b z*b t else 0 := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, if_pos (hl z hz), if_pos (hl t ht)]

/-- Center the row of the squared product matrix. -/
theorem center (a b : ℝ) :
    (a*b)^2-1 = (a^2-1)+(b^2-1)+(a^2-1)*(b^2-1) := by ring

/-- Count a collision by first fixing its first sample pair, then its
free third sample. At most B choices for the last sample remain. -/
theorem collision_bound {ι κ : Type*} (I : Finset ι) (S : Finset κ)
    (n : ι → κ → ℕ) (B : ℕ) (hb : ∀ i ∈ I, ∀ z ∈ S, n i z ≤ B) :
    (∑ i ∈ I, ∑ z ∈ S, n i z) ≤ I.card * (S.card * B) := by
  calc
    _ ≤ ∑ _i ∈ I, ∑ _z ∈ S, B :=
      sum_le_sum fun i hi => sum_le_sum fun z hz => hb i hi z hz
    _ = _ := by simp

/-- Bound the error after squaring a nonnegative row average. -/
theorem square_error (q : ℝ) (hn : 0 ≤ q) (hb : q ≤ 16) :
    |q^2-1| ≤ 17*|q-1| := by
  rw [show q^2-1 = (q+1)*(q-1) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ q+1)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- Costs in powers of K after normalizing by the two samples. -/
theorem product_exponents :
    ((10:ℚ)*7+8)/8-12 = -9/4 ∧
    ((10:ℚ)*5+6)/6-12 = -8/3 ∧
    ((8:ℚ)*5+6)/6-8 = -1/3 ∧
    (((13:ℚ)+8)/2-13)/8 = -5/16 := by norm_num

end BitstringSieve.Mixed.ProductMatrices
