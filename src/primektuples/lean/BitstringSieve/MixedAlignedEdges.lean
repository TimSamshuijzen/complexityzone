import BitstringSieve.MixedTwoRootTail

/-!
Finite algebra for ALIGNED_EDGES.md. The maximal trace estimate and
the asymptotic arithmetic counts are outside this module.
-/
open Finset
namespace BitstringSieve.Mixed.AlignedEdges

/-- Translating the summation index while changing the two offsets preserves
all four arguments. -/
theorem translate {F : Type*} [Field F] (f : F → ℝ) (A B t x y r c : F) :
    (f (A * ((c-r) + (r-t*x))) * f (B * ((c-r) + (r-t*x)))) *
      (f (A * ((c-r) + (r-t*y))) * f (B * ((c-r) + (r-t*y)))) =
    (f (A * (c-t*x)) * f (B * (c-t*x))) *
      (f (A * (c-t*y)) * f (B * (c-t*y))) := by
  rw [show (c-r) + (r-t*x) = c-t*x by ring,
      show (c-r) + (r-t*y) = c-t*y by ring]

/-- A collision with a different translation fixes the original direction
through the determinant of two ordered root pairs. -/
theorem collision {F : Type*} [Field F] {t v x y a b r s : F}
    (hx : r-t*x = s-v*a) (hy : r-t*y = s-v*b) :
    t*(x*b-y*a) = (r-s)*(b-a) := by
  linear_combination -b * hx + a * hy

theorem forced_direction {F : Type*} [Field F] {t v x y a b r s : F}
    (hx : r-t*x = s-v*a) (hy : r-t*y = s-v*b)
    (hrs : r ≠ s) (hba : b ≠ a) :
    x*b-y*a ≠ 0 ∧ t = (r-s)*(b-a)/(x*b-y*a) := by
  have h := collision hx hy
  have hn : x*b-y*a ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h
    exact mul_ne_zero (sub_ne_zero.mpr hrs) (sub_ne_zero.mpr hba) h.symm
  exact ⟨hn, (eq_div_iff hn).2 h⟩

/-- Paying the reciprocal multiplicity counts each image exactly once. -/
theorem reciprocal_fiber {ι κ : Type*} [DecidableEq κ] (I : Finset ι)
    (f : ι → κ) (w : κ → ℝ) :
    (∑ i ∈ I, w (f i) / ((I.filter (fun j => f j = f i)).card : ℝ)) =
    ∑ y ∈ I.image f, w y := by
  rw [← sum_fiberwise_of_maps_to (fun i => mem_image_of_mem f)]
  refine sum_congr rfl fun y hy => ?_
  have hp : 0 < (I.filter fun i => f i = y).card := by
    obtain ⟨i, hi, he⟩ := mem_image.mp hy
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, he⟩⟩
  have hn : ((I.filter fun i => f i = y).card : ℝ) ≠ 0 := by positivity
  calc
    _ = ∑ _i ∈ I.filter (fun i => f i = y),
        w y / ((I.filter (fun j => f j = y)).card : ℝ) := by
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn]

/-- Interpolate the sixteenth moment carrying an inverse multiplicity and
the tenth carrying the multiplicity itself, in a common finite measure. -/
theorem interpolate {ι : Type*} (I : Finset ι) (w m g : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hm : ∀ i ∈ I, 0 < m i) :
    (∑ i ∈ I, w i * g i^13)^2 ≤
      (∑ i ∈ I, w i * (g i^16 / m i)) * ∑ i ∈ I, w i * (m i * g i^10) := by
  let a := fun i => g i^8 / Real.sqrt (m i)
  let b := fun i => Real.sqrt (m i) * g i^5
  have ha (i) (hi : i ∈ I) : a i ^ 2 = g i^16 / m i := by
    dsimp [a]
    rw [div_pow, Real.sq_sqrt (hm i hi).le]
    ring
  have hb (i) (hi : i ∈ I) : b i ^ 2 = m i * g i^10 := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (hm i hi).le]
    ring
  have hab (i) (hi : i ∈ I) : a i * b i = g i^13 := by
    dsimp [a, b]
    rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hm i hi)).ne']
    ring
  have h := DirectionLags.weighted I w a b hw
  have e (u v : ι → ℝ) (he : ∀ i ∈ I, u i = v i) :
      ∑ i ∈ I, w i * u i = ∑ i ∈ I, w i * v i :=
    sum_congr rfl fun i hi => by rw [he i hi]
  rw [e (fun i => a i * b i) _ hab, e (fun i => a i ^ 2) _ ha,
      e (fun i => b i ^ 2) _ hb] at h
  exact h

/-- A lower cutoff on the entry itself converts the thirteenth moment
into a selected fourth moment. -/
theorem fourth_cut {g T : ℝ} (ht : 0 ≤ T) (h : T ≤ g) :
    T^9 * g^4 ≤ g^13 := by
  calc
    _ ≤ g^9 * g^4 := by gcongr
    _ = _ := by ring

/-- The factorization used for the unrestricted signed bound. -/
theorem pair_power {g u a b : ℝ} (h : u^2 ≤ a*b) :
    (g^2*u^2)^39 ≤ (g^13)^6 * (u^2)^31 * (a^4*b^4)^2 := by
  calc
    _ = (g^13)^6 * (u^2)^31 * (u^2)^8 := by ring
    _ ≤ (g^13)^6 * (u^2)^31 * (a*b)^8 := by gcongr
    _ = _ := by ring

/-- The complete moment, transfer, tail, and final Hölder exponents. -/
theorem exponents :
    (24:ℚ) - 2*4 = 16 ∧
    -(7:ℚ) + 4*3 - 8 = -3 ∧
    (-(3:ℚ)-1)/2 = -2 ∧
    -(2:ℚ) + (9/2)*(2/5+1/200) = -71/400 ∧
    -(71:ℚ)/400 < -11/80 ∧
    (6:ℚ)/39 + 31/39 + 2/39 = 1 ∧
    (18:ℚ)/117 + 50/117 + 37/117 + 12/117 = 1 ∧
    -(1:ℚ) + 124/117 + 4/39 - 4/13 + (37/117)*(4/5) + (4/39)*(3/4) = 12/65 ∧
    (-(1:ℚ) + 4/5 + 12/65)/2 = -1/130 := by
  norm_num

end BitstringSieve.Mixed.AlignedEdges
