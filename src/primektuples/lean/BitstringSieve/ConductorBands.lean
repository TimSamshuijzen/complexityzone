import BitstringSieve.DualWindows

/-!
See CONDUCTOR_BANDS.md. These are finite identities, norm estimates
and scale calculations. The analytic input is external to this file.
-/

open Finset
open scoped ComplexConjugate
namespace BitstringSieve.ConductorBands
noncomputable section

/-- The arithmetic progression in a lift has zero sum unless
the frequency survives the geometric sum. -/
theorem lift_sum (a z : ℂ) (n : ℕ) (hz : z^n = 1) :
    ∑ i ∈ range n, a*z^i = if z = 1 then (n:ℂ)*a else 0 := by
  rw [← mul_sum]
  split_ifs with h
  · simp [h, mul_comm]
  · have hs : (∑ i ∈ range n, z^i) * (z-1) = 0 := by
      rw [geom_sum_mul, hz, sub_self]
    rw [(mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr h), mul_zero]

/-- Separate the two Gauss transforms, with no absolute values
between the completed frequencies. -/
theorem two_gauss {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (u : ι → ℂ) (v : κ → ℂ) (A : ι → ℂ) (B : κ → ℂ)
    (c x y g : ℂ)
    (hx : ∑ i ∈ I, u i*A i = x*g) (hy : ∑ j ∈ J, v j*B j = y*g) :
    (∑ i ∈ I, ∑ j ∈ J, c*u i*v j*(A i*B j)) = g^2*(c*x*y) := by
  calc
    _ = c * (∑ i ∈ I, u i*A i) * (∑ j ∈ J, v j*B j) := by
      rw [mul_sum (s := I), sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [hx, hy]; ring

theorem unit_phase (z : ℂ) (h : ‖z‖ = 1) :
    conj z * z = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

/-- Retaining all the product residues in a primitive component
recovers its coefficient exactly. -/
theorem recombine {α : Type*} (A : Finset α) (phase x : α → ℂ)
    (h : ∀ a ∈ A, ‖phase a‖ = 1) :
    ∑ a ∈ A, conj (phase a) * (phase a * x a) = ∑ a ∈ A, x a := by
  refine sum_congr rfl fun a ha => ?_
  rw [← mul_assoc, unit_phase _ (h a ha), one_mul]

/-- A mask on the product argument costs its squared norm. The
primitive characters may be a proper subset of the full basis. -/
theorem mask_energy {ι α : Type*} [DecidableEq ι] (I J : Finset ι)
    (A : Finset α) (u : ι → α → ℂ) (b phase : ι → ℂ)
    (w : ℝ) (hw : 0 ≤ w) (hj : J ⊆ I)
    (ho : ∀ i ∈ I, ∀ j ∈ I, (∑ a ∈ A, u i a * conj (u j a)) =
      if i = j then (w : ℂ) else 0)
    (hp : ∀ i ∈ J, ‖phase i‖ = 1) :
    w * (∑ i ∈ J, ‖phase i*b i‖^2) ≤
      ∑ a ∈ A, ‖∑ i ∈ I, b i*u i a‖^2 := by
  rw [GaussPair.energy I A b u w ho, GaussPair.phase_energy J phase b hp]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hj (fun _ _ _ => sq_nonneg _)) hw

/-- The original quotient of characters and the product used in
the large sieve have equal absolute values after conjugating
the coefficients of the first polynomial. -/
theorem quotient_product {ι κ : Type*} (I : Finset ι) (K : Finset κ)
    (b u : ι → ℂ) (c v : κ → ℂ) :
    ‖(∑ i ∈ I, b i * conj (u i)) * ∑ j ∈ K, c j * v j‖ =
    ‖∑ i ∈ I, ∑ j ∈ K, (conj (b i)*c j)*(u i*v j)‖ := by
  have he : (∑ i ∈ I, ∑ j ∈ K, (conj (b i)*c j)*(u i*v j)) =
      conj (∑ i ∈ I, b i * conj (u i)) * (∑ j ∈ K, c j * v j) := by
    simp only [map_sum, map_mul, starRingEnd_self_apply]
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [he, norm_mul, norm_mul, RCLike.norm_conj]

/-- Collect the product coefficients without a uniform bound
on the individual number of representations beyond D. -/
theorem convolution_norm {ι : Type*} (I : Finset ι) (T : Finset ℕ)
    (f : ι → ℕ) (b : ι → ℂ) (D : ℕ)
    (hf : ∀ i ∈ I, f i ∈ T)
    (hd : ∀ t ∈ T, (I.filter fun i => f i = t).card ≤ D)
    (hb : ∀ i ∈ I, ‖b i‖ ≤ 1) :
    ∑ t ∈ T, ‖∑ i ∈ I with f i = t, b i‖^2 ≤ (D:ℝ)*I.card := by
  refine le_trans (ThreePrimeIndices.grouped_norm I T f b D hf hd) ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∑ _i ∈ I, (1:ℝ)^2 :=
      sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hb i hi) 2
    _ = _ := by simp

/-- A bilinear energy bound summed over arbitrary residue classes. -/
theorem sparse_energy {α : Type*} (A : Finset α) (b c : α → ℂ)
    {B C : ℝ} (hb : ∑ i ∈ A, ‖b i‖^2 ≤ B) (hc : ∑ i ∈ A, ‖c i‖^2 ≤ C) :
    ‖∑ i ∈ A, b i*c i‖^2 ≤ B*C := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le A
    (fun i => b i * c i)) 2
  simp only [norm_mul] at h
  exact h.trans (ForcedPrime.pair_square A (fun i => ‖b i‖) (fun i => ‖c i‖) hb hc)

/-- The two stationary congruences in the prime-power calculation,
after clearing unit denominators. -/
theorem critical_point {R : Type*} [CommRing R] (x y a : R)
    (hx : IsUnit x) (hy : IsUnit y)
    (h₁ : x^2*y = a) (h₂ : x*y^2 = a) : x = y ∧ x^3 = a := by
  have he : x = y := by
    apply (hx.mul hy).mul_right_inj.mp
    linear_combination h₁ - h₂
  exact ⟨he, by rw [← h₁, ← he]; ring⟩

theorem inverse_taylor {R : Type*} [CommRing R] (a b : R) :
    (1+a)*(1+b)*(1-a-b+a^2+a*b+b^2) =
    1 + a^3 + b^3 + a^2*b + a*b^2 + a^3*b + a^2*b^2 + a*b^3 := by ring

/-- Only characteristics two and three need the crude bound. -/
theorem hessian (z : ℤ) : (2*z)*(2*z)-z*z = 3*z^2 := by ring

open ThreePrimeIndices

theorem lift_repetition (x f b c : ℝ) :
    b/2-c-(x+f+b-c)/2 = -(x+f)/2-c/2 := by ring

theorem lift_target {x f b c : ℝ} (hc : 133/10000 ≤ c) :
    b/2-c-(x+f+b-c)/2 < -(x+f)/2-66/10000 := by
  rw [lift_repetition]
  linarith

theorem lift_zero (s : Scales) (hd : 3939/10000 ≤ s.d)
    {b c : ℝ} (h : b ≤ c) :
    b/2-c-(s.x+s.d+s.ρ-c)/2 < -(s.x+s.f)/2-66/10000 := by
  linarith [s.sizes.2.2, s.rlo]

theorem lift_spectral (s : Scales) (hd : 3939/10000 ≤ s.d) (he : 3939/10000 ≤ s.e)
    {b c : ℝ} (hb : 0 ≤ b) (h : b ≤ c) :
    b/2-c+(s.x-s.d-s.e-s.ρ-b+c)/4-(s.f+b-c)/2+
      max 0 (s.f+b-c-s.x)/2 + max 0 (s.d+s.ρ-c-s.e-b-s.x)/4 +
      7/64*max 0 (s.d+s.ρ-c-s.x) < -(s.x+s.f)/2-66/10000 := by
  have h₁ : max 0 (s.f+b-c-s.x) ≤ 10/1000 :=
    max_le (by norm_num) (by linarith [s.sizes.2.2, s.xlo])
  have h₂ : max 0 (s.d+s.ρ-c-s.e-b-s.x) ≤ 0 :=
    max_le le_rfl (by linarith [s.dhi, s.xlo, s.rhi])
  have h₃ : max 0 (s.d+s.ρ-c-s.x) ≤ 198/1000 :=
    max_le (by norm_num) (by linarith [s.dhi, s.xlo, s.rhi])
  linarith [s.xhi, s.rlo]

theorem large_gap (s : Scales) {c : ℝ} (hc : 23/100 ≤ c) :
    -c < -(s.x+s.f)/2-66/10000 := by
  linarith [s.xhi, s.sizes.2.2]

theorem sieve_length (s : Scales) (hd : 3939/10000 ≤ s.d)
    {c : ℝ} (hc : c ≤ 133/10000) :
    s.x+s.e+s.f < 2*(s.x+s.d+s.ρ-c) := by
  linarith [s.xlo, s.ehi, s.sizes.2.2, s.rlo]

/-- The exponents of the projected norm and of the multiplicative
large sieve give the advertised bound after normalization. -/
theorem sieve_normalization (y z f b c n : ℝ) :
    -b-y-z-f + ((n-(z-c)) + (2*(z-c)+y+f+b-c))/2 =
    -c-b/2 + (n-z-y-f)/2 := by ring

theorem sparse_budget {x y z f n : ℝ}
    (hn : n ≤ z+y-x-133/10000) :
    (n-z-y-f)/2 < -(x+f)/2-66/10000 := by linarith

theorem per_modulus (s : Scales) (he : 3939/10000 ≤ s.e) :
    3806/10000 ≤ s.e-133/10000 := by linarith

theorem corner :
    (206:ℝ)/1000+402/1000+402/1000-133/10000 = 9967/10000 ∧
    (402:ℝ)/1000-133/10000 = 3887/10000 := by norm_num

end
end BitstringSieve.ConductorBands
