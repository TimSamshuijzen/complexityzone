import BitstringSieve.ConductorBands

/-!
See PHASE_PAIRING.md. These finite lemmas cover the paired
transforms, the shifted correlation and the exponents. The
analytic estimates in the note are outside this module.
-/

open Finset
open scoped ComplexConjugate
namespace BitstringSieve.PhasePairing
noncomputable section

/-- Pair the two primitive expansions before estimating their
sizes. Only the original additive Fourier coefficient remains. -/
theorem cancel_phases {ι α : Type*} [DecidableEq ι] (I : Finset ι)
    (A : Finset α) (u : ι → α → ℂ) (c v r : ι → ℂ) (n : ℂ)
    (ho : ∀ i ∈ I, ∀ j ∈ I, (∑ a ∈ A, u i a * conj (u j a)) =
      if i = j then n else 0)
    (hv : ∀ i ∈ I, ‖v i‖ = 1) :
    (∑ a ∈ A, (∑ i ∈ I, (v i*c i)*u i a) *
      (∑ j ∈ I, (conj (v j)*r j)*conj (u j a))) =
      n * ∑ i ∈ I, c i*r i := by
  have he := ForcedPrime.expansion I I A (fun i => v i*c i)
    (fun j => conj (v j)*r j) u (fun j a => conj (u j a)) (fun _ => 1)
  simp only [one_mul] at he
  rw [he, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi]
  · rw [ho i hi i hi, if_pos rfl]
    linear_combination (n*c i*r i) * ConductorBands.unit_phase (v i) (hv i hi)
  · intro j hj hji
    rw [ho i hi j hj, if_neg (Ne.symm hji), mul_zero]

/-- Summing over the shifts recovers a single positive square. -/
theorem all_shifts {G : Type*} [Group G] [Fintype G] (g w : G → ℂ) :
    (∑ t : G, ∑ x : G, g (t*x)*conj (g x)*(w (t*x)*conj (w x))) =
      ((‖∑ x : G, g x*w x‖^2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun t => ?_
  simp only [show (Equiv.mulRight x) t = t*x from rfl, map_mul]
  ring

theorem center {G : Type*} [Group G] [Fintype G] (g w m : G → ℂ) :
    (∑ t : G, ∑ x : G, (g (t*x)*conj (g x)-m t)*(w (t*x)*conj (w x))) =
      ((‖∑ x : G, g x*w x‖^2 : ℝ) : ℂ) -
        ∑ t : G, m t * ∑ x : G, w (t*x)*conj (w x) := by
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  rw [all_shifts]

theorem shift_energy {G : Type*} [Group G] [Fintype G] (w : G → ℂ) (t : G) :
    ‖∑ x : G, w (t*x)*conj (w x)‖ ≤ ∑ x : G, ‖w x‖^2 := by
  have he : (∑ x : G, ‖w (t*x)‖^2) = ∑ x : G, ‖w x‖^2 :=
    Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun _ => rfl
  have hu : (∑ x : G, ‖conj (w x)‖^2) = ∑ x : G, ‖w x‖^2 := by simp
  have h := ConductorBands.sparse_energy univ (fun x => w (t*x))
    (fun x => conj (w x)) he.le hu.le
  rw [← sq] at h
  exact le_of_sq_le_sq h (sum_nonneg fun _ _ => sq_nonneg _)

/-- Cauchy in the outer variable keeps the whole square in each
modulus. No second application in the modulus is required. -/
theorem outer_square {ι κ : Type*} (I : Finset ι) (K : Finset κ)
    (a h : ι → κ → ℂ) (B : ℝ)
    (ha : ∀ i ∈ I, ∑ j ∈ K, ‖a i j‖^2 ≤ B) :
    (∑ i ∈ I, ‖∑ j ∈ K, a i j*h i j‖^2) ≤
       B * ∑ i ∈ I, ∑ j ∈ K, ‖h i j‖^2 := by
  rw [mul_sum]
  exact sum_le_sum fun i hi =>
    ConductorBands.sparse_energy K (a i) (h i) (ha i hi) le_rfl

/-- The factor left by the two successive divisibility tests. -/
theorem two_lifts (h k l a g r h' k' k'' : ℕ)
    (hh : h = g*r*h') (hl : k = l*k') (ha : k' = a*k'') :
    h*k = (g*l)*(r*a)*(h'*k'') := by
  rw [hh, hl, ha]
  ring

/-- Moving a fixed multiplier to the level leaves just one
copy of it in the common inverse. -/
theorem shared_inverse {n b u p r i : ℤ}
    (hi : n ∣ b*p*r*u*i-1) :
    n ∣ b*u*p*(r*i)-1 ∧ n ∣ b*u*r*(p*i)-1 := by
  constructor <;> convert hi using 1 <;> ring

/-- A support bound also applies to inputs selected after
seeing the modulus. -/
theorem harmonic_norm {ι : Type*} (I : Finset ι) (a : ι → ℂ) {T : ℝ}
    (h : ∑ i ∈ I, ‖a i‖^2 ≤ T) :
    (∑ i ∈ I, ‖a i‖)^2 ≤ (I.card:ℝ)*T := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (I.card:ℝ)))
  simpa using sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => ‖a i‖)

open ThreePrimeIndices

/-- All the exponents here are for the square, with its common
factor 1/Z removed. D = X^d is the total conductor index and
B = X^b the product of the two inclusion-exclusion divisors. -/
theorem restored_scale (x e f z b d : ℝ) :
    d + (z-d) + 2*(e+x+(f+b-d)) - 2*(b+x+e+f+z) =
      -z-2*d := by ring

theorem repeated_scale (x f b d : ℝ) :
    -2*d - (x+(f+b-d)) = -(x+f) - b - d := by ring

theorem repeated_target {x f b d : ℝ} (h : 132/10000 ≤ b+d) :
    -2*d - (x+(f+b-d)) ≤ -(x+f) - 132/10000 := by
  rw [repeated_scale]
  linarith

theorem zero_target (s : Scales) (hd : 3939/10000 ≤ s.d)
    {d : ℝ} (h : 0 ≤ d) :
    -2*d-(s.x+s.d+s.ρ-d) < -(s.x+s.f) - 132/10000 := by
  linarith [s.sizes.2.2, s.rlo]

theorem spectral_scale (x e f z b d : ℝ) :
    -2*d + b + x + (z-d-e)/2 - (z-d) - (f+b-d) + (x+f) =
    2*x - (z+e)/2 - d/2 := by ring

theorem spectral_budget (s : Scales) (hd : 3939/10000 ≤ s.d)
    (he : 3939/10000 ≤ s.e) {b d : ℝ} (hb : 0 ≤ b) (h : b ≤ d) :
    2*s.x - (s.x+s.d+s.ρ+s.e)/2 - d/2 +
      max 0 (s.f+b-d-s.x)/2 + max 0 (s.f-d-s.x)/2 +
      max 0 (s.d+s.ρ-d-s.e-s.x-b)/2 +
      7/32 * max 0 (s.d+s.ρ-d-b-s.x) < -30/1000 := by
  have h₁ : max 0 (s.f+b-d-s.x) ≤ 10/1000 :=
    max_le (by norm_num) (by linarith [s.sizes.2.2, s.xlo])
  have h₂ : max 0 (s.f-d-s.x) ≤ 10/1000 :=
    max_le (by norm_num) (by linarith [s.sizes.2.2, s.xlo])
  have h₃ : max 0 (s.d+s.ρ-d-s.e-s.x-b) ≤ 0 :=
    max_le le_rfl (by linarith [s.dhi, s.xlo, s.rhi])
  have h₄ : max 0 (s.d+s.ρ-d-b-s.x) ≤ 198/1000 :=
    max_le (by norm_num) (by linarith [s.dhi, s.xlo, s.rhi])
  linarith [s.xhi, s.rlo]

theorem long_index (s : Scales) {d : ℝ} (hd : 23/100 ≤ d) :
    -2*d < -(s.x+s.f) - 30/1000 := by
  linarith [s.sizes.2.2, s.xhi]

theorem inverse_interval (s : Scales) (hd : 3939/10000 ≤ s.d)
    (he : 3939/10000 ≤ s.e) {d : ℝ} (h : 0 ≤ d) (hu : d ≤ 23/100) :
    (s.x+s.d+s.ρ-d)/2+s.f < s.x+s.e ∧
    s.f < s.x+s.d+s.ρ-d := by
  constructor <;> linarith [s.xhi, s.xlo, s.dhi, s.rhi, s.rlo, s.sizes.2.2]

theorem smooth_budget {x f b : ℝ} (h : x+132/10000 ≤ f+2*b) :
    -2*b-2*f ≤ -(x+f)-132/10000 := by linarith

theorem harmonic_budget (s : Scales) (hd : 3939/10000 ≤ s.d)
    (he : 3939/10000 ≤ s.e) :
    1575/10000 + max (-(s.x+s.d+s.ρ)) (s.d+s.ρ-s.x-2*s.e) <
      -(s.x+s.f) - 132/10000 := by
  rcases le_total (-(s.x+s.d+s.ρ)) (s.d+s.ρ-s.x-2*s.e) with h|h
  · rw [max_eq_right h]
    linarith [s.dhi, s.rhi, s.sizes.2.2]
  · rw [max_eq_left h]
    linarith [s.rlo, s.sizes.2.2]

theorem high_corner :
    (206:ℝ)/1000 + 132/10000 - 213/1000 = 62/10000 ∧
    (206:ℝ)/1000 + 132/10000 ≤ 213/1000 + 2*(31/10000) ∧
    (402:ℝ)/1000 - 213/1000 - 133/10000 = 1757/10000 := by norm_num

end
end BitstringSieve.PhasePairing
