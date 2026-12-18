import BitstringSieve.JointFactors

/-!
Finite identities and rational budgets for DUAL_WINDOWS.md.
The Poisson and spectral estimates in the note are outside Lean.
-/

open Finset
open scoped ComplexConjugate
namespace BitstringSieve.DualWindows
noncomputable section

/-- Finite Fourier inversion against a periodic kernel. The index
type can be a pair of residues. Normalization is in the inverse. -/
theorem completion {ι κ : Type*} (I : Finset ι) (K : Finset κ)
    (w p : ι → ℂ) (b : κ → ℂ) (e : ι → κ → ℂ)
    (hi : ∀ i ∈ I, w i = ∑ t ∈ K, b t * e i t) :
    ∑ i ∈ I, w i * p i = ∑ t ∈ K, b t * ∑ i ∈ I, e i t * p i := by
  simp_rw [mul_sum]
  rw [sum_comm (s := K)]
  refine sum_congr rfl fun i h => ?_
  rw [hi i h, sum_mul]
  simp only [mul_assoc]

/-- Energy before taking absolute values. This retains the
off-diagonal terms until orthogonality has been applied. -/
theorem gram {ι κ : Type*} (I : Finset ι) (K : Finset κ)
    (b : κ → ℂ) (e : ι → κ → ℂ) :
    (∑ i ∈ I, (∑ t ∈ K, b t * e i t) * conj (∑ t ∈ K, b t * e i t)) =
      ∑ t ∈ K, ∑ s ∈ K, b t * conj (b s) *
        ∑ i ∈ I, e i t * conj (e i s) := by
  conv_rhs => rw [sum_comm]
  simp only [map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm (s := I)]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm (s := I)]
  refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_
  ring

theorem energy {ι κ : Type*} [DecidableEq κ]
    (I : Finset ι) (K : Finset κ) (b : κ → ℂ) (e : ι → κ → ℂ) (c : ℂ)
    (ho : ∀ t ∈ K, ∀ s ∈ K,
      ∑ i ∈ I, e i t * conj (e i s) = if t = s then c else 0) :
    (∑ i ∈ I, (∑ t ∈ K, b t * e i t) * conj (∑ t ∈ K, b t * e i t)) =
       (∑ t ∈ K, b t * conj (b t)) * c := by
  rw [gram, sum_mul]
  refine sum_congr rfl fun t ht => ?_
  rw [sum_eq_single_of_mem t ht, ho t ht t ht, if_pos rfl]
  intro s hs hne
  rw [ho t ht s hs, if_neg (Ne.symm hne), mul_zero]

/-- Independent oscillations in two coordinates have a product Gram matrix. -/
theorem tensor_gram {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (a b : ι → ℂ) (c d : κ → ℂ) :
    (∑ i ∈ I, ∑ j ∈ J, (a i * c j) * conj (b i * d j)) =
      (∑ i ∈ I, a i * conj (b i)) * ∑ j ∈ J, c j * conj (d j) := by
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul]
  ring

/-- The projections onto either axis and the complementary product
partition even the modes lying in both strips. -/
theorem split_axes (u v : ℂ) : u + v - u*v + (1-u)*(1-v) = 1 := by ring

/-- The inner weights can be exchanged between the two representations
of the cross product. -/
theorem cross_products (U K : Finset ℕ) (b : ℕ → ℝ) :
    (∑ u ∈ U, ∑ v ∈ U, ∑ k ∈ K, ∑ l ∈ K,
       if k*v = l*u then b u * b v else 0) =
    ∑ u ∈ U, ∑ k ∈ K, ∑ v ∈ U, ∑ l ∈ K,
       if k*u = l*v then b u * b v else 0 := by
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm (s := K)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by simp [eq_comm]

/-- Product multiplicity controls the weighted, rather than unweighted,
repeated-ratio contribution. -/
theorem weighted_repetitions {ι : Type*} (I : Finset ι) (T : Finset ℕ)
    (f : ι → ℕ) (b : ι → ℝ) (D : ℕ) (hf : ∀ i ∈ I, f i ∈ T)
    (hd : ∀ t ∈ T, (I.filter fun i => f i = t).card ≤ D) :
    (∑ i ∈ I, ∑ j ∈ I, if f i = f j then b i * b j else 0) ≤
      (D:ℝ) * ∑ i ∈ I, b i ^ 2 := by
  have he : (∑ i ∈ I, ∑ j ∈ I, if f i = f j then b i * b j else 0) =
      ∑ t ∈ T, (∑ i ∈ I with f i = t, b i)^2 := by
    simp only [sq, sum_filter, sum_mul, mul_sum]
    rw [sum_comm (s := T)]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_single_of_mem (f i) (hf i hi)]
    · simp [eq_comm, mul_comm]
    · intro t _ h
      simp [Ne.symm h]
  rw [he]
  have h := ThreePrimeIndices.grouped_norm I T f (fun i => (b i : ℂ)) D hf hd
  simpa only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

/-- The area after the Fourier cut, with two independently
variable side lengths. -/
theorem rectangle_scale (a b l r : ℝ) :
    (a+l)+(b+r) - (l+r) = a+b := by ring

/-- Summing the cross terms costs only one copy of the
multiplicity. The exponent after the square root is independent
of the enlarged spatial support. -/
theorem weighted_diagonal (x b f : ℝ) :
    ((b - (x-b+133/10000)) + f)/2 - (b+f) =
    -(x+f)/2 - 665/100000 := by ring

open ThreePrimeIndices

theorem diagonal_budget (s : Scales) :
    s.base - (s.x+s.f)/2 - 66/10000 ≤ 99991/100000 := by
  unfold Scales.base
  linarith [s.xhi, s.blo, s.rhi, s.fhi, s.dhi, s.ehi]

theorem zero_dual (s : Scales) (hd : 3939/10000 ≤ s.d) :
    8/1000 - (s.x+s.d+s.ρ)/2 < -(s.x+s.f)/2 - 66/10000 := by
  linarith [s.rlo, s.sizes.2.2]

/-- On dyadic pieces, i and j measure the loss of length
relative to the full inner and outer supports. -/
theorem spectral_terms (s : Scales) (hd : 3939/10000 ≤ s.d)
    (he : 3939/10000 ≤ s.e) {i j w y : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hw : w+i = s.x+213/10000) (hy : s.x+s.e+213/10000 ≤ y+i+j) :
    max 0 (s.f-w) ≤ i ∧
    max 0 (s.x+s.d+s.ρ-y-w) ≤ 2*i+j ∧
    max 0 (s.x+s.d+s.ρ-2*w) ≤ s.d+s.ρ-s.x-426/10000+2*i := by
  refine ⟨max_le hi ?_, max_le (by linarith) ?_, max_le ?_ ?_⟩
  · linarith [s.sizes.2.2, s.xlo]
  · linarith [s.xlo, s.dhi, s.rhi]
  · linarith [s.xhi, s.rlo]
  · linarith

theorem spectral_budget (s : Scales) (hd : 3939/10000 ≤ s.d)
    (he : 3939/10000 ≤ s.e) {i j w y : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hw : w+i = s.x+213/10000) (hy : s.x+s.e+213/10000 ≤ y+i+j) :
    8/1000-i-j + (3*w-y-(s.x+s.d+s.ρ))/4 - s.f/2 +
      max 0 (s.f-w)/2 + max 0 (s.x+s.d+s.ρ-y-w)/4 +
      7/64 * max 0 (s.x+s.d+s.ρ-2*w) < -(s.x+s.f)/2 - 66/10000 := by
  obtain ⟨h₁,h₂,h₃⟩ := spectral_terms s hd he hi hj hw hy
  linarith [s.xhi, s.rlo, s.rhi]

/-- A second moment bound controls every finite collection of
exceptional twists. -/
theorem exceptional_count {ι : Type*} (I : Finset ι) (g : ι → ℝ)
    (c M : ℝ) (hc : 0 < c) (h : ∑ i ∈ I, g i ^ 2 ≤ M) :
    ((I.filter fun i => c ≤ |g i|).card : ℝ) ≤ M / c^2 := by
  rw [le_div_iff₀ (by positivity : 0 < c^2)]
  let J := I.filter fun i => c ≤ |g i|
  calc
    _ = ∑ _i ∈ J, c^2 := by simp [J]
    _ ≤ ∑ i ∈ J, g i ^ 2 := by
      refine sum_le_sum fun i hi => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ hc.le (mem_filter.mp hi).2 2
    _ ≤ ∑ i ∈ I, g i ^ 2 := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ M := h

theorem exceptional_area (x f : ℝ) :
    -(x+f) - 2*(-(x+f)/2 - 66/10000) = 132/10000 := by ring

theorem mean_gain {u v : ℝ} (h : 133/10000 ≤ u+v) :
    -(u+v)/2 < -(66:ℝ)/10000 := by linarith

theorem twist_ranges {t : ℝ} (h : t ≤ 134/10000) :
    132/10000 - 2*(134/10000 : ℝ) = -136/10000 ∧
    t < 39/1000 := by constructor <;> linarith

end
end BitstringSieve.DualWindows
