import BitstringSieve.PhasePairing

/-!
Finite steps of DIRICHLET_BOUNDS.md. The external analytic
estimates are discussed there. No RH or GRH axiom is added.
-/

open Finset
open scoped ComplexConjugate
namespace BitstringSieve.DirichletBounds
noncomputable section

/-- Summing over the starting residue keeps only the diagonal
character energies, including the principal character error. -/
theorem residue_variance {ι α : Type*} [DecidableEq ι] (I : Finset ι)
    (A : Finset α) (u : ι → α → ℂ) (z : ι → ℂ) (m : ℝ)
    (ho : ∀ i ∈ I, ∀ j ∈ I, (∑ a ∈ A, u i a * conj (u j a)) =
      if i = j then (m : ℂ) else 0) :
    ∑ a ∈ A, ‖∑ i ∈ I, z i * u i a‖^2 = m * ∑ i ∈ I, ‖z i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, map_sum, map_mul]
  have h := ForcedPrime.expansion I I A z (fun i => conj (z i))
    u (fun i a => conj (u i a)) (fun _ => 1)
  simp only [one_mul] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi]
  · rw [ho i hi i hi, if_pos rfl, mul_comm]
  · intro j hj hji
    rw [ho i hi j hj, if_neg (Ne.symm hji), mul_zero]

/-- At each translated anchor the moved coordinates contain
the same inner box and are contained in the same outer box. -/
theorem translated_box {ι : Type*} (I : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i n, 0 ≤ f i n) (U T a : ℕ) (ha : a ≤ U) :
    (∏ i ∈ I, ∑ j ∈ Ico U T, f i j) ≤
      (∏ i ∈ I, ∑ j ∈ Ico a (a+T), f i j) ∧
    (∏ i ∈ I, ∑ j ∈ Ico a (a+T), f i j) ≤
      (∏ i ∈ I, ∑ j ∈ Ico 0 (U+T), f i j) := by
  constructor <;> apply prod_le_prod (fun i _ => sum_nonneg fun j _ => hf i j) <;>
    intro i _ <;> refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hf i j) <;>
    intro j hj <;> simp only [mem_Ico] at * <;> omega

/-- The anchor may now be summed independently. -/
theorem average_anchor {ι : Type*} (I : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i n, 0 ≤ f i n) (w : ℕ → ℝ) (hw : ∀ a, 0 ≤ w a) (U T : ℕ) :
    (∑ a ∈ range U, w a) * (∏ i ∈ I, ∑ j ∈ Ico U T, f i j) ≤
      (∑ a ∈ range U, w a * ∏ i ∈ I, ∑ j ∈ Ico a (a+T), f i j) ∧
    (∑ a ∈ range U, w a * ∏ i ∈ I, ∑ j ∈ Ico a (a+T), f i j) ≤
      (∑ a ∈ range U, w a) * (∏ i ∈ I, ∑ j ∈ Ico 0 (U+T), f i j) := by
  rw [sum_mul, sum_mul]
  constructor
  · exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
      (translated_box I f hf U T a (mem_range.mp ha).le).1 (hw a)
  · exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
      (translated_box I f hf U T a (mem_range.mp ha).le).2 (hw a)

/-- Cost of replacing one short average by its residue mean
in the presence of the other factors. -/
theorem replace_factor {ι : Type*} (I : Finset ι) (f g w : ι → ℝ)
    {V M : ℝ} (hv : ∑ i ∈ I, (f i - g i)^2 ≤ V)
    (hm : ∑ i ∈ I, w i ^ 2 ≤ M) :
    ((∑ i ∈ I, f i*w i) - ∑ i ∈ I, g i*w i)^2 ≤ V*M := by
  simpa only [sub_mul, sum_sub_distrib] using
    ForcedPrime.pair_square I (fun i => f i - g i) w hv hm

/-- Charge disjoint intervals of persistent deviations to a
single bound on the integrated squared error. -/
theorem exceptional_count {ι : Type*} (I : Finset ι) (e : ι → ℝ)
    {h b v : ℝ} (he : ∀ i ∈ I, h*b^2 ≤ e i)
    (hv : ∑ i ∈ I, e i ≤ v) :
    (I.card : ℝ) * (h*b^2) ≤ v := by
  simpa using (sum_le_sum he).trans hv

/-- Flat character coefficients can add coherently. If the
columns are orthogonal, a conjugate row synthesizes one point. -/
theorem flat_input {ι α : Type*} [DecidableEq α] (I : Finset ι)
    (A : Finset α) (u : ι → α → ℂ) (K : α → ℂ) (a : α) (ha : a ∈ A)
    (m : ℂ) (ho : ∀ b ∈ A, (∑ i ∈ I, conj (u i a) * u i b) =
      if b = a then m else 0) :
    (∑ b ∈ A, K b * (∑ i ∈ I, conj (u i a) * u i b) *
      conj (∑ i ∈ I, conj (u i a) * u i b)) = K a * m * conj m := by
  rw [sum_eq_single_of_mem a ha]
  · rw [ho a ha, if_pos rfl]
  · intro b hb hba
    rw [ho b hb, if_neg hba, mul_zero, zero_mul]

/-- Selections may vary from one lifting index to another.
The natural cost is the sum of the squared cardinalities. -/
theorem selected_square {ι κ : Type*} (I : Finset ι)
    (S : ι → Finset κ) (w : ι → κ → ℂ) {M : ι → ℝ}
    (hw : ∀ i ∈ I, ∀ j ∈ S i, ‖w i j‖ ≤ M i) :
    (∑ i ∈ I, ‖∑ j ∈ S i, w i j‖^2) ≤
      ∑ i ∈ I, ((S i).card * M i)^2 := by
  refine sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (hw i hi)

/-- On large conductors the character cannot be cancelled by
multiplying by one of the small-modulus residue characters. -/
theorem small_twist {G : Type*} [Group G] (χ ψ : G →* ℂ)
    (g : G) (hg : χ g ≠ 1) (hp : ψ g = 1) :
    χ * ψ ≠ 1 := by
  intro he
  have hh := DFunLike.congr_fun he g
  simp only [MonoidHom.mul_apply, MonoidHom.one_apply, hp, mul_one] at hh
  exact hg hh

/-- A common Gauss coefficient, the two square-root bounds,
and the normalization in the weighted square. -/
theorem coordinate_exponent (x e f z b c r : ℝ) :
    -2*b - (z-c) + (x+e) + (f+b-c+r) - 2*(x+e+z+f) =
    r-b-3*z-(x+e)-f := by ring

theorem weighted_target {x e f z b r j : ℝ} (hb : 0 ≤ b)
    (hj : 2*j ≤ z+e-r-132/10000) :
    z + 2*j + (r-b-3*z-(x+e)-f) ≤ -z-x-f-132/10000 := by linarith

theorem uniform_selection {x e d : ℝ} (hx : 205/1000 ≤ x)
    (he : 3939/10000 ≤ e) (hd : 3939/10000 ≤ d) :
    2*(4898/10000:ℝ) ≤ x+d+e-132/10000 := by linarith

theorem upper_corner :
    2*(4984/10000:ℝ) = 206/1000+402/1000+402/1000-132/10000 ∧
    (608:ℝ)/1000 - 4984/10000 = 1096/10000 ∧
    4984/10000 - 3887/10000 = (1097:ℝ)/10000 := by norm_num

/-- The log-bandwidth and Gauss weights leave one reciprocal
square root per modulus, uniformly in its size. -/
theorem per_modulus (q d : ℝ) :
    -2*q + d + (q-d) = -q := by ring

end
end BitstringSieve.DirichletBounds
