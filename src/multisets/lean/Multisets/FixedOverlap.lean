import Multisets.FixedWeights

/-!
# Overlap of translated shift polynomials

Two translated copies can interact only when m-2a = n-2b. If their
coefficients have nonnegative real scalar product at each overlap,
the full energy dominates the sum of the diagonal terms.
-/

open Filter Topology Finset AddCircle
open scoped InnerProductSpace ComplexConjugate

namespace Multisets.PrimeFourier

variable {x η : ℝ} {S : Finset ℕ} {c : S → ℂ}

/-- Compatible phases where translated shift spectra intersect. -/
def Compatible (x η : ℝ) (c : S → ℂ) : Prop :=
  ∀ i j : S, ∀ a ∈ active x η, ∀ b ∈ active x η,
    (i.val:ℤ) - 2*a = (j.val:ℤ) - 2*b → 0 ≤ (conj (c i) * c j).re

theorem compatible_nonnegative (x η : ℝ) (u : S → ℝ) (hu : ∀ i, 0 ≤ u i) :
    Compatible x η (fun i => (u i:ℂ)) := by
  intro i j _ _ _ _ _
  rw [Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_nonneg (hu i) (hu j)

/-- In particular, arbitrary complex coefficients are allowed for a
collection of disjoint translates. -/
def Separated (x η : ℝ) (S : Finset ℕ) : Prop :=
  ∀ i j : S, ∀ a ∈ active x η, ∀ b ∈ active x η,
    (i.val:ℤ) - 2*a = (j.val:ℤ) - 2*b → i = j

theorem Separated.compatible (h : Separated x η S) (c : S → ℂ) : Compatible x η c := by
  intro i j a ha b hb he
  rw [h i j a ha b hb he,mul_comm,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  exact sq_nonneg _

theorem separated_of_spacing (h : ∀ i j : S, i ≠ j → η*x/2 ≤ |(i.val:ℝ) - j.val|) :
    Separated x η S := by
  intro i j a ha b hb he
  by_contra hn
  obtain ⟨ha₁,ha₂⟩ := (mem_filter.mp ha).2
  obtain ⟨hb₁,hb₂⟩ := (mem_filter.mp hb).2
  have he' : (i.val:ℝ) - 2*a = (j.val:ℝ) - 2*b := by exact_mod_cast he
  exact (not_lt_of_ge (h i j hn)) (abs_lt.mpr ⟨by linarith, by linarith⟩)

private noncomputable def translated (x η : ℝ) (m : ℕ) : Signal :=
  star (shifts x η) * fourier (m:ℤ)

private theorem translated_eq (x η : ℝ) (m : ℕ) :
    translated x η m =
      ∑ a ∈ active x η, (Real.log a : ℂ) • fourier ((m:ℤ) - 2*a) := by
  rw [translated,shifts_active,star_sum,sum_mul]
  apply sum_congr rfl
  intro a _
  ext1 t
  simp only [tone,ContinuousMap.mul_apply,ContinuousMap.smul_apply,ContinuousMap.star_apply,
    smul_eq_mul,Complex.star_def,map_mul,Complex.conj_ofReal,Nat.cast_mul,Nat.cast_ofNat,
    sub_eq_add_neg,fourier_add,fourier_neg]
  ring

private theorem translated_norm (x η : ℝ) (m : ℕ) :
    ‖asL2 (translated x η m)‖^2 = ‖asL2 (shifts x η)‖^2 := by
  rw [l2_integral,l2_integral]
  congr 1
  funext t
  simp only [translated,ContinuousMap.mul_apply,ContinuousMap.star_apply,norm_mul,norm_star,
    show ‖fourier (m:ℤ) t‖ = 1 from Circle.norm_coe _,mul_one]

private theorem overlap_nonneg (hx : 0 < x) (h : Compatible x η c) (i j : S) :
    0 ≤ (⟪c i • asL2 (translated x η i.val),c j • asL2 (translated x η j.val)⟫_ℂ).re := by
  rw [translated_eq,translated_eq,map_sum,map_sum,Finset.smul_sum,Finset.smul_sum,
    sum_inner,Complex.re_sum]
  apply sum_nonneg
  intro a ha
  rw [inner_sum,Complex.re_sum]
  apply sum_nonneg
  intro b hb
  have hl (p : ℕ) (hp : p ∈ active x η) : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast ((mem_primesTo hx.le).mp (mem_filter.mp hp).1).1.one_lt.le)
  have he := orthonormal_iff_ite.mp (orthonormal_fourier (T := 1))
    ((i.val:ℤ) - 2*a) ((j.val:ℤ) - 2*b)
  change ⟪asL2 (fourier _),asL2 (fourier _)⟫_ℂ = _ at he
  rw [map_smul,map_smul,inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,
    he,Complex.conj_ofReal]
  split
  · rename_i hab
    rw [show conj (c i) * (c j * (↑(Real.log a) * (↑(Real.log b) * (1:ℂ)))) =
        (conj (c i)*c j) * ↑(Real.log a * Real.log b) by rw [Complex.ofReal_mul]; ring,
        Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero]
    exact mul_nonneg (h i j a ha b hb hab) (mul_nonneg (hl a ha) (hl b hb))
  · simp

theorem compatible_energy (hx : 0 < x) (h : Compatible x η c) :
    ‖asL2 (shifts x η)‖^2 * (∑ i, ‖c i‖^2) ≤
      ‖asL2 (star (shifts x η) * poly S c)‖^2 := by
  let v (i : S) := c i • asL2 (translated x η i.val)
  have he : asL2 (star (shifts x η) * poly S c) = ∑ i, v i := by
    simp only [v,translated,poly,mul_sum,mul_smul_comm,map_sum,map_smul]
  have hi (z : Signal) :
      ‖asL2 z‖^2 = (⟪asL2 z,asL2 z⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_re _).symm.trans (by rw [Complex.ofReal_pow]; rfl)
  rw [hi (star (shifts x η) * poly S c),he,sum_inner,Complex.re_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [inner_sum,Complex.re_sum]
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j => (⟪v i,v j⟫_ℂ).re)
    (fun j _ => overlap_nonneg hx h i j) (mem_univ i))
  dsimp only
  rw [inner_self_eq_norm_sq_to_K]
  change _ = ((‖v i‖:ℂ)^2).re
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  unfold v
  rw [norm_smul,mul_pow,translated_norm,mul_comm]

end Multisets.PrimeFourier
