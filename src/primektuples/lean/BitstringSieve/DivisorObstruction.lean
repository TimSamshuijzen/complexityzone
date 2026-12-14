import BitstringSieve.GroupedFactors
import Mathlib.GroupTheory.Perm.Sign

/-!
See DIVISOR_OBSTRUCTION.md. The permutation sum vanishes if there
are two unexposed labels. The tensor perturbation preserves every
test which fails to see one coordinate and can change the prime test.
-/

open Finset Equiv
namespace BitstringSieve.DivisorObstruction
noncomputable section

/-- Precomposing by the transposition of two invisible labels changes
the sign and leaves the observation unchanged. -/
theorem hidden_labels {α : Type*} [Fintype α] [DecidableEq α]
    (visible : Finset α) {a b : α} (ha : a ∉ visible) (hb : b ∉ visible)
    (hne : a ≠ b) (f : Equiv.Perm α → ℤ)
    (hf : ∀ σ τ : Equiv.Perm α, (∀ i ∈ visible, σ i = τ i) → f σ = f τ) :
    ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℤ) * f σ = 0 := by
  let w (σ : Equiv.Perm α) := (Equiv.Perm.sign σ : ℤ) * f σ
  have hw (σ : Equiv.Perm α) : w (σ * swap a b) = -w σ := by
    have hc : f (σ * swap a b) = f σ := by
      refine hf _ _ fun i hi => ?_
      have hia : i ≠ a := by rintro rfl; contradiction
      have hib : i ≠ b := by rintro rfl; contradiction
      simp [Equiv.swap_apply_of_ne_of_ne hia hib]
    simp [w, hc, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
  have hs : (∑ σ, w σ) = -∑ σ, w σ := by
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight (swap a b)) _ _ fun σ => ?_
    change w σ = -w (σ * swap a b)
    rw [hw, neg_neg]
  change ∑ σ, w σ = 0
  omega

/-- Three labels give five possible partitions. The prime state carries
weight two, the three semiprime states minus one each, the triple one. -/
theorem triple {A : Type*} [CommRing A] (c x y z : A) :
    2*c - (c+x) - (c+y) - (c+z) + (c+x+y+z) = 0 := by ring

/-- No exposed product containing all but at most one label can fit. -/
theorem exposure {s t θ : ℝ} (h : 1 ≤ s+t) (hmax : t < 1-θ) :
    θ < s := by linarith

section Tensor
variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]

theorem separated (f g : ι → α → ℝ) :
    ∑ a : ι → α, (∏ i, f i (a i)) * ∏ i, g i (a i) =
      ∏ i, ∑ x, f i x * g i x := by
  rw [Fintype.prod_sum (κ := fun _ : ι => α)]
  simp_rw [prod_mul_distrib]

/-- An arbitrary test on every other coordinate can be expanded as
a sum over their point indicators. -/
theorem invisible (f g : ι → α → ℝ) (i : ι)
    (h : ∑ x, f i x * g i x = 0) :
    ∑ a : ι → α, (∏ j, f j (a j)) * ∏ j, g j (a j) = 0 := by
  rw [separated]
  exact prod_eq_zero (mem_univ i) h

omit [DecidableEq ι] in
theorem positive (f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    0 ≤ 1 + ∏ i, f i ∧ 0 ≤ 1 - ∏ i, f i := by
  have h : |∏ i, f i| ≤ 1 := by
    rw [abs_prod]
    exact prod_le_one (fun i _ => abs_nonneg _) (fun i _ => hf i)
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor <;> linarith

theorem detectable (f g : ι → α → ℝ)
    (h : ∀ i, 0 < ∑ x, f i x * g i x) :
    0 < ∑ a : ι → α, (∏ j, f j (a j)) * ∏ j, g j (a j) := by
  rw [separated]
  exact prod_pos fun i _ => h i

/-- The arithmetic obstruction gives an absolute approximation bound
against every test having zero correlation with the perturbation. -/
theorem absolute_bound (f : ι → α → ℝ) (P G : (ι → α) → ℝ)
    (hf : ∀ i x, |f i x| ≤ 1) (hg : ∑ a, (∏ i, f i (a i))*G a = 0) :
    |∑ a, (∏ i, f i (a i))*P a| ≤ ∑ a, |P a - G a| := by
  calc
    _ = |∑ a, (∏ i, f i (a i))*(P a - G a)| := by
      simp_rw [mul_sub, sum_sub_distrib, hg, sub_zero]
    _ ≤ ∑ a, |(∏ i, f i (a i))*(P a - G a)| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      refine sum_le_sum fun a _ => ?_
      rw [abs_mul, abs_prod]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (prod_le_one (fun i _ => abs_nonneg _) (fun i _ => hf i _))

end Tensor
end
end BitstringSieve.DivisorObstruction
