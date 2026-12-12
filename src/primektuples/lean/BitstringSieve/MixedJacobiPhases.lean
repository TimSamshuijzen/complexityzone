import BitstringSieve.MixedEqualConductor
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
Jacobi phases of the maximal conductor triple. The shift acts on
the character product. The inverse first power sees a modular
hyperbola and the second power a quadratic discriminant.
See JACOBI_PHASES.md for the analytic estimates.
-/
open Finset
namespace BitstringSieve.Mixed.JacobiPhases
noncomputable section

variable {F : Type*} [Field F] [Fintype F]

def shifted (χ ψ : MulChar F ℂ) (h : F) : ℂ :=
  ∑ v : F, χ v * ψ (v+h)

/-- Change of variable v = -h x. -/
theorem shifted_jacobi (χ ψ : MulChar F ℂ) {h : F} (hh : h ≠ 0) :
    shifted χ ψ h = χ (-h) * ψ h * jacobiSum χ ψ := by
  unfold shifted jacobiSum
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (-h) (neg_ne_zero.mpr hh))
       (fun v => χ v * ψ (v+h)), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.mulLeft₀_apply]
  rw [show -h * x + h = h * (1-x) by ring, map_mul, map_mul ψ]
  ring

theorem shift_unit (χ ψ : MulChar F ℂ) {h u : F} (hh : h ≠ 0) (hu : u ≠ 0) :
    shifted χ ψ (u*h) = (χ*ψ) u * shifted χ ψ h := by
  rw [shifted_jacobi χ ψ (mul_ne_zero hu hh), shifted_jacobi χ ψ hh,
    ← mul_neg, map_mul, map_mul ψ, MulChar.mul_apply]
  ring

/-- The nonprincipal inverse pair contributes -1 at the prime 3. -/
theorem inverse_shifted {χ : MulChar F ℂ} (hc : χ ≠ 1) {h : F} (hh : h ≠ 0) :
    shifted χ χ⁻¹ h = -1 := by
  rw [shifted_jacobi χ χ⁻¹ hh, jacobiSum_nontrivial_inv hc,
    ← neg_one_mul h, map_mul]
  have h₁ : χ h * χ⁻¹ h = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (isUnit_iff_ne_zero.mpr hh)]
  have h₂ : χ (-1) * χ (-1) = 1 := by rw [← map_mul, neg_mul_neg, one_mul, map_one]
  calc
    _ = -(χ (-1) * χ (-1)) * (χ h * χ⁻¹ h) := by ring
    _ = _ := by rw [h₁, h₂, mul_one]

theorem shifted_gauss {χ ψ : MulChar F ℂ} (hp : χ*ψ ≠ 1)
    {e : AddChar F ℂ} (he : e.IsPrimitive) {h : F} (hh : h ≠ 0) :
    shifted χ ψ h = χ (-h) * ψ h *
      (gaussSum χ e * gaussSum ψ e / gaussSum (χ*ψ) e) := by
  have hc : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [shifted_jacobi χ ψ hh, jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum hc hp he]

theorem shifted_star (χ ψ : MulChar F ℂ) (h : F) :
    star (shifted χ ψ h) = shifted χ⁻¹ ψ⁻¹ h := by
  simp only [shifted, star_sum, star_mul, MulChar.star_apply', mul_comm]

theorem shifted_norm_sq {χ ψ : MulChar F ℂ}
    (hc : χ ≠ 1) (hd : ψ ≠ 1) (hp : χ*ψ ≠ 1) {h : F} (hh : h ≠ 0)
    (hchar : ringChar ℂ ≠ ringChar F) :
    shifted χ ψ h * star (shifted χ ψ h) = (Fintype.card F : ℂ) := by
  rw [shifted_star, shifted_jacobi χ ψ hh, shifted_jacobi χ⁻¹ ψ⁻¹ hh]
  have ha (ξ : MulChar F ℂ) (u : F) (hu : u ≠ 0) : ξ u * ξ⁻¹ u = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (isUnit_iff_ne_zero.mpr hu)]
  calc
    _ = (χ (-h) * χ⁻¹ (-h)) * (ψ h * ψ⁻¹ h) *
        (jacobiSum χ ψ * jacobiSum χ⁻¹ ψ⁻¹) := by ring
    _ = _ := by rw [ha χ _ (neg_ne_zero.mpr hh), ha ψ _ hh, one_mul, one_mul,
                        jacobiSum_mul_jacobiSum_inv hchar hc hd hp]

omit [Fintype F] in
theorem inverse_match (x y h : F) (hx : x ≠ 0) (hy : y ≠ 0) (hh : h ≠ 0) :
    x⁻¹ + h = y⁻¹ ↔ (1+h*x)*(1-h*y) = 1 := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := (1+h*x)*(1-h*y))]
  have he : (1+h*x)*(1-h*y)-1 = -(h*x*y) * (x⁻¹ + h - y⁻¹) := by
    field_simp
    ring
  rw [he, mul_eq_zero]
  simp [hh, hx, hy]

omit [Fintype F] in
/-- The exact discriminant of the two-factor convolution. -/
theorem square_discriminant (r s h : F) :
    ((r+h)*(s+h) - r*s - h^2)^2 - 4*h^2*(r*s) = h^2 * (r-s)^2 := by
  ring

/-- Normalize by the positive square root of the field size. -/
def phase (χ ψ : MulChar F ℂ) (h : F) : ℂ :=
  shifted χ ψ h / (Real.sqrt (Fintype.card F) : ℂ)

theorem phase_unit {χ ψ : MulChar F ℂ}
    (hc : χ ≠ 1) (hd : ψ ≠ 1) (hp : χ*ψ ≠ 1) {h : F} (hh : h ≠ 0)
    (hchar : ringChar ℂ ≠ ringChar F) :
    phase χ ψ h * star (phase χ ψ h) = 1 := by
  have he : (Real.sqrt (Fintype.card F) : ℂ) * (Real.sqrt (Fintype.card F) : ℂ) =
      (Fintype.card F : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card F))
  have hz : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold phase
  rw [star_div₀, show star (Real.sqrt (Fintype.card F) : ℂ) =
      (Real.sqrt (Fintype.card F) : ℂ) by simp, div_mul_div_comm,
      shifted_norm_sq hc hd hp hh hchar, he, div_self hz]

/-- Fixed coefficient vector, varying integer phase power. -/
def moment {ι : Type*} (S : Finset ι) (a z : ι → ℂ) (r : ℤ) : ℂ :=
  ∑ i ∈ S, a i * (z i)^r

/-- Finite polynomial testing is a linear combination of the moments. -/
theorem polynomial_test {ι : Type*} (S : Finset ι) (a z : ι → ℂ)
    (R : Finset ℤ) (c : ℤ → ℂ) :
    (∑ i ∈ S, a i * ∑ r ∈ R, c r * (z i)^r) =
      ∑ r ∈ R, c r * moment S a z r := by
  simp_rw [moment, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun i _ => by ring

/-- Cosine and i times sine recover the sum and difference of the
forward and reverse powers, retaining complex coefficient weights. -/
theorem two_parts {ι : Type*} (S : Finset ι) (a z : ι → ℂ)
    (hz : ∀ i ∈ S, z i * star (z i) = 1) :
    (∑ i ∈ S, a i * ((z i + star (z i)) / 2)) =
        (moment S a z 1 + moment S a z (-1)) / 2 ∧
    (∑ i ∈ S, a i * ((z i - star (z i)) / 2)) =
        (moment S a z 1 - moment S a z (-1)) / 2 := by
  have he (i : ι) (hi : i ∈ S) : (z i)⁻¹ = star (z i) :=
    inv_eq_of_mul_eq_one_right (hz i hi)
  simp only [moment, zpow_one, zpow_neg, ← sum_add_distrib, ← sum_sub_distrib,
    sum_div]
  constructor <;> refine sum_congr rfl fun i hi => ?_ <;> rw [he i hi] <;> ring

/-- Squaring the shifted sum gives the two-variable multiplicative
convolution, with the same characters in both factors. -/
theorem shifted_square (χ ψ : MulChar F ℂ) (h : F) :
    shifted χ ψ h ^ 2 =
      ∑ r : F, ∑ s : F, χ (r*s) * ψ ((r+h)*(s+h)) := by
  rw [shifted, sq, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [map_mul, map_mul ψ]
  ring

omit [Fintype F] in
/-- Each square root of the discriminant recovers one ordered pair
of factors. The parameter is h times their difference. -/
theorem square_recover (x y h a : F) (hh : h ≠ 0) (ht : (2 : F) ≠ 0)
    (ha : a^2 = (y-x-h^2)^2 - 4*h^2*x) :
    let r := (y-x-h^2+a)/(2*h)
    let s := (y-x-h^2-a)/(2*h)
    r*s = x ∧ (r+h)*(s+h) = y ∧ h*(r-s) = a := by
  dsimp
  have he : (y-x-h^2+a)/(2*h) * ((y-x-h^2-a)/(2*h)) = x := by
    field_simp
    linear_combination -ha
  refine ⟨he, ?_, ?_⟩
  · rw [add_mul, mul_add, he]
    field_simp
    ring
  · field_simp
    ring

open Filter
open scoped Topology

/-- Only the linear coefficient survives in a fixed Laurent
polynomial when all other normalized moments tend to zero.
No convergence assumption on the first moment is needed. -/
theorem isolate_first (M : ℕ → ℤ → ℂ) (R : Finset ℤ) (c : ℤ → ℂ)
    (h1 : 1 ∈ R)
    (h : ∀ r ∈ R, r ≠ 1 → Tendsto (fun n => M n r) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ r ∈ R, c r * M n r) - c 1 * M n 1) atTop (𝓝 0) := by
  have he (n : ℕ) : (∑ r ∈ R, c r * M n r) - c 1 * M n 1 =
      ∑ r ∈ R.erase 1, c r * M n r := by
    rw [← sum_erase_add _ _ h1, add_sub_cancel_right]
  simp_rw [he]
  have hz : Tendsto (fun n => ∑ r ∈ R.erase 1, c r * M n r) atTop
      (𝓝 (∑ _r ∈ R.erase 1, (0 : ℂ))) := by
    refine tendsto_finset_sum _ fun r hr => ?_
    obtain ⟨hr1, hrR⟩ := mem_erase.mp hr
    simpa using (h r hrR hr1).const_mul (c r)
  simpa using hz

/-- Simultaneous cosine and i-sine projections on any number of
groups of primes. For a configuration of signs, each subset indexes
the groups whose phases are conjugated. -/
theorem split_groups {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (z sign : ι → ℂ) :
    (∏ i ∈ S, (z i + sign i * star (z i)) / 2) =
      (∑ T ∈ S.powerset, (∏ i ∈ T, sign i * star (z i)) *
        ∏ i ∈ S \ T, z i) / 2 ^ S.card := by
  rw [prod_div_distrib, prod_const,
    ← Finset.prod_add (fun i => sign i * star (z i)) z S]
  simp_rw [add_comm (z _) _]

end
end BitstringSieve.Mixed.JacobiPhases
