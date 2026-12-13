import BitstringSieve.MixedRowEnergyTail

/-!
Finite steps for TWO_ROOT_TAIL.md. The complete trace estimates, spectral
bounds and asymptotic deductions are outside this module.
-/
open Finset
namespace BitstringSieve.Mixed.TwoRootTail

/-- A signed cube and a second moment control the positive cube when the
negative part is bounded. -/
theorem positive_cube {r c : ℝ} (hc : 0 ≤ c) (hr : -c ≤ r) :
    max r 0 ^ 3 ≤ r^3 + c*r^2 := by
  rcases le_total 0 r with h | h
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_right h]
    have hp : 0 ≤ (r+c)*r^2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- The diagonal removed from a squared root total leaves ordered pairs. -/
theorem distinct_roots {ι : Type*} [DecidableEq ι] (I : Finset ι) (w : ι → ℝ) :
    ∑ x ∈ I, ∑ y ∈ I.erase x, w x * w y =
      (∑ x ∈ I, w x)^2 - ∑ x ∈ I, w x ^ 2 :=
  (RowEnergyTail.distinct_columns I w).symm

/-- Removing the common edge shifts both root energies by the same amount. -/
theorem remove_edge (x y e : ℝ) :
    min (x-e) (y-e) = min x y - e := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (sub_le_sub_right h e)]
  · rw [min_eq_right h, min_eq_right (sub_le_sub_right h e)]

/-- Split the inner product of two Gram rows into the paths through the
two roots and the paths through a different index. -/
theorem split_paths {ι : Type*} [DecidableEq ι] (I : Finset ι) (g : ι → ι → ℝ)
    (x y : ι) (hx : x ∈ I) (hy : y ∈ I) (hxy : y ≠ x) :
    (∑ a ∈ I, g x a * g a y) =
      (g x x + g y y) * g x y +
        ∑ a ∈ (I.erase x).erase y, g x a * g a y := by
  rw [← add_sum_erase I (fun a => g x a * g a y) hx,
      ← add_sum_erase (I.erase x) (fun a => g x a * g a y) (mem_erase.mpr ⟨hxy, hy⟩)]
  ring

/-- Both squared lengths in Cauchy can omit the two distinguished roots. -/
theorem paths_sq {ι : Type*} (I : Finset ι) (u v : ι → ℝ) :
    (∑ a ∈ I, u a * v a)^2 ≤ (∑ a ∈ I, u a^2) * ∑ a ∈ I, v a^2 :=
  sum_mul_sq_le_sq_mul_sq I u v

/-- Color perturbation or removal of the direct edge in a weighted square. -/
theorem square_error {z : ℝ} (hz : 0 ≤ z) (u v : ℝ) :
    z*(u+v)^2 ≤ 2*z*u^2 + 2*z*v^2 := by
  have hp := mul_nonneg hz (sq_nonneg (u-v))
  linarith

/-- Pointwise factorization for the five factors of Hölder, with an
optional restriction on the angle between the two rows. -/
theorem five_factors {z u a b t : ℝ}
    (h : u^2 ≤ t^2 * (a*b)) :
    (z*u^2)^10 ≤ t^14 * (z^2)^4 * (u^2)^3 * (z*a^3) * (z*b^3) * (a^4*b^4) := by
  calc
    _ = z^10 * (u^2)^3 * (u^2)^7 := by ring
    _ ≤ z^10 * (u^2)^3 * (t^2*(a*b))^7 := by gcongr
    _ = _ := by ring

/-- When the first length dominates, use both row factors on that side. -/
theorem unequal {z u a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : u^2 ≤ a*b) (hratio : b ≤ t*a) :
    (z*u^2)^10 ≤ t^3 * (z^2)^4 * (u^2)^3 * (z*a^3)^2 * (a^4*b^4) := by
  calc
    _ = z^10 * (u^2)^3 * (u^2)^7 := by ring
    _ ≤ z^10 * (u^2)^3 * (a*b)^7 := by gcongr
    _ = z^10 * (u^2)^3 * a^7 * b^4 * b^3 := by ring
    _ ≤ z^10 * (u^2)^3 * a^7 * b^4 * (t*a)^3 := by gcongr
    _ = _ := by ring

/-- Refined pair estimate using the sampled tenth moment of a Gram entry. -/
theorem tenth_factor {z u a b : ℝ} (hz : 0 ≤ z)
    (h : u^2 ≤ a*b) :
    (z*u^2)^21 ≤ z^5 * (z^2)^8 * (u^2)^9 * (a^4*b^4)^3 := by
  calc
    _ = z^21 * (u^2)^9 * (u^2)^12 := by ring
    _ ≤ z^21 * (u^2)^9 * (a*b)^12 := by gcongr
    _ = _ := by ring

/-- Normalizations and powers in the two-root estimates. -/
theorem exponents :
    (3:ℚ)/8 + 5/2 * (11/20) = 7/4 ∧
    -(1:ℚ) + 3/10 * (4/3) + 1/5 + 2/10 = -1/5 ∧
    -(1:ℚ)/5 + 1/5 * (4/5) + 2/5 * (3/4) = 13/50 ∧
    (-(1:ℚ) + 4/5 + 13/50)/2 = 3/100 ∧
    (13:ℚ)/50 - 7/5 * (3/70) = 1/5 ∧
    (13:ℚ)/50 - 3/10 * (1/5) = 1/5 ∧
    (1:ℚ)/3 + 1/3 * (4/5) = 3/5 ∧
    -(1:ℚ) - 1/21 + 9/21 * (4/3) + 6/21 + 2/7*(4/5 + 3/4) = 53/210 ∧
    (-(1:ℚ) + 4/5 + 53/210)/2 = 11/420 ∧
    (13:ℚ)/50 + 2/5 * (-1+3*(17/60)) = 1/5 := by
  norm_num

end BitstringSieve.Mixed.TwoRootTail
