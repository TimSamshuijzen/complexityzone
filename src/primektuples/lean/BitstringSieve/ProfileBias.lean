import BitstringSieve.PositivePairs

/-!
See PROFILE_BIAS.md. Algebra and inequalities in the smooth comparison.
The interval estimates, integrals and limiting arguments are external.
-/
open Finset
namespace BitstringSieve.ProfileBias

/-- Keeping a prescribed prime inside the double Möbius argument
gives two positive choices. Either free factor gives one negative choice. -/
theorem local_sign (k j : ℕ) :
    (-1:ℤ)^(k+j) * (-2)^k * 2^j = 2^k * (-2)^j := by
  rw [pow_add]
  calc
    _ = ((-1:ℤ)^k * (-2)^k) * ((-1:ℤ)^j * 2^j) := by ring
    _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num

/-- Separating the two convolutions, with the shared factor left fixed. -/
theorem separate {ι : Type*} (S : Finset ι) (m f g : ι → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, m i * m j * (f i * g j) =
       (∑ i ∈ S, m i * f i) * (∑ j ∈ S, m j * g j) := by
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- The extra three main terms are computable regardless of
the unknown prime-pair term. -/
theorem pair (p q d e : ℝ) :
    (p+d)*(q+e)-p*q = d*q+p*e+d*e := by ring

theorem normalization {l v : ℝ} (hl : 0 < l) (hv : 0 < v) (q : ℝ) :
    (v^2*l/2) * ((v*l)^2 * q / (v*l)^4) = q / (2*l) := by
  field_simp
  ring

/-- E is the integral of x times the squared second derivative,
D is the other nonnegative second derivative term, and F is the
squared first derivative integral. -/
theorem diagonal {c r E D F Q : ℝ} (hr : 0 < r) (hc : r ≤ c)
    (he : 2 ≤ r^2 * E) (hd : 0 ≤ D) (hf : F ≤ r*E)
    (hq : 2*Q = c*E+D-F) : (c-r)/r^2 ≤ Q := by
  have he' : 2 / r^2 ≤ E := by
    rw [div_le_iff₀ (by positivity)]
    rwa [mul_comm]
  have h := mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr hc)
  rw [← mul_div_assoc, mul_comm (c-r), mul_div_assoc] at h
  linarith

theorem large {r Q : ℝ} (hr : 0 < r) (hr' : r ≤ 1/100)
    (h : (24/100-r)/r^2 ≤ Q) : 2300 ≤ Q := by
  refine le_trans ?_ h
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_self_le_mul_self hr.le hr']

theorem bias {Q : ℝ} (h : 2300 ≤ Q) :
    5294600 ≤ Q+Q+Q*Q := by nlinarith

/-- Boundary values when the first profile is flat at either end.
The two inputs represent the zeroth and first moments of F''. -/
theorem affine_zero {c z m₀ m₁ : ℝ} (h₀ : m₀ = -1) (h₁ : m₁ = c) :
    z * (c*m₀+m₁) = 0 := by rw [h₀,h₁]; ring

/-- Decreasing increments in absolute value for the convex multiplier. -/
theorem two_primes {x y xy : ℝ} (h : x-1 ≤ xy-y) :
    0 ≤ 1 - x - y + xy := by linarith

end BitstringSieve.ProfileBias
