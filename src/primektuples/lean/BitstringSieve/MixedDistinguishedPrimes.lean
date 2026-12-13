import BitstringSieve.MixedShortLines
import Mathlib.Analysis.MeanInequalities

/-!
Two distinguished prime factors. See DISTINGUISHED_PRIMES.md.
The average over moduli splits into exact rational equalities and
divisors of nonzero numerators. The analytic estimates are in the note.
-/
open Finset
namespace BitstringSieve.Mixed.DistinguishedPrimes

/-- The progression for the free variable t after fixing s mod M. -/
theorem progression (m r s t a h M : ℤ) (he : r*t = m*s+h)
    (hs : s ≡ a [ZMOD M]) : r*t ≡ m*a+h [ZMOD M*m] := by
  rw [Int.modEq_iff_dvd] at *
  obtain ⟨j, hj⟩ := hs
  refine ⟨j, ?_⟩
  rw [he]
  linear_combination m * hj

/-- Clearing a common denominator in a modular sum. The u_i are
the signed numerators, z_i their modular quotients and t_i = D / x_i.
The multiplier h stays inside the divisibility test. -/
theorem clear_denominators {ι : Type*} (I : Finset ι) (q : ℕ)
    (D h : ℤ) (u x t : ι → ℤ) (z : ι → ZMod q)
    (ht : ∀ i ∈ I, x i * t i = D)
    (hz : ∀ i ∈ I, z i * (x i : ZMod q) = u i)
    (hs : (h : ZMod q) * ∑ i ∈ I, z i = 0) :
    (q : ℤ) ∣ h * ∑ i ∈ I, u i * t i := by
  have H : (∑ i ∈ I, (u i : ZMod q) * t i) = (∑ i ∈ I, z i) * (D : ZMod q) := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [← hz i hi, mul_assoc, ← Int.cast_mul, ht i hi]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_sum]
  simp only [Int.cast_mul]
  rw [H, ← mul_assoc, hs, zero_mul]

/-- Every nonzero numerator contributes to at most its number of divisors
of distinct moduli. The exact equalities may occur at every modulus. -/
theorem average_collisions {ι : Type*} (I : Finset ι) (Q : Finset ℕ)
    (N : ι → ℤ) (T : ℕ)
    (ht : ∀ i ∈ I, N i ≠ 0 → (N i).natAbs.divisors.card ≤ T) :
    (∑ q ∈ Q, ∑ i ∈ I, if q ∣ (N i).natAbs then 1 else 0 : ℕ) ≤
      Q.card * (I.filter fun i => N i = 0).card + I.card * T := by
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ I, ((if N i = 0 then Q.card else 0) + T) := by
      refine sum_le_sum fun i hi => ?_
      by_cases h : N i = 0
      · simp [h]
      · rw [if_neg h, zero_add, ← sum_filter]
        simp only [sum_const, smul_eq_mul, mul_one]
        refine (card_le_card ?_).trans (ht i hi h)
        intro q hq
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2, by omega⟩
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter]
      simp [mul_comm]

/-- Power mean used for the sums over longer factors and over moduli. -/
theorem moment {ι : Type*} (I : Finset ι) (f : ι → ℂ) (j : ℕ) (hj : 0 < j) :
    ‖∑ i ∈ I, f i‖ ^ (2*j) ≤
      (I.card : ℝ) ^ (2*j-1) * ∑ i ∈ I, ‖f i‖ ^ (2*j) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I f) (2*j)).trans
  have h : 1 ≤ 2*j := by omega
  have hh : (1 : ℝ) ≤ ((2*j : ℕ) : ℝ) := by exact_mod_cast h
  have hp := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg I (f := fun i => ‖f i‖)
    hh (fun i _ => norm_nonneg _)
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub h] at hp
  simpa only [Real.rpow_natCast] using hp

/-- Splitting repeated fractions by gcd costs no power. -/
theorem multiplicity (A K G : ℝ) (h : G ≠ 0) (j : ℕ) :
    G^(2*j) * ((A/G)*(K/G))^j = (A*K)^j := by
  rw [pow_mul, ← mul_pow]
  congr 1
  field_simp
  ring

/-- The three short factors c,d1,d2 in a Type I term have product at
most U^3. If R ≥ U^4, the complementary variable is at least U. -/
theorem long_factor (c a b y U : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hu : 0 < U) (h1 : c ≤ U) (h2 : a ≤ U) (h3 : b ≤ U)
    (hy : 0 ≤ y) (hs : U^4 ≤ c*a*b*y) : U ≤ y := by
  have h : c*a*b*y ≤ U*U*U*y := by gcongr
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < U^3 by positivity)
  nlinarith [hs.trans h]

/-- Normalize the two contributions after the moment estimate. -/
theorem normalize (H A B K : ℝ) (ha : A ≠ 0) (hb : B ≠ 0) (j : ℕ) :
    (H*(A*K)^j + (A*K)^(2*j))/(B*A^(2*j)) =
      H/B*(K/A)^j + K^(2*j)/B := by
  simp only [mul_pow, div_pow, pow_add, two_mul]
  field_simp
  ring

/-- For comparable scales, the fourth moment gives the threshold 8/15. -/
theorem comparable (b a : ℝ) (hb : b < 8/15)
    (ha : b/4 ≤ a) (ha' : a ≤ b/2) :
    2*(2*b-1)-a < 0 ∧ 4*(2*b-1)-(b-a) < 0 ∧
    3/2*(2*b-1)+b/2-3*b/4 < 0 ∧ 2*(2*b-1)-b < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- For the uniform range use the fourth moment above the switching point. -/
theorem fourth (h r k a : ℝ) (hh : h ≤ 1/2+k) (hr : 1/2 ≤ r)
    (hk : k < 1/18) (ha : 1/6 ≤ a) (hb : a ≤ r/2) :
    h-r+2*k-a < 0 ∧ 4*k-(r-a) < 0 := by
  constructor <;> linarith

/-- The sixth moment covers the factors below the switching point. -/
theorem sixth (h r k a : ℝ) (hh : h ≤ 1/2+k) (hr : 1/2 ≤ r)
    (hk : k < 1/18) (ha : r/4 ≤ a) (hb : a ≤ 1/6) :
    h-r+3*k-2*a < 0 ∧ 6*k-(r-a) < 0 := by
  constructor <;> linarith

theorem type_one (h r k : ℝ) (hl : 1/2 ≤ h) (hh : h ≤ 1/2+k) (hr : 1/2 ≤ r)
    (hk : k < 1/18) :
    3/2*k+h/2-3*r/4 < 0 ∧ 2*k-h < 0 := by
  constructor <;> linarith

/-- The mean over the free variable disappears for every centered test. -/
theorem centered {ι : Type*} (I : Finset ι) (g N : ι → ℂ) (a : ℂ)
    (hg : ∑ i ∈ I, g i = 0) :
    ∑ i ∈ I, g i * N i = ∑ i ∈ I, g i * (N i - a) := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hg, zero_mul, sub_zero]

end BitstringSieve.Mixed.DistinguishedPrimes
