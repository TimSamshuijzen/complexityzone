import BitstringSieve.MixedSingleTwist
import Mathlib.NumberTheory.VonMangoldt

/-!
Large divisors in the conductor-1080 twist. See SHORT_LINES.md.
Here multiplication in ArithmeticFunction is Dirichlet convolution.
The estimates using Poisson summation and Bettin–Chandee are in the note.
-/
open Finset Nat ArithmeticFunction
namespace BitstringSieve.Mixed.ShortLines
noncomputable section

def truncMu (C : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ≤ C then (μ d : ℝ) else 0, by simp⟩

def coeff (C : ℕ) := truncMu C * Λ

theorem full_coefficient :
    (μ : ArithmeticFunction ℝ) * Λ =
      -((μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log) := by
  have hz : (-((μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log)) * ζ = Λ := by
    ext n
    rw [coe_mul_zeta_apply]
    change (∑ i ∈ n.divisors, -((μ i : ℝ) * ArithmeticFunction.log i)) = Λ n
    rw [sum_neg_distrib, sum_moebius_mul_log_eq, neg_neg]
  calc
    _ = ((μ : ArithmeticFunction ℝ) * Λ) * ζ * μ := by
      rw [mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
    _ = _ := by
      rw [mul_assoc (μ : ArithmeticFunction ℝ) Λ, vonMangoldt_mul_zeta,
        moebius_mul_log_eq_vonMangoldt, ← hz, mul_assoc, coe_zeta_mul_coe_moebius, mul_one]

theorem small_coefficient {d C : ℕ} (h : d ≤ C) :
    coeff C d = -(μ d : ℝ) * Real.log d := by
  have he : coeff C d = ((μ : ArithmeticFunction ℝ) * Λ) d := by
    rw [coeff, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hprod, hn⟩ := mem_divisorsAntidiagonal.mp hx
    have hs : x.1 ≤ C := (le_of_dvd (Nat.pos_of_ne_zero hn) ⟨x.2, hprod.symm⟩).trans h
    simp [truncMu, hs]
  rw [he, full_coefficient]
  change -((μ d : ℝ) * Real.log d) = _
  ring

theorem all_divisors (t C : ℕ) :
    ∑ d ∈ t.divisors, coeff C d =
      ∑ a ∈ t.divisors, truncMu C a * (Real.log t - Real.log a) := by
  rw [← coe_mul_zeta_apply, coeff, mul_assoc, vonMangoldt_mul_zeta,
    ArithmeticFunction.mul_apply, sum_divisorsAntidiagonal (fun a b =>
      truncMu C a * ArithmeticFunction.log b)]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨hd, ht⟩ := mem_divisors.mp ha
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_zero_of_dvd_ne_zero ht hd)
  rw [log_apply, Nat.cast_div hd ha0, Real.log_div (Nat.cast_ne_zero.mpr ht) ha0]

theorem large_divisors (t C : ℕ) :
    ∑ d ∈ t.divisors with C < d, coeff C d =
      (∑ a ∈ t.divisors, truncMu C a) * Real.log t := by
  rw [sum_mul]
  have h := all_divisors t C
  rw [← sum_filter_add_sum_filter_not t.divisors (fun d => C < d) (coeff C)] at h
  rw [eq_sub_of_add_eq h, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : C < a
  · simp [ha, truncMu, not_le.mpr ha]
  · have hs := le_of_not_gt ha
    rw [if_pos ha, small_coefficient hs]
    simp [truncMu, hs]
    ring

/-- The diagonal subtraction removes the prime and corrects higher powers. -/
def packet (C t d : ℕ) :=
  (coeff C d - if d = t then Λ t else 0) / Real.log t

theorem packet_sum {t C : ℕ} (ht : 1 < t) (hc : C < t) :
    ∑ d ∈ t.divisors with C < d, packet C t d =
      (∑ a ∈ t.divisors, truncMu C a) - Λ t / Real.log t := by
  have hh : t ∈ t.divisors.filter (fun d => C < d) :=
    mem_filter.mpr ⟨mem_divisors.mpr ⟨dvd_refl t, by omega⟩, hc⟩
  have hl := (Real.log_pos (Nat.one_lt_cast.mpr ht : 1 < (t : ℝ))).ne'
  unfold packet
  rw [← sum_div, sum_sub_distrib, large_divisors, sum_ite_eq', if_pos hh, sub_div,
    mul_div_cancel_right₀ _ hl]

theorem edge (x y b : ℝ) :
    x*y = ((1-x)-1)*(b-y) + x*b := by ring

/-- After scaling by p, two solutions are separated by a multiple of the
line step. A step larger than the entire window forces equality. -/
theorem unique_solution (x y D X : ℤ) (hx : 0 ≤ x) (hx' : x ≤ X)
    (hy : 0 ≤ y) (hy' : y ≤ X) (hD : X < D) (hd : D ∣ x-y) : x = y := by
  have h := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

theorem short_product (D X B u v : ℝ) (hD : 0 < D)
    (h : D * (u*v) < X^2) (hb : X^2 ≤ D*B) :
    u*v < B :=
  lt_of_mul_lt_mul_left (h.trans_le hb) hD.le

/-- The two congruences for the Poisson frequency, after clearing inverses. -/
theorem mode (k j b m r : ℤ) (h : k = m*j-r*b) :
    k ≡ m*j [ZMOD r] ∧ k ≡ -r*b [ZMOD m] := by
  rw [h, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  constructor
  · exact ⟨b, by ring⟩
  · exact ⟨-j, by ring⟩

/-- Translation on a finite cyclic group restricts the surviving
Fourier modes. The plus sign in the kernel matches Poisson summation. -/
theorem frequency_support {M : ℕ} [NeZero M] (a : ZMod M)
    (f g : ZMod M → ℂ) (w z : ℂ)
    (hf : ∀ t, f (t+a) = w * f t) (hg : ∀ t, g (t+a) = z * g t)
    (hn : ∑ t, f t * g t ≠ 0) : w*z = 1 := by
  apply mul_right_cancel₀ hn
  rw [one_mul, mul_sum]
  calc
    _ = ∑ t, f (t+a) * g (t+a) := by
      exact sum_congr rfl fun t _ => by rw [hf, hg]; ring
    _ = _ := Equiv.sum_comp (Equiv.addRight a) (fun t => f t * g t)

/-- Turn two equal ratios modulo r into a congruence of products. -/
theorem collision {r : ℕ} (a b x y xi yi : ZMod r)
    (hx : xi*x = 1) (hy : yi*y = 1) (he : a*xi = b*yi) : a*y = b*x := by
  calc
    _ = a*xi*(x*y) := by rw [← mul_assoc, mul_assoc a xi, hx, mul_one]
    _ = b*x := by rw [he, mul_comm x y, ← mul_assoc, mul_assoc b yi, hy, mul_one]

/-- Exponents after normalization by X, ignoring smoothing losses. -/
theorem balanced (δ z : ℝ) (hs : δ < 1/38)
    (hz : z ≤ 1/2+δ) :
    -3/20*(1+δ) + 17/20*δ + z/4 < 0 ∧
    -1/8*(1+δ) + δ + z/8 < 0 := by
  constructor <;> linarith

/-- The four terms left by the collision count, on the log scale. -/
theorem unbalanced (q v r k : ℝ) (hq : q ≤ 1/2) (hr : r < 1/2)
    (hk : k = q+v+r-1) (hs : 2*k < min q r) :
    2*k-q < 0 ∧ 2*k-r < 0 ∧ k-v < 0 ∧ k+r-(q+v) < 0 := by
  rw [lt_min_iff] at hs
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Two distinct primes above sqrt d cannot both occur in d. -/
theorem one_large_prime {d p q : ℕ} (hd : 0 < d) (hp : p.Prime) (hq : q.Prime)
    (hp' : p ∣ d) (hq' : q ∣ d) (hs : d < p*q) : p = q := by
  by_contra hn
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hn
  exact (not_le_of_gt hs) (Nat.le_of_dvd hd (hc.mul_dvd_of_dvd_of_dvd hp' hq'))

/-- The extra estimate on boxes of comparable scales, with both moduli
of size X^b. The first inequality checks the range of the numerator. -/
theorem comparable (b : ℝ) (hb : b < 14/27) :
    2*b-1 < b/10 ∧ -(2*b)/2 + 15/16*b + 7/8*(2*b-1) < 0 := by
  constructor <;> linarith

end
end BitstringSieve.Mixed.ShortLines
