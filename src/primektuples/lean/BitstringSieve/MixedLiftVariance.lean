import BitstringSieve.MixedDistinguishedPrimes

/-!
Finite parts of LIFT_VARIANCE.md. The complex variance is written with
z * star z so that the identity is purely algebraic.
-/
open Finset
namespace BitstringSieve.Mixed.LiftVariance

theorem fiber (I : Finset ℕ) (f : ℕ → ℂ) (a : ℂ)
    (ha : ∑ i ∈ I, f i = I.card * a) :
    ∑ i ∈ I, (f i-a) * star (f i-a) =
      (∑ i ∈ I, f i * star (f i)) - I.card * a * star a := by
  simp only [star_sub, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum,
    ← star_sum, ha, sum_const, nsmul_eq_mul, star_mul', star_natCast]
  ring

/-- Deleting the zero term of the geometric sum gives the signed kernel. -/
theorem remove_zero (q : ℕ) (hq : 0 < q) (z : ℂ) (hz : z^q = 1) :
    ∑ k ∈ (range q).erase 0, z^k =
      (if z = 1 then (q : ℂ) else 0) - 1 := by
  have H := add_sum_erase (range q) (fun k => z^k) (mem_range.mpr hq)
  beta_reduce at H
  rw [pow_zero, BitstringSieve.Mixed.PrimeSteps.wave z q hz] at H
  linear_combination H

/-- The factor g contains only primes dividing D, and n is coprime
to D. Precisely the divisors of n survive the coprimality test. -/
theorem good_divisors (n g D b : ℕ) (hn : 0 < n) (hg : 0 < g)
    (hs : g ∣ D^b) (hc : n.Coprime D) :
    ((g*n).divisors.filter fun q => q.Coprime D) = n.divisors := by
  ext q
  rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hq⟩
    have H : q.Coprime g := Nat.Coprime.of_dvd_right hs (hq.pow_right b)
    exact ⟨H.dvd_of_dvd_mul_left hd, hn.ne'⟩
  · rintro ⟨hd, _⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd g, (Nat.mul_pos hg hn).ne'⟩,
      Nat.Coprime.of_dvd_left hd hc⟩

theorem switch_divisor (n g D b : ℕ) (hn : 0 < n) (hg : 0 < g)
    (hs : g ∣ D^b) (hc : n.Coprime D) (f : ℕ → ℝ) :
    (∑ q ∈ (g*n).divisors with q.Coprime D, f q) =
      ∑ w ∈ n.divisors, f (n/w) := by
  rw [good_divisors n g D b hn hg hs hc, Nat.sum_div_divisors]

theorem switch_error (positive largeMean smallMean : ℝ) :
    positive - largeMean =
      (positive - smallMean) + (smallMean - largeMean) := by ring

/-- Nonzero frequency survives restriction to a progression of unit step. -/
theorem progression_nonzero {R : Type*} [CommRing R] (z d inv l u : R)
    (hz : z ≠ 0) (hd : inv*d = 1) (hl : l*u = 1) : z*l*inv ≠ 0 := by
  intro he
  have h : z*l*inv*d*u = z := by rw [mul_assoc (z*l), hd, mul_one, mul_assoc, hl, mul_one]
  rw [he, zero_mul, zero_mul] at h
  exact hz h.symm

/-- The small exceptional prime argument starts with this elementary case. -/
theorem common_prime (p k d c : ℕ) (hp : p.Prime) (hd : p ∣ d)
    (h : p ∣ k*c+d) : p ∣ k ∨ p ∣ c := by
  exact hp.dvd_mul.mp ((Nat.dvd_add_iff_left hd).mpr h)

/-- The three fourth/sixth moment boxes, in base-X logarithms. -/
def near (x y : ℝ) : Prop := y-1/1000 ≤ x ∧ x ≤ y+1/1000

theorem fourth_box (h a k : ℝ) (hh : near h (8/15)) (ha : near a (4/15))
    (hk : near k (1/15)) :
    h-2*(a+k) < -1/20 ∧ k+3*a-h > 1/10 ∧
    50/800-2*k < -1/100 ∧ 50/800-2*k+2*a-h < -1/100 := by
  unfold near at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem sixth_box (h a k : ℝ) (hs :
    (near h (8/15) ∧ near a (2/15) ∧ near k (1/15)) ∨
    (near h (5/9) ∧ near a (1/6) ∧ near k (1/18))) :
    h-3*(a+k) < -1/20 ∧ k+5*a-h > 1/10 ∧
    50/800-4*k < -1/100 ∧ 50/800-4*k+4*a-h < -1/100 := by
  unfold near at *
  rcases hs with ⟨hh,ha,hk⟩ | ⟨hh,ha,hk⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem loss_budget :
    (1/800 : ℝ)/80 > 1/100000 ∧ (4/1000000 : ℝ) < 1/100000 := by norm_num

/-- Re-pair the four factors when the third partial product is too large. -/
theorem regroup (c a b : ℝ) (hc : c ≤ 26/100) (ha : a ≤ 26/100)
    (hb : b ≤ 26/100) (ht : 74/100 < c+a+b) :
    48/100 < c+a ∧ c+a ≤ 52/100 := by
  constructor <;> linarith

theorem comparable_fourth (b k a : ℝ) (hb : 8/15 ≤ b)
    (hk : k ≤ 1/15+3/10000000) (ha : 2/15+2/1000000 ≤ a)
    (ha' : a ≤ 4/15-2/1000000) :
    2*k-a < 0 ∧ 4*k+a-b < 0 := by
  constructor <;> linarith

theorem comparable_edge (b k a : ℝ) (hb : 8/15 ≤ b)
    (hk : k ≤ 1/15+3/10000000) :
    (a ≤ 2/15+2/1000000 → 6*k+a-b ≤ 4/1000000) ∧
    (a ≤ 4/15+25/10000000 → 4*k+a-b ≤ 4/1000000) := by
  constructor <;> intro ha <;> linarith

theorem uniform_edge (r k a : ℝ) (hr : 1/2-2/100000000 ≤ r)
    (hk : k ≤ 1/18+2/10000000) (ha : a ≤ 1/6+2/1000000) :
    6*k+a-r ≤ 4/1000000 := by linarith

end BitstringSieve.Mixed.LiftVariance
