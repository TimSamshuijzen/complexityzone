import BitstringSieve.QuarterFactors

/-!
See DOMINANT_DIVISOR.md. The divisor switch, the size comparisons
and the cancellation on a large prime factor are finite statements.
The estimates in progressions are external.
-/
open Nat Finset ArithmeticFunction
namespace BitstringSieve.DominantDivisor
noncomputable section

/-- q is the cutoff for the larger factor, t for the smaller. -/
def choices (n q t : ℕ) : Finset ℕ :=
  n.divisors.filter fun b => b < n/b ∧ (q < n/b ∨ b ≤ t)

/-- If p is the larger factor, these are exactly the divisors of
its cofactor. The two tests may both hold for a given divisor. -/
theorem choices_eq {p s q t : ℕ} (hp : p.Prime) (hs : 0 < s) (hlt : s < p)
    (ht : q < p ∨ s ≤ t) : choices (p*s) q t = s.divisors := by
  ext b
  simp only [choices, mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hb,hn⟩,h₁,_⟩
    have hpos : 0 < b := Nat.pos_of_dvd_of_pos hb (Nat.mul_pos hp.pos hs)
    have hbp : b < p := by
      by_contra! h
      have hb₁ := (Nat.le_div_iff_mul_le hpos).mp h₁.le
      exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hlt hp.pos))
        ((Nat.mul_le_mul h h).trans hb₁)
    have hc := hp.coprime_iff_not_dvd.mpr (not_dvd_of_pos_of_lt hpos hbp)
    exact ⟨hc.symm.dvd_of_dvd_mul_left hb, hs.ne'⟩
  · rintro ⟨hb,_⟩
    have hbs := Nat.le_of_dvd hs hb
    have hbp := lt_of_le_of_lt hbs hlt
    have hpq : p ≤ p*s/b :=
      (Nat.le_div_iff_mul_le (Nat.pos_of_dvd_of_pos hb hs)).mpr (Nat.mul_le_mul_left p hbs)
    exact ⟨⟨dvd_mul_of_dvd_right hb p, (Nat.mul_pos hp.pos hs).ne'⟩, hbp.trans_le hpq,
        ht.imp (fun h => h.trans_le hpq) (fun h => hbs.trans h)⟩

def corrected (n q t : ℕ) : ℤ :=
  μ n + ∑ b ∈ choices n q t, (μ ^ 2) b

theorem corrected_zero {p s q t : ℕ} (hp : p.Prime) (hs : 0 < s) (hlt : s < p)
    (ht : q < p ∨ s ≤ t) : corrected (p*s) q t = 0 := by
  have hc := hp.coprime_iff_not_dvd.mpr (not_dvd_of_pos_of_lt hs hlt)
  have he : (μ ^ 2) * (ζ : ArithmeticFunction ℤ) = μ := by
    rw [sq, mul_assoc, moebius_mul_coe_zeta, mul_one]
  rw [corrected, choices_eq hp hs hlt ht, ← coe_mul_zeta_apply, he,
      isMultiplicative_moebius.map_mul_of_coprime hc, moebius_apply_prime hp]
  ring

/-- The selected range survives the partition into large proper products. -/
theorem active {r z x : ℝ} (hz : r < z) (hx : z < x) :
    2*r < x+z ∧ r < x := by constructor <;> linarith

/-- Fixing the cofactor and the shorter divisor leaves a small modulus. -/
theorem small_modulus {n a b c e q : ℕ} (hn : n = a*(b*c))
    (ha : 0 < a) (hb : 0 < b) (h : q*e < c) : a*b*e*q < n := by
  calc
    _ = a*b*(q*e) := by ring
    _ < a*b*c := Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos ha hb)
    _ = _ := by rw [hn, mul_assoc]

/-- x,y,w are the exponents of the largest divisor, the product of
the remaining divisors and the marked factor respectively. -/
theorem comparable {x y w g : ℝ} (hx : x ≤ w+y+g)
    (hw : w + 3*y/2 ≤ 1 - 3*g) (hg : 0 < g) :
    x + y/2 ≤ 1 - 2*g ∧ w + 3*y/2 + 2*g < 1 := by constructor <;> linarith

/-- With m = √X the two tests cover every pair for the choice b = 1. -/
theorem pair_coverage {d e m q : ℝ} (hd : e ≤ d) (he : 0 ≤ e)
    (hm : 0 ≤ m) (hq : 0 < q) (hl : q^9 ≤ m) :
    q * min e m < d ∨ e^3*q^6 ≤ m^4 := by
  by_cases h : q * min e m < d
  · exact Or.inl h
  right
  have hh : e ≤ q*m := hd.trans ((not_lt.mp h).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hq.le))
  calc
    _ ≤ (q*m)^3 * q^6 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he hh 3) (by positivity)
    _ = q^9*m^3 := by ring
    _ ≤ m*m^3 := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by ring

/-- After switching both cofactors, the order is decided by the smaller
factors whenever the shift is smaller than the second divisor. -/
theorem order_switch {a b d e : ℤ} (ha : 0 < a) (he : 0 < e)
    (h : |a*d - b*e| < e) (hne : a ≠ b) : e < d ↔ a < b := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  constructor
  · intro hd
    by_contra! hba
    have hab : b + 1 ≤ a := by omega
    nlinarith [mul_le_mul_of_nonneg_right hab he.le]
  · intro hab
    have hab' : a + 1 ≤ b := by omega
    nlinarith [mul_le_mul_of_nonneg_right hab' he.le]

/-- The transition d = t*w assigns every correction to exactly one sum.
In applications use the comparison before rounding the two thresholds. -/
theorem transition {b c t w : ℝ} (hb : 0 < b) (hw : 0 < w) :
    (b ≤ t ∨ w < c) ↔ (if b*c ≤ t*w then b ≤ t else w < c) := by
  split_ifs with h
  · refine ⟨?_, Or.inl⟩
    rintro (h₁ | h₂)
    · exact h₁
    · exact le_of_mul_le_mul_right ((mul_lt_mul_of_pos_left h₂ hb).le.trans h) hw
  · refine ⟨?_, Or.inr⟩
    rintro (h₁ | h₂)
    · by_contra! h₃
      exact h ((mul_le_mul_of_nonneg_left h₃ hb.le).trans (mul_le_mul_of_nonneg_right h₁ hw.le))
    · exact h₂

/-- The endpoint 1/10 also occurs in counting the product of two
corrections by inverse congruences, even before using prime estimates. -/
theorem two_errors {t g : ℝ} (ht : 10*t + 6*g < 1)
    (ht₀ : 0 ≤ t) (hg : 0 ≤ g) :
    t + 3*(1/2+t+g)/2 < 1 ∧ 3*(1/2+t+g)/2 < 1 ∧ t < 1/10 := by
  repeat' constructor
  all_goals linarith

/-- Both prime and very unbalanced semiprime inputs disappear. -/
theorem prime_zero {p q t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) :
    corrected p q t = 0 := by
  simpa using corrected_zero (q := q) (t := t) hp (s := 1) Nat.one_pos hp.one_lt (Or.inr ht)

/-- Expansion of the two-position correction before bounding any sum. -/
theorem two_positions {A : Type*} [CommRing A] (p a f g r b h k : A) :
    (p-a+f+g)*(r-b+h+k) - (p-a)*(r-b) =
      (f+g)*r - (f+g)*b + p*(h+k) - a*(h+k) + (f+g)*(h+k) := by ring

section Series
variable {A : Type*} [CommRing A]

/-- In a quotient where two large factors cannot occur, invert
the truncation of the free sequence at the upper cutoff. -/
theorem remove_long {m r l : A} (h : m*(r+l) = 1) (hz : l^2 = 0) :
    (m + m^2*l)*r = 1 := by
  linear_combination (1+m*l)*h - m^2*hz

/-- An expansion with two or more factors v. The correction b is
the part of u^2 below the short cutoff. -/
theorem short_expansion {r u v g b : A} (h : g*r = 1) (hv : v = u*r - 1)
    (n : ℕ) (hz : (-v)^(n+2) = 0) :
    g + b*r = 2*u - (u^2-b)*r + u*v^2*(∑ j ∈ range n, (-v)^j) := by
  have ht := geom_sum_mul (-v) n
  have hh : u = g*(1+v) := by rw [hv]; linear_combination -u*h
  have hn : v^2*(-v)^n = 0 := by
    rw [pow_add, neg_sq, mul_comm] at hz
    exact hz
  linear_combination -(1-v+v^2*(∑ j ∈ range n, (-v)^j))*hh +
    g*v^2*ht - u*hv + g*hn
end Series

/-- The two complementary tails have equal size. The middle pairs
are counted without orientation. -/
theorem integer_weight {a b c k : ℤ} (h : a+b+c = k) :
    c - (a-b) = k - 2*a := by omega

/-- Inclusion-exclusion for the two possible oversized factors in
the short formula. The simultaneous failure is impossible. -/
theorem two_failures {p q u v w : ℕ} (hm : p*q*(u*v) ≤ w*w) :
    (if p*u ≤ w ∧ q*v ≤ w then (1:ℤ) else 0) =
    1 - (if w < p*u then (1:ℤ) else 0) - (if w < q*v then (1:ℤ) else 0) := by
  have nh : ¬ (w < p*u ∧ w < q*v) := by
    rintro ⟨hp,hq⟩
    have hc : w*w < (p*u)*(q*v) := by
      have hh := Nat.mul_le_mul hp hq
      nlinarith
    rw [show (p*u)*(q*v) = p*q*(u*v) by ring] at hc
    exact (not_lt_of_ge hm) hc
  split_ifs <;> omega

/-- The finite expansion for the unweighted pair transfer. -/
theorem integer_transfer {A : Type*} [CommRing A] (p q d e f g : A) :
    (p-d+f)*(q-e+g) - p*q =
      (f-d)*q + p*(g-e) + (f-d)*(g-e) := by ring

end
end BitstringSieve.DominantDivisor
