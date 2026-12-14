import BitstringSieve.RoughInverse

/-!
See QUARTER_FACTORS.md. We check the finite expansion, including its
boundary terms. The progression estimates and the interpretation of
the quotient of the convolution ring are outside this file.
-/
namespace BitstringSieve.QuarterFactors

section Inverse
variable {A : Type*} [CommRing A]

/-- Linear approximation for the inverse of the small part of R.
The error has at least two factors from the removed part f. -/
theorem first_order (m r f : A) (n : ℕ) (hinv : m*r = 1) :
    (r-f)*(m^(n+1) + ((n:A)+1)*m^(n+2)*f) =
    m^n + (n:A)*m^(n+1)*f - ((n:A)+1)*m^(n+2)*f^2 := by
  linear_combination (m^n + ((n:A)+1)*m^(n+1)*f)*hinv

/-- Truncating the geometric series after the fourth power.
This holds in any commutative quotient where f^5 vanishes. -/
theorem reciprocal (m l f : A) (c : ℕ → A)
    (hinv : m*(l+f) = 1) (h₁ : l*c 1 = 1)
    (h₂ : l*c 2 = c 1) (h₃ : l*c 3 = c 2)
    (h₄ : l*c 4 = c 3) (h₅ : l*c 5 = c 4) (hz : f^5 = 0) :
    m = c 1 - c 2*f + c 3*f^2 - c 4*f^3 + c 5*f^4 := by
  have h : (l+f)*(c 1 - c 2*f + c 3*f^2 - c 4*f^3 + c 5*f^4) = 1 := by
    linear_combination h₁ - f*h₂ + f^2*h₃ - f^3*h₄ + f^4*h₅ + c 5*hz
  rw [← mul_one m, ← h, ← mul_assoc, hinv, one_mul]

def coeff (s q : ℕ → A) (p : A) (i : ℕ) :=
  s i + q i + (i:A)*s (i+1)*p

/-- The nonzero terms after projecting to the target interval.
The first term includes the part summable by a free interval estimate. -/
def six (s q : ℕ → A) (p b : A) :=
  -(s 2 + q 2)*b + s 3*b^2 + 2*q 3*p*b +
    3*s 4*p^2*b - q 4*p^3 - 3*s 5*p^4

/-- The term s 4 * p^3 is low after first shortening s 4 * p. -/
def low (s q : ℕ → A) (p : A) :=
  s 1 + q 1 - q 2*p + (q 3 - s 3)*p^2 + 2*s 4*p^3

/-- Every monomial has at least five units of length, assigning
weight one to p and q, two to b, and zero to s. -/
def high (s q : ℕ → A) (p b : A) :=
  q 3*b^2 - q 4*(3*p^2*b + 3*p*b^2 + b^3) - s 4*b^3 +
    s 5*(-8*p^3*b - 6*p^2*b^2 + b^4) + (q 5 + 5*s 6*p)*(p+b)^4

theorem collect_terms (s q : ℕ → A) (p b : A) :
    let c := coeff s q p
    c 1 - c 2*(p+b) + c 3*(p+b)^2 - c 4*(p+b)^3 + c 5*(p+b)^4 =
      six s q p b + low s q p + high s q p b := by
  simp only [coeff, six, low, high, Nat.cast_ofNat, Nat.cast_one, Nat.reduceAdd]
  ring

theorem decomposition (s q : ℕ → A) (m l p b : A)
    (hinv : m*(l+(p+b)) = 1)
    (h₁ : l*coeff s q p 1 = 1) (h₂ : l*coeff s q p 2 = coeff s q p 1)
    (h₃ : l*coeff s q p 3 = coeff s q p 2) (h₄ : l*coeff s q p 4 = coeff s q p 3)
    (h₅ : l*coeff s q p 5 = coeff s q p 4)
    (hz : (p+b)^5 = 0) (hh : high s q p b = 0) :
    m = six s q p b + low s q p := by
  rw [reciprocal m l (p+b) (coeff s q p) hinv h₁ h₂ h₃ h₄ h₅ hz,
      collect_terms, hh, add_zero]

end Inverse

/-- Two length-one factors which miss the intermediate interval
necessarily give a length-two factor. -/
theorem pair {x y t a b : ℝ} (ht : a < 2*t)
    (hx : t < x) (hy : t < y) (h : ¬ (a < x+y ∧ x+y ≤ b)) : b < x+y :=
  lt_of_not_ge (fun h' => h ⟨by linarith,h'⟩)

/-- The three estimates used after imposing an extra congruence. -/
theorem ranges {x y g a : ℝ} (hx : x ≤ 580/1000) (hy : y ≤ 580/1000)
    (hg : g ≤ 1/10000) (ha : 161/1000 ≤ a) (hb : a ≤ 259/1000) :
    x+y-1+4*g < a ∧ 2*(x+y-1)+a+8*g < min x y ∧
    129/1000 + 2*g + 3*y/2 < 1 ∧ x+y/2+g < 1 := by
  rw [lt_min_iff]
  exact ⟨by linarith, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- a and b are the exponents at the ends of the permitted factor
interval. t=b-a and v=u-2*b are the two small length cutoffs. -/
theorem moving {u δ : ℝ}
    (hd : 0 < δ) (hs : 5*δ < 7-12*u) (hr : 4*δ < 7*u-4) :
    let a := 2*u-1+δ
    let b := 2-3*u-δ
    let t := b-a
    let v := u-2*b
    0 < v ∧ v < t ∧ a < 2*t ∧ 2*b+t > u ∧ 2*b < 4/7 ∧
      3*a < 4/7 ∧ 2*a+b > u ∧ a-t < t ∧ 2*a < 4/7 ∧
      2*u-1 < a ∧ 2*(2*u-1)+b < u := by
  dsimp only
  repeat' constructor
  all_goals linarith

/-- j counts primes in the quarter range and k counts larger primes.
This assumes that a collection of five length units cannot occur and
that at most three quarters alone do not reach the lower endpoint. -/
theorem counts {j k : ℕ} (h : j + 2*k ≤ 4) (h₀ : k = 0 → 4 ≤ j) :
    (k = 1 ∧ j ≤ 1) ∨ (k = 2 ∧ j = 0) ∨ (k = 1 ∧ j = 2) ∨
    (k = 0 ∧ j = 4) := by omega

/-- A quarter prime and all the tiny primes together cannot cross
the lower endpoint without giving an intermediate divisor. -/
theorem first_crossing {p a t b : ℝ} (hb : a+t ≤ b)
    (hp : p ≤ a) (xs : List ℝ) (hx : ∀ x ∈ xs, x ≤ t)
    (avoid : ∀ ys : List ℝ, List.IsPrefix ys xs → ¬ (a < p + ys.sum ∧ p + ys.sum ≤ b)) :
    p + xs.sum ≤ a := by
  induction xs generalizing p with
  | nil => simpa using hp
  | cons x xs ih =>
    have h : p+x ≤ a := by
      by_contra! h
      have hh := avoid [x] ⟨xs, by simp⟩
      simp only [List.sum_singleton] at hh
      exact hh ⟨h, by linarith [hx x (by simp)]⟩
    rw [List.sum_cons, ← add_assoc]
    apply ih h (fun y hy => hx y (by simp [hy]))
    intro ys hys
    obtain ⟨zs,hzs⟩ := hys
    simpa [add_assoc] using avoid (x::ys) ⟨zs, by simp [hzs]⟩

open ArithmeticFunction
/-- Removing the complete sum of the coefficients on a small cofactor
uses only the convolution inverse, including for non-squarefree inputs. -/
theorem collapse (p : ℕ) :
    RoughInverse.M p ^ 2 * RoughInverse.R p = RoughInverse.M p := by
  rw [sq, mul_assoc, RoughInverse.inverse, mul_one]

/-- The correction for a prime with one cofactor and the three other
cases when the sum of small divisors collapses. -/
theorem weights (m c : ℤ) :
    -m+c = -(m-c) ∧ (-1:ℤ)^2*m+m = 2*m ∧
    (-1:ℤ)^3*m+m = 0 ∧ (-1:ℤ)^4*m+m = 2*m := by
  exact ⟨by ring, by ring, by ring, by ring⟩

end BitstringSieve.QuarterFactors
