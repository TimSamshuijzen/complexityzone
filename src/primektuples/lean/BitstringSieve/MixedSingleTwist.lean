import BitstringSieve.MixedBinaryTernary

/-!
One primitive twist at 1080. SINGLE_TWIST.md gives the prime estimates.
The character computations below use signs at 8, exponents modulo 9
at 27, and a pair of conjugate quartic characters at 5.
-/
open Finset
namespace BitstringSieve.Mixed.SingleTwist

def tau (x : ℕ) : ℤ :=
  if x % 8 = 1 ∨ x % 8 = 7 then 1 else -1

def tau' (x : ℕ) : ℤ :=
  if x % 8 = 1 ∨ x % 8 = 3 then 1 else -1

theorem eight : ∀ b : Fin 8, b.val % 2 = 1 →
    tau (b.val+6) = tau' b.val ∧ tau (b.val+2) = -tau' b.val := by decide

theorem flip : ∀ b : Fin 8, b.val % 2 = 1 →
    tau (b.val+4) = -tau b.val ∧ tau' (b.val+4) = -tau' b.val := by decide

/-- Exponent of 2 modulo 27, reduced modulo 9 for the even character.
The entries at multiples of 3 are unused. -/
def log27 (x : ℕ) : ℕ :=
  [0, 0, 1, 0, 2, 5, 0, 7, 3, 0, 6, 4, 0, 8, 8, 0, 4, 6, 0, 3, 7, 0, 5, 2, 0, 1, 0][x % 27]?.getD 0

theorem table : ∀ i : Fin 18, log27 (2^i.val) = i.val % 9 := by decide

theorem twenty_seven :
    ∀ b : Fin 27, ∀ h : Fin 27, (h.val = 2 ∨ h.val = 25) →
      b.val % 3 ≠ 0 → (b.val+h.val) % 3 ≠ 0 →
      (log27 (b.val+h.val) + log27 b.val) % 9 =
        if log27 b.val % 3 = 0 then 0 else 3 := by
  set_option maxRecDepth 4096 in
    decide

noncomputable section

/-- The order-three Fourier expansion evaluated at the trivial
and the two nontrivial cube roots, whose sum is -1. -/
theorem cubic (w : ℂ) :
    (1+2*w)/3 + 2*((1-w)/3) = 1 ∧ (1+2*w)/3 - (1-w)/3 = w := by
  constructor <;> ring

def quartic (u v : ℂ) := ((-1+Complex.I)/2)*u + ((-1-Complex.I)/2)*v

/-- Evaluate at b/h = 2, 3, 4 modulo five. -/
theorem five :
    quartic Complex.I (-Complex.I) = -1 ∧
    quartic (-Complex.I) Complex.I = 1 ∧ quartic (-1) (-1) = 1 := by
  unfold quartic
  refine ⟨?_, ?_, ?_⟩
  · linear_combination Complex.I_sq
  · linear_combination -Complex.I_sq
  · ring

theorem six_terms (x y z u v : ℂ) :
    (x+y+z)*(u+v) = x*u+x*v+y*u+y*v+z*u+z*v := by ring

/-- A nonzero twist cannot disappear in all six terms. -/
theorem six_bound {ι : Type*} (S : Finset ι) (a T : ι → ℂ) (c : ℝ)
    (ha : ∀ i ∈ S, ‖a i‖ = c) :
    ‖∑ i ∈ S, a i * T i‖ ≤ c * ∑ i ∈ S, ‖T i‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun i hi => by rw [norm_mul, ha i hi])

/-- The restriction to reduced residues does not affect the pairing
when translation by half the period reverses all terms. -/
theorem half_period (f : ℕ → ℂ) (M : ℕ)
    (h : ∀ i ∈ range M, f (i+M) = -f i) :
    ∑ i ∈ range (M+M), f i = 0 := by
  rw [sum_range_add]
  have hs : (∑ i ∈ range M, f (M+i)) = ∑ i ∈ range M, -f i :=
    sum_congr rfl fun i hi => by rw [add_comm, h i hi]
  rw [hs, sum_neg_distrib, add_neg_cancel]

/-- Support of the signed composite weight. Let s be a maximal
divisor at most Y. If the complementary factor factors again, a
split with both sides above Y exists. -/
theorem large_factors (s a b Y : ℕ) (hs : 0 < s) (hsy : s ≤ Y) (ha : 1 < a) (hb : 1 < b)
    (hsize : Y^3 < s*(a*b))
    (hmax : ∀ d : ℕ, d ∣ s*(a*b) → d ≤ Y → d ≤ s) :
    ∃ d e : ℕ, d*e = s*(a*b) ∧ Y < d ∧ Y < e := by
  have ha' : Y < s*a := by
    by_contra! h
    have H := hmax (s*a) ⟨b, by ring⟩ h
    exact (not_le_of_gt (by simpa using Nat.mul_lt_mul_of_pos_left ha hs : s < s*a)) H
  have hb' : Y < s*b := by
    by_contra! h
    have H := hmax (s*b) ⟨a, by ring⟩ h
    exact (not_le_of_gt (by simpa using Nat.mul_lt_mul_of_pos_left hb hs : s < s*b)) H
  by_cases h : Y < b
  · exact ⟨s*a,b,by ring,ha',h⟩
  by_cases g : Y < a
  · exact ⟨s*b,a,by ring,hb',g⟩
  have hh := Nat.mul_le_mul hsy (Nat.mul_le_mul (le_of_not_gt g) (le_of_not_gt h))
  exact False.elim ((not_le_of_gt hsize) (by simpa [pow_succ, mul_assoc] using hh))

theorem replace_one (prime sieve : ℂ) :
    prime = -(sieve-prime) + sieve := by ring

theorem replace_both (x y a b : ℂ) :
    x*y = (a-x)*(b-y) + x*b + a*y - a*b := by ring

/-- Algebra of the convolution split, in a commutative ring with
multiplication standing for Dirichlet convolution. -/
theorem vaughan {R : Type*} [CommRing R] (mu lo hi ones l s t : R)
    (hm : mu = lo+hi) (hinv : mu*ones = 1) (hl : l = s+t) :
    l = lo*(ones*l) - lo*s*ones + s + (hi*ones)*t := by
  rw [hm] at hinv
  rw [hl]
  linear_combination -t * hinv

/-- Mean of the signed local factor at 5 over the four units.
The configurations with two allowed starts have cancelling signs. -/
theorem local_five (a b : ℝ) :
    (0*a + 0*a - b - b)/4 = -(2*a+2*b)/12 ↔ a = 2*b := by
  constructor <;> intro h <;> linarith

theorem compare_model (s t : ℝ) :
    t - (s-t)/3 = (4*t-s)/3 := by ring

theorem quadratic_step (A B C x c : ℝ) :
    (4/3 : ℝ) * ((A*(x-c)^2+B*(x-c)+C) -
        ((A*x^2+B*x+C)+(A*(x-c)^2+B*(x-c)+C))/2) =
      (2/3 : ℝ) * (-2*A*x*c + A*c^2 - B*c) := by ring

end
end BitstringSieve.Mixed.SingleTwist
