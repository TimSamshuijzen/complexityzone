import BitstringSieve.CentralDivisors
import Mathlib.NumberTheory.VonMangoldt

/-!
See ROUGH_INVERSE.md. Multiplication of arithmetic functions
is Dirichlet convolution. The inverse-sum estimates are external.
-/
open Finset Nat ArithmeticFunction
namespace BitstringSieve.RoughInverse
noncomputable section

/-- Restrict to integers avoiding the primes of P. -/
def sift (P : ℕ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n.Coprime P then f n else 0, by simp⟩

theorem sift_apply (P n : ℕ) (f : ArithmeticFunction ℤ) :
    sift P f n = if n.Coprime P then f n else 0 := rfl

theorem sift_mul (P : ℕ) (f g : ArithmeticFunction ℤ) :
    sift P f * sift P g = sift P (f*g) := by
  ext n
  rw [ArithmeticFunction.mul_apply, sift_apply, ArithmeticFunction.mul_apply]
  by_cases hn : n.Coprime P
  · rw [if_pos hn]
    refine sum_congr rfl fun x hx => ?_
    have he := (mem_divisorsAntidiagonal.mp hx).1
    rw [← he, Nat.coprime_mul_iff_left] at hn
    rw [sift_apply, sift_apply, if_pos hn.1, if_pos hn.2]
  · rw [if_neg hn]
    refine sum_eq_zero fun x hx => ?_
    have he := (mem_divisorsAntidiagonal.mp hx).1
    rw [← he, Nat.coprime_mul_iff_left] at hn
    rw [sift_apply, sift_apply]
    by_cases h : x.1.Coprime P
    · simp [show ¬ x.2.Coprime P from fun h' => hn ⟨h,h'⟩]
    · simp [h]

def M (P : ℕ) := sift P μ
def R (P : ℕ) := sift P (ζ : ArithmeticFunction ℤ)

theorem inverse (P : ℕ) : M P * R P = 1 := by
  rw [M, R, sift_mul, moebius_mul_coe_zeta]
  ext n
  rw [sift_apply, one_apply]
  by_cases h : n = 1 <;> simp [h]

def short (P W : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≤ W then M P n else 0, by simp⟩

def remnant (P W : ℕ) := 1 - short P W * R P

theorem vanishes (P W n : ℕ) (hn : n ≤ W) : remnant P W n = 0 := by
  have he : (short P W * R P) n = (M P * R P) n := by
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hp, hpos⟩ := mem_divisorsAntidiagonal.mp hx
    have hu : x.1 ≤ W := (le_of_dvd (Nat.pos_of_ne_zero hpos) ⟨x.2, hp.symm⟩).trans hn
    simp [short, hu]
  change (1 : ArithmeticFunction ℤ) n - (short P W * R P) n = 0
  rw [he, inverse, sub_self]

theorem group_identity {α : Type*} [CommRing α] (m r b : α) (h : m*r = 1) :
    m = m*(1-b*r)^2 + 2*b - r*b^2 := by
  linear_combination (2*b-r*b^2)*h

theorem split (P W : ℕ) :
    M P = M P * remnant P W ^ 2 + 2 * short P W - R P * short P W ^ 2 :=
  group_identity _ _ _ (inverse P)

/-- x and y denote the logarithmic lengths of the structured
and arbitrary sequences, w is the cutoff exponent. -/
theorem cutoff {x y : ℝ} (h₁ : 5*x+2*y < 4) (h₂ : 2*x+5*y < 4)
    (hx : 2/5 < x) :
    ∃ w : ℝ, 0 < w ∧ x+y-1 < w ∧ 4*w < x ∧ w + 3*y/2 < 1 ∧
        x + y/2 < 1 ∧ 2*(x+y-1)+x/2 < min x y := by
  have hm : max 0 (x+y-1) < min (x/4) (1-3*y/2) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    constructor <;> constructor <;> linarith
  obtain ⟨w, hw₁, hw₂⟩ := exists_between hm
  obtain ⟨ha, hb⟩ := max_lt_iff.mp hw₁
  obtain ⟨hc, hd⟩ := lt_min_iff.mp hw₂
  refine ⟨w, ha, hb, by linarith, by linarith, by linarith, ?_⟩
  rw [lt_min_iff]
  constructor <;> linarith

/-- Equal caps with an extra prescribed residue of length X^g.
The four strict inequalities pay for the two contributions
in each of the free and bilinear sums. -/
theorem extra_cutoff {x y v g : ℝ} (hx : x ≤ v) (hy : y ≤ v) (hg : 0 ≤ g)
    (h : 7*v + 16*g < 4) :
    let j := x+y+g-1
    j + g + y/2 < 3*x/4 ∧ j < y/2 ∧
    j + 3*g < x/4 ∧ 2*j + x/2 + 6*g < min x y := by
  dsimp only
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [lt_min_iff]
  constructor <;> linarith

def allowed (u v : ℚ) : Prop := u ≤ v ∧ 2*u + 5*v < 4

theorem tiers :
    allowed (50/100) (599/1000) ∧ allowed (51/100) (595/1000) ∧
    allowed (52/100) (591/1000) ∧ allowed (532/1000) (587/1000) ∧
    allowed (55/100) (579/1000) ∧ allowed (56/100) (575/1000) ∧
    allowed (571/1000) (571/1000) ∧
    (7:ℚ)*(55/100) + 16*(9/1000) < 4 ∧
    (7:ℚ)*(57/100) + 16*(6/10000) < 4 := by norm_num [allowed]

/-- The lower half of the sum with a logarithm centered at the square root. -/
def lowerTerm (d a : ℕ) : ℝ :=
  if d < a then ((μ d : ℝ) * ArithmeticFunction.log a - (μ d : ℝ) * ArithmeticFunction.log d) / 2 else 0

def half (n : ℕ) : ℝ := ∑ x ∈ n.divisorsAntidiagonal, lowerTerm x.1 x.2

theorem pair_term {d a : ℕ} (h : Squarefree (d*a)) :
    ((μ d : ℝ) * ArithmeticFunction.log a - (μ d : ℝ) * ArithmeticFunction.log d) / 2 =
      lowerTerm d a - (μ (d*a) : ℝ) * lowerTerm a d := by
  obtain ⟨hc, _, ha⟩ := Nat.squarefree_mul_iff.mp h
  have he : (μ (d*a) : ℝ) * (μ a : ℝ) = (μ d : ℝ) := by
    rw [isMultiplicative_moebius.map_mul_of_coprime hc, Int.cast_mul, mul_assoc, ← sq,
      ← Int.cast_pow, moebius_sq_eq_one_of_squarefree ha, Int.cast_one, mul_one]
  rcases lt_trichotomy d a with hlt | heq | hgt
  · simp [lowerTerm, hlt, not_lt_of_ge hlt.le]
  · subst d
    simp [lowerTerm]
  · rw [lowerTerm, lowerTerm, if_neg (not_lt_of_ge hgt.le), if_pos hgt]
    linear_combination (ArithmeticFunction.log a - ArithmeticFunction.log d) / 2 * -he

theorem half_identity {n : ℕ} (hn : Squarefree n) :
    Λ n = (1 - (μ n : ℝ)) * half n := by
  have h₁ : ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * ArithmeticFunction.log x.2 = Λ n := by
    rw [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
    rfl
  have h₂ : ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * ArithmeticFunction.log x.1 = -Λ n := by
    rw [sum_divisorsAntidiagonal (fun d _ => (μ d : ℝ) * ArithmeticFunction.log d)]
    exact sum_moebius_mul_log_eq
  have hs : ∑ x ∈ n.divisorsAntidiagonal, lowerTerm x.2 x.1 = half n := by
    unfold half
    conv_lhs => rw [← map_swap_divisorsAntidiagonal, Finset.sum_map]
    rfl
  calc
    Λ n = ∑ x ∈ n.divisorsAntidiagonal,
        ((μ x.1 : ℝ) * ArithmeticFunction.log x.2 - (μ x.1 : ℝ) * ArithmeticFunction.log x.1) / 2 := by
      rw [← sum_div, sum_sub_distrib, h₁, h₂]
      ring
    _ = ∑ x ∈ n.divisorsAntidiagonal,
        (lowerTerm x.1 x.2 - (μ n : ℝ) * lowerTerm x.2 x.1) := by
      refine sum_congr rfl fun x hx => ?_
      rw [← (mem_divisorsAntidiagonal.mp hx).1] at hn ⊢
      exact pair_term hn
    _ = (1 - (μ n : ℝ)) * half n := by
      rw [sum_sub_distrib, ← mul_sum, hs, sub_mul, one_mul]
      rfl

theorem half_prime {n : ℕ} (hn : Squarefree n) :
    (if n.Prime then Real.log n else 0) = (1 - (μ n : ℝ)) * half n := by
  rw [← half_identity hn]
  split_ifs with hp
  · exact (vonMangoldt_apply_prime hp).symm
  · exact (vonMangoldt_eq_zero_iff.mpr fun h =>
      moebius_ne_zero_iff_squarefree.mpr hn (moebius_apply_isPrimePow_not_prime h hp)).symm

/-- Exponents for the two factors in Maynard's fixed residue estimate. -/
theorem progression {t a η : ℝ} (hη : 0 < η) (h₁ : η ≤ a)
    (h₂ : a ≤ 1/20) (ht : t ≤ 1/2 + η/4) :
    a + 2*(t-a) < 1 ∧ 12*a + 7*(t-a) < 4 ∧ 20*a + 19*(t-a) < 10 := by
  refine ⟨by linarith, by linarith, by linarith⟩

end
end BitstringSieve.RoughInverse
