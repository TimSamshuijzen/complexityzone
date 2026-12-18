import BitstringSieve.CongruenceErrors
import Mathlib.Analysis.Complex.Basic

/-!
See THREE_PRIME_INDICES.md. This module verifies the finite reduction
and the exponent calculations. Poisson summation and the spectral
large sieve estimate used in the note are outside this module.
-/

open Finset
namespace BitstringSieve.ThreePrimeIndices
noncomputable section

/-- Reciprocity with Bezout representatives of the two inverses. -/
theorem inverse_reciprocity {m n i j : ℝ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hi : m*i + n*j = 1) :
    i/n + j/m = 1/(m*n) := by
  field_simp
  linear_combination (m*n)*hi

/-- The small phase in the original Poisson formula combines with
the correction from reciprocity using y = p + 2 b h. -/
theorem shift_phase {p y b h d e r k : ℝ}
    (hp : p ≠ 0) (hy : y ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (he : e ≠ 0) (hr : r ≠ 0) (ht : y = p+2*b*h) :
    2*k/(b*d*r*(p*e)) - 4*h*k/(r*y*d*(p*e)) = 2*k/(b*d*r*y*e) := by
  field_simp
  rw [ht]
  ring

/-- A common representative of the inverse works for both moduli. -/
theorem inverse_restriction {m j u v w : ℤ} (hj : u*v*w ∣ m*j-1) :
    u*v ∣ m*j-1 ∧ u*w ∣ m*j-1 := by
  refine ⟨dvd_trans (dvd_mul_right _ _) hj, dvd_trans ?_ hj⟩
  rw [mul_right_comm u v w]
  exact dvd_mul_right _ _

/-- A single copy of the shared factor suffices after squaring. -/
theorem phase_difference {u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (j k l : ℝ) :
    k*j/(u*v) - l*j/(u*w) = (k*w-l*v)*j/(u*v*w) := by
  field_simp
  ring

theorem level_recovery {v w p q : ℕ} (hv : Nat.Prime v)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (he : v*w = p*q) :
    v = p ∨ v = q := by
  have hd : v ∣ p*q := ⟨w, he.symm⟩
  rcases hv.dvd_mul.mp hd with h|h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hv hp).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hv hq).mp h)

/-- After removing multiples of the corresponding prime, the
zero spectral index consists precisely of repeated pairs. -/
theorem collision {v w k l : ℕ} (hv : Nat.Prime v) (hw : Nat.Prime w)
    (hk : ¬ v ∣ k) : k*w = l*v ↔ v = w ∧ k = l := by
  constructor
  · intro h
    have hd : v ∣ k*w := h.symm ▸ dvd_mul_left v l
    have he := (Nat.prime_dvd_prime_iff_eq hv hw).mp
      ((hv.dvd_mul.mp hd).resolve_left hk)
    subst w
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hv.pos h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- For distinct primes and a fixed spectral index the first
frequency lies in just one class modulo the first prime. -/
theorem difference_fibre {v w k l k' l' : ℤ} (h : IsCoprime v w)
    (he : k*w-l*v = k'*w-l'*v) : v ∣ k-k' := by
  apply h.dvd_of_dvd_mul_right
  exact ⟨l-l', by linear_combination he⟩

/-- Squared norm of a sequence grouped by an integer difference.
The bound also applies to the larger fibres for equal primes. -/
theorem grouped_norm {ι α : Type*} [DecidableEq α] (I : Finset ι)
    (A : Finset α) (f : ι → α) (z : ι → ℂ) (B : ℕ)
    (hf : ∀ i ∈ I, f i ∈ A)
    (hb : ∀ a ∈ A, (I.filter fun i => f i = a).card ≤ B) :
    (∑ a ∈ A, ‖∑ i ∈ I with f i = a, z i‖ ^ 2) ≤
      (B:ℝ) * ∑ i ∈ I, ‖z i‖ ^ 2 := by
  have ht : (∑ a ∈ A, ∑ i ∈ I with f i = a, ‖z i‖ ^ 2) =
      ∑ i ∈ I, ‖z i‖ ^ 2 := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i hi => by simp [hf i hi]
  rw [← ht, mul_sum]
  refine sum_le_sum fun a ha => ?_
  let T := I.filter fun i => f i = a
  calc
    _ ≤ (∑ i ∈ T, ‖z i‖)^2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le T z) 2
    _ ≤ (T.card : ℝ) * ∑ i ∈ T, ‖z i‖ ^ 2 := sq_sum_le_card_mul_sum_sq ..
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb a ha) (by positivity)

/-- The longer fibres at equal primes are paid for by their
smaller number of levels. -/
theorem level_norm_budget {P F : ℝ} (hp : 0 < P) :
    P^2 * (F^2*(1+F/P)) + P * F^3 ≤ 2*P^2*F^2*(1+F/P) := by
  have hid : P^2 * (F^2*(1+F/P)) = P^2*F^2 + P*F^3 := by
    field_simp
    ring
  have he : 2*P^2*F^2*(1+F/P) = 2*(P^2 * (F^2*(1+F/P))) := by ring
  rw [he, hid]
  nlinarith [sq_nonneg (P*F)]

/-- Exponents of P, B, D, E, F and the auxiliary modulus r. -/
structure Scales where
  x : ℝ
  b : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  ρ : ℝ
  xlo : 205/1000 ≤ x
  xhi : x ≤ 206/1000
  blo : 203/1000 ≤ b
  bhi : b ≤ 204/1000
  dhi : d ≤ 402/1000
  ehi : e ≤ 402/1000
  flo : 0 ≤ f
  fhi : f ≤ x+b+d+e-1+1/100000
  rlo : 0 ≤ ρ
  rhi : ρ ≤ 1/1000000

namespace Scales
variable (s : Scales)

theorem sizes :
    187/1000 ≤ s.d ∧ 187/1000 ≤ s.e ∧ s.f ≤ 215/1000 := by
  have := s.fhi
  have := s.flo
  have := s.dhi
  have := s.ehi
  have := s.xhi
  have := s.bhi
  constructor
  · linarith
  constructor <;> linarith

/-- The extra spectral factor from the length of the dual m sum. -/
theorem dual_loss :
    max 0 (s.d-s.e-s.x) ≤ 10/1000 := by
  exact max_le (by norm_num) (by linarith [s.sizes.2.1, s.dhi, s.xlo])

theorem exceptional_loss :
    7/64 * max 0 (s.d-s.x) ≤ 22/1000 := by
  have : max 0 (s.d-s.x) ≤ 197/1000 :=
    max_le (by norm_num) (by linarith [s.dhi, s.xlo])
  linarith

/-- After Poisson normalization and summation over small residues.
The other powers of logarithms are absorbed by the strict margins. -/
def base : ℝ := 1+s.x-s.b+s.f+5*s.ρ

theorem spectral :
    s.base + (s.x-s.d-s.e)/4 - min s.f s.x/2 + s.ρ/2 +
      max 0 (s.d-s.e-s.x)/4 + 7/64 * max 0 (s.d-s.x) < 991/1000 := by
  have hm : s.f-10/1000 ≤ min s.f s.x :=
    le_min (by linarith) (by linarith [s.sizes.2.2, s.xlo])
  unfold base
  linarith [s.dual_loss, s.exceptional_loss, s.rhi, s.xhi, s.dhi,
    s.ehi, s.fhi, s.blo]

theorem ramanujan :
    s.base - (s.d+s.x)/2 < 913/1000 := by
  unfold base
  linarith [s.fhi, s.rhi, s.xhi, s.dhi, s.ehi]

/-- At multiples k = v j the remaining divisor and the inverse
variable have well separated lengths. -/
theorem multiple_sizes (hm : s.x ≤ s.f) :
    388/1000 ≤ s.d ∧ 388/1000 ≤ s.e ∧ s.f-s.x ≤ 10/1000 := by
  have := s.fhi
  have := s.dhi
  have := s.ehi
  have := s.bhi
  constructor
  · linarith
  constructor <;> linarith

theorem multiple_cost (hm : s.x ≤ s.f) :
    s.base - s.x + (s.ρ+s.d-s.x-s.e)/2 < 93/100 ∧
    s.base - s.x + (s.f-s.x-s.d)/2 < 93/100 := by
  have hs := s.multiple_sizes hm
  obtain ⟨hl, he, hj⟩ := hs
  unfold base
  constructor <;> linarith [s.xhi, s.blo, s.dhi, s.rhi, s.xlo]

theorem diagonal_frequency (hf : s.f ≤ 1999/10000) :
    s.base - (s.x+s.f)/2 < 99998/100000 := by
  unfold base
  linarith [s.xhi, s.blo, s.rhi]

theorem diagonal_product (hg : s.d+s.e ≤ 7908/10000) :
    s.base - (s.x+s.f)/2 < 99998/100000 := by
  unfold base
  linarith [s.xhi, s.blo, s.rhi, s.fhi]

theorem local_product (hg : s.d+s.e ≤ 1+s.b-2*s.x-2/10000) :
    s.base - (s.x+s.f)/2 < 99998/100000 := by
  unfold base
  linarith [s.rhi, s.fhi]

end Scales

theorem covered_labels :
    (2:ℝ)*(202/1000+1929/10000) < 7908/10000 ∧
    (2:ℝ)*(202/1000+1934/10000) = 7908/10000 ∧
    (2:ℝ)*(202/1000+200/1000) > 7908/10000 := by norm_num

/-- The repeated-pair bound exceeds the target at the upper corner
even before the residue losses. -/
theorem remaining_diagonal :
    (206:ℝ)/1000 + (804/1000)/2 + (1-203/1000)/2 = 10065/10000 := by
  norm_num

end
end BitstringSieve.ThreePrimeIndices
