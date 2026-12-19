import BitstringSieve.LargestPrime

/-!
Finite arithmetic and weight identities in SIMULTANEOUS_FACTORS.md.
The distribution bounds on the four inputs are analytic estimates.
-/

open Finset
namespace BitstringSieve.SimultaneousFactors
noncomputable section

/-- No prime smaller than p divides this cofactor. Includes the cofactor 1. -/
def rough (p r : ℕ) : Prop := ∀ l : ℕ, l.Prime → l ∣ r → p ≤ l

theorem least_factor {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    (p*r).minFac = p ↔ rough p r := by
  have hn : p*r ≠ 1 := by
    have := Nat.le_mul_of_pos_right p hr
    have := hp.one_lt
    omega
  constructor
  · intro he l hl h
    rw [← he]
    exact Nat.minFac_le_of_dvd hl.one_lt (dvd_mul_of_dvd_right h p)
  · intro h
    refine le_antisymm (Nat.minFac_le_of_dvd hp.one_lt (dvd_mul_right p r)) ?_
    have hl := Nat.minFac_prime hn
    rcases hl.dvd_mul.mp (Nat.minFac_dvd (p*r)) with hd | hd
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hl hp).mp hd).symm
    · exact h _ hl hd

theorem distinct {p q r s : ℕ} (hp : 2 < p) (h : p*r + 2 = q*s) : p ≠ q := by
  rintro rfl
  have hd : p ∣ 2 := (Nat.dvd_add_right (dvd_mul_right p r)).mp
    (by rw [h]; exact dvd_mul_right p s)
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)

/-- All later solutions to a fixed gap have the same progression parameter. -/
theorem later {p q r s r' s' : ℕ} (hp : p.Prime) (hq : q.Prime) (h2 : 2 < p)
    (h : p*r + 2 = q*s) (h' : p*r' + 2 = q*s') (hr : r ≤ r') :
    ∃ k : ℕ, r' = r + q*k ∧ s' = s + p*k := by
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).mpr (distinct h2 h)
  have he : p * (r' - r) = q * (s' - s) := by
    rw [Nat.mul_sub, Nat.mul_sub]
    omega
  have hd : q ∣ p * (r' - r) := by rw [he]; exact dvd_mul_right _ _
  obtain ⟨k, hk⟩ := hc.symm.dvd_of_dvd_mul_left hd
  have hkr : r' = r + q*k := by omega
  refine ⟨k, hkr, Nat.eq_of_mul_eq_mul_left hq.pos ?_⟩
  rw [← h', hkr, Nat.mul_add, Nat.mul_add, ← h]
  ring

theorem shift {p q r s : ℕ} (h : p*r + 2 = q*s) (k : ℕ) :
    p*(r + q*k) + 2 = q*(s + p*k) := by
  rw [Nat.mul_add, Nat.mul_add, ← h]
  ring

/-- The gap and the absence of all smaller prime divisors are retained. -/
theorem restricted {p q r s r' s' : ℕ} (hp : p.Prime) (hq : q.Prime) (h2 : 2 < p)
    (h : p*r + 2 = q*s) (hr : r ≤ r') (hr' : 0 < r') (hs' : 0 < s') :
    p*r' + 2 = q*s' ∧ (p*r').minFac = p ∧ (q*s').minFac = q ↔
      ∃ k : ℕ, r' = r + q*k ∧ s' = s + p*k ∧ rough p (r+q*k) ∧ rough q (s+p*k) := by
  rw [least_factor hp hr', least_factor hq hs']
  constructor
  · rintro ⟨he, hu, hv⟩
    obtain ⟨k, hk, hk'⟩ := later hp hq h2 h he hr
    exact ⟨k, hk, hk', hk ▸ hu, hk' ▸ hv⟩
  · rintro ⟨k, rfl, rfl, hu, hv⟩
    exact ⟨shift h k, hu, hv⟩

/-- a and b flag active members. u and v are the exact weights V(p)/V_Y. -/
def single (a b : Bool) (u v : ℝ) : ℝ :=
  if a then (if b then 0 else 1-u) else (if b then 1-v else 0)

def double (a b : Bool) (u v : ℝ) : ℝ := if a && b then u+v-1 else 0

def halfCount (a b : Bool) : ℝ := if a = b then 0 else 1/2

def moment (a b : Bool) (g t : ℝ) : ℝ :=
  ((if a then g else 0) + (if b then t else 0))/2

def isolated (a b : Bool) (g t : ℝ) : ℝ :=
  if a = b then 0 else moment a b g t

theorem credits (a b : Bool) (u v : ℝ) :
    let j := isolated a b (2*u-1) (2*v-1)
    single a b u v = halfCount a b - j ∧
    double a b u v = moment a b (2*u-1) (2*v-1) - j ∧
    single a b u v - double a b u v = LargestPrime.score a b u v := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> cases a <;> cases b <;>
    simp [single, double, halfCount, isolated, moment, LargestPrime.score,
      LargestPrime.charge] <;> ring

/-- Retaining the terms below the pivot gives a one-sided bound on the
isolated moment with a known sign. -/
theorem pivot {ι : Type*} (P : Finset ι) (g : ι → ℝ) (t : ℝ) :
    ∑ i ∈ P, g i ≤ t * P.card + ∑ i ∈ P, max 0 (g i - t) := by
  rw [mul_comm t, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by linarith [le_max_right (0 : ℝ) (g i - t)]

/-- A check on the implication with a common error budget e. -/
theorem comparison {C J A U D twins e : ℝ}
    (hu : U = C-J) (hd : D = A-J) (hc : C + twins ≤ 3.51065 + e)
    (ha : 2.2513 - e ≤ A) (hj : J ≤ C/20 + 1.3973 + e) (he : 0 ≤ e) :
    0.6784 + twins/20 - 3*e ≤ D ∧
    0.35*U + 0.3825*twins + 0.0002 - 3*e ≤ D ∧
    U-D+twins ≤ 1.25935 + 2*e := by
  constructor
  · linarith
  constructor <;> linarith

theorem sufficient {U D twins e : ℝ}
    (hl : 0.6664-e ≤ U-D+twins) (hr : U-D ≤ 0.666+e) :
    0.0004-2*e ≤ twins := by linarith

end
end BitstringSieve.SimultaneousFactors
