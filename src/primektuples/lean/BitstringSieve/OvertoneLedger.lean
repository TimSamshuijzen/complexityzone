import Mathlib.Tactic
import Mathlib.Data.Nat.Squarefree

/-!
A finite divisor bound for the fifth-root survivor set.
All scores are integers. The analytic estimates in SWITCHED_SEMIPRIMES.md
are separate arguments on paper.
-/

open Finset
namespace BitstringSieve.OvertoneLedger

/-- Two ordered factors, including units. -/
def tau (m : ℕ) : ℤ := m.divisors.card

/-- Three ordered factors, including units. -/
def tau3 (m : ℕ) : ℤ := ∑ d ∈ m.divisors, tau d

/-- Six times the nonnegative weight Q of the note. -/
def score (m : ℕ) : ℤ := 18 - 9 * tau m + 2 * tau3 m

def primeBit (m : ℕ) : ℤ := if m.Prime then 1 else 0

def eligible (u m : ℕ) : Prop :=
  1 < m ∧ Squarefree m ∧ m < (u+1)^5 ∧ ∀ p ∈ m.primeFactors, u < p

variable {m n u : ℕ}

theorem powerset_sum (hm : Squarefree m) (b : ℤ) :
    ∑ d ∈ m.divisors, b ^ d.primeFactors.card = (1+b)^m.primeFactors.card := by
  calc
    _ = ∑ t ∈ m.primeFactors.powerset, ∏ _p ∈ t, b := by
      refine sum_nbij' Nat.primeFactors (fun t => ∏ p ∈ t, p) ?_ ?_ ?_ ?_ ?_
      · exact fun d hd => mem_powerset.mpr (Nat.primeFactors_mono
          (Nat.dvd_of_mem_divisors hd) hm.ne_zero)
      · intro t ht
        have hh := prod_dvd_prod_of_subset t m.primeFactors (fun p => p) (mem_powerset.mp ht)
        rw [Nat.prod_primeFactors_of_squarefree hm] at hh
        exact Nat.mem_divisors.mpr ⟨hh,hm.ne_zero⟩
      · exact fun d hd => Nat.prod_primeFactors_of_squarefree
          (hm.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
      · exact fun t ht => Nat.primeFactors_prod fun _ hp =>
          Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp)
      · intro d hd
        rw [prod_const]
    _ = _ := by rw [← prod_one_add,prod_const]

theorem tau_eq (hm : Squarefree m) : tau m = 2^m.primeFactors.card := by
  simpa [tau] using powerset_sum hm 1

theorem tau3_eq (hm : Squarefree m) : tau3 m = 3^m.primeFactors.card := by
  have he := powerset_sum hm 2
  norm_num at he
  rw [tau3,← he]
  exact sum_congr rfl fun _ hd => tau_eq (hm.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))

theorem few (h : eligible u m) :
    1 ≤ m.primeFactors.card ∧ m.primeFactors.card ≤ 4 := by
  obtain ⟨hl,hs,hh,hp⟩ := h
  have he := Nat.prod_primeFactors_of_squarefree hs
  constructor
  · by_contra! h
    rw [card_eq_zero.mp (by omega : m.primeFactors.card = 0), prod_empty] at he
    omega
  by_contra! h
  apply (not_le.mpr hh)
  calc
    _ ≤ (u+1)^m.primeFactors.card := Nat.pow_le_pow_right (by omega) h
    _ = ∏ _p ∈ m.primeFactors, (u+1) := (prod_const _).symm
    _ ≤ ∏ p ∈ m.primeFactors, p := prod_le_prod' hp
    _ = m := he

theorem prime_iff_single (hs : Squarefree m) : m.Prime ↔ m.primeFactors.card = 1 := by
  constructor
  · exact fun hp => by rw [hp.primeFactors,card_singleton]
  intro hc
  obtain ⟨p,hp⟩ := card_eq_one.mp hc
  have ht := Nat.prime_of_mem_primeFactors (show p ∈ m.primeFactors by simp [hp])
  have he := Nat.prod_primeFactors_of_squarefree hs
  rw [hp,prod_singleton] at he
  exact he ▸ ht

theorem ledger (h : eligible u m) :
    (tau m = 2 ∧ score m = 6 ∧ primeBit m = 1) ∨
    (tau m = 4 ∧ score m = 0 ∧ primeBit m = 0) ∨
    (tau m = 8 ∧ score m = 0 ∧ primeBit m = 0) ∨
    (tau m = 16 ∧ score m = 36 ∧ primeBit m = 0) := by
  have hs := h.2.1
  obtain ⟨hl,hh⟩ := few h
  simp only [score,tau_eq hs,tau3_eq hs,primeBit,prime_iff_single hs]
  interval_cases m.primeFactors.card <;> norm_num

theorem pointwise (hl : eligible u n) (hr : eligible u m) :
    score n * (4 - tau m) + score m * (4 - tau n) ≤ 24 * (primeBit n * primeBit m) := by
  rcases ledger hl with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩ <;>
    rcases ledger hr with ⟨hd,he,hf⟩|⟨hd,he,hf⟩|⟨hd,he,hf⟩|⟨hd,he,hf⟩ <;>
    norm_num [ha,hb,hc,hd,he,hf]

def mass (A : Finset ℕ) (g : ℕ) := ∑ n ∈ A, (score n + score (n+g))
def marked (A : Finset ℕ) (g : ℕ) :=
  ∑ n ∈ A, (score n * tau (n+g) + score (n+g) * tau n)
def pairs (A : Finset ℕ) (g : ℕ) := ∑ n ∈ A, primeBit n * primeBit (n+g)

theorem divisor_test {A : Finset ℕ} {g : ℕ}
    (h : ∀ n ∈ A, eligible u n ∧ eligible u (n+g)) :
    4 * mass A g - marked A g ≤ 24 * pairs A g := by
  rw [mass,marked,pairs,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun n hn => ?_
  have he := pointwise (h n hn).1 (h n hn).2
  linarith only [he]

theorem positive {A : Finset ℕ} {g : ℕ}
    (h : ∀ n ∈ A, eligible u n ∧ eligible u (n+g))
    (hsmall : marked A g < 4 * mass A g) : 0 < pairs A g := by
  linarith only [hsmall,divisor_test h]

/-- The gap is fixed. The sets may be any finite samples of eligible starts.
A strict inequality at unbounded sieve depths already implies unbounded primes. -/
theorem supply {g : ℕ} (A : ℕ → Finset ℕ)
    (h : ∀ u, ∀ n ∈ A u, eligible u n ∧ eligible u (n+g))
    (hsmall : ∀ b : ℕ, ∃ u ≥ b, marked (A u) g < 4 * mass (A u) g) :
    ∀ b : ℕ, ∃ p > b, p.Prime ∧ (p+g).Prime := by
  intro b
  obtain ⟨u,hu,ht⟩ := hsmall b
  have hp := positive (h u) ht
  by_contra hn
  apply hp.ne'
  unfold pairs
  apply sum_eq_zero
  intro p hmem
  by_cases h₁ : p.Prime
  · have hh : u < p := (h u p hmem).1.2.2.2 p (by simp [h₁.primeFactors])
    have h₂ : ¬ (p+g).Prime := fun he => hn ⟨p,hu.trans_lt hh,h₁,he⟩
    simp [primeBit,h₂]
  simp [primeBit,h₁]

end BitstringSieve.OvertoneLedger
