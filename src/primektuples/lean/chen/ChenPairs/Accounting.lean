import ChenPairs.Switch

/-! # Exact accounting before the final relaxation in inequality (28) -/

open Chen Finset
open scoped Classical

namespace ChenPairs.Sieve

noncomputable section

def middleTotal (h x : ℕ) := ∑ q ∈ midPrimes x, shiftedSievedPrimeCountAt h x q

/-- All marks on discarded primes and the third and later marks on any
regular prime. Each of these was charged in the analytic middle sum. -/
def excess (h x : ℕ) :=
  (∑ p ∈ shiftedKeyExceptionalPrimes h x, (marks x (p + h)).card) +
    ∑ p ∈ regular h x, ((marks x (p + h)).card - 2)

theorem middleTotal_eq (h x : ℕ) :
    middleTotal h x = ∑ p ∈ shiftedKeySievedPrimes h x, (marks x (p + h)).card := by
  unfold marks
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← card_filter]
  unfold shiftedSievedPrimeCountAt
  congr 1
  ext p
  simp only [shiftedKeySievedPrimes, mem_filter]
  tauto

private theorem regular_identity {h : ℕ} (hh : Even h) (x : ℕ) :
    2 * (pairs h x).card + 2 * (balanced h x).card + (light h x).card +
      (triples h x).card + (∑ p ∈ regular h x, (marks x (p + h)).card) =
      2 * (regular h x).card + ∑ p ∈ regular h x, ((marks x (p + h)).card - 2) := by
  unfold pairs balanced light triples
  simp only [card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [show 2 * (regular h x).card = ∑ _p ∈ regular h x, 2 by simp [mul_comm],
    ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases ht : (p + h).Prime
  · simp [ht, prime_no_marks hp ht, prime_no_band ht]
  by_cases hz : (marks x (p + h)).card = 0
  · simp [ht, hz, (unmarked_band_iff hh hp hz).mpr ht]
  by_cases ho : (marks x (p + h)).card = 1
  · by_cases hb : Band x (p + h) <;> simp [ht, ho, hb]
  · simp [ht, hz, ho]
    omega

/-- A natural-number identity with no asymptotic or parity assumption on x. -/
theorem accounting {h : ℕ} (hh : Even h) (x : ℕ) :
    2 * (pairs h x).card + 2 * (balanced h x).card + (light h x).card +
      (triples h x).card + middleTotal h x + 2 * (shiftedKeyExceptionalPrimes h x).card =
      2 * shiftedSievedPrimeCount h x + excess h x := by
  have he : shiftedKeyExceptionalPrimes h x ⊆ shiftedKeySievedPrimes h x := filter_subset _ _
  have hs : (regular h x).card + (shiftedKeyExceptionalPrimes h x).card =
      shiftedSievedPrimeCount h x := card_sdiff_add_card_eq_card he
  have hm : (∑ p ∈ regular h x, (marks x (p + h)).card) +
      (∑ p ∈ shiftedKeyExceptionalPrimes h x, (marks x (p + h)).card) = middleTotal h x := by
    rw [middleTotal_eq]
    exact sum_sdiff he
  have hr := regular_identity hh x
  unfold excess
  omega

/-- The extra charge in the switched sum counts the surplus witnesses,
including repetitions and witnesses with no regular one-mark target. -/
def surplus (h x : ℕ) := excess h x + (shiftedSieveOmega h x - (triples h x).card)

theorem corrected_identity {h : ℕ} (h0 : 0 < h) (hh : Even h) (x : ℕ) :
    2 * (pairs h x).card + 2 * (balanced h x).card + (light h x).card +
      middleTotal h x + shiftedSieveOmega h x + 2 * (shiftedKeyExceptionalPrimes h x).card =
      2 * shiftedSievedPrimeCount h x + surplus h x := by
  have := accounting hh x
  have := triples_le_omega h0 hh x
  unfold surplus
  omega

end
end ChenPairs.Sieve
