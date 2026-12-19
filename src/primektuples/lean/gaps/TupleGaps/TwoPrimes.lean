import TupleGaps.Patterns
import PrimeGaps.Unconditional246

/-! # Infinitely many translates with at least two primes

Use the general tuple theorem with the proved distribution theorem and
certificate. The numerical gap theorem alone does not imply this statement.
-/

open Finset

namespace TupleGaps

/-- Discharge both inputs of the theorem for arbitrary ordered 50-tuples. -/
theorem ordered_fifty (h : Fin 50 → ℕ) (hmono : StrictMono h)
    (ha : Finset.Admissible (univ.image h)) :
    {n : ℕ | 2 ≤ (univ.filter fun i => (n + h i).Prime).card}.Infinite :=
  Gaps246.thm_dhl bombieriVinogradov PrimeGaps.existsEpsCert50 h hmono ha

variable {H : Finset ℕ}

/-- Increasing enumeration preserves the number of prime offsets. -/
theorem fifty (ha : BitstringSieve.Admissible H) (hk : H.card = 50) :
    {n : ℕ | 2 ≤ (H.filter fun h => (n + h).Prime).card}.Infinite := by
  let f : Fin 50 → ℕ := H.orderEmbOfFin hk
  have hf : StrictMono f := (H.orderEmbOfFin hk).strictMono
  have he : univ.image f = H := H.image_orderEmbOfFin_univ hk
  have hadm : Finset.Admissible (univ.image f) := he.symm ▸ (admissible_iff H).mp ha
  refine (ordered_fifty f hf hadm).mono fun n hn => ?_
  change 2 ≤ (H.filter fun h => (n + h).Prime).card
  rw [← he, filter_image, card_image_of_injective _ hf.injective]
  exact hn

/-- Every admissible finite pattern of size at least 50 has arbitrarily
large translates in which at least two distinct members are prime. -/
theorem two_primes (ha : BitstringSieve.Admissible H) (hk : 50 ≤ H.card) :
    ∀ B : ℕ, ∃ n ≥ B, 2 ≤ (H.filter fun h => (n + h).Prime).card := by
  obtain ⟨K, hK, hcard⟩ := exists_subset_card_eq hk
  intro B
  obtain ⟨n, hn, hB⟩ := (fifty (admissible_subset ha hK) hcard).exists_gt B
  exact ⟨n, hB.le, le_trans hn (card_le_card (filter_subset_filter _ hK))⟩

end TupleGaps
