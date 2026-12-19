import BitstringSieve.Counting
import PrimeGapsTheory.NumberTheory.Admissible

/-! # The two admissibility predicates and dilations of an offset set -/

open Finset

namespace TupleGaps

variable {H K : Finset ℕ}

/-- Counting occupied residues is equivalent to exhibiting a missing residue. -/
theorem admissible_iff (H : Finset ℕ) :
    BitstringSieve.Admissible H ↔ Finset.Admissible H := by
  rw [Finset.admissible_iff_forall_prime_exists_lt_mod_ne]
  constructor
  · intro ha p hp
    have hc : (H.image (· % p)).card < (range p).card := by
      rw [card_range]
      exact ha p hp
    obtain ⟨a, ha', hn⟩ := not_subset.mp (mt card_le_card hc.not_ge)
    exact ⟨a, mem_range.mp ha', fun h hh he => hn (mem_image.mpr ⟨h, hh, he⟩)⟩
  · intro ha p hp
    obtain ⟨a, hlt, hmiss⟩ := ha p hp
    have hs : H.image (· % p) ⊂ range p := by
      constructor
      · intro r hr
        obtain ⟨h, _, rfl⟩ := mem_image.mp hr
        exact mem_range.mpr (Nat.mod_lt h hp.pos)
      · intro he
        obtain ⟨h, hh, he'⟩ := mem_image.mp (he (mem_range.mpr hlt))
        exact hmiss h hh he'
    simpa only [BitstringSieve.nu, card_range] using card_lt_card hs

theorem admissible_subset (ha : BitstringSieve.Admissible H) (hs : K ⊆ H) :
    BitstringSieve.Admissible K :=
  (admissible_iff K).mpr (((admissible_iff H).mp ha).subset hs)

/-- Multiplication acts on the old residue set. This also covers primes
dividing the multiplier, at which all offsets map to zero. -/
theorem nu_dilate_le (H : Finset ℕ) (D p : ℕ) :
    BitstringSieve.nu (H.image (D * ·)) p ≤ BitstringSieve.nu H p := by
  have he : (H.image (D * ·)).image (· % p) =
      (H.image (· % p)).image (fun r => D * r % p) := by
    rw [image_image, image_image]
    exact image_congr (fun h _ => (Nat.mul_mod_mod D h p).symm)
  unfold BitstringSieve.nu
  rw [he]
  exact card_image_le

theorem admissible_dilate (ha : BitstringSieve.Admissible H) (D : ℕ) :
    BitstringSieve.Admissible (H.image (D * ·)) :=
  fun p hp => (nu_dilate_le H D p).trans_lt (ha p hp)

end TupleGaps
