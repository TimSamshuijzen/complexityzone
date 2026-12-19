import ChenPairs.Marks

/-! # What the switched triple sum detects

Chen's Ω is a count of witnesses. Different witnesses can have the same
product, and the shifted product need only be rough, not prime.
-/

open Chen Finset
open scoped Classical

namespace ChenPairs.Sieve

noncomputable section

/-- The lower coordinates hit at least once by the shifted triple sum. -/
def omegaStarts (h x : ℕ) : Finset ℕ :=
  (shiftedKeyOmegaWitnesses h x).image (fun w => w.1.1 * w.1.2 * w.2 - h)

variable {h x p : ℕ}

theorem omega_not_isP2 (hp : p ∈ regular h x) (hw : p ∈ omegaStarts h x) :
    ¬IsP2 (p + h) := by
  obtain ⟨⟨⟨a, b⟩, c⟩, hw, he⟩ := mem_image.mp hw
  obtain ⟨hab, hc⟩ := mem_sigma.mp hw
  have ha := (mem_filter.mp hab).2.1
  have hb := (mem_filter.mp hab).2.2.1
  have hc' := (mem_filter.mp hc).2.1
  have hpos := (regular_data hp).1.pos
  change a * b * c - h = p at he
  have he' : p + h = a * b * c := by omega
  intro h₂
  have hl := (isP2_iff.mp h₂).2
  rw [he', (Nat.perm_primeFactorsList_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc'.ne_zero).length_eq,
    List.length_append, (Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq,
    Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb, Nat.primeFactorsList_prime hc'] at hl
  simp at hl

/-- Exactly the same middle-divisor set and empty switched fibre occur
for a prime pair and for a semiprime with both factors above x^(1/3). -/
theorem full_weight_iff (h0 : 0 < h) (hh : Even h) (hp : p ∈ regular h x) :
    (marks x (p + h) = ∅ ∧ p ∉ omegaStarts h x) ↔
      p ∈ pairs h x ∨ p ∈ balanced h x := by
  constructor
  · rintro ⟨hz, _⟩
    have hk := card_eq_zero.mpr hz
    by_cases ht : (p + h).Prime
    · exact .inl (mem_filter.mpr ⟨hp, ht⟩)
    · exact .inr (mem_filter.mpr ⟨hp, hk, (unmarked_band_iff hh hp hk).mpr ht⟩)
  · intro hm
    have hk : (marks x (p + h)).card = 0 := by
      rcases hm with ht | hb
      · exact prime_no_marks hp (mem_filter.mp ht).2
      · exact (mem_filter.mp hb).2.1
    exact ⟨card_eq_zero.mp hk, fun hw => omega_not_isP2 hp hw (unmarked_isP2 h0 hh hp hk)⟩

/-- If exactly one middle prime divides the regular neighbour, the band
test and a nonempty switched fibre are equivalent. -/
theorem one_mark_switch (h0 : 0 < h) (hh : Even h) (hp : p ∈ regular h x)
    (hk : (marks x (p + h)).card = 1) :
    Band x (p + h) ↔ p ∈ omegaStarts h x := by
  rw [one_mark_band_iff hh hp hk]
  refine ⟨fun hn => ?_, omega_not_isP2 hp⟩
  have hb : p ∈ shiftedKeyRegularBadPrimes h x := by
    obtain ⟨hs, he⟩ := mem_sdiff.mp hp
    exact mem_filter.mpr ⟨hs, hn, fun ht => he (mem_filter.mpr ⟨hs, ht⟩)⟩
  rcases shiftedKeyRegularBadPrimes_classification h0 hh hb with
      ⟨a, b, hab, ha, hb, had, hbd⟩ | ⟨a, b, c, hab, hc, he⟩
  · have hmany : 1 < (marks x (p + h)).card :=
      one_lt_card.mpr ⟨a, mem_filter.mpr ⟨ha, had⟩, b, mem_filter.mpr ⟨hb, hbd⟩, hab⟩
    omega
  · refine mem_image.mpr ⟨⟨(a, b), c⟩, mem_sigma.mpr ⟨hab, hc⟩, ?_⟩
    change a * b * c - h = p
    omega

/-- Project to distinct lower coordinates and keep precisely the regular
one-mark cases. This avoids charging triples that already lost all weight. -/
theorem triples_eq (h0 : 0 < h) (hh : Even h) (x : ℕ) :
    triples h x = (omegaStarts h x).filter (fun p =>
      p ∈ regular h x ∧ (marks x (p + h)).card = 1) := by
  ext p
  simp only [triples, mem_filter]
  exact ⟨fun ⟨hp, hk, hb⟩ => ⟨(one_mark_switch h0 hh hp hk).mp hb, hp, hk⟩,
    fun ⟨hw, hp, hk⟩ => ⟨hp, hk, (one_mark_switch h0 hh hp hk).mpr hw⟩⟩

theorem triples_le_omega (h0 : 0 < h) (hh : Even h) (x : ℕ) :
    (triples h x).card ≤ shiftedSieveOmega h x := by
  rw [triples_eq h0 hh, ← shiftedKeyOmegaWitnesses_card]
  exact (card_filter_le _ _).trans card_image_le

end
end ChenPairs.Sieve
