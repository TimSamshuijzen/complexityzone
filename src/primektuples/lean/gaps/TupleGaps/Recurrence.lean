import BitstringSieve.Main

/-! # Extracting a single pair that recurs at arbitrarily large starts -/

open BitstringSieve Finset Filter

namespace TupleGaps

variable {H : Finset ℕ}

/-- The finite pigeonhole argument goes in front of the quantifier over
bounds. A single ordered pair then works for all bounds. -/
theorem fixed_pair_of_two
    (ht : ∀ B : ℕ, ∃ n ≥ B, 2 ≤ (H.filter fun h => (n + h).Prime).card) :
    ∃ a ∈ H, ∃ b ∈ H, a < b ∧ InfinitelyManyPrimeTuples {a, b} := by
  have hf : ∃ᶠ n : ℕ in atTop, ∃ a ∈ H, ∃ b ∈ H,
      a < b ∧ (n + a).Prime ∧ (n + b).Prime := by
    refine frequently_atTop.mpr fun B => ?_
    obtain ⟨n, hn, hc⟩ := ht B
    obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.mp hc
    obtain ⟨ha', hpa⟩ := mem_filter.mp ha
    obtain ⟨hb', hpb⟩ := mem_filter.mp hb
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨n, hn, a, ha', b, hb', h, hpa, hpb⟩
    · exact ⟨n, hn, b, hb', a, ha', h, hpb, hpa⟩
  obtain ⟨a, ha, h⟩ := (frequently_exists_finset H).mp hf
  obtain ⟨b, hb, h'⟩ := (frequently_exists_finset H).mp h
  obtain ⟨_, hab, _⟩ := h'.exists
  refine ⟨a, ha, b, hb, hab, fun B => ?_⟩
  obtain ⟨n, hn, _, hpa, hpb⟩ := frequently_atTop.mp h' B
  exact ⟨n, hn, by simp [hpa, hpb]⟩

/-- Translating the starting point by the smaller offset preserves
arbitrarily large starts. -/
theorem translate_pair {a b : ℕ} (hab : a ≤ b) (h : InfinitelyManyPrimeTuples {a, b}) :
    InfinitelyManyPrimeTuples {0, b - a} := by
  intro B
  obtain ⟨n, hn, hp⟩ := h B
  have ha := hp a (by simp)
  have hb := hp b (by simp)
  exact ⟨n + a, by omega, by simp [ha, hb, Nat.add_assoc, Nat.add_sub_of_le hab]⟩

end TupleGaps
