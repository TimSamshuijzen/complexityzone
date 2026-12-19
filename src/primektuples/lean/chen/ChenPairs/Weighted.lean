import ChenPairs.Scales
import ChenPairs.Normalization

/-! # Weighted lower bounds for the regular survivors

All results here are unconditional except the explicitly stated consequence
of finiteness of the set of prime pairs. The analytic input comes from the
intermediate shifted estimates, not the public Chen count.
-/

open Chen BitstringSieve Filter Finset
open scoped Classical

namespace ChenPairs.Sieve

variable {h : ℕ}

/-- Before bounding the switched triple sum, retain its actual distinct
one-mark targets. Counts refer to regular lower primes. -/
theorem before_switch (h0 : 0 < h) (hh : Even h) :
    ∀ᶠ x : ℕ in atTop, 2.640805 * mainTerm h x + (excess h x : ℝ) / 2 ≤
      ((pairs h x).card : ℝ) + (balanced h x).card +
        (((light h x).card : ℝ) + (triples h x).card) / 2 := by
  filter_upwards [richert_lower h0, eventually_shiftedKeyExceptionalPrimes_card_le h hh,
    eventually_shifted_rpow_091_le_singular_error h 0.000003 (by norm_num)] with x hw he hx
  have he' : ((shiftedKeyExceptionalPrimes h x).card : ℝ) ≤ 0.000003 * mainTerm h x := by
    refine he.trans (hx.trans ?_)
    exact le_of_eq (by unfold mainTerm; ring)
  have heq := congrArg (Nat.cast : ℕ → ℝ) (accounting hh x)
  push_cast at heq
  linarith only [hw, he', heq]

/-- Every sufficiently large scale. Each balanced semiprime keeps one
unit of weight, a semiprime with a middle factor keeps half a unit. -/
theorem weighted_lower (h0 : 0 < h) (hh : Even h) :
    ∀ᶠ x : ℕ in atTop, 0.6706 * mainTerm h x + (surplus h x : ℝ) / 2 ≤
      ((pairs h x).card : ℝ) + (balanced h x).card + ((light h x).card : ℝ) / 2 := by
  filter_upwards [before_switch h0 hh, omega_upper h0 hh] with x hb hu
  unfold surplus
  rw [Nat.cast_add, Nat.cast_sub (triples_le_omega h0 hh x)]
  linarith only [hb, hu]

theorem pairs_le_tupleCount (h x : ℕ) :
    (pairs h x).card ≤ tupleCount {0, h} x := by
  apply card_le_card
  intro p hp
  obtain ⟨hr, ht⟩ := mem_filter.mp hp
  have hs := (mem_sdiff.mp hr).1
  refine mem_filter.mpr ⟨(mem_filter.mp hs).1, ?_⟩
  simp [ht, (regular_data hr).1]

/-- The project count of genuine prime pairs, with the exact two classes
of semiprime that still contribute to the weighted lower bound. -/
theorem tupleCount_weighted (h0 : 0 < h) (hh : Even h) :
    ∀ᶠ x : ℕ in atTop,
      0.3353 * singularSeries {0, h} * x / (Real.log x) ^ 2 + (surplus h x : ℝ) / 2 ≤
        (tupleCount {0, h} x : ℝ) + (balanced h x).card + ((light h x).card : ℝ) / 2 := by
  have ha := (admissible_iff_even h0).mpr (by simpa using hh)
  filter_upwards [weighted_lower h0 hh] with x hw
  have hp : ((pairs h x).card : ℝ) ≤ tupleCount {0, h} x := by
    exact_mod_cast pairs_le_tupleCount h x
  rw [singularSeries_eq h0 ha, Nat.sub_zero]
  rw [show 0.3353 * (2 * chenConst h) * x / (Real.log x) ^ 2 = 0.6706 * mainTerm h x by
    unfold mainTerm; ring]
  linarith only [hp, hw]

theorem semiprime_le (h0 : 0 < h) (hh : Even h) (x : ℕ) :
    (balanced h x).card + (light h x).card ≤ (semiprimeStarts 0 h x).card := by
  have hd : Disjoint (balanced h x) (light h x) := by
    refine disjoint_left.mpr fun p hb hl => ?_
    exact (mem_filter.mp hl).2.2 (mem_filter.mp hb).2.2
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro p hp
  have aux {q r : ℕ} (hr : p ∈ regular h x) (hq : q.Prime) (hr' : r.Prime) (hlt : q < r)
      (he : p + h = q * r) : p ∈ semiprimeStarts 0 h x :=
    mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hr).1).1, by simpa using (regular_data hr).1,
      q, r, hq, hr', hlt.ne, he⟩
  rcases mem_union.mp hp with hb | hl
  · have hr := (mem_filter.mp hb).1
    obtain ⟨q, r, hq, hr', hlt, he, _⟩ := (balanced_iff h0 hh hr).mp hb
    exact aux hr hq hr' hlt he
  · have hr := (mem_filter.mp hl).1
    obtain ⟨q, r, hq, hr', hlt, he, _⟩ := (light_iff hh hr).mp hl
    exact aux hr hq hr' hlt he

/-- Strengthening of the squarefree count from the original bridge for
patterns {0,h}. Keep half the number of singly marked semiprimes as well
as the correction surplus on the lower-bound side. -/
theorem starts_lower (h0 : 0 < h) (hh : Even h) :
    ∀ᶠ x : ℕ in atTop,
      0.3353 * singularSeries {0, h} * x / (Real.log x) ^ 2 +
        ((surplus h x : ℝ) + (light h x).card) / 2 ≤ ((starts 0 h x).card : ℝ) := by
  filter_upwards [tupleCount_weighted h0 hh] with x hw
  have hle : ((balanced h x).card : ℝ) + (light h x).card ≤ (semiprimeStarts 0 h x).card := by
    exact_mod_cast semiprime_le h0 hh x
  rw [count_split, Nat.cast_add]
  linarith only [hw, hle]

theorem eventually_no_pairs (hf : {p : ℕ | p.Prime ∧ (p + h).Prime}.Finite) :
    ∀ᶠ x : ℕ in atTop, pairs h x = ∅ := by
  obtain ⟨N, hN⟩ := hf.bddAbove
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.9)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (N : ℝ))]
    with x hx
  refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  obtain ⟨hr, ht'⟩ := mem_filter.mp hp
  have hu : p ≤ N := hN (show p ∈ {p : ℕ | p.Prime ∧ (p + h).Prime} from
      ⟨(regular_data hr).1, ht'⟩)
  exact (regular_data hr).2.2.1.not_ge ((Nat.cast_le.mpr hu).trans hx)

/-- If only finitely many prime pairs occur, even the restricted
semiprimes alone must eventually meet the full weighted bound. -/
theorem semiprimes_of_finite_pairs (h0 : 0 < h) (hh : Even h)
    (hf : {p : ℕ | p.Prime ∧ (p + h).Prime}.Finite) :
    ∀ᶠ x : ℕ in atTop, 0.6706 * mainTerm h x + (surplus h x : ℝ) / 2 ≤
      ((balanced h x).card : ℝ) + ((light h x).card : ℝ) / 2 := by
  filter_upwards [weighted_lower h0 hh, eventually_no_pairs hf] with x hw he
  simpa [he] using hw

end ChenPairs.Sieve
