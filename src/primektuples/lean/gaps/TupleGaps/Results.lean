import TupleGaps.TwoPrimes
import TupleGaps.Dilation
import TupleGaps.Density

/-! # Recurring pairs and prime-square windows

The two offsets are chosen by the theorem. No prescribed difference is assumed.
-/

open BitstringSieve Finset

namespace TupleGaps

variable {H : Finset ℕ}

/-- A fixed pair of offsets recurs infinitely often in every large
admissible tuple. -/
theorem some_pair (ha : BitstringSieve.Admissible H) (hk : 50 ≤ H.card) :
    ∃ a ∈ H, ∃ b ∈ H, a < b ∧ InfinitelyManyPrimeTuples {a, b} :=
  fixed_pair_of_two (two_primes ha hk)

/-- Both conclusions hold for the same pair. -/
theorem some_pair_windows (ha : BitstringSieve.Admissible H) (hk : 50 ≤ H.card) :
    ∃ a ∈ H, ∃ b ∈ H, a < b ∧ InfinitelyManyPrimeTuples {a, b} ∧ WindowSupply {a, b} := by
  obtain ⟨a, ha', b, hb, hab, hp⟩ := some_pair ha hk
  exact ⟨a, ha', b, hb, hab, hp, (windowSupply_iff _).mpr hp⟩

/-- For every positive D at least one of 2D, 4D, ..., 246D recurs as a
prime difference. No condition on intervening integers is imposed. -/
theorem multiple_gap {D : ℕ} (hD : 0 < D) :
    ∃ j ∈ Icc 1 123, InfinitelyManyPrimeTuples {0, D * (2 * j)} := by
  obtain ⟨ha, hk⟩ := dilated_fifty hD
  obtain ⟨a, ha', b, hb, hab, hp⟩ := some_pair ha hk.ge
  exact gap_of_dilated_pair hD ha' hb hab hp

theorem some_gap : ∃ d : ℕ, 0 < d ∧ d ≤ 246 ∧ InfinitelyManyPrimeTuples {0, d} := by
  obtain ⟨j, hj, hp⟩ := multiple_gap (D := 1) (by decide)
  obtain ⟨hl, hu⟩ := mem_Icc.mp hj
  exact ⟨2 * j, by omega, by omega, by simpa only [one_mul] using hp⟩

theorem some_gap_windows :
    ∃ d : ℕ, 0 < d ∧ d ≤ 246 ∧ InfinitelyManyPrimeTuples {0, d} ∧ WindowSupply {0, d} := by
  obtain ⟨d, hl, hu, hp⟩ := some_gap
  exact ⟨d, hl, hu, hp, (windowSupply_iff _).mpr hp⟩

/-- A finite lower bound on the number of distinct recurring gaps. -/
theorem gap_count (X : ℕ) : X / 246 ≤ (recurringGaps X).card * 123 :=
  count_of_multiples multiple_gap X

/-- At least 1/30258 of all positive integers in lower natural density
are differences between primes infinitely often. -/
theorem positive_density :
    1 / 30258 ≤ Filter.liminf (fun X : ℕ => ((recurringGaps X).card : ℝ) / X) Filter.atTop :=
  density_of_count gap_count

open scoped Classical in
theorem window_density :
    1 / 30258 ≤ Filter.liminf (fun X : ℕ =>
      (((Icc 1 X).filter fun d => WindowSupply {0, d}).card : ℝ) / X) Filter.atTop := by
  simpa only [recurringGaps_eq_windows] using positive_density

end TupleGaps
