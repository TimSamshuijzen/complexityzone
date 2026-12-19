import TupleGaps.Patterns
import TupleGaps.Recurrence
import PrimeGapsTheory.Gap246.Tuple.H50

/-! # The 50 offsets of diameter 246 and their dilations -/

open BitstringSieve Finset
open Gaps246 (H50)

namespace TupleGaps

/-- Admissibility and size of each positive multiple of the reference tuple. -/
theorem dilated_fifty {D : ℕ} (hD : 0 < D) :
    BitstringSieve.Admissible (H50.image (D * ·)) ∧ (H50.image (D * ·)).card = 50 := by
  refine ⟨admissible_dilate ((admissible_iff H50).mpr Gaps246.admissible_H50) D, ?_⟩
  have hinj : Function.Injective (D * ·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hD he
  rw [card_image_of_injective _ hinj, Gaps246.card_H50]

/-- Every positive difference in the original set is twice an integer in [1,123]. -/
theorem half_difference {a b : ℕ} (ha : a ∈ H50) (hb : b ∈ H50) (hab : a < b) :
    ∃ j ∈ Icc 1 123, b - a = 2 * j := by
  have heven : ∀ t ∈ H50, t % 2 = 0 := by
    set_option maxRecDepth 4000 in decide
  have hd := Gaps246.diameter_H50
  rw [diameter_eq_max_sub_min ⟨a, ha⟩] at hd
  have hmin := min'_le H50 a ha
  have hmax := le_max' H50 b hb
  have h₁ := heven a ha
  have h₂ := heven b hb
  exact ⟨(b - a) / 2, mem_Icc.mpr (by omega), by omega⟩

/-- Keep the multiplier when turning the recurring offsets into a gap. -/
theorem gap_of_dilated_pair {D a b : ℕ} (hD : 0 < D) (ha : a ∈ H50.image (D * ·))
    (hb : b ∈ H50.image (D * ·)) (hab : a < b) (hp : InfinitelyManyPrimeTuples {a, b}) :
    ∃ j ∈ Icc 1 123, InfinitelyManyPrimeTuples {0, D * (2 * j)} := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
  have huv := (Nat.mul_lt_mul_left hD).mp hab
  obtain ⟨j, hj, he⟩ := half_difference hu hv huv
  refine ⟨j, hj, ?_⟩
  rw [← he, Nat.mul_sub]
  exact translate_pair hab.le hp

end TupleGaps
