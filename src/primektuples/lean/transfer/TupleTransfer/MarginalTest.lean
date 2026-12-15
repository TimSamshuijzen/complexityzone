import TupleTransfer.AggregateMargins
import TupleTransfer.SharedTest

/-!
# Signed survival test using only one-member sweeps in the tail

The lower bound for recovery is unconditional. The inequality for the
short-product gap along an unbounded sequence remains a hypothesis.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

theorem marginal_tail (hx : 243 ≤ x) :
    tailModel x - marginalCredit overlapHigh x ≤ sharedTail x ∧
    sharedTail x ≤ tailModel x - marginalCredit overlapLow x := by
  obtain ⟨hl,hh⟩ := (marginal_bounds hx).2.1
  exact ⟨sub_le_sub_left hh _,sub_le_sub_left hl _⟩

theorem marginal_survival :
    ∀ᶠ x in atTop, 261/10000 * roughCount {0,2} (fifth x) x + marginalCredit overlapLow x ≤
      roughCount {0,2} x.sqrt x + shortGap {0,2} x (fifth x) x.sqrt (9/10) := by
  filter_upwards [shared_reference_bound,model_ceiling,eventually_ge_atTop 243] with x hb hm hx
  linarith only [hb,hm,(marginal_tail hx).2]

theorem pairs_of_margins
    (hw : ∃ᶠ x in atTop, shortGap {0,2} x (fifth x) x.sqrt (9/10) ≤
      17/1250 * roughCount {0,2} (fifth x) x + marginalCredit overlapLow x) :
    PositiveLimsup {0,2} := by
  have ht := fifth_to_pairs (d := 1/80) (c := 1/110) twins_admissible (by decide)
    (by norm_num) (by norm_num)
  refine ⟨1/110 * prediction {0,2},mul_pos (by norm_num) (prediction_pos twins_admissible),
    (hw.and_eventually (marginal_survival.and ht)).mono ?_⟩
  exact fun _ hh => hh.2.2 (by linarith only [hh.2.1,hh.1])

theorem twins_of_marginal_mixed {c : ℝ} (hc : c < 17/1250)
    (h : ∃ᶠ x in atTop, let u := fifth x
      mixedGap {0,2} x u x.sqrt (shortRows (9/10) x u x.sqrt) ≤
        c * roughCount {0,2} u x + marginalCredit overlapLow x) :
    InfinitelyManyPrimeTuples {0,2} := by
  refine (pairs_of_margins ?_).infinite
  refine (h.and_eventually (mixed_short twins_admissible (by decide)
    (sub_pos.mpr hc))).mono fun x hx => ?_
  have hb := (abs_le.mp (hx.2 (9/10))).1
  have hh := hx.1
  dsimp only at hh
  linarith only [hb,hh]

end
end TupleTransfer.Lower.Collision
