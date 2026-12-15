import TupleTransfer.SharedGap

/-!
# Consequences of the improved unconditional recovery

An unbounded sequence satisfying the new short-product test
is still needed. The test only needs the total mixed count,
with an optional additional allowance for six-hit occurrences.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

def sharedAllowance (x : ℕ) := tailMixed x / 4 + 11/12 * sixMixed x

theorem short_survival :
    ∀ᶠ x in atTop, shortGap {0,2} x (fifth x) x.sqrt (9/10) ≤
      17/1250 * roughCount {0,2} (fifth x) x + sharedAllowance x →
      roughCount {0,2} (fifth x) x / 80 ≤ roughCount {0,2} x.sqrt x := by
  filter_upwards [shared_reference_bound,shared_tail_bound] with x hb ht
  intro hh
  rw [sharedAllowance] at hh
  linarith only [hb,ht,hh]

theorem pairs_of_sharing
    (hw : ∃ᶠ x in atTop, shortGap {0,2} x (fifth x) x.sqrt (9/10) ≤
      17/1250 * roughCount {0,2} (fifth x) x + sharedAllowance x) :
    PositiveLimsup {0,2} := by
  have ht := fifth_to_pairs (d := 1/80) (c := 1/110) twins_admissible (by decide)
    (by norm_num) (by norm_num)
  refine ⟨1/110 * prediction {0,2},mul_pos (by norm_num) (prediction_pos twins_admissible),
    (hw.and_eventually (short_survival.and ht)).mono ?_⟩
  exact fun _ hh => hh.2.2 (by linarith only [hh.2.1 hh.1])

theorem twins_of_quarter
    (hw : ∃ᶠ x in atTop, shortGap {0,2} x (fifth x) x.sqrt (9/10) ≤
      17/1250 * roughCount {0,2} (fifth x) x + tailMixed x / 4) :
    InfinitelyManyPrimeTuples {0,2} := by
  refine (pairs_of_sharing (hw.mono fun x hh => hh.trans (add_le_add le_rfl ?_))).infinite
  have hn : 0 ≤ sixMixed x := by
    unfold sixMixed weightedMixed
    refine sum_nonneg fun n _ => mul_nonneg (by positivity) ?_
    dsimp only
    split <;> norm_num
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hn)

theorem twins_of_shared_mixed {c : ℝ} (hc : c < 17/1250)
    (h : ∃ᶠ x in atTop, let u := fifth x
      mixedGap {0,2} x u x.sqrt (shortRows (9/10) x u x.sqrt) ≤
        c * roughCount {0,2} u x + sharedAllowance x) :
    InfinitelyManyPrimeTuples {0,2} := by
  refine (pairs_of_sharing ?_).infinite
  refine (h.and_eventually (mixed_short twins_admissible (by decide)
    (sub_pos.mpr hc))).mono fun x hx => ?_
  have hb := (abs_le.mp (hx.2 (9/10))).1
  have hh := hx.1
  dsimp only at hh
  linarith only [hb,hh]

end
end TupleTransfer.Lower.Collision
