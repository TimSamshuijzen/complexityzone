import TupleTransfer.ConditionalLines

/-!
# Distributing the correction for repeated hits

U n records early hits, V n records all hits. Condition on i in U n,
then on j in V n different from i. Each pair can be credited with the
reciprocal of the early hit count. Only the cell size and the sum of
early hit counts are needed for a lower bound.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v y i j n k : ℕ} {A M a b : ℝ}
variable {U V : ℕ → Finset ℕ}

def twoHits (S : Finset ℕ) (U V : ℕ → Finset ℕ) (i j : ℕ) :=
  S.filter (fun n => i ∈ U n ∧ j ∈ V n)

def hitTotal (S : Finset ℕ) (U : ℕ → Finset ℕ) :=
  ∑ n ∈ S, ((U n).card:ℝ)

def credit (S : Finset ℕ) (U : ℕ → Finset ℕ) := bestLine S.card (hitTotal S U)

def pairCredit (S : Finset ℕ) (U V : ℕ → Finset ℕ) (i j : ℕ) :=
  credit (twoHits S U V i j) U

def credits (S I J : Finset ℕ) (U V : ℕ → Finset ℕ) :=
  ∑ i ∈ I, ∑ j ∈ J.erase i, pairCredit S U V i j

theorem credit_data (hs : ∀ n ∈ S, 0 < (U n).card) :
    (S.card:ℝ) ≤ hitTotal S U ∧ ((S.card:ℝ) = 0 → hitTotal S U = 0) := by
  constructor
  · have hh := sum_le_sum (s := S) (fun n hn => show (1:ℝ) ≤ (U n).card by
      exact_mod_cast (show 1 ≤ (U n).card from hs n hn))
    simpa [hitTotal] using hh
  intro he
  have : S = ∅ := card_eq_zero.mp (Nat.cast_eq_zero.mp he)
  simp [hitTotal,this]

theorem twoHits_pos : ∀ n ∈ twoHits S U V i j, 0 < (U n).card :=
  fun _ hn => card_pos.mpr ⟨i,(mem_filter.mp hn).2.1⟩

theorem credit_nn (hs : ∀ n ∈ S, 0 < (U n).card) : 0 ≤ credit S U :=
  bestLine_nn (Nat.cast_nonneg _) (credit_data hs).1 (credit_data hs).2

theorem credit_ge (hs : ∀ n ∈ S, 0 < (U n).card) (hk : 0 < k) :
    lineValue k S.card (hitTotal S U) ≤ credit S U :=
  line_le_best (Nat.cast_nonneg _) (credit_data hs).1 (credit_data hs).2 hk

theorem line_sum (S : Finset ℕ) (U : ℕ → Finset ℕ) (k : ℕ) :
    (∑ n ∈ S, lineValue k 1 (U n).card) = lineValue k S.card (hitTotal S U) := by
  simp only [lineValue,hitTotal,← sum_div,sum_sub_distrib,sum_const,mul_one,nsmul_eq_mul]
  ring

theorem credit_le (hs : ∀ n ∈ S, 0 < (U n).card) :
    credit S U ≤ ∑ n ∈ S, 1 / ((U n).card:ℝ) := by
  rw [credit,bestLine,← line_sum]
  exact sum_le_sum fun n hn => line_minorant (pivot_pos _ _) (hs n hn)

/-- Splitting a cell, for example by the two offsets hit, cannot lower the credit. -/
theorem credit_split (hs : ∀ n ∈ S, 0 < (U n).card)
    (P : ℕ → Prop) [DecidablePred P] :
    credit S U ≤ credit (S.filter P) U + credit (S.filter fun n => ¬ P n) U := by
  have hk := pivot_pos (S.card:ℝ) (hitTotal S U)
  rw [credit,bestLine,← line_sum,← sum_filter_add_sum_filter_not S P,line_sum,line_sum]
  exact add_le_add (credit_ge (fun n hn => hs n (mem_filter.mp hn).1) hk)
    (credit_ge (fun n hn => hs n (mem_filter.mp hn).1) hk)

end
end TupleTransfer.Lower.Collision
