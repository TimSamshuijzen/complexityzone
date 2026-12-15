import TupleTransfer.ConditionedSieve

/-!
# Splitting the credit according to which member each prime hits

For a pair, fix one offset h. The two divisibility tests divide each
cell into four disjoint pieces. Each can use its own optimal line.
The inequalities also hold for larger patterns and arbitrary tests.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v y i j n k : ℕ} {A M a b : ℝ}
variable {U V : ℕ → Finset ℕ}

def binaryCredit (S : Finset ℕ) (U : ℕ → Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :=
  credit (S.filter P) U + credit (S.filter fun n => ¬ P n) U

def offsetCredit (S : Finset ℕ) (U : ℕ → Finset ℕ) (h i j : ℕ) :=
  binaryCredit (S.filter fun n => trial i ∣ n+h) U (fun n => trial j ∣ n+h) +
  binaryCredit (S.filter fun n => ¬ trial i ∣ n+h) U (fun n => trial j ∣ n+h)

theorem offset_ge (hs : ∀ n ∈ S, 0 < (U n).card) (h i j : ℕ) :
    credit S U ≤ offsetCredit S U h i j := by
  refine (credit_split hs (fun n => trial i ∣ n+h)).trans ?_
  exact add_le_add (credit_split (fun n hn => hs n (mem_filter.mp hn).1) _)
    (credit_split (fun n hn => hs n (mem_filter.mp hn).1) _)

theorem binary_le (hs : ∀ n ∈ S, 0 < (U n).card) (P : ℕ → Prop) [DecidablePred P] :
    binaryCredit S U P ≤ ∑ n ∈ S, 1 / ((U n).card:ℝ) := by
  rw [← sum_filter_add_sum_filter_not S P]
  exact add_le_add (credit_le (fun n hn => hs n (mem_filter.mp hn).1))
    (credit_le (fun n hn => hs n (mem_filter.mp hn).1))

theorem offset_le (hs : ∀ n ∈ S, 0 < (U n).card) (h i j : ℕ) :
    offsetCredit S U h i j ≤ ∑ n ∈ S, 1 / ((U n).card:ℝ) := by
  rw [← sum_filter_add_sum_filter_not S (fun n => trial i ∣ n+h)]
  exact add_le_add (binary_le (fun n hn => hs n (mem_filter.mp hn).1) _)
    (binary_le (fun n hn => hs n (mem_filter.mp hn).1) _)

theorem credit_discard {P : ℕ → Prop} [DecidablePred P]
    (hs : ∀ n ∈ S, 0 < (U n).card) (h i j : ℕ) :
    credit S U ≤ offsetCredit (S.filter fun n => ¬ P n) U h i j +
      ((S.filter P).card:ℝ) := by
  have hh : credit (S.filter P) U ≤ ((S.filter P).card:ℝ) := by
    refine (credit_le (fun n hn => hs n (mem_filter.mp hn).1)).trans ?_
    have he (n : ℕ) (hn : n ∈ S.filter P) : 1 / ((U n).card:ℝ) ≤ 1 :=
      div_le_self zero_le_one (by exact_mod_cast
        (show 1 ≤ (U n).card from hs n (mem_filter.mp hn).1))
    simpa using sum_le_sum he
  rw [add_comm]
  exact (credit_split hs P).trans (add_le_add hh
    (offset_ge (fun n hn => hs n (mem_filter.mp hn).1) h i j))

end
end TupleTransfer.Lower.Collision
