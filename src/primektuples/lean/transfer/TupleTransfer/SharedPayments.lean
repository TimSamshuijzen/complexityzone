import TupleTransfer.HitPatterns
import TupleTransfer.OrderedPayments

/-!
# Conservation of the total recovery at a start

Keep exactly the prior payments for short products. A small
product cannot be resolved, so its line is the fixed cubic.
Each mixed tail pair gets a share of the unused recovery.
-/

open Filter Topology Real
open Finset BitstringSieve

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {x u v w y i j k n m h p q d a b t L M : ℕ}

variable {A B C I : Finset ℕ}

def shortPayment (x n : ℕ) (e : ℕ × ℕ) : ℝ :=
  if farAt x e.1 e.2 then 0 else
    let C := cell {0,2} x (fifth x) x.sqrt e.1 e.2
    let P := resolved {0,2} x (fifth x) x.sqrt e.1 e.2
    lineValue (chosenLine P C (hitsAt x)) 1 (hitsAt x n).card

theorem payment_le (hl : ∀ i j, farAt x i j → largeAt x i j)
    (ht : 0 < (hitsAt x n).card) (e : ℕ × ℕ) :
    let t := (hitsAt x n).card
    shortPayment x n e ≤ 1/(t:ℝ) -
      (if farMixed x n e then 1/(t:ℝ) else 0) -
      (if ¬ largeAt x e.1 e.2 then 1/(t:ℝ) - lineValue 3 1 t else 0) := by
  intro t
  by_cases hf : farAt x e.1 e.2
  · rw [shortPayment,if_pos hf,if_neg (not_not.mpr (hl _ _ hf)),sub_zero]
    split
    · simp
    · rw [sub_zero]; positivity
  have hm : ¬ farMixed x n e := fun h => hf h.1
  rw [shortPayment,if_neg hf,if_neg hm,sub_zero]
  dsimp only
  by_cases hb : largeAt x e.1 e.2
  · rw [if_neg (not_not.mpr hb),sub_zero]
    exact line_minorant (chosen_pos _ _ _) ht
  · have hh : ¬ resolved {0,2} x (fifth x) x.sqrt e.1 e.2 := fun h => hb h.1
    rw [if_pos hb,chosenLine,if_neg hh,sub_sub_cancel]

theorem payment_budget (hx : 0 < x) (hu : 3 ≤ fifth x)
    (hl : ∀ i j, farAt x i j → largeAt x i j) (hn : n ∈ startsAt x) :
    let t := (hitsAt x n).card
    (∑ e ∈ (hitsAt x n).offDiag, shortPayment x n e) +
      (mixedEdges x n).card * sharedRate t ≤ ∑ _e ∈ (hitsAt x n).offDiag, 1/(t:ℝ) := by
  intro t
  by_cases ht : 0 < (hitsAt x n).card
  · have hh := sum_le_sum (s := (hitsAt x n).offDiag) (fun e _ => payment_le hl ht e)
    simp only [sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul] at hh
    rw [sum_const,nsmul_eq_mul]
    have hb := share_budget hx hu hn ht
    dsimp only [t,mixedEdges,fixedEdges] at hb ⊢
    linarith only [hh,hb]
  · have he := card_eq_zero.mp (Nat.eq_zero_of_not_pos ht)
    simp [mixedEdges,he]

def weightedMixed (x : ℕ) (f : ℕ → ℝ) :=
  ∑ n ∈ startsAt x, (mixedEdges x n).card * f (hitsAt x n).card

def shortCredit (x : ℕ) :=
  ∑ i ∈ band x, ∑ j ∈ shortRows (9/10) x (fifth x) x.sqrt i,
    chosenCredit (resolved {0,2} x (fifth x) x.sqrt i j)
      (cell {0,2} x (fifth x) x.sqrt i j) (hitsAt x)

theorem short_sum (x : ℕ) :
    shortCredit x = ∑ n ∈ startsAt x, ∑ e ∈ (hitsAt x n).offDiag, shortPayment x n e := by
  have hs : ∀ n, hitsAt x n ⊆ band x := fun _ => filter_subset _ _
  rw [← start_sum hs,shortCredit]
  refine sum_congr rfl fun i _ => ?_
  rw [shortRows,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : farAt x i j
  · rw [if_neg (not_not.mpr he)]
    simp only [shortPayment,if_pos he,sum_const_zero]
  · rw [if_pos he,chosen_sum]
    simp only [shortPayment,if_neg he,cell]

theorem sharing_sieve (hx : 0 < x) (hu : 3 ≤ fifth x) (hy : fifth x ≤ x.sqrt)
    (hl : ∀ i j, farAt x i j → largeAt x i j) :
    roughCount {0,2} (fifth x) x - hitMoment {0,2} x (fifth x) x.sqrt 1 +
      (shortCredit x + weightedMixed x sharedRate) ≤ roughCount {0,2} x.sqrt x := by
  have hs : ∀ n, hitsAt x n ⊆ band x := fun _ => filter_subset _ _
  have he : (startsAt x).filter (fun n => hitsAt x n = ∅) = sifted {0,2} x.sqrt x := by
    ext n
    rw [mem_filter]
    exact ⟨fun h => (no_obstruction h.1).mp h.2, fun hn => by
      have hh := sifted_anti {0,2} x hy hn
      exact ⟨hh,(no_obstruction hh).mpr hn⟩⟩
  rw [first_total,roughCount,roughCount,← he]
  refine recovery_from_sum hs hs (fun _ => Subset.rfl) (startsAt x) ?_
  rw [short_sum,weightedMixed,← sum_add_distrib,
    start_sum hs (startsAt x) (fun n _ => 1/((hitsAt x n).card:ℝ))]
  exact sum_le_sum fun _ hn => payment_budget hx hu hl hn

end
end TupleTransfer.Lower.Collision
