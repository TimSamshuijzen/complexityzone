import TupleTransfer.ResolvedProducts

/-!
# Unconditional bounds for the signed tail at the fifth root

The first moment is kept entirely on the side of the shorter products.
In the ordered double sum, split at pq = x^β, keeping every third hit
of each retained pair. These bounds require no estimate of the actual
number of intersections in the tail.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

variable {c e : ℝ}

def signedTail (H : Finset ℕ) (x u y : ℕ) (β : ℝ) :=
  ∑ i ∈ stages u y, ∑ j ∈ tailRow β x (stages u y) i, signedCell H x u y i j

def shortGap (H : Finset ℕ) (x u y : ℕ) (β : ℝ) :=
  momentError H x u y 1 + ∑ i ∈ stages u y,
    ∑ j ∈ (stages u y).erase i with ¬ beyond β x (trial i) (trial j),
      signedCell H x u y i j

theorem short_add_tail (H : Finset ℕ) (x u y : ℕ) (β : ℝ) :
    shortGap H x u y β + signedTail H x u y β = resolvedGap H x u y := by
  rw [shortGap,signedTail,resolved_gap,add_assoc,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm,tailRow,sum_filter_add_sum_filter_not]

theorem signed_tail_bound (ha : Admissible H) (hk : H.card = 2)
    (hb : 22/25 ≤ β) (hc : -2 * log (2*β-1) ≤ c - 1/2000)
    (he : 1057/4000 * (c^2/2) ≤ e) :
    ∀ᶠ x in atTop, signedTail H x (fifth x) x.sqrt β ≤ e * roughCount H (fifth x) x := by
  have hz := fifth_depth.grows (by norm_num)
  filter_upwards [triangle_cost ha hk (by linarith : 1/2 < β) hc,
    tail_is_large H hb,hz.eventually (eventually_ge_atTop (width H)),
    hz.eventually (eventually_ge_atTop 2)] with x hw ht hs hu
  rw [mul_comm e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw.trans he)
    (show 0 ≤ roughCount H (fifth x) x from Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  exact signed_cell_upper hu hk hs (fifth_product x) (ht i j (mem_filter.mp hj).2)
    (mem_erase.mp (mem_filter.mp hj).1).1 x.sqrt

theorem tail_88 (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, signedTail H x (fifth x) x.sqrt (22/25) ≤
      399/10000 * roughCount H (fifth x) x :=
  signed_tail_bound (c := 1099/2000) ha hk le_rfl (by
    linarith only [log_twenty_two]) (by norm_num)

theorem tail_90 (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, signedTail H x (fifth x) x.sqrt (9/10) ≤
      33/1250 * roughCount H (fifth x) x :=
  signed_tail_bound (c := 447/1000) ha hk (by norm_num) (by
    linarith only [log_nine_tenths]) (by norm_num)

theorem resolved_of_short_90 (ha : Admissible H) (hk : H.card = 2)
    (hw : ∃ᶠ x in atTop, shortGap H x (fifth x) x.sqrt (9/10) ≤
      17/1250 * roughCount H (fifth x) x) :
    ∃ᶠ x in atTop, resolvedGap H x (fifth x) x.sqrt ≤ roughCount H (fifth x) x / 25 := by
  refine (hw.and_eventually (tail_90 ha hk)).mono fun x h => ?_
  rw [← short_add_tail _ _ _ _ (9/10)]
  linarith only [h.1,h.2]

theorem twins_of_short_90
    (hw : ∃ᶠ x in atTop, shortGap {0,2} x (fifth x) x.sqrt (9/10) ≤
      17/1250 * roughCount {0,2} (fifth x) x) :
    InfinitelyManyPrimeTuples {0,2} :=
  (pairs_of_resolved twins_admissible (by decide)
    (resolved_of_short_90 twins_admissible (by decide) hw)).infinite

end
end TupleTransfer.Lower.Collision
