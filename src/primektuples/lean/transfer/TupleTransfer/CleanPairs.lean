import TupleTransfer.SharedHits
import TupleTransfer.HitSpacing

/-!
# Reduction to separated pairs with coprime residual members

Both starts and their separation must exceed B. For each of the k²
pairs of members, strip one p from the member hit in each tuple and
require the two remaining numbers to be coprime.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}

open scoped Classical

def partners (H : Finset ℕ) (x i h n : ℕ) (B : ℝ) :=
  (bulk H x i h B).filter fun m =>
    (m + ⌊B⌋₊ < n ∨ n + ⌊B⌋₊ < m) ∧ independent H (trial i) h n m

def cleanAt (H : Finset ℕ) (x i h : ℕ) (B : ℝ) : ℝ :=
  ∑ n ∈ bulk H x i h B, ((partners H x i h n B).card:ℝ)

def clean (H : Finset ℕ) (x i : ℕ) (B : ℝ) :=
  ∑ h ∈ H, cleanAt H x i h B

def overhead (H : Finset ℕ) (x u : ℕ) := 7 + 2 * (H.card:ℝ)^2 * factorLimit x u

theorem overhead_nn (H : Finset ℕ) (x : ℕ) (hu : 2 ≤ u) : 0 ≤ overhead H x u := by
  have := limit_nn x u hu
  unfold overhead
  positivity

theorem clean_nn (H : Finset ℕ) (x i : ℕ) (B : ℝ) : 0 ≤ clean H x i B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem partners_cover (H : Finset ℕ) (x i h n : ℕ) (B : ℝ) :
    (bulk H x i h B).card ≤ (partners H x i h n B).card +
      ((near H x i h n B).card + (entangled H x i h n).card) := by
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_union_le _ _) _))
  intro m hm
  have ha := (mem_filter.mp hm).1
  by_cases he : independent H (trial i) h n m
  · by_cases ht : m + ⌊B⌋₊ < n ∨ n + ⌊B⌋₊ < m
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,ht,he⟩)
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ha,by omega⟩))
  exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ha,he⟩))

theorem bulk_bound (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hb : ((x:ℝ)+1)/u ≤ B) (hh : h ∈ H) :
    (trial i:ℝ) * ((bulk H x i h B).card:ℝ)^2 ≤ (trial i:ℝ) * cleanAt H x i h B +
      (3 + 2 * (H.card:ℝ)^2 * factorLimit x u) * B * (bulk H x i h B).card := by
  have he (n : ℕ) (hn : n ∈ bulk H x i h B) :
      (trial i:ℝ) * (bulk H x i h B).card ≤
        (trial i:ℝ) * (partners H x i h n B).card +
          (3 + 2 * (H.card:ℝ)^2 * factorLimit x u) * B := by
    have hc := Nat.cast_le (α := ℝ) |>.mpr (partners_cover H x i h n B)
    push_cast at hc
    have hs := shared_bound s hi hu hb hh (mem_filter.mp hn).1
    have ht := near_bound H x h n (buffer_prime s hi hu hb)
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (trial i)),hs,ht]
  have hg := sum_le_sum he
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hg
  rw [cleanAt]
  linarith only [hg]

theorem clean_bound_at (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hb : ((x:ℝ)+1)/u ≤ B) (hh : h ∈ H) :
    (trial i:ℝ) * ((hits H x i h).card:ℝ)^2 ≤ (trial i:ℝ) * cleanAt H x i h B +
      overhead H x u * B * (hits H x i h).card := by
  have hp := buffer_prime s hi hu hb
  have hB := (Nat.cast_nonneg _).trans hp
  have ht := front_bound H x h hp
  have he := split_hits H x i h B
  have hv : ((bulk H x i h B).card:ℝ) ≤ (hits H x i h).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hl := limit_nn x u hu
  have hg := (bulk_bound s hi hu hb hh).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hv (by positivity)) _)
  have hc := mul_le_mul ht (add_le_add_right hv ((hits H x i h).card:ℝ))
    (by positivity) (by positivity)
  rw [show ((front H x i h B).card:ℝ) = (hits H x i h).card - (bulk H x i h B).card
    from eq_sub_of_add_eq he] at hc
  rw [overhead]
  linarith only [hg,hc]

theorem clean_bound (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hb : ((x:ℝ)+1)/u ≤ B) :
    (trial i:ℝ) * squares H x i ≤ (trial i:ℝ) * clean H x i B +
      overhead H x u * B * deleted H x i := by
  have hh := sum_le_sum (s := H) fun _ hh => clean_bound_at s hi hu hb hh
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    hits_total (s.start.trans (s.primes hi).1) x] at hh
  exact hh

end
end TupleTransfer.Lower.Collision
