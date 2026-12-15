import TupleTransfer.WindowScale

/-!
# Comparing each ratio to its share of deletions

Errors in the numerator cost E/p per offset. The lower bound for
the mixed denominator retains B-E of the original buffer.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

open scoped Classical

theorem Accurate.numerator (acc : Accurate H x u y B E) (hi : i ∈ stages u y)
    (hh : h ∈ H) :
    (trial i:ℝ) * ((hits H x i h).card:ℝ)^2 ≤ (trial i:ℝ) * cleanAt H x i h B +
      2 * E * (hits H x i h).card := by
  have ha := sum_le_sum (s := bulk H x i h B) fun n hn =>
    acc.same i hi h hh n (mem_filter.mp hn).1
  rw [sum_add_distrib,sum_const,← mul_sum,sum_const,nsmul_eq_mul,nsmul_eq_mul] at ha
  have hb : ((bulk H x i h B).card:ℝ) ≤ (hits H x i h).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hs := mul_le_mul_of_nonneg_right (acc.small i hi h hh)
    (Nat.cast_nonneg (α := ℝ) (hits H x i h).card)
  rw [show ((front H x i h B).card:ℝ) = (hits H x i h).card - (bulk H x i h B).card
    from eq_sub_of_add_eq (split_hits H x i h B)] at hs
  rw [cleanAt]
  linarith only [ha,hs,mul_le_mul_of_nonneg_right hb acc.nn]

theorem Accurate.lower (s : Segment H x u y K) (acc : Accurate H x u y B E)
    (hi : i ∈ stages u y) (hp : 0 < B) :
    deleted H x i ≤ exchange H x i B * population H x B (i+1) + 2 * E * freq H i := by
  have hr := pop_pos H x (i+1) hp
  have ht : 0 < (trial i:ℝ) := Nat.cast_pos.mpr (prm_pos _)
  have he (h : ℕ) (hh : h ∈ H) :
      ((hits H x i h).card:ℝ) ≤ rowRatio H x i h B * population H x B (i+1) +
        2 * E / trial i := by
    let D := ((hits H x i h).card:ℝ)
    change D ≤ _
    have hl := acc.nn
    rcases (show 0 ≤ D from Nat.cast_nonneg _).eq_or_lt with hz | hd
    · exact hz.ge.trans (add_nonneg (mul_nonneg (row_nn _ _ _ _ hp) hr.le) (by positivity))
    have hg := add_pos_of_nonneg_of_pos (mixed_nn H x i h B) (mul_pos hp hd)
    have hc : cleanAt H x i h B ≤ rowRatio H x i h B * (D * population H x B (i+1)) := by
      conv_lhs => rw [← div_mul_cancel₀ (cleanAt H x i h B) hg.ne']
      refine mul_le_mul_of_nonneg_left ?_ (row_nn H x i h hp)
      rw [population,mul_add,mul_comm D B]
      exact add_le_add_right (mixed_le hh x i B) _
    apply le_of_mul_le_mul_right _ ht
    rw [add_mul,div_mul_cancel₀ _ ht.ne']
    apply le_of_mul_le_mul_right _ hd
    unfold D at *
    linarith only [acc.numerator hi hh,mul_le_mul_of_nonneg_left hc ht.le]
  have hw := sum_le_sum he
  rw [hits_total (s.start.trans (s.primes hi).1) x,sum_add_distrib,← sum_mul,
    sum_const,nsmul_eq_mul] at hw
  rw [s.frequency hi,exchange]
  exact hw.trans_eq (by unfold trial; ring)

theorem Accurate.upper (s : Segment H x u y K) (acc : Accurate H x u y B E)
    (hi : i ∈ stages u y) (hp : 0 < B) :
    exchange H x i B * population H x (B-E) i ≤ deleted H x i := by
  rw [exchange,sum_mul,← hits_total (s.start.trans (s.primes hi).1) x]
  apply sum_le_sum
  intro h hh
  let D := ((hits H x i h).card:ℝ)
  have hd : 0 ≤ D := Nat.cast_nonneg _
  have hs (n : ℕ) : ((partners H x i h n B).card:ℝ) ≤ D :=
    Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans (filter_subset _ _)))
  have ht : cleanAt H x i h B * (alive H x i - E) ≤ D * mixedAt H x i h B := by
    rw [cleanAt,mixedAt,sum_mul,mul_sum]
    apply sum_le_sum
    intro n hn
    have hc := sub_le_iff_le_add.mpr (acc.mixed i hi h hh n (mem_filter.mp hn).1)
    exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hs n) (Nat.cast_nonneg _))
  have hv : cleanAt H x i h B ≤ D * D := by
    refine (sum_le_sum (s := bulk H x i h B) fun n _ => hs n).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hd
  change cleanAt H x i h B / (mixedAt H x i h B + B * D) * (alive H x i + (B-E)) ≤ D
  rcases (show 0 ≤ mixedAt H x i h B + B * D from
    add_nonneg (mixed_nn _ _ _ _ _) (mul_nonneg hp.le hd)).eq_or_lt with he|he
  · rw [← he,div_zero,zero_mul]
    exact hd
  rw [div_mul_eq_mul_div,div_le_iff₀ he]
  linarith only [ht,mul_le_mul_of_nonneg_right hv hp.le]

end
end TupleTransfer.Lower.Collision
