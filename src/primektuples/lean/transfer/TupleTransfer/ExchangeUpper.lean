import TupleTransfer.ReplacementCount

/-!
# An unconditional upper bound for the exchange sum

First obtain bounds on each offset's ratio with denominators B
and N - C B. Combining them gives the correct leading coefficient
with an error summable by reciprocal telescoping.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}

open scoped Classical

theorem row_upper (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hp : 0 < B) (hb : ((x:ℝ)+1)/u ≤ B) (h : ℕ) :
    let D : ℝ := (hits H x i h).card
    rowRatio H x i h B * B ≤ D ∧
    rowRatio H x i h B * (alive H x i - overhead H x u * B) ≤ D := by
  let D : ℝ := (hits H x i h).card
  let V := alive H x i - overhead H x u * B
  have hd : 0 ≤ D := Nat.cast_nonneg _
  have hn := mixed_nn H x i h B
  have hs (n : ℕ) : ((partners H x i h n B).card:ℝ) ≤ D :=
    Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans (filter_subset _ _)))
  have ht : cleanAt H x i h B ≤ D * D := by
    refine (sum_le_sum (s := bulk H x i h B) fun n _ => hs n).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hd
  have hc : cleanAt H x i h B * V ≤ D * mixedAt H x i h B := by
    rw [cleanAt,mixedAt,sum_mul,mul_sum]
    apply sum_le_sum
    intro n hn
    have hh := replacement_lower s hi hu hb (mem_filter.mp hn).1
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hs n) (Nat.cast_nonneg _))
  change cleanAt H x i h B / (mixedAt H x i h B + B * D) * B ≤ D ∧
    cleanAt H x i h B / (mixedAt H x i h B + B * D) * V ≤ D
  rcases (show 0 ≤ mixedAt H x i h B + B * D from add_nonneg hn (mul_nonneg hp.le hd)).eq_or_lt
      with he | he
  · simpa only [← he,div_zero,zero_mul,and_self] using hd
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ he,div_le_iff₀ he]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right ht hp.le,mul_nonneg hd hn]
  linarith only [hc,mul_nonneg hp.le (sq_nonneg D)]

def remainder (C : ℝ) := (C+1)*(C+2)

theorem scalar_upper {a r C e : ℝ} (hc : 0 ≤ C) (hp : 0 < B)
    (hr : 0 ≤ r) (ha : r ≤ a) (he : 0 ≤ e)
    (h₁ : e * B ≤ a-r) (h₂ : e * (a-C*B) ≤ a-r) :
    e ≤ log (a+B) - log (r+B) + remainder C * B * (1/(r+B) - 1/(a+B)) := by
  have hv := add_pos_of_nonneg_of_pos hr hp
  have hw := add_pos_of_nonneg_of_pos (hr.trans ha) hp
  have hh : e * (r+B) ≤ (C+2)*(a-r) := by
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ C+1 by positivity),
      mul_le_mul_of_nonneg_left ha he]
  have hl := one_sub_inv_le_log_of_pos (div_pos hw hv)
  rw [log_div hw.ne' hv.ne',inv_div,← div_self hw.ne',← sub_div,div_le_iff₀ hw] at hl
  have ht : 1/(r+B) - 1/(a+B) = (a-r)/((r+B)*(a+B)) := by
    rw [div_sub_div _ _ hv.ne' hw.ne',one_mul,mul_one,add_sub_add_right_eq_sub]
  rw [ht,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ (mul_pos hv hw)]
  rw [remainder]
  linarith only [mul_le_mul_of_nonneg_right hl hv.le,mul_le_mul_of_nonneg_right h₂ hv.le,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ (C+1)*B by positivity)]

theorem exchange_upper_step (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hp : 0 < B) (hb : ((x:ℝ)+1)/u ≤ B) :
    let V := population H x B
    exchange H x i B ≤ log (V i) - log (V (i+1)) +
      remainder (overhead H x u) * B * (1/V (i+1) - 1/V i) := by
  have he := s.start.trans (s.primes hi).1
  apply scalar_upper (overhead_nn H x hu) hp (alive_nn _ _ _) (alive_anti H x (Nat.le_succ i))
    (exchange_nn _ _ _ hp)
  · change exchange H x i B * _ ≤ deleted H x i
    rw [exchange,sum_mul,← hits_total he x]
    exact sum_le_sum fun h _ => (row_upper s hi hu hp hb h).1
  change exchange H x i B * _ ≤ deleted H x i
  rw [exchange,sum_mul,← hits_total he x]
  exact sum_le_sum fun h _ => (row_upper s hi hu hp hb h).2

theorem exchange_upper (s : Segment H x u y K) (hu : 2 ≤ u) (hb : ((x:ℝ)+1)/u ≤ B) :
    exchangeSum H x u y B ≤ log (roughCount H u x + B) - log (roughCount H y x + B) +
      remainder (overhead H x u) := by
  have hu' : 0 < u := by omega
  have hp := lt_of_lt_of_le (by positivity : 0 < ((x:ℝ)+1)/u) hb
  let V := population H x B
  have hg := sum_le_sum (s := stages u y) fun _ hi => exchange_upper_step s hi hu hp hb
  rw [sum_add_distrib,← mul_sum,stages,Depth.telescope (fun i => log (V i)) (cutoff_mono s.order),
    sum_Ico_sub (fun i => 1/V i) (cutoff_mono s.order)] at hg
  have hs : B * (1/V (Depth.cutoff y) - 1/V (Depth.cutoff u)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (sub_le_self _
      (one_div_nonneg.mpr (pop_pos H x (Depth.cutoff u) hp).le)) hp.le).trans ?_
    rw [mul_one_div]
    exact (div_le_one (pop_pos H x (Depth.cutoff y) hp)).mpr
      (le_add_of_nonneg_left (alive_nn _ _ _))
  have hc : 0 ≤ remainder (overhead H x u) := by
    have := overhead_nn H x hu
    unfold remainder
    positivity
  have he := hg.trans (add_le_add_left (show remainder (overhead H x u) * B *
      (1 / V (Depth.cutoff y) - 1 / V (Depth.cutoff u)) ≤ remainder (overhead H x u)
        by rw [mul_assoc]; exact mul_le_of_le_one_right hc hs) _)
  unfold V population at he
  rw [alive_cut,alive_cut] at he
  exact he

end
end TupleTransfer.Lower.Collision
