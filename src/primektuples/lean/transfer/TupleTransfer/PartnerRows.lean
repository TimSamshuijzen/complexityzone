import TupleTransfer.ExchangePairs

/-!
# One comparison per first-hit class

If any one bulk hit has few partners relative to replacements, it
bounds the whole class. Charge only the bulk of classes in which
every single comparison fails.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}

open scoped Classical

variable {T : ℝ}

def excess (H : Finset ℕ) (x i h : ℕ) (B T : ℝ) :=
  if ∀ n ∈ bulk H x i h B, T * ((replacements H x i n B).card + B) <
      (trial i:ℝ) * (partners H x i h n B).card
  then ((bulk H x i h B).card:ℝ) else 0

def charged (H : Finset ℕ) (x i : ℕ) (B T : ℝ) :=
  ∑ h ∈ H, excess H x i h B T

def exceptions (H : Finset ℕ) (x u y : ℕ) (B T : ℝ) :=
  ∑ i ∈ stages u y, charged H x i B T

theorem charged_nn (H : Finset ℕ) (x i : ℕ) (B T : ℝ) :
    0 ≤ charged H x i B T := by
  apply sum_nonneg
  intro h _
  unfold excess
  split <;> positivity

theorem one_witness (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hb : ((x:ℝ)+1)/u ≤ B) (ht : 0 ≤ T) (hh : h ∈ H) :
    ((hits H x i h).card:ℝ) ≤
      (T * population H x B (i+1) + overhead H x u * B) / trial i +
      excess H x i h B T := by
  have hp := buffer_prime s hi hu hb
  have hp' : 0 < (trial i:ℝ) := Nat.cast_pos.mpr (prm_pos _)
  have hB := hp'.trans_le hp
  have hf := front_bound H x h hp
  rw [← split_hits H x i h B,← sub_le_iff_le_add,le_div_iff₀ hp',excess,overhead]
  split
  · have hl := limit_nn x u (show 1 < u from hu)
    linarith only [hf,hB,mul_nonneg ht (pop_pos H x (i+1) hB).le,
      mul_nonneg (mul_nonneg (sq_nonneg (H.card:ℝ)) hl) hB.le]
  · rename_i hn
    push_neg at hn
    obtain ⟨n,hn,hle⟩ := hn
    have hr : ((replacements H x i n B).card:ℝ) + B ≤ population H x B (i+1) :=
      add_le_add_right (Nat.cast_le.mpr (card_le_card fun _ hm =>
        replacement_survives hh (mem_filter.mp hn).1 hm)) B
    have hw := hle.trans (mul_le_mul_of_nonneg_left hr ht)
    have hc := (Nat.cast_le (α := ℝ)).mpr (partners_cover H x i h n B)
    push_cast at hc
    have he := shared_bound s hi hu hb hh (mem_filter.mp hn).1
    have ha := near_bound H x h n hp
    linarith only [hf,hw,he,ha,mul_le_mul_of_nonneg_left hc hp'.le,hB]

theorem charged_step (s : Segment H x u y K) (hi : i ∈ stages u y)
    (hu : 2 ≤ u) (hb : ((x:ℝ)+1)/u ≤ B) (ht : 0 ≤ T) :
    deleted H x i ≤ T * freq H i * population H x B (i+1) +
      overhead H x u * B * freq H i + charged H x i B T := by
  have he := sum_le_sum (s := H) fun _ hh => one_witness s hi hu hb ht hh
  rw [hits_total (s.start.trans (s.primes hi).1) x,sum_add_distrib,sum_const,nsmul_eq_mul] at he
  rw [s.frequency hi,charged]
  exact he.trans_eq (by unfold trial; ring)

theorem partner_bound (s : Segment H x u y K) (hu : 2 ≤ u)
    (hb : ((x:ℝ)+1)/u ≤ B) (ht : 0 ≤ T) :
    (roughCount H u x + B) * exp (-(T * (log (rho H u) - log (rho H y)))) ≤
      roughCount H y x + B + overhead H x u * B * (log (rho H u) - log (rho H y)) +
      exceptions H x u y B T := by
  have hu' : 0 < u := by omega
  have hp := lt_of_lt_of_le (by positivity : 0 < ((x:ℝ)+1)/u) hb
  have hc := mul_nonneg (overhead_nn H x hu) hp.le
  have hh := padded_bound s hp (fun i => mul_nonneg ht (freq_nn H i))
    (fun i => add_nonneg (mul_nonneg hc (freq_nn H i)) (charged_nn H x i B T))
    (fun i hi => by rw [← add_assoc]; exact charged_step s hi hu hb ht)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← add_assoc] at hh
  exact le_trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left s.total_freq ht)))
    (add_nonneg (Nat.cast_nonneg _) hp.le)) (hh.trans
      (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left s.total_freq hc) _) _))

end
end TupleTransfer.Lower.Collision
