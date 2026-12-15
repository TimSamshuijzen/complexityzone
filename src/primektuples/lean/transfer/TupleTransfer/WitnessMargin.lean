import TupleTransfer.PairMargin

/-!
# A sharper test for the classes with no witness

The error for an uncharged class is now at most E/p. For pairs
this allows more exceptions and extends the range of thresholds.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

open scoped Classical

theorem Accurate.witness (acc : Accurate H x u y B E) (hi : i ∈ stages u y)
    (hp : 0 < B) (ht : 0 ≤ T) (hh : h ∈ H) :
    ((hits H x i h).card:ℝ) ≤
      (T * population H x B (i+1) + E) / trial i + excess H x i h B T := by
  have hp' : 0 < (trial i:ℝ) := Nat.cast_pos.mpr (prm_pos _)
  rw [← sub_le_iff_le_add,le_div_iff₀ hp',excess]
  split
  · rw [← split_hits H x i h B,add_sub_cancel_right,mul_comm]
    exact (acc.small i hi h hh).trans (le_add_of_nonneg_left
      (mul_nonneg ht (pop_pos H x (i+1) hp).le))
  · rename_i hn
    push_neg at hn
    obtain ⟨n,hn,hle⟩ := hn
    have hr : ((replacements H x i n B).card:ℝ) + B ≤ population H x B (i+1) :=
      add_le_add_right (Nat.cast_le.mpr (card_le_card fun _ hm =>
        replacement_survives hh (mem_filter.mp hn).1 hm)) B
    rw [sub_zero,mul_comm]
    exact (acc.same i hi h hh n (mem_filter.mp hn).1).trans
      (add_le_add_right (hle.trans (mul_le_mul_of_nonneg_left hr ht)) _)

theorem precise_witness_bound (s : Segment H x u y K) (acc : Accurate H x u y B E)
    (hp : 0 < B) (ht : 0 ≤ T) :
    (roughCount H u x + B) * exp (-(T * (log (rho H u) - log (rho H y)))) ≤
      roughCount H y x + B + E * (log (rho H u) - log (rho H y)) +
      exceptions H x u y B T := by
  have hstep (i : ℕ) (hi : i ∈ stages u y) :
      deleted H x i ≤ T * freq H i * population H x B (i+1) +
        (E * freq H i + charged H x i B T) := by
    have he := sum_le_sum (s := H) fun _ hh => acc.witness hi hp ht hh
    rw [hits_total (s.start.trans (s.primes hi).1) x,sum_add_distrib,sum_const,nsmul_eq_mul] at he
    rw [s.frequency hi,charged]
    exact he.trans_eq (by unfold trial; ring)
  have hh := padded_bound s hp (fun i => mul_nonneg ht (freq_nn H i))
    (fun i => add_nonneg (mul_nonneg acc.nn (freq_nn H i)) (charged_nn H x i B T)) hstep
  rw [sum_add_distrib,← mul_sum,← mul_sum,← add_assoc] at hh
  exact le_trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left s.total_freq ht)))
    (add_nonneg (Nat.cast_nonneg _) hp.le)) (hh.trans
      (add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left s.total_freq acc.nn) _) _))

theorem sharp_partner_survival (ha : Admissible H) (hk : H.card = 2) :
    ∀ᶠ x in atTop, ∀ T : ℝ, 0 ≤ T → (11/6)*T ≤ log (rootLog x) - 6 →
      nearExceptions H x T ≤ expectedStarts H x (fifth x) / 30 * exp (-((11/6)*T)) →
      30 * nearBuffer H fifth x < roughCount H (nearRoot x) x := by
  have s := pair_start ha hk
  filter_upwards [s.segments,s.supply,precision_eventually s zero_lt_one,
    s.ratio.eventually_le_const (pair_cost_sharp ha hk),rootLog_grows.eventually_gt_atTop 0]
    with x seg hs acc hl hr
  intro T ht hv he
  rw [one_mul] at acc
  let B := nearBuffer H fifth x
  have hp : 0 < B := div_pos seg.initial hr
  have hn := precise_witness_bound seg acc hp ht
  have ht' := mul_le_mul_of_nonneg_left hl ht
  rw [mul_comm T (11/6)] at ht'
  have hu := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ht'))
    (add_nonneg (Nat.cast_nonneg _) hp.le)).trans hn
  have hg := mul_le_mul_of_nonneg_right (hs.trans (le_add_of_nonneg_right hp.le))
    (exp_pos (-((11/6)*T))).le
  have hw : 384 / rootLog x < exp (-((11/6)*T)) := by
    rw [← log_lt_log_iff (by positivity) (exp_pos _),log_div (by norm_num) hr.ne',log_exp]
    linarith only [hv,log_384]
  have hm := mul_lt_mul_of_pos_left hw seg.initial
  rw [← mul_div_assoc,mul_comm (expectedStarts H x (fifth x)),mul_div_assoc] at hm
  change 384 * B < _ at hm
  change 30*B < _
  unfold nearExceptions at he
  unfold B at *
  linarith only [he,hm,hg.trans hu,hp,mul_le_mul_of_nonneg_left hl hp.le]

theorem pairs_of_sharp_partners (ha : Admissible H) (hk : H.card = 2)
    (he : ∃ᶠ x in atTop, ∃ T : ℝ, 0 ≤ T ∧ (11/6)*T ≤ log (rootLog x) - 6 ∧
      nearExceptions H x T ≤ expectedStarts H x (fifth x) / 30 * exp (-((11/6)*T))) :
    InfinitelyManyPrimeTuples H := by
  apply pairs_of_thirty ha hk
  refine (he.and_eventually (sharp_partner_survival ha hk)).mono ?_
  rintro x ⟨⟨T,ht,hv,hc⟩,hs⟩
  exact hs T ht hv hc

theorem sharp_obstruction (ha : Admissible H) (hk : H.card = 2)
    (hf : ¬ InfinitelyManyPrimeTuples H) :
    ∀ᶠ x in atTop, ∀ T : ℝ, 0 ≤ T → (11/6)*T ≤ log (rootLog x) - 6 →
      expectedStarts H x (fifth x) / 30 * exp (-((11/6)*T)) < nearExceptions H x T := by
  have ht := mt (pairs_of_sharp_partners ha hk) hf
  rw [not_frequently] at ht
  exact ht.mono fun _ h T ht hv => lt_of_not_ge fun hc => h ⟨T,ht,hv,hc⟩

end
end TupleTransfer.Lower.Collision
