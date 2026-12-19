import TupleTransfer.NextPrime

/-!
# Many common distances between consecutive primes

Use the second moment for all pairs at a given distance to bound the
contribution of the consecutive pairs with that distance.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.ShortGaps
noncomputable section

def richNext (x H : ℕ) (c : ℝ) :=
  (allowed 0 H).filter fun d => c * x / (log x)^2 ≤ ((nextStarts x d).card:ℝ)

variable {x H d : ℕ} {c : ℝ}

theorem mem_richNext : d ∈ richNext x H c ↔
    0 < d ∧ d < H ∧ Even d ∧ c * x / (log x)^2 ≤ ((nextStarts x d).card:ℝ) := by
  simp only [richNext,allowed,mem_filter,mem_range,gap,Nat.zero_sub,zero_add,Nat.sub_zero]
  tauto

private theorem next_mass (hx : 1 < x) (hH : 0 < H) (hc : 0 ≤ c) :
    (nextTotal x H:ℝ) * scale 2 x ≤
      H/2*c + ∑ d ∈ richNext x H c, score x d := by
  have hh : (2:ℝ)*(allowed 0 H).card ≤ H := by
    exact_mod_cast allowed_card (mem_range.mpr hH)
  calc
    _ ≤ (∑ _d ∈ allowed 0 H, c) + ∑ d ∈ richNext x H c, score x d := by
      unfold nextTotal richNext
      rw [Nat.cast_sum,sum_mul,sum_filter,← sum_add_distrib]
      refine sum_le_sum fun d hd => ?_
      have he : 0 < d ∧ Even d := by simpa [gap] using (mem_filter.mp hd).2
      split_ifs with h
      · rw [score,pairs,if_pos he]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (next_le x d))
          (scale_nonneg 2 x)).trans (le_add_of_nonneg_left hc)
      rw [add_zero,scale,← mul_div_assoc,div_le_iff₀ (by positivity)]
      exact (le_div_iff₀ (sq_pos_of_pos (log_pos (by exact_mod_cast hx)))).mp (not_le.mp h).le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith only [hh]) hc) _

/-- All pairs counted here are consecutive and have both endpoints at most x. -/
theorem many_next {w : ℕ → ℕ} {a c b : ℝ} (hw : Window w a)
    (hc : 0 ≤ c) (hb : c/2 < b) (hb' : b < a-a^2) :
    ∀ᶠ x : ℕ in atTop,
      (b-c/2)^2 / momentBound * w x ≤ ((richNext x (w x) c).card:ℝ) := by
  filter_upwards [next_lower hw hb',hw.positive,eventually_gt_atTop 1,score_second]
    with x hm hp hx hs
  have hsub : richNext x (w x) c ⊆ Icc 1 (w x) := by
    intro d hd
    obtain ⟨hl,hu,_⟩ := mem_richNext.mp hd
    exact mem_Icc.mpr ⟨hl,hu.le⟩
  refine count_of_mass hp (sub_nonneg.mpr hb.le) hsub ?_ (hs _)
  linarith only [hm.trans_le (next_mass hx hp hc)]

theorem many_next_log {C c : ℝ} (hC : 1 < C) (hc : 0 < c)
    (hc' : c < 2*(1/C-(1/C)^2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop,
      δ * logWindow C x ≤ ((richNext x (logWindow C x) c).card:ℝ) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (show c/2 < 1/C-(1/C)^2 by linarith)
  exact ⟨_,div_pos (sq_pos_of_pos (sub_pos.mpr hb)) moment_pos,
    many_next (log_window (zero_lt_one.trans hC)) hc.le hb hb'⟩

/-- At the same explicit density as many_two_log, a quarter of the
prime-pair scale is available even with the consecutiveness condition. -/
theorem many_next_two_log :
    ∀ᶠ x : ℕ in atTop, (⌈2 * log x⌉₊:ℝ) / (256 * momentBound) ≤
      ((richNext x ⌈2 * log x⌉₊ (1/4)).card:ℝ) := by
  filter_upwards [many_next (log_window (C := 2) (by norm_num)) (c := 1/4) (b := 3/16)
    (by norm_num) (by norm_num) (by norm_num)] with x hx
  refine le_trans (le_of_eq ?_) hx
  unfold logWindow
  ring

end
end TupleTransfer.ShortGaps
