import TupleTransfer.MomentLimit

/-!
# A necessary discrepancy under finiteness

For any supplied starting power and any final cutoff of logarithmic
depth one half, finiteness forces a signed bias at least as large as
the whole limiting cubic reference, up to arbitrary fixed slack.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

theorem forced_gap (s : Start H z α K d) (hy : LogDepth Y (1/2))
    (hs : ∀ᶠ x in atTop, Y x ≤ x.sqrt) (hf : ¬ InfinitelyManyPrimeTuples H)
    (hc : c < cubicLimit H α) :
    ∀ᶠ x in atTop, c * roughCount H (z x) x < cubicGap H x (z x) (Y x) := by
  obtain ⟨v,hv,hv'⟩ := exists_between hc
  have ht := ((rough_error_zero s.adm hy hs).add (normalized_of_finite hf))
  simp only [sub_add_cancel,add_zero] at ht
  have hp := sub_pos.mpr hv
  have hb := ((plus_one_density H s.depth s.ap).const_mul d).const_mul (v-c)
  have he := ht.eventually_lt hb (mul_pos hp (mul_pos s.dp (main_pos s.adm s.ap)))
  filter_upwards [he,s.supply,segments_to s hy hs,(reference_limit s hy hs).eventually_const_le hv']
    with x hx h₁ seg h₂
  have h₃ : roughCount H (Y x) x < (v-c) * (d * expectedStarts H x (z x)) := by
    refine lt_of_mul_lt_mul_right ?_ (scale_nonneg H.card x)
    rw [mul_assoc,mul_assoc d]
    exact hx
  have hh := h₃.trans_le (mul_le_mul_of_nonneg_left h₁ hp.le)
  have hg := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ roughCount H (z x) x from Nat.cast_nonneg _)
  linarith only [hh,hg,intersection_bound H x seg.order]

theorem tuples_of_gap (s : Start H z α K d) (hy : LogDepth Y (1/2))
    (hs : ∀ᶠ x in atTop, Y x ≤ x.sqrt) (hc : c < cubicLimit H α)
    (hw : ∃ᶠ x in atTop, cubicGap H x (z x) (Y x) ≤ c * roughCount H (z x) x) :
    InfinitelyManyPrimeTuples H := by
  by_contra hf
  exact hw ((forced_gap s hy hs hf hc).mono fun _ h => not_le.mpr h)

end
end TupleTransfer.Lower.Collision
