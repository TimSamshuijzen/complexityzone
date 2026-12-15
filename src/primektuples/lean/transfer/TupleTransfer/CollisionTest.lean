import TupleTransfer.CollisionScale

/-!
# Consequence of a bound on separated collisions

If the observed energy is below the critical quadratic scale, any
fixed multiple of the buffer survives, once x is sufficiently large.
This is a pointwise implication, so a subsequence of estimates works.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}

theorem segments_to (s : Start H z α K d) (hy : LogDepth Y (1/2))
    (hs : ∀ᶠ x in atTop, Y x ≤ x.sqrt) :
    ∀ᶠ x in atTop, Segment H x (z x) (Y x) K := by
  obtain ⟨a,h₁,h₂⟩ := exists_between s.early
  have hh := s.depth
  unfold LogDepth at hh
  have he := hy.grows (by norm_num)
  unfold LogDepth at hy
  filter_upwards [s.segments,hs,hh.eventually_lt_const h₁,hy.eventually_const_lt h₂,
    he.eventually (eventually_gt_atTop 0),Mertens.log_grows.eventually_gt_atTop 0]
    with x seg hx hz hy' hp hl
  have ho : z x ≤ Y x := Nat.cast_le (α := ℝ) |>.mp
    ((log_le_log_iff (Nat.cast_pos.mpr (Nat.zero_lt_of_lt seg.start)) (Nat.cast_pos.mpr hp)).mp
      ((div_lt_div_iff_of_pos_right hl).mp (hz.trans hy')).le)
  exact ⟨seg.adm,seg.dim,seg.kp,seg.start,ho,hx,seg.classes⟩

theorem beat_buffer (s : Start H z α K d) (hy : LogDepth Y (1/2))
    (hs : ∀ᶠ x in atTop, Y x ≤ x.sqrt)
    (ht : Tendsto t atTop atTop) (hg : 0 < γ)
    (hb : ∀ᶠ x : ℕ in atTop, ((x:ℝ)+1)/z x ≤ b x)
    (hr : Tendsto (fun x => log (expectedStarts H x (z x) / b x) / t x) atTop (𝓝 γ))
    (hc : logCost H α * c < γ^2) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ x in atTop, energy H x (z x) (Y x) (b x) ≤ c * t x ^ 2 →
      C * b x < roughCount H (Y x) x := by
  have hh := hr.add (ht.const_div_atTop (log d - log (C+1)))
  rw [add_zero] at hh
  have he := (scaled_cost s hy ht c).eventually_lt (hh.pow 2) hc
  filter_upwards [segments_to s hy hs,s.supply,ht.eventually_gt_atTop 0,
    (s.depth.grows s.ap).eventually (eventually_ge_atTop 2),hb,
    hh.eventually_const_lt hg,he] with x seg hu hp hz hb' hv hw
  intro h
  by_contra! hsmall
  have hu' : 0 < z x := by omega
  have hb₀ : 0 < b x := lt_of_lt_of_le (by positivity) hb'
  have hl := log_lower_of_small seg hb₀ s.dp hu hC hsmall
  have hL : 0 ≤ log (rho H (z x)) - log (rho H (Y x)) :=
    (sum_nonneg fun i _ => freq_nn H i).trans seg.total_freq
  have hh' := (log_bound seg hz hb').trans
    (mul_le_mul_of_nonneg_left (add_le_add_right h _) hL)
  simp only [Pi.add_apply,Pi.pow_apply,← add_div] at hv hw
  have hx := (pow_le_pow_left₀ ((div_pos_iff_of_pos_right hp).mp hv).le hl 2).trans hh'
  rw [div_pow,lt_div_iff₀ (sq_pos_of_pos hp),mul_assoc,add_mul,div_mul_cancel₀ _ (sq_pos_of_pos hp).ne'] at hw
  exact not_lt.mpr hx hw

end
end TupleTransfer.Lower.Collision
