import TupleTransfer.CollisionBuffers

/-!
# Prime tuples from collisions on a subsequence

The full-cutoff test allows growth as (log x)². The earlier test
stops at nearRoot and allows growth as (log log x)².
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}

def fullEnergy (H : Finset ℕ) (z : ℕ → ℕ) (x : ℕ) :=
  energy H x (z x) x.sqrt (fullBuffer z x)

def nearEnergy (H : Finset ℕ) (z : ℕ → ℕ) (x : ℕ) :=
  energy H x (z x) (nearRoot x) (nearBuffer H z x)

theorem full_survival (s : Start H z α K d) (hc : logCost H α * c < α^2)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ x in atTop, fullEnergy H z x ≤ c * log x ^ 2 →
      C * fullBuffer z x < roughCount H x.sqrt x :=
  beat_buffer s sqrt_depth (Eventually.of_forall fun _ => le_rfl) Mertens.log_grows
    s.ap (Eventually.of_forall fun _ => le_rfl) (full_scale s) hc hC

theorem full_count (s : Start H z α K d) (hc : logCost H α * c < α^2)
    (C : ℝ) (hC : 0 < C) :
    ∀ᶠ x in atTop, fullEnergy H z x ≤ c * log x ^ 2 →
      C * fullBuffer z x < tupleCount H x := by
  let w : ℝ := ((width H + 2 : ℕ):ℝ)
  have hw : 0 ≤ w := Nat.cast_nonneg _
  filter_upwards [s.segments,full_survival s hc (add_pos_of_pos_of_nonneg hC hw)]
    with x seg hh
  intro he
  have hp : (0:ℝ) < z x := Nat.cast_pos.mpr (Nat.zero_lt_of_lt seg.start)
  have ht : (1:ℝ) ≤ fullBuffer z x := (one_le_div hp).mpr
    ((Nat.cast_le.mpr ((seg.order.trans seg.stop).trans (Nat.sqrt_le_self x))).trans
      (le_add_of_nonneg_right zero_le_one))
  have hl : roughCount H x.sqrt x ≤ (tupleCount H x:ℝ) + w := large_ends H x
  linarith only [hh he,hl,mul_le_mul_of_nonneg_left ht hw]

theorem of_full_multiples (s : Start H z α K d)
    (he : ∀ C : ℝ, 0 < C → ∃ᶠ x in atTop, C * fullBuffer z x < roughCount H x.sqrt x) :
    InfinitelyManyPrimeTuples H := by
  by_contra hf
  obtain ⟨N,hN⟩ := finite_count_bound hf
  let w : ℝ := ((width H + 2 : ℕ):ℝ)
  have hw : 0 ≤ w := Nat.cast_nonneg _
  obtain ⟨x,hx,seg⟩ := ((he (N+w+1) (by positivity)).and_eventually s.segments).exists
  have hp : (0:ℝ) < z x := Nat.cast_pos.mpr (Nat.zero_lt_of_lt seg.start)
  have ht : (1:ℝ) ≤ fullBuffer z x := (one_le_div hp).mpr
    ((Nat.cast_le.mpr ((seg.order.trans seg.stop).trans (Nat.sqrt_le_self x))).trans
      (le_add_of_nonneg_right zero_le_one))
  have hl := le_mul_of_one_le_right (by positivity : 0 ≤ (N:ℝ)+w+1) ht
  have hu : roughCount H x.sqrt x ≤ (tupleCount H x:ℝ) + w := large_ends H x
  linarith only [hl,hx,hu,Nat.cast_le (α := ℝ) |>.mpr (hN x)]

theorem of_full (s : Start H z α K d) (hc : logCost H α * c < α^2)
    (he : ∃ᶠ x in atTop, fullEnergy H z x ≤ c * log x ^ 2) :
    InfinitelyManyPrimeTuples H :=
  of_full_multiples s fun _ hC =>
    (he.and_eventually (full_survival s hc hC)).mono fun _ hx => hx.2 hx.1

theorem near_survival (s : Start H z α K d) (hc : logCost H α * c < (1/2)^2)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ x in atTop, nearEnergy H z x ≤ c * log (log x) ^ 2 →
      C * nearBuffer H z x < roughCount H (nearRoot x) x :=
  beat_buffer s nearRoot_depth nearRoot_le (tendsto_log_atTop.comp Mertens.log_grows)
    (by norm_num : (0:ℝ) < 1/2) (buffer_order s) (near_scale s) hc hC

theorem of_near_multiples (s : Start H z α K d)
    (he : ∀ C : ℝ, 0 < C → ∃ᶠ x in atTop, C * nearBuffer H z x < roughCount H (nearRoot x) x) :
    InfinitelyManyPrimeTuples H := by
  let D := 2 * (K * H.card * mainTerm H (1/2))
  have hk := s.kp
  have hd : 0 ≤ D := mul_nonneg (by norm_num) (mul_nonneg
    (mul_nonneg hk.le (Nat.cast_nonneg _)) (main_pos s.adm (by norm_num)).le)
  have hp := main_pos s.adm s.ap
  let C := (D+2)/mainTerm H α
  have hC : 0 < C := div_pos (by linarith) hp
  have ht := (plus_one_density H s.depth s.ap).const_mul C
  rw [show C * mainTerm H α = D+2 from div_mul_cancel₀ _ hp.ne'] at ht
  refine infinitelyMany_of_nearRoot_with hk.le s.upper (show D < D+1 by linarith) ?_
  refine ((he C hC).and_eventually ((ht.eventually_const_le (show D+1 < D+2 by linarith)).and
    (rootLog_grows.eventually_gt_atTop 0))).mono ?_
  rintro x ⟨hv,hl,hr⟩
  rw [nearBuffer,← mul_div_assoc,div_lt_iff₀ hr] at hv
  have hg := mul_le_mul_of_nonneg_right hv.le (scale_nonneg H.card x)
  rw [expectedStarts,mul_assoc C] at hg
  rw [scaledRough,mul_right_comm]
  exact hl.trans hg

theorem of_near (s : Start H z α K d) (hc : logCost H α * c < (1/2)^2)
    (he : ∃ᶠ x in atTop, nearEnergy H z x ≤ c * log (log x) ^ 2) :
    InfinitelyManyPrimeTuples H :=
  of_near_multiples s fun _ hC =>
    (he.and_eventually (near_survival s hc hC)).mono fun _ hx => hx.2 hx.1

end
end TupleTransfer.Lower.Collision
