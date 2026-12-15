import TupleTransfer.StartingDepth

/-!
# A test that permits T to grow

All constants except the starting fraction, the class bound and
the two Mertens constants can be chosen independently of x.
For T ≤ √log x the floor alone is large enough for infinitude.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {T : ℕ} {K d c : ℝ}
variable {α : ℝ} {z : ℕ → ℕ} {N : ℕ}

def limitCost (H : Finset ℕ) (α K d : ℝ) (N : ℕ) :=
  N * (log (mainTerm H α / prediction H) + 1) + log (K/d)

def testAt (H : Finset ℕ) (z : ℕ → ℕ) (K : ℝ) (N T : ℕ) (c : ℝ) (x : ℕ) :=
  middle H x (z x) (nearRoot x) K N T c

theorem Start.pass (s : Start H z α K d) (hn : 2 ≤ N) (hc : 19/20 ≤ c) :
    ∀ᶠ x in atTop, ∀ T : ℕ, N ≤ T → (T:ℝ) ≤ rootLog x →
      limitCost H α K d N < (1-c) * log T →
      testAt H z K N T c x →
      cap H x (z x) K T < roughCount H (nearRoot x) x := by
  filter_upwards [s.segments,s.supply,s.mesh_root.eventually_le_const
    (by norm_num : (0:ℝ) < 1/100),s.ratio.eventually_le_const
    (lt_add_of_pos_right _ zero_lt_one)] with x hx hs h₁ h₂
  intro T ht hr hg hm
  have hf := (mul_le_mul_of_nonneg_right hr (mesh_nn H (z x))).trans h₁
  exact hx.middle_survival hn ht hc hf s.dp hs
    ((add_le_add_right (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg N)) _).trans_lt hg) hm

theorem eventually_affordable (H : Finset ℕ) (α K d : ℝ) (N : ℕ) (hc : c < 1) :
    ∀ᶠ T : ℕ in atTop, limitCost H α K d N < (1-c) * log T := by
  have h := (Mertens.log_grows.const_mul_atTop (sub_pos.mpr hc)).eventually_gt_atTop
    (limitCost H α K d N)
  exact h

theorem Start.of_floors (s : Start H z α K d)
    (hgap : 2 * H.card * prediction H < mainTerm H α)
    (h : ∃ᶠ x in atTop, ∃ T : ℕ, 0 < T ∧ (T:ℝ) ≤ rootLog x ∧
      cap H x (z x) K T < roughCount H (nearRoot x) x) :
    InfinitelyManyPrimeTuples H := by
  have hg := mul_lt_mul_of_pos_left hgap s.kp
  obtain ⟨b,hb,hb'⟩ := exists_between hg
  refine infinitelyMany_of_nearRoot_with s.kp.le s.upper
    (show 2 * (K * H.card * mainTerm H (1/2)) < b by rw [half_main]; linarith only [hb]) ?_
  have ht := ((plus_one_density H s.depth s.ap).const_mul K).eventually_const_le hb'
  refine (h.and_eventually ht).mono ?_
  rintro x ⟨⟨T,hT,hr,he⟩,hl⟩
  have hs : K * expectedStarts H x (z x) ≤ roughCount H (nearRoot x) x * rootLog x := by
    rw [cap_eq H x (z x) K hT,mul_comm]
    exact mul_le_mul he.le hr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [scaledRough,mul_right_comm]
  exact hl.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs (scale_nonneg _ _))

theorem Start.of_middle (s : Start H z α K d)
    (hgap : 2 * H.card * prediction H < mainTerm H α) (hn : 2 ≤ N) (hc : 19/20 ≤ c)
    (h : ∃ᶠ x in atTop, ∃ T : ℕ, N ≤ T ∧ (T:ℝ) ≤ rootLog x ∧
      limitCost H α K d N < (1-c) * log T ∧ testAt H z K N T c x) :
    InfinitelyManyPrimeTuples H := by
  apply s.of_floors hgap
  refine (h.and_eventually (s.pass hn hc)).mono ?_
  rintro x ⟨⟨T,hT,hr,hg,hm⟩,hp⟩
  exact ⟨T,by omega,hr,hp T hT hr hg hm⟩

theorem pair_gap (ha : Admissible H) (hk : H.card = 2) :
    2 * H.card * prediction H < mainTerm H (1/5) := by
  have he : mainTerm H (1/5) = (25/4) * prediction H := by
    rw [← half_main,mainTerm,mainTerm,hk]
    ring
  rw [he,hk,Nat.cast_ofNat]
  linarith [prediction_pos ha]

theorem general_gap (ha : Admissible H) (hd : 0 < H.card) :
    2 * H.card * prediction H < mainTerm H (initialPower H) := by
  have hp := edge_gt hd
  have hh : 0 < edge H := zero_lt_one.trans hp
  have he : mainTerm H (initialPower H) = edge H ^ H.card * prediction H := by
    rw [← half_main,mainTerm,mainTerm,mul_left_comm,← mul_pow,initialPower]
    congr 2
    field_simp
    ring
  rw [he]
  refine mul_lt_mul_of_pos_right (lt_of_lt_of_le ?_ (le_self_pow₀ hp.le hd.ne')) (prediction_pos ha)
  unfold edge
  linarith [Nat.cast_nonneg (α := ℝ) H.card]

end
end TupleTransfer.Lower
