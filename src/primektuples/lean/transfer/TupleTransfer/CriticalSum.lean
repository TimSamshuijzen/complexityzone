import TupleTransfer.ThresholdLaw

/-!
# A sum test at the critical coefficient

An unbounded saving from log T among finitely many fixed integer
levels suffices. The saving may grow arbitrarily slowly. Only one
suitable finite interval is used in the proof.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {T : ℕ} {K d : ℝ}
variable {α : ℝ} {z : ℕ → ℕ} {N : ℕ}

def PositiveLiminf (H : Finset ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x in atTop, ε ≤ normalized H x

theorem PositiveLiminf.infinite (h : PositiveLiminf H) : InfinitelyManyPrimeTuples H := by
  obtain ⟨ε,hε,he⟩ := h
  exact PositiveLimsup.infinite ⟨ε,hε,he.frequently⟩

theorem Start.empty_eventually (s : Start H z α K d) (h : PositiveLiminf H) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in atTop, ∀ A ≥ a,
      exceptionalMass H x (z x) (nearRoot x) A = 0 := by
  obtain ⟨ε,hε,hh⟩ := h
  obtain ⟨a,ha,he⟩ := s.empty_imp hε
  exact ⟨a,ha,(hh.and he).mono (fun _ hx => hx.2 hx.1)⟩

def levelSum (H : Finset ℕ) (x u y N T : ℕ) :=
  ∑ j ∈ Ico N T, (H.card:ℝ) * exceptionalMass H x u y j

theorem Segment.profile_le_sum (s : Segment H x u y K) (hT : 0 < T) (hn : N ≤ T) :
    floorProfile H x u y K T ≤
      N * (log (rho H u) - log (rho H y)) + levelSum H x u y N T := by
  have hh (j : ℕ) (_ : j ∈ range T) :
      (H.card:ℝ) * clippedMass H x u y (cap H x u K T) j ≤
      (H.card:ℝ) * exceptionalMass H x u y j :=
    mul_le_mul_of_nonneg_left (clip_le H x u y (s.cap_pos hT) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  rw [floorProfile,profile,mul_sum]
  refine (sum_le_sum hh).trans ?_
  rw [← sum_range_add_sum_Ico _ hn,levelSum]
  apply add_le_add_right
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s := range N) (fun j _ => s.mass_le (j:ℝ))

theorem Start.sum_test (s : Start H z α K d) (ht : 0 < T) (hn : N ≤ T) :
    ∀ᶠ x in atTop, levelSum H x (z x) (nearRoot x) N T + limitCost H α K d N < log T →
      cap H x (z x) K T < roughCount H (nearRoot x) x := by
  filter_upwards [s.segments,s.supply,s.ratio.eventually_le_const
    (lt_add_of_pos_right _ zero_lt_one)] with x seg hs hh
  intro hg
  refine seg.floor_beaten ht s.dp hs ((seg.profile_le_sum ht hn).trans_lt ?_)
  have hp := Nat.cast_pos (α := ℝ) |>.mpr ht
  rw [limitCost,log_div s.kp.ne' s.dp.ne'] at hg
  rw [log_div (mul_pos hp s.dp).ne' s.kp.ne',log_mul hp.ne' s.dp.ne']
  linarith only [hg,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) N)]

theorem Start.sum_frequent (s : Start H z α K d) (ht : 0 < T) (hn : N ≤ T)
    (h : ∃ᶠ x in atTop,
      levelSum H x (z x) (nearRoot x) N T + limitCost H α K d N < log T) :
    PositiveLimsup H :=
  s.floor_density ht ((h.and_eventually (s.sum_test ht hn)).mono fun _ hx => hx.2 hx.1)

theorem Start.sum_eventual (s : Start H z α K d) (ht : 0 < T) (hn : N ≤ T)
    (h : ∀ᶠ x in atTop,
      levelSum H x (z x) (nearRoot x) N T + limitCost H α K d N < log T) :
    PositiveLiminf H := by
  have hp : 0 < K * mainTerm H α / T :=
    div_pos (mul_pos s.kp (main_pos s.adm s.ap)) (Nat.cast_pos.mpr ht)
  refine ⟨_,half_pos hp,?_⟩
  filter_upwards [h,s.sum_test ht hn,s.floor_imp ht] with x hx hs hi
  exact hi (hs hx)

/-- The upper estimates can have an x threshold depending on j. -/
theorem Start.saving (s : Start H z α K d) (q : ℕ → ℝ)
    (h : ∀ᶠ j : ℕ in atTop, ∀ᶠ x in atTop,
      H.card * exceptionalMass H x (z x) (nearRoot x) j ≤ q (j+1) - q j)
    (hq : Tendsto (fun j : ℕ => log j - q j) atTop atTop) : PositiveLiminf H := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨T,ht,hn,hg⟩ := ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop N).and (hq.eventually_gt_atTop (limitCost H α K d N - q N)))).exists
  have hh : ∀ᶠ x in atTop, ∀ j ∈ Ico N T,
      H.card * exceptionalMass H x (z x) (nearRoot x) j ≤ q (j+1) - q j :=
    (Finset.eventually_all _).mpr fun j hj => hN j (mem_Ico.mp hj).1
  apply s.sum_eventual ht hn
  filter_upwards [hh] with x hx
  have hu := sum_le_sum hx
  rw [Finset.sum_Ico_sub q hn] at hu
  rw [levelSum]
  linarith only [hg,hu]

end
end TupleTransfer.Lower
