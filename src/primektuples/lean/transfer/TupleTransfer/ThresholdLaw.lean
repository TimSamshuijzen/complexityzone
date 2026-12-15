import TupleTransfer.ProfileDensity

/-!
# A dichotomy for the original exceptional-prime sums

The order of quantifiers is important. One can first fix a threshold
and only then let x increase. No uniformity for growing thresholds
is required for the positive-limsup criterion.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {K d c : ℝ}
variable {α : ℝ} {z : ℕ → ℕ} {N : ℕ}

theorem Start.persistent_middle (s : Start H z α K d) (hf : ¬ PositiveLimsup H)
    (hn : 2 ≤ N) (hc : 19/20 ≤ c) (hc' : c < 1) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ x in atTop, ∃ j : ℕ, N ≤ j ∧ 5*j < 2*T ∧
      c < (j:ℝ) * H.card * clippedMass H x (z x) (nearRoot x) (cap H x (z x) K T) j := by
  filter_upwards [eventually_affordable H α K d N hc',eventually_ge_atTop N] with T ht ht'
  have h : ¬ ∃ᶠ x in atTop, testAt H z K N T c x :=
    fun hm => hf (s.fixed_test hn ht' hc ht hm)
  rw [not_frequently] at h
  filter_upwards [h] with x hx
  unfold testAt middle at hx
  push_neg at hx
  exact hx

theorem Start.fixed_level (s : Start H z α K d) (hf : ¬ PositiveLimsup H)
    (N : ℕ) (hc : c < 1) :
    ∃ j : ℕ, N ≤ j ∧ ∃ᶠ x in atTop,
      c < (j:ℝ) * H.card * exceptionalMass H x (z x) (nearRoot x) j := by
  let c' := max (19/20) c
  have hc' : c' < 1 := max_lt (by norm_num) hc
  obtain ⟨T,ht,hT⟩ := ((s.persistent_middle hf (le_max_left 2 N)
    (le_max_left _ _) hc').and (eventually_gt_atTop 0)).exists
  by_contra! h
  have hl : ∀ᶠ x in atTop, ∀ j ∈ Ico N T,
      (j:ℝ) * H.card * exceptionalMass H x (z x) (nearRoot x) j ≤ c := by
    refine (Finset.eventually_all _).mpr ?_
    intro j hj
    simpa only [not_frequently,not_lt] using h j (mem_Ico.mp hj).1
  obtain ⟨x,⟨j,hj,hj',he⟩,hs,hh⟩ := (ht.and (s.segments.and hl)).exists
  have hu := mul_le_mul_of_nonneg_left (clip_le H x (z x) (nearRoot x)
    (hs.cap_pos hT) (Nat.cast_nonneg j)) (show (0:ℝ) ≤ (j:ℝ) * H.card by positivity)
  exact (not_lt.mpr (le_max_right _ c)) (he.trans_le
    (hu.trans (hh j (mem_Ico.mpr ⟨(le_max_right _ _).trans hj,by omega⟩))))

theorem Start.positive_of_thresholds (s : Start H z α K d) :
    (∃ c : ℝ, c < 1 ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ x in atTop,
      (j:ℝ) * H.card * exceptionalMass H x (z x) (nearRoot x) j ≤ c) → PositiveLimsup H := by
  rintro ⟨c,hc',h⟩
  by_contra hf
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨j,hj,he⟩ := s.fixed_level hf N hc'
  exact he ((hN j hj).mono fun _ hv => not_lt.mpr hv)

theorem Start.positive_iff_bounded_levels (s : Start H z α K d) :
    PositiveLimsup H ↔ ∃ a : ℝ, 0 < a ∧ ∃ᶠ x in atTop, ∀ A ≥ a,
      exceptionalMass H x (z x) (nearRoot x) A = 0 := by
  refine ⟨s.empty_above,?_⟩
  rintro ⟨a,ha,h⟩
  obtain ⟨N,hN⟩ := exists_nat_gt a
  let L := max 2 N
  obtain ⟨T,ht,hT⟩ := ((eventually_affordable H α K d L
    (by norm_num : (19:ℝ)/20 < 1)).and (eventually_ge_atTop L)).exists
  have hl : 2 ≤ L := le_max_left _ _
  refine s.fixed_test hl hT le_rfl ht ((h.and_eventually s.segments).mono ?_)
  rintro x ⟨hx,seg⟩
  refine middle_of_full ?_ seg (by omega)
  intro j hj _
  have he : a ≤ j := hN.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hj))
  rw [hx j he,mul_zero]
  norm_num

theorem Start.persistent_if_finite (s : Start H z α K d)
    (hgap : 2 * H.card * prediction H < mainTerm H α)
    (hf : ¬InfinitelyManyPrimeTuples H) (hn : 2 ≤ N) (hc : 19/20 ≤ c) :
    ∀ᶠ x in atTop, ∀ T : ℕ, N ≤ T → (T:ℝ) ≤ rootLog x →
      limitCost H α K d N < (1-c) * log T →
      ∃ j : ℕ, N ≤ j ∧ 5*j < 2*T ∧
        c < (j:ℝ) * H.card * clippedMass H x (z x) (nearRoot x) (cap H x (z x) K T) j := by
  have hh := mt (s.of_middle hgap hn hc) hf
  rw [not_frequently] at hh
  filter_upwards [hh] with x hx
  intro T ht hr hg
  have hm : ¬testAt H z K N T c x := fun he => hx ⟨T,ht,hr,hg,he⟩
  unfold testAt middle at hm
  push_neg at hm
  exact hm

end
end TupleTransfer.Lower
