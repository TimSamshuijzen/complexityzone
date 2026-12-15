import TupleTransfer.ProfileTest

/-!
# A fixed number of levels and positive upper density on the tuple scale

At fixed T, clearing the floor on a subsequence gives a positive
normalized prime count on a subsequence. In the reverse direction
such a count makes every sufficiently high threshold empty.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y T : ℕ} {A K d c : ℝ}
variable {α : ℝ} {z : ℕ → ℕ} {N : ℕ}

def PositiveLimsup (H : Finset ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ x in atTop, ε ≤ normalized H x

theorem PositiveLimsup.infinite (h : PositiveLimsup H) : InfinitelyManyPrimeTuples H := by
  obtain ⟨ε,hε,he⟩ := h
  by_contra hf
  exact he ((normalized_of_finite hf).eventually_lt_const hε |>.mono fun _ hv => not_le.mpr hv)

theorem Segment.no_exceptions (s : Segment H x u y K)
    (hA : 0 ≤ A) (hh : K * expectedStarts H x u ≤ A * roughCount H y x) :
    exceptionalMass H x u y A = 0 := by
  apply sum_eq_zero
  intro i hi
  change i ∈ stages u y at hi
  have ht := (mem_Ico.mp hi).2
  have he : roughCount H y x ≤ alive H x (i+1) := by
    rw [← alive_cut H x y]
    exact alive_anti H x ht
  have hu := (s.drop_le hi).trans (mul_le_mul_of_nonneg_right
    (hh.trans (mul_le_mul_of_nonneg_left he hA)) (freq_nn _ _))
  rw [deleted] at hu
  rw [charge,if_pos]
  linarith only [hu]

theorem Start.near_sub (s : Start H z α K d) :
    Tendsto (fun x => scaledRough H nearRoot x - normalized H x) atTop (𝓝 0) :=
  rough_error_zero s.adm nearRoot_depth nearRoot_le

theorem Start.floor_imp (s : Start H z α K d) (hT : 0 < T) :
    ∀ᶠ x in atTop, cap H x (z x) K T < roughCount H (nearRoot x) x →
      K * mainTerm H α / T / 2 ≤ normalized H x := by
  let ε := K * mainTerm H α / T
  have hp : 0 < ε :=
    div_pos (mul_pos s.kp (main_pos s.adm s.ap)) (Nat.cast_pos.mpr hT)
  have ht := (((plus_one_density H s.depth s.ap).const_mul K).div_const (T:ℝ)).sub s.near_sub
  rw [sub_zero] at ht
  filter_upwards [ht.eventually_const_le (half_lt_self hp)] with x hl
  intro hc
  have hh := mul_le_mul_of_nonneg_right hc.le (scale_nonneg H.card x)
  simp only [Pi.sub_apply,scaledRough] at hl
  rw [cap,expectedStarts,div_mul_eq_mul_div,mul_assoc K] at hh
  linarith only [hl,hh]

theorem Start.floor_density (s : Start H z α K d) (hT : 0 < T)
    (h : ∃ᶠ x in atTop, cap H x (z x) K T < roughCount H (nearRoot x) x) :
    PositiveLimsup H := by
  let ε := K * mainTerm H α / T
  have hp : 0 < ε :=
    div_pos (mul_pos s.kp (main_pos s.adm s.ap)) (Nat.cast_pos.mpr hT)
  exact ⟨ε/2,half_pos hp,(h.and_eventually (s.floor_imp hT)).mono (fun _ hx => hx.2 hx.1)⟩

theorem Start.fixed_test (s : Start H z α K d) (hn : 2 ≤ N) (hn' : N ≤ T)
    (hc : 19/20 ≤ c) (hg : limitCost H α K d N < (1-c) * log T)
    (hm : ∃ᶠ x in atTop, testAt H z K N T c x) : PositiveLimsup H := by
  apply s.floor_density (show 0 < T by omega)
  refine (hm.and_eventually ((s.pass hn hc).and
    (rootLog_grows.eventually_ge_atTop (T:ℝ)))).mono ?_
  rintro x ⟨h,hp,ht⟩
  exact hp T hn' ht hg h

theorem Start.empty_imp (s : Start H z α K d) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in atTop, ε ≤ normalized H x → ∀ A ≥ a,
      exceptionalMass H x (z x) (nearRoot x) A = 0 := by
  let D := K * mainTerm H α
  have hd : 0 < D := mul_pos s.kp (main_pos s.adm s.ap)
  let a := 4*D/ε
  have ha : 0 < a := by unfold a; positivity
  have he := ((plus_one_density H s.depth s.ap).const_mul K).eventually_le_const
    (show K * mainTerm H α < 2*D by change D < _; linarith)
  refine ⟨a,ha,?_⟩
  filter_upwards [s.segments,he,s.near_sub.eventually_const_le (by linarith : -(ε/2) < 0),
    eventually_gt_atTop 1] with x seg hu hx hx'
  intro hv A hA
  have hp := log_pos (by exact_mod_cast hx' : (1:ℝ) < x)
  have ht : 0 < scale H.card x := div_pos (pow_pos hp _) (by positivity)
  have hl : ε/2 ≤ scaledRough H nearRoot x := by linarith only [hv,hx]
  have hb : 2*D ≤ A * scaledRough H nearRoot x := by
    refine le_trans (b := a * (ε/2)) ?_ (mul_le_mul hA hl (by positivity) (ha.trans_le hA).le)
    unfold a
    exact le_of_eq (by field_simp; ring)
  apply seg.no_exceptions (ha.trans_le hA).le
  apply le_of_mul_le_mul_right _ ht
  rw [expectedStarts,mul_assoc K,mul_assoc _ (rho H (z x)),mul_assoc A]
  rw [mul_assoc (↑x+1:ℝ)] at hu
  exact hu.trans hb

theorem Start.empty_above (s : Start H z α K d) (h : PositiveLimsup H) :
    ∃ a : ℝ, 0 < a ∧ ∃ᶠ x in atTop, ∀ A ≥ a,
      exceptionalMass H x (z x) (nearRoot x) A = 0 := by
  obtain ⟨ε,hε,hh⟩ := h
  obtain ⟨a,ha,he⟩ := s.empty_imp hε
  exact ⟨a,ha,(hh.and_eventually he).mono (fun _ hx => hx.2 hx.1)⟩

end
end TupleTransfer.Lower
