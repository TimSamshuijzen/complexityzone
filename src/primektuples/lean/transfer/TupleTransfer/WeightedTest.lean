import TupleTransfer.WeightedTransfer

/-!
# Fixed weighted tests and prime-tuple density

The cost of ordinary primes tends to a fixed upper bound. Any finite
collection of estimates beating it gives a positive normalized count.
The thresholds may have unrelated starting values of x.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y i : ℕ} {K d A B b : ℝ}
variable {a q : ℕ → ℝ} {N T : ℕ} {c α : ℝ} {z : ℕ → ℕ}

def logCost (H : Finset ℕ) (α : ℝ) := log (mainTerm H α / prediction H)

theorem common_floor (hd : 0 < d) (q : ℕ → ℝ) (N T : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ j ∈ Ico N T, b ≤ payDepth d (q j) := by
  by_cases hn : (Ico N T).Nonempty
  · obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Ico N T) (fun i => payDepth d (q i)) hn
    exact ⟨_,payDepth_pos hd (q j),hj⟩
  exact ⟨1,zero_lt_one,fun j hj => (hn ⟨j,hj⟩).elim⟩

theorem Start.weighted_imp (s : Start H z α K d) (g : Thresholds a) (hnt : N ≤ T)
    (hl : logCost H α < credit a q N T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x in atTop,
      checksPass H x (z x) (nearRoot x) K d a q N T → ε ≤ normalized H x := by
  obtain ⟨b,hb,hb'⟩ := common_floor s.dp q N T
  have hp := mul_pos hb (main_pos s.adm s.ap)
  refine ⟨_,half_pos hp,?_⟩
  have ht := (((plus_one_density H s.depth s.ap).const_mul b).sub s.near_sub)
  have hj := s.mesh_zero.const_mul (2*K)
  rw [sub_zero] at ht
  rw [mul_zero] at hj
  filter_upwards [s.segments,s.supply,s.ratio.eventually_lt_const hl,
    hj.eventually_le_const hb,ht.eventually_const_le (half_lt_self hp)] with x seg hs hh hm he
  intro hw
  have hv := seg.weighted_survival s.dp hs g hnt hm hb' hh hw
  have hu := mul_le_mul_of_nonneg_right hv.le (scale_nonneg H.card x)
  simp only [Pi.sub_apply,scaledRough] at he
  rw [expectedStarts,mul_assoc b] at hu
  linarith only [hu,he]

theorem Start.weighted_frequent (s : Start H z α K d) (g : Thresholds a) (hnt : N ≤ T)
    (hl : logCost H α < credit a q N T)
    (hw : ∃ᶠ x in atTop, checksPass H x (z x) (nearRoot x) K d a q N T) :
    PositiveLimsup H := by
  obtain ⟨ε,hε,he⟩ := s.weighted_imp g hnt hl
  exact ⟨ε,hε,(hw.and_eventually he).mono fun _ hx => hx.2 hx.1⟩

theorem Start.weighted_eventual (s : Start H z α K d) (g : Thresholds a) (hnt : N ≤ T)
    (hl : logCost H α < credit a q N T)
    (hw : ∀ j ∈ Ico N T, ∀ᶠ x in atTop,
      smallTail H x (z x) (nearRoot x) K d (a j) (q j)) : PositiveLiminf H := by
  obtain ⟨ε,hε,he⟩ := s.weighted_imp g hnt hl
  exact ⟨ε,hε,((Finset.eventually_all _ |>.mpr hw).and he).mono fun _ hx => hx.2 hx.1⟩

/-- A formulation that also detects sparse sets of successful levels. -/
theorem Start.weighted_series (s : Start H z α K d) (g : Thresholds a)
    (hdiv : ∀ N, ∃ T ≥ N, logCost H α < credit a q N T)
    (hw : ∀ᶠ j in atTop, ∀ᶠ x in atTop,
      smallTail H x (z x) (nearRoot x) K d (a j) (q j)) : PositiveLiminf H := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hw
  obtain ⟨T,ht,hl⟩ := hdiv N
  exact s.weighted_eventual g ht hl (fun j hj => hN j (mem_Ico.mp hj).1)

theorem tailRatio_empty (he : exceptionalMass H x u y A = 0) :
    tailRatio H x u y A = 0 := by
  have hh : ∀ i ∈ stages u y, charge H x A i = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun i _ => charge_nn H x A i)).mp he
  have hw : weightedMass H x u y A = 0 :=
    sum_eq_zero fun i hi => by rw [hh i hi,zero_mul]
  rw [tailRatio,hw,mul_zero,zero_div]

theorem Start.weighted_zero (s : Start H z α K d) (h : PositiveLiminf H) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in atTop, ∀ A ≥ a,
      tailRatio H x (z x) (nearRoot x) A = 0 := by
  obtain ⟨a,ha,hh⟩ := s.empty_eventually h
  exact ⟨a,ha,hh.mono fun _ hx A hA => tailRatio_empty (hx A hA)⟩

end
end TupleTransfer.Lower
