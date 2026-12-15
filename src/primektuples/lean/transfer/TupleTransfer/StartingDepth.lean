import TupleTransfer.MiddleLevels

/-!
# From the finite estimates to fixed admissible patterns

Collect the proven starting fractions, class bounds and limiting
density ratios needed in the tests. The last cutoff is always nearRoot.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {K d : ℝ}
variable {α : ℝ} {z : ℕ → ℕ}

structure Start (H : Finset ℕ) (z : ℕ → ℕ) (α K d : ℝ) : Prop where
  adm : Admissible H
  dim : 0 < H.card
  kp : 0 < K
  dp : 0 < d
  ap : 0 < α
  early : α < 1/2
  depth : LogDepth z α
  upper : ∀ᶠ i in atTop, ClassUpperAt H K i
  supply : ∀ᶠ x in atTop, d * expectedStarts H x (z x) ≤ roughCount H (z x) x

theorem pair_start (ha : Admissible H) (hk : H.card = 2) :
    Start H fifth (1/5) 45 (3/25) :=
  ⟨ha,by omega,by norm_num,by norm_num,by norm_num,by norm_num,fifth_depth,
    pair_late_classes ha hk,pair_fifth ha hk fifth_depth⟩

theorem general_start (ha : Admissible H) (hd : 0 < H.card) :
    Start H (early H) (initialPower H) (lateFactor H) (1/2) := by
  obtain ⟨hp,he,hz,hs⟩ := early_estimates ha hd
  have hh := zero_lt_one.trans (edge_gt hd)
  exact ⟨ha,hd,by unfold lateFactor; positivity,by norm_num,hp,he,hz,
    general_late_classes ha hd,hs⟩

theorem Start.segments (s : Start H z α K d) :
    ∀ᶠ x in atTop, Segment H x (z x) (nearRoot x) K := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 s.upper
  filter_upwards [before_near s.depth s.ap s.early, nearRoot_le,
    (cut_grows s.depth s.ap).eventually (eventually_ge_atTop N),
    (s.depth.grows s.ap).eventually (eventually_gt_atTop (width H))] with x h₁ h₂ h₃ h₄
  exact ⟨s.adm,s.dim,s.kp,h₄,h₁,h₂,fun i hi => hN i (h₃.trans hi)⟩

theorem Start.loss_bounds (s : Start H z α K d) :
    ∀ᶠ x in atTop, ∀ A : ℝ, 0 < A →
      lostMass H x (z x) (nearRoot x) A ≤
        K * expectedStarts H x (z x) * (1/A + mesh H (z x)) ∧
      A^2 * H.card * weightedMass H x (z x) (nearRoot x) A ≤
        K * expectedStarts H x (z x) * (1 + A * H.card / (z x+1:ℝ)) := by
  filter_upwards [s.segments] with x hx
  exact fun _ h => ⟨hx.lost_le h,hx.weighted_le h⟩

theorem log_ratio_at (ha : Admissible H) (hz : LogDepth z α) (hα : 0 < α) :
    Tendsto (fun x => log (rho H (z x)) - log (rho H (nearRoot x)))
      atTop (𝓝 (log (mainTerm H α / prediction H))) := by
  have h := (depth_density H hz hα).div
    (depth_density H nearRoot_depth (by norm_num)) (main_pos ha (by norm_num)).ne'
  rw [half_main] at h
  have hp := div_pos (main_pos ha hα) (prediction_pos ha)
  refine (h.log hp.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl := log_pos (by exact_mod_cast hx : (1:ℝ) < x)
  simp only [Pi.div_apply]
  rw [mul_div_mul_right _ _ (pow_pos hl H.card).ne',
    log_div (rho_pos ha _).ne' (rho_pos ha _).ne']

theorem Start.ratio (s : Start H z α K d) :
    Tendsto (fun x => log (rho H (z x)) - log (rho H (nearRoot x)))
      atTop (𝓝 (log (mainTerm H α / prediction H))) :=
  log_ratio_at s.adm s.depth s.ap

theorem Start.mesh_zero (s : Start H z α K d) :
    Tendsto (fun x => mesh H (z x)) atTop (𝓝 0) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (s.depth.grows s.ap)
  exact (tendsto_atTop_mono (f := fun x => (z x:ℝ))
    (g := fun x => (z x:ℝ)+1) (fun _ => le_add_of_nonneg_right zero_le_one) ht).const_div_atTop _

theorem Start.mesh_root (s : Start H z α K d) :
    Tendsto (fun x => rootLog x * mesh H (z x)) atTop (𝓝 0) := by
  have h := s.depth
  unfold LogDepth at h
  have hp : 0 < α/2 := half_pos s.ap
  have hu := ((rootLog_grows.const_div_atTop (H.card:ℝ)).div_const (α/2))
  rw [zero_div] at hu
  refine squeeze_zero' ?_ ?_ hu
  · exact Eventually.of_forall fun x => mul_nonneg (Real.sqrt_nonneg _) (mesh_nn _ _)
  filter_upwards [h.eventually_const_le (half_lt_self s.ap),
    rootLog_grows.eventually_gt_atTop 0, Mertens.log_grows.eventually_gt_atTop 0]
    with x hx hr hl
  have he : rootLog x ^ 2 = log x := Real.sq_sqrt hl.le
  have hw : α/2 * rootLog x ^ 2 ≤ (z x:ℝ)+1 := by
    rw [he]
    exact ((le_div_iff₀ hl).mp hx).trans ((log_le_self (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one))
  rw [mesh,← mul_div_assoc,div_div,div_le_div_iff₀ (by positivity) (mul_pos hr hp)]
  linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) H.card)]

end
end TupleTransfer.Lower
