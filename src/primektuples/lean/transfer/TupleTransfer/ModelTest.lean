import TupleTransfer.ModelPath

/-!
# Scalar extinction for every summable dyadic log saving

Use the prime frequencies of the given pattern in the actual
incomplete sieve interval. Each finite set of sufficiently high
thresholds can be enforced once x is large enough.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Model

noncomputable section

variable {q : ℕ → ℝ} {J : Finset ℕ} {j : ℕ} {r f d : ℝ}
variable {H : Finset ℕ} {u y x : ℕ} {α K : ℝ} {z : ℕ → ℕ}

theorem frequency_lower (s : Segment H x u y K) (hm : mesh H u ≤ 1/2) :
    log (rho H u) - log (rho H y) ≤ 2 * ∑ i ∈ stages u y, freq H i := by
  have hh (i : ℕ) (hi : i ∈ stages u y) :
      log (dens H i) - log (dens H (i+1)) ≤ 2 * freq H i := by
    have hp : 0 < dens H i := rho_pos s.adm _
    have hf : 0 < 1 - freq H i := factor_pos (prm_succ_prime i) s.adm
    rw [show dens H (i+1) = dens H i * (1-freq H i) from rho_prm_succ _ _,log_mul hp.ne' hf.ne']
    have hv := one_sub_inv_le_log_of_pos hf
    have hl := (s.freq_le hi).trans hm
    have hr : (1 - freq H i)⁻¹ ≤ 1 + 2 * freq H i := by
      rw [inv_le_iff_one_le_mul₀ hf]
      nlinarith [freq_nn H i]
    linarith
  have he := sum_le_sum hh
  rwa [← mul_sum,stages,Depth.telescope (fun i => log (dens H i)) (cutoff_mono s.order),
    dens_cut,dens_cut] at he

theorem finite_constraints (s : Start H z α K d) (hd : d ≤ 1)
    (hq : ∀ j ∈ J, 0 ≤ q j)
    (hl : 2 * (d + ∑ j ∈ J, 2 * (q j + 1) / dyadic j) < logCost H α) :
    ∀ᶠ x in atTop, path H (z x) J q d (Depth.cutoff (nearRoot x)) = 0 := by
  have hm : ∀ᶠ x in atTop, ∀ j ∈ J, dyadic j * mesh H (z x) ≤ 1 := by
    refine (Finset.eventually_all _).mpr ?_
    intro j _
    have he := s.mesh_zero.const_mul (dyadic j)
    rw [mul_zero] at he
    exact he.eventually_le_const zero_lt_one
  filter_upwards [s.segments,hm,s.ratio.eventually_const_lt hl,
    s.mesh_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with x seg hx hh hm'
  refine path_zero seg.order s.dp.le hd hq (fun i hi j hj =>
    (mul_le_mul_of_nonneg_left (seg.freq_le hi) (dyadic_grid.pos j).le).trans (hx j hj)) ?_
  linarith only [hh,frequency_lower seg hm']

theorem small_cost (h : Summable (fun j => q j / dyadic j)) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ J : Finset ℕ, (∀ j ∈ J, N ≤ j) →
      ∑ j ∈ J, 2 * (q j + 1) / dyadic j < ε := by
  have hg : Summable (fun j => 1 / dyadic j) := by
    simpa only [one_div_pow,dyadic] using summable_geometric_two
  have hs : Summable (fun j => 2 * (q j + 1) / dyadic j) := by
    simpa only [mul_div_assoc,add_div] using (h.add hg).mul_left 2
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp hs ε he
  refine ⟨S.sup id + 1,?_⟩
  intro J hj
  have hd : Disjoint J S := by
    refine Finset.disjoint_left.mpr ?_
    intro j h₁ h₂
    exact (Nat.not_lt.mpr (show j ≤ S.sup id from Finset.le_sup (f := id) h₂)) (hj j h₁)
  exact lt_of_le_of_lt (le_abs_self _) (by simpa only [Real.norm_eq_abs] using hS J hd)

def Extinction (H : Finset ℕ) (z : ℕ → ℕ) (d : ℝ) (q : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ J : Finset ℕ, (∀ j ∈ J, N ≤ j) → ∀ᶠ x in atTop, ∃ R : ℕ → ℝ,
    R (Depth.cutoff (z x)) = d ∧ R (Depth.cutoff (nearRoot x)) = 0 ∧
    (∀ i, 0 ≤ R i) ∧ Antitone R ∧
    (∀ i ∈ stages (z x) (nearRoot x), R i - R (i+1) ≤ freq H i) ∧
    ∀ j ∈ J, dyadic j * weighted H (z x) (nearRoot x) R (dyadic j) ≤ exp (-q j)

theorem extinction (s : Start H z α K d) (hd : d ≤ 1) (hl : 2*d < logCost H α)
    (hq : ∀ j, 0 ≤ q j) (hs : Summable (fun j => q j / dyadic j)) :
    Extinction H z d q := by
  obtain ⟨N,hN⟩ := small_cost hs (show 0 < logCost H α / 2 - d by linarith)
  refine ⟨N,?_⟩
  intro J hj
  have hh := finite_constraints (J := J) s hd (fun j _ => hq j) (by linarith only [hN J hj])
  filter_upwards [hh,s.segments] with x hx seg
  refine ⟨path H (z x) J q d,path_start _ _ _ _ _ le_rfl,hx,path_nn _ _ _ _ s.dp.le,
    path_anti _ _ _ _ s.dp.le,?_,fun _ h => path_bound H seg.order s.dp.le h q⟩
  intro i hi
  rw [path_step J q d (mem_Ico.mp hi).1]
  exact drop _ _ _ _

end
end TupleTransfer.Lower.Model
