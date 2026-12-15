import TupleTransfer.ModelTest

/-!
# Necessity of summability for extinction in the scalar model

The one-step inequality and the reciprocal-gap budget used here are
the same as in the actual prime-tuple argument.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Model

noncomputable section

variable {q : ℕ → ℝ} {J : Finset ℕ} {j : ℕ} {r f d : ℝ}
variable {H : Finset ℕ} {u y x : ℕ} {α K : ℝ} {z : ℕ → ℕ}

variable {R : ℕ → ℝ} {N T : ℕ}

def bill (H : Finset ℕ) (u y : ℕ) (R : ℕ → ℝ) (A : ℝ) :=
  ∑ i ∈ stages u y, relativeBill (R i) (R (i+1)) (freq H i) A

theorem bill_budget (s : Segment H x u y K) (hn : ∀ i, 0 ≤ R i) (ha : Antitone R)
    (hnt : N ≤ T) :
    ∑ j ∈ Ico N T, gapWeight dyadic j * bill H u y R (dyadic j) ≤
      log (rho H u) - log (rho H y) := by
  simp only [bill,mul_sum]
  rw [sum_comm]
  refine (sum_le_sum ?_).trans s.total_freq
  intro i _
  exact dyadic_grid.budget N T hnt
    (div_nonneg (sub_nonneg.mpr (ha (Nat.le_succ i))) (hn (i+1))) (freq_nn H i)
    (fun j => relativeBill (R i) (R (i+1)) (freq H i) (dyadic j))
    (fun j => relative_spec (hn (i+1)) (freq_nn H i) (dyadic_grid.pos j))

theorem bill_lower (s : Segment H x u y K) (hd : 0 < d)
    (h₁ : R (Depth.cutoff u) = d) (h₂ : R (Depth.cutoff y) = 0)
    (hn : ∀ i, 0 ≤ R i) (ha : Antitone R)
    (hdp : ∀ i ∈ stages u y, R i - R (i+1) ≤ freq H i)
    (hm : 2 * mesh H u ≤ payDepth d (netDepth 1 d q j))
    (hw : dyadic j * weighted H u y R (dyadic j) ≤ exp (-q j)) :
    netDepth 1 d q j ≤ bill H u y R (dyadic j) := by
  let B := payDepth d (netDepth 1 d q j)
  have hb : 0 < B := payDepth_pos hd _
  have hh (i : ℕ) (hi : i ∈ stages u y) := scalar_step (hn (i+1))
    (ha (Nat.le_succ i)) (freq_nn H i) zero_le_one
    (by simpa only [one_mul] using hdp i hi) hb
    (by rw [mul_one]; exact (mul_le_mul_of_nonneg_left (s.freq_le hi)
      (by norm_num : (0:ℝ) ≤ 2)).trans hm) (dyadic j)
  have hg := sum_le_sum hh
  rw [← mul_sum,← mul_sum,sum_sub_distrib,stages,
    Depth.telescope (fun i => log (max (R i) B)) (cutoff_mono s.order),
    h₁,h₂,max_eq_right hb.le] at hg
  change B^2 * (log (max d B) - log B - bill H u y R (dyadic j)) ≤
    2 * 1 * weighted H u y R (dyadic j) at hg
  have hp : (1:ℝ) ≤ dyadic j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hw' : 0 ≤ weighted H u y R (dyadic j) := by
    refine sum_nonneg ?_
    intro i _
    split
    · exact mul_nonneg (freq_nn _ _) (hn _)
    exact le_rfl
  have he : 2*1*weighted H u y R (dyadic j) ≤ B^2 :=
    (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left hw' hp).trans hw)
      (by norm_num : (0:ℝ) ≤ 2*1)).trans_eq (exp_payment zero_lt_one hd q j)
  have hl := le_of_mul_le_mul_left ((hg.trans he).trans_eq (mul_one _).symm)
    (sq_pos_of_pos hb)
  have hlog : log d - log B - 1 = netDepth 1 d q j := log_payDepth hd _
  linarith only [hl,hlog,log_le_log hd (le_max_left d B)]

theorem extinction_iff (s : Start H z α K d) (hd : d ≤ 1) (hl : 2*d < logCost H α)
    (hq : ∀ j, 0 ≤ q j) :
    Extinction H z d q ↔ Summable (fun j => q j / dyadic j) := by
  refine ⟨?_,extinction s hd hl hq⟩
  rintro ⟨N,hN⟩
  by_contra hs
  obtain ⟨T,ht,hg⟩ := net_divergence 1 d (logCost H α) hq hs N
  have hm : ∀ᶠ x in atTop, ∀ j ∈ Ico N T,
      2 * mesh H (z x) ≤ payDepth d (netDepth 1 d q j) := by
    have hh := s.mesh_zero.const_mul 2
    rw [mul_zero] at hh
    exact (Finset.eventually_all _).mpr fun j _ =>
      hh.eventually_le_const (payDepth_pos s.dp _)
  obtain ⟨x,⟨R,h₁,h₂,hn,ha,hdp,hw⟩,seg,hh,hm'⟩ :=
    ((hN (Ico N T) (fun _ hj => (mem_Ico.mp hj).1)).and
      (s.segments.and ((s.ratio.eventually_lt_const hg).and hm))).exists
  refine (not_le.mpr hh) (le_trans (sum_le_sum ?_) (bill_budget seg hn ha ht))
  intro j hj
  exact mul_le_mul_of_nonneg_left
    (bill_lower seg s.dp h₁ h₂ hn ha hdp (hm' j hj) (hw j hj)) (dyadic_grid.weight_nn j)

end
end TupleTransfer.Lower.Model
