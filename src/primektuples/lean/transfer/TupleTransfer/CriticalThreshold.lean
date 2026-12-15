import TupleTransfer.CriticalSum

/-!
# A logarithmically shrinking saving at the critical coefficient

The bound on k j E(j) may approach one. Each j is held fixed as x
increases. The conclusion forces all sufficiently high levels to be
identically empty, uniformly over all sufficiently large x.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {j : ℕ} {K d c : ℝ}
variable {α : ℝ} {z : ℕ → ℕ}

def criticalBudget (c : ℝ) (j : ℕ) :=
  log ((j:ℝ)-1) - c * log (log ((j:ℝ)-1))

theorem log_prev_grows : Tendsto (fun j : ℕ => log ((j:ℝ)-1)) atTop atTop := by
  have h : Tendsto (fun j : ℕ => (j:ℝ)-1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (b+1)]
      with j hj
    exact le_sub_iff_add_le.mpr hj
  exact tendsto_log_atTop.comp h

theorem budget_saving (hc : 0 < c) :
    Tendsto (fun j : ℕ => log j - criticalBudget c j) atTop atTop := by
  have hh := (tendsto_log_atTop.comp log_prev_grows).const_mul_atTop hc
  refine tendsto_atTop_mono' atTop ?_ hh
  filter_upwards [eventually_gt_atTop 1] with j hj
  have hp := sub_pos.mpr (by exact_mod_cast hj : (1:ℝ) < j)
  have he := log_le_log hp (sub_le_self _ zero_le_one)
  change c * log (log ((j:ℝ)-1)) ≤ _
  rw [criticalBudget]
  linarith

theorem budget_step (hc : 0 < c) (hj : 2 ≤ j) (hp : c < log ((j:ℝ)-1)) :
    (1 - c / log ((j:ℝ)-1)) / j ≤ criticalBudget c (j+1) - criticalBudget c j := by
  have hv := hc.trans hp
  have hj' : 1 < (j:ℝ) := by exact_mod_cast (show 1 < j from hj)
  have hl := log_pos hj'
  have hu := log_le_sub_one_of_pos (div_pos hl hv)
  rw [log_div hl.ne' hv.ne',show log (j:ℝ) / log ((j:ℝ)-1) - 1 =
    (log j - log ((j:ℝ)-1)) / log ((j:ℝ)-1) by rw [sub_div,div_self hv.ne']] at hu
  have hh := harmonic_jump hj
  rw [add_sub_cancel_right] at hh
  have hn := sub_nonneg.mpr ((div_le_one hv).mpr hp.le)
  rw [criticalBudget,criticalBudget,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  refine (le_of_eq (mul_one_div _ _).symm).trans
    ((mul_le_mul_of_nonneg_left hh hn).trans ?_)
  have he := mul_le_mul_of_nonneg_left hu hc.le
  rw [sub_mul,one_mul,div_mul_eq_mul_div, mul_div_assoc]
  linarith only [he]

theorem Start.of_critical (s : Start H z α K d) (hc : 0 < c)
    (h : ∀ᶠ j : ℕ in atTop, ∀ᶠ x in atTop,
      (j:ℝ) * H.card * exceptionalMass H x (z x) (nearRoot x) j ≤
        1 - c / log ((j:ℝ)-1)) : PositiveLiminf H := by
  apply s.saving (criticalBudget c) _ (budget_saving hc)
  filter_upwards [h,eventually_ge_atTop 2,log_prev_grows.eventually_gt_atTop c] with j hh hj hp
  filter_upwards [hh] with x hx
  refine le_trans ?_ (budget_step hc hj hp)
  rw [le_div_iff₀ (by exact_mod_cast (show 0 < j by omega) : (0:ℝ) < j)]
  linarith only [hx]

theorem Start.positive_iff_critical (s : Start H z α K d) :
    PositiveLiminf H ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ x in atTop,
      (j:ℝ) * H.card * exceptionalMass H x (z x) (nearRoot x) j ≤
        1 - c / log ((j:ℝ)-1) := by
  constructor
  · intro h
    obtain ⟨a,ha,hh⟩ := s.empty_eventually h
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [log_prev_grows.eventually_gt_atTop 1,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop a] with j hj hj'
    filter_upwards [hh] with x hx
    rw [hx j hj',mul_zero]
    exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hj)).mpr hj.le)
  rintro ⟨c,hc,hh⟩
  exact s.of_critical hc hh

theorem Start.critical_gap (s : Start H z α K d) (hc : 0 < c)
    (h : ∀ᶠ j : ℕ in atTop, ∀ᶠ x in atTop,
      (j:ℝ) * H.card * exceptionalMass H x (z x) (nearRoot x) j ≤
        1 - c / log ((j:ℝ)-1)) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ x in atTop, ∀ A ≥ a,
      exceptionalMass H x (z x) (nearRoot x) A = 0 :=
  s.empty_eventually (s.of_critical hc h)

end
end TupleTransfer.Lower
