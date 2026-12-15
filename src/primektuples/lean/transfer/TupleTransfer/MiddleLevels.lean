import TupleTransfer.Profile

/-!
# A test on finitely many intermediate levels

The lowest levels cost a constant depending on N. The highest
three fifths satisfy the required estimate automatically. Sum the
remaining bounds using a telescoping inequality for 1/j.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y j T : ℕ} {K d c : ℝ}

variable {N : ℕ}

def middle (H : Finset ℕ) (x u y : ℕ) (K : ℝ) (N T : ℕ) (c : ℝ) : Prop :=
  ∀ j : ℕ, N ≤ j → 5*j < 2*T →
    (j:ℝ) * H.card * clippedMass H x u y (cap H x u K T) j ≤ c

theorem middle_of_full (h : ∀ j : ℕ, N ≤ j → 5*j < 2*T →
    (j:ℝ) * H.card * exceptionalMass H x u y j ≤ c)
    (s : Segment H x u y K) (hT : 0 < T) : middle H x u y K N T c := by
  intro j hj hj'
  exact (mul_le_mul_of_nonneg_left (clip_le H x u y (s.cap_pos hT) (Nat.cast_nonneg j))
    (by positivity)).trans (h j hj hj')

theorem harmonic_jump {j : ℕ} (hj : 2 ≤ j) :
    1/(j:ℝ) ≤ log ((j:ℝ)+1-1) - log ((j:ℝ)-1) := by
  have ht : 1 < (j:ℝ) := by exact_mod_cast (show 1 < j from hj)
  have hp := sub_pos.mpr ht
  have hv : 0 < (j:ℝ) := by linarith
  have h := log_le_sub_one_of_pos (div_pos hp hv)
  rw [log_div hp.ne' hv.ne',sub_div,div_self hv.ne'] at h
  rw [add_sub_cancel_right]
  linarith

theorem Segment.mid_sum (s : Segment H x u y K) (hn : 2 ≤ N) (hn' : N ≤ T)
    (hc : 19/20 ≤ c) (hf : T * mesh H u ≤ 1/100)
    (hm : middle H x u y K N T c) :
    floorProfile H x u y K T ≤ N * (log (rho H u) - log (rho H y)) + c * log T := by
  have ht : 0 < T := by omega
  have h0 : 0 ≤ c := by linarith
  let B := cap H x u K T
  let f (j : ℕ) := (H.card:ℝ) * clippedMass H x u y B j
  have hlo : (∑ j ∈ range N, f j) ≤ N * (log (rho H u) - log (rho H y)) := by
    have hh (j : ℕ) (_ : j ∈ range N) : f j ≤ log (rho H u) - log (rho H y) :=
      (mul_le_mul_of_nonneg_left (clip_le H x u y (s.cap_pos ht) (Nat.cast_nonneg j))
        (Nat.cast_nonneg H.card)).trans (s.mass_le _)
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hh
  let g (j : ℕ) := log ((j:ℝ)-1)
  have hhi (j : ℕ) (hj : j ∈ Ico N T) : f j ≤ c * (g (j+1) - g j) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    have h : (j:ℝ)*f j ≤ c := by
      unfold f B
      rw [← mul_assoc]
      rcases lt_or_ge (5*j) (2*T) with h | h
      · exact hm j hl h
      exact (s.high_automatic ht hf h hu.le).trans hc
    have hp : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    rw [mul_comm] at h
    refine ((le_div_iff₀ hp).mpr h).trans ?_
    rw [← mul_one_div c]
    unfold g
    rw [Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (harmonic_jump (hn.trans hl)) h0
  have h₁ := sum_le_sum hhi
  rw [← Finset.mul_sum _ _ c,Finset.sum_Ico_sub g hn'] at h₁
  have h₂ : g T - g N ≤ log T := by
    have hN : (2:ℝ) ≤ N := by exact_mod_cast hn
    have hT : (2:ℝ) ≤ T := by exact_mod_cast (hn.trans hn')
    exact (sub_le_self _ (log_nonneg (by linarith : 1 ≤ (N:ℝ)-1))).trans
      (log_le_log (by linarith) (sub_le_self _ zero_le_one))
  change (H.card:ℝ) * (∑ j ∈ range T, clippedMass H x u y B j) ≤ _
  rw [mul_sum,← sum_range_add_sum_Ico _ hn']
  exact add_le_add hlo (h₁.trans (mul_le_mul_of_nonneg_left h₂ h0))

theorem Segment.middle_survival (s : Segment H x u y K) (hn : 2 ≤ N) (hn' : N ≤ T)
    (hc : 19/20 ≤ c) (hf : T * mesh H u ≤ 1/100)
    (hd : 0 < d) (hs : d * expectedStarts H x u ≤ roughCount H u x)
    (hcost : N * (log (rho H u) - log (rho H y)) + log (K/d) < (1-c) * log T)
    (hm : middle H x u y K N T c) :
    cap H x u K T < roughCount H y x := by
  refine s.floor_beaten (by omega) hd hs ((s.mid_sum hn hn' hc hf hm).trans_lt ?_)
  have ht : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  rw [log_div s.kp.ne' hd.ne'] at hcost
  rw [log_div (mul_pos ht hd).ne' s.kp.ne',log_mul ht.ne' hd.ne']
  linarith

end
end TupleTransfer.Lower
