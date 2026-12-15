import TupleTransfer.MixedPartners

/-!
# A direct lower bound from mixed pairs

Add the accumulated error for the omitted partners to the current
population. Its logarithmic loss at each step is at most the ratio
of same-hit to mixed pairs, with the buffer included.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {rate charge : ℕ → ℝ}

def padded (H : Finset ℕ) (x u : ℕ) (B : ℝ) (charge : ℕ → ℝ) (i : ℕ) :=
  population H x B i + ∑ j ∈ Ico (Depth.cutoff u) i, charge j

theorem padded_bound (s : Segment H x u y K) (hp : 0 < B)
    (hr : ∀ i, 0 ≤ rate i) (hc : ∀ i, 0 ≤ charge i)
    (hstep : ∀ i ∈ stages u y, deleted H x i ≤ rate i * population H x B (i+1) + charge i) :
    (roughCount H u x + B) * exp (-(∑ i ∈ stages u y, rate i)) ≤
      roughCount H y x + B + ∑ i ∈ stages u y, charge i := by
  let P := padded H x u B charge
  have hpop (j : ℕ) : population H x B j ≤ P j :=
    le_add_of_nonneg_right (sum_nonneg fun j _ => hc j)
  have hn (j : ℕ) : 0 < P j := (pop_pos H x j hp).trans_le (hpop j)
  have hlog (i : ℕ) (hi : i ∈ stages u y) : log (P i) - log (P (i+1)) ≤ rate i := by
    have he : P i - P (i+1) = deleted H x i - charge i := by
      unfold P padded population deleted
      rw [sum_Ico_succ_top (mem_Ico.mp hi).1]
      ring
    have hh := (sub_le_iff_le_add.mpr (hstep i hi)).trans
      (mul_le_mul_of_nonneg_left (hpop (i+1)) (hr i))
    rw [← log_div (hn i).ne' (hn (i+1)).ne']
    refine (log_le_sub_one_of_pos (div_pos (hn i) (hn (i+1)))).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ (hn (i+1)),add_mul,one_mul]
    exact sub_le_iff_le_add.mp (he.le.trans hh)
  have he := sum_le_sum (s := stages u y) hlog
  rw [stages,Depth.telescope (fun i => log (P i)) (cutoff_mono s.order)] at he
  have hh := Real.exp_le_exp.mpr (show log (P (Depth.cutoff u)) + (-(∑ i ∈ stages u y, rate i)) ≤
    log (P (Depth.cutoff y)) by unfold stages; linarith only [he])
  rw [exp_add,exp_log (hn _),exp_log (hn _)] at hh
  unfold P padded population at hh
  rw [alive_cut,alive_cut,Ico_self,sum_empty,add_zero] at hh
  exact hh

theorem exchange_bound (s : Segment H x u y K) (hu : 2 ≤ u) (hb : ((x:ℝ)+1)/u ≤ B) :
    (roughCount H u x + B) * exp (-exchangeSum H x u y B) ≤
      roughCount H y x + B + overhead H x u * B * (log (rho H u) - log (rho H y)) := by
  have hu' : 0 < u := by omega
  have hp := lt_of_lt_of_le (by positivity : 0 < ((x:ℝ)+1)/u) hb
  have hc := mul_nonneg (overhead_nn H x hu) hp.le
  have hh := padded_bound s hp (fun i => exchange_nn H x i hp)
    (fun i => mul_nonneg hc (freq_nn H i)) (fun _ hi => exchange_step s hi hu hp hb)
  rw [← mul_sum] at hh
  exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left s.total_freq hc) _)

end
end TupleTransfer.Lower.Collision
