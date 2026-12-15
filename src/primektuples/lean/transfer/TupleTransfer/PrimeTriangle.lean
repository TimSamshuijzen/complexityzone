import TupleTransfer.FactorPacking
import TupleTransfer.StartingDepth

/-!
# Frequency mass of the prime products in the tail
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

variable {c K : ℝ}

def tailRow (β : ℝ) (x : ℕ) (I : Finset ℕ) (i : ℕ) :=
  (I.erase i).filter fun j => beyond β x (trial i) (trial j)

theorem tail_freq (ha : Admissible H) (hi : i ∈ stages u y) :
    tailMass (stages u y) (freq H) i ≤
      freq H i + (log (rho H (trial i)) - log (rho H y)) := by
  obtain ⟨hl,hh⟩ := mem_Ico.mp hi
  have he : ((stages u y).filter (i ≤ ·)).erase i = Ico (i+1) (Depth.cutoff y) := by
    ext k
    simp only [mem_erase,mem_filter,stages,mem_Ico]
    omega
  have ht (r : ℕ) (_ : r ∈ Ico (i+1) (Depth.cutoff y)) :
      freq H r ≤ log (dens H r) - log (dens H (r+1)) := by
    have hp : 0 < dens H r := rho_pos ha _
    have hf : 0 < 1-freq H r := factor_pos (prm_succ_prime r) ha
    rw [show dens H (r+1) = dens H r * (1-freq H r) from rho_prm_succ _ _,
      log_mul hp.ne' hf.ne']
    linarith only [log_le_sub_one_of_pos hf]
  rw [tailMass,← sum_erase_add _ _ (mem_filter.mpr ⟨hi,le_rfl⟩),he,add_comm]
  refine add_le_add le_rfl ((sum_le_sum ht).trans_eq ?_)
  rw [Depth.telescope (fun r => log (dens H r)) hh,dens_cut]
  rfl

theorem product_mass (s : Segment H x u y K)
    (ht : ∀ i ∈ stages u y, ∀ j ∈ tailRow β x (stages u y) i,
      (log (rho H (trial i)) - log (rho H y)) +
      (log (rho H (trial j)) - log (rho H y)) ≤ c - 2*d)
    (hm : ∀ i ∈ stages u y, freq H i ≤ d) :
    (∑ i ∈ stages u y, ∑ j ∈ tailRow β x (stages u y) i, freq H i * freq H j) ≤ c^2/2 := by
  refine triangle_mass (freq_nn H) _ _ (fun i _ =>
    (filter_subset _ _).trans (erase_subset _ _)) ?_
  intro i hi j hj
  have hj' := mem_of_mem_erase (mem_filter.mp hj).1
  linarith only [tail_freq s.adm hi,tail_freq s.adm hj',ht i hi j hj,hm i hi,hm j hj']

theorem tail_is_large (H : Finset ℕ) (hb : 22/25 ≤ β) :
    ∀ᶠ x in atTop, ∀ i j, beyond β x (trial i) (trial j) →
      largeProduct H x (fifth x) i j := by
  have hz := tendsto_rpow_atTop (show 0 < β+1/5-1 by linarith)
  filter_upwards [(hz.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2,
    eventually_ge_atTop (width H),eventually_gt_atTop 0] with x hx hw hp
  intro i j ht
  have hu : (x:ℝ)^((1:ℝ)/5) < (fifth x:ℝ)+1 := Nat.lt_floor_add_one _
  have hx' : (0:ℝ) < x := by positivity
  have he : (x:ℝ)+width H ≤ (x:ℝ)^β * (x:ℝ)^((1:ℝ)/5) := by
    rw [← Real.rpow_add hx',show β+1/5 = β+1/5-1+1 by ring,Real.rpow_add hx',Real.rpow_one]
    have hm : (width H:ℝ) ≤ x := Nat.cast_le.mpr hw
    exact le_trans (by linarith : (x:ℝ)+width H ≤ 2*x) (mul_le_mul_of_nonneg_right hx hx'.le)
  have hh := he.trans_lt (mul_lt_mul_of_pos_right ht (Real.rpow_pos_of_pos hx' _)
    |>.trans_le (mul_le_mul_of_nonneg_left hu.le (by positivity)))
  unfold largeProduct
  exact_mod_cast hh

end
end TupleTransfer.Lower.Collision
