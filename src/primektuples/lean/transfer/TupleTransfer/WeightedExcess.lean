import TupleTransfer.ClassExcess

/-!
# Transporting only the excess losses

With weight (ρ(y)/ρ(i))² the difference between adjacent weights
cancels the allowances 2 fᵢ Nᵢ up to a second-order term. The
cumulative correction is bounded by the largest frequency times
the logarithmic loss of density.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

def retentionWeight (H : Finset ℕ) (y i : ℕ) := (rho H y / dens H i)^2

def weightedExcess (H : Finset ℕ) (x u y : ℕ) :=
  ∑ i ∈ stages u y, retentionWeight H y (i+1) * netExcess H x i

theorem weighted_le_rows (H : Finset ℕ) (x u y : ℕ) :
    weightedExcess H x u y ≤
      ∑ i ∈ stages u y, retentionWeight H y (i+1) * residueExcess H x i :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (excess_le_residues _ _ _) (sq_nonneg _)

theorem weight_step (s : Segment H x u y K) (hi : i ∈ stages u y) :
    retentionWeight H y i = retentionWeight H y (i+1) * (1-freq H i)^2 ∧
    retentionWeight H y (i+1) ≤ 1 := by
  have hp : 0 < dens H i := rho_pos s.adm _
  have hn : 0 < dens H (i+1) := rho_pos s.adm _
  have hf : 0 < 1-freq H i := factor_pos (prm_succ_prime i) s.adm
  have hr : rho H y ≤ dens H (i+1) := by
    rw [← dens_cut H y]
    exact rho_antitone H (prm_strictMono.monotone (mem_Ico.mp hi).2)
  refine ⟨?_,pow_le_one₀ (div_nonneg (rho_nonneg H y) hn.le) ((div_le_one hn).mpr hr)⟩
  rw [retentionWeight,retentionWeight,← mul_pow,
    show dens H (i+1) = dens H i * (1-freq H i) from rho_prm_succ _ _]
  field_simp
  ring

theorem excess_step (s : Segment H x u y K) (hi : i ∈ stages u y) :
    retentionWeight H y i * alive H x i - retentionWeight H y (i+1) * alive H x (i+1) ≤
      retentionWeight H y (i+1) * netExcess H x i +
        (mesh H u * roughCount H u x) * freq H i := by
  obtain ⟨he,hw⟩ := weight_step s hi
  have hn : alive H x i ≤ roughCount H u x := by
    rw [← alive_cut H x u]
    exact alive_anti H x (mem_Ico.mp hi).1
  have hf := freq_nn H i
  have hm : freq H i ^ 2 * alive H x i ≤ mesh H u * roughCount H u x * freq H i := by
    rw [show freq H i ^ 2 * alive H x i = freq H i * alive H x i * freq H i by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (s.freq_le hi) hn (alive_nn _ _ _)
      (mesh_nn _ _)) hf
  have hd : (1-freq H i)^2 * alive H x i - alive H x (i+1) ≤
      netExcess H x i + freq H i ^ 2 * alive H x i := by
    have hu : deleted H x i - 2 * freq H i * alive H x i ≤ netExcess H x i := le_max_right _ _
    unfold deleted at hu
    linarith only [hu]
  rw [he,mul_assoc,← mul_sub]
  refine (mul_le_mul_of_nonneg_left hd (show 0 ≤ retentionWeight H y (i+1) from
    sq_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl ((mul_le_of_le_one_left
    (mul_nonneg (sq_nonneg _) (alive_nn _ _ _)) hw).trans hm)

theorem excess_bound (s : Segment H x u y K) :
    ((rho H y / rho H u)^2 - mesh H u * (log (rho H u) - log (rho H y))) *
      roughCount H u x ≤ roughCount H y x + weightedExcess H x u y := by
  have h := sum_le_sum (s := stages u y) fun i hi => excess_step s hi
  rw [sum_add_distrib,← mul_sum,stages,
    Depth.telescope (fun i => retentionWeight H y i * alive H x i) (cutoff_mono s.order),
    alive_cut,alive_cut,retentionWeight,retentionWeight,dens_cut,dens_cut,
    div_self (rho_pos s.adm y).ne',one_pow,one_mul] at h
  have ht := mul_le_mul_of_nonneg_left s.total_freq
    (mul_nonneg (mesh_nn H u) (show 0 ≤ roughCount H u x from Nat.cast_nonneg _))
  unfold weightedExcess stages
  unfold stages at ht
  linarith only [h,ht]

end
end TupleTransfer.Lower.Collision
