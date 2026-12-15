import TupleTransfer.LastPrimes

/-!
# A lower bound at the final cutoff allowing exceptional primes

At a good prime the count before deletion is at most 1 + A ν/p
times the count after deletion. Multiply these factors on good
steps and charge bad steps to the uniform class estimate.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {n x : ℕ}

def freq (H : Finset ℕ) (i : ℕ) := (nu H (prm (i+1)):ℝ) / prm (i+1)
def alive (H : Finset ℕ) (x i : ℕ) := roughCount H (prm i) x

def charge (H : Finset ℕ) (x : ℕ) (A : ℝ) (i : ℕ) : ℝ :=
  if alive H x i ≤ (1 + A * freq H i) * alive H x (i+1) then 0 else 1 / (prm (i+1):ℝ)

/-- Sum of 1/p over exceptional primes in (z,y]. -/
def exceptionalMass (H : Finset ℕ) (x z y : ℕ) (A : ℝ) :=
  ∑ i ∈ Ico (Depth.cutoff z) (Depth.cutoff y), charge H x A i

def keep (A r t : ℝ) := exp (A * (log t - log r))

variable {A K : ℝ} {y z : ℕ}

theorem prime_keep (ha : Admissible H) (hA : 0 ≤ A) (i : ℕ) :
    keep A (dens H i) (dens H (i+1)) * (1 + A * freq H i) ≤ 1 := by
  have hp : 0 < dens H i := rho_pos ha _
  have he : 0 < 1 - freq H i := factor_pos (prm_succ_prime i) ha
  have hh : dens H (i+1) = dens H i * (1 - freq H i) := rho_prm_succ _ _
  rw [keep,hh,log_mul hp.ne' he.ne',add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_left (show 1 + A * freq H i ≤ exp (A * freq H i)
    by linarith [add_one_le_exp (A * freq H i)]) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos he) hA]

theorem charge_step (ha : Admissible H) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hi : ClassUpperAt H K n) (hx : prm (n+1) ≤ x.sqrt)
    (hn : z ≤ n) :
    keep A (dens H n) (dens H (n+1)) * alive H x n ≤ alive H x (n+1) +
      K * (x+1:ℝ) * dens H z * H.card * charge H x A n := by
  have hp : 0 ≤ alive H x n := Nat.cast_nonneg _
  have hp' : 0 ≤ alive H x (n+1) := Nat.cast_nonneg _
  unfold charge
  split
  · rename_i h
    rw [mul_zero,add_zero]
    refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hp' (prime_keep ha hA n)
  have he : keep A (dens H n) (dens H (n+1)) ≤ 1 := by
    rw [keep,exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hA (sub_nonpos.mpr
      (log_le_log (rho_pos ha _) (rho_antitone H (prm_lt_succ n).le)))
  refine (mul_le_of_le_one_left hp he).trans (sub_le_iff_le_add'.mp ?_)
  refine (rough_step_with n hi hx).trans ?_
  rw [← Depth.dropAt,Depth.drop_formula]
  have hr := rho_antitone H (prm_strictMono.monotone hn)
  have hv : (nu H (prm (n+1)):ℝ) ≤ H.card := by exact_mod_cast nu_le_card H _
  have h := mul_le_mul hr (div_le_div_of_nonneg_right hv (Nat.cast_nonneg (prm (n+1))))
    (by positivity) (rho_nonneg _ _)
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ K * (x+1:ℝ))).trans_eq
    (by rw [dens]; ring)

theorem accumulated (ha : Admissible H) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hz : z ≤ y) (hy : prm y ≤ x.sqrt) (hu : ∀ i ≥ z, ClassUpperAt H K i) :
    keep A (dens H z) (dens H y) * alive H x z ≤ alive H x y +
      K * (x+1:ℝ) * dens H z * H.card * ∑ i ∈ Ico z y, charge H x A i := by
  induction y, hz using Nat.le_induction with
  | base => simp [keep]
  | succ i hi ih =>
    have hh := ih ((prm_lt_succ i).le.trans hy)
    have h := charge_step ha hA hK (hu i hi) hy hi
    have hm : 0 ≤ ∑ j ∈ Ico z i, charge H x A j :=
      sum_nonneg fun j _ => by unfold charge; split <;> positivity
    have hd : 0 ≤ dens H z := rho_nonneg _ _
    have ht : keep A (dens H i) (dens H (i+1)) ≤ 1 := by
      rw [keep,exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hA (sub_nonpos.mpr
        (log_le_log (rho_pos ha _) (rho_antitone H (prm_lt_succ i).le)))
    have he : keep A (dens H z) (dens H (i+1)) =
        keep A (dens H i) (dens H (i+1)) * keep A (dens H z) (dens H i) := by
      rw [keep,keep,keep,← exp_add]; congr 1; ring
    rw [sum_Ico_succ_top hi,he,mul_assoc]
    refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ keep A (dens H i) (dens H (i+1)) from (exp_pos _).le)).trans ?_
    rw [mul_add]
    linarith only [h,mul_le_of_le_one_left
      (show 0 ≤ K * (x+1:ℝ) * dens H z * H.card * ∑ j ∈ Ico z i, charge H x A j by positivity) ht]

/-- A deterministic lower bound, valid for any choice of A ≥ 0. -/
theorem survivor_lower (ha : Admissible H) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hz : z ≤ y) (hy : y ≤ x.sqrt) (hu : ∀ i ≥ Depth.cutoff z, ClassUpperAt H K i) :
    keep A (rho H z) (rho H y) * roughCount H z x -
      K * (x+1:ℝ) * rho H z * H.card * exceptionalMass H x z y A ≤ roughCount H y x := by
  by_cases hh : Depth.cutoff y = 0
  · have h' : Depth.cutoff z = 0 := Nat.eq_zero_of_le_zero (hh ▸ cutoff_mono hz)
    have he : primorial z = primorial y := by
      rw [← cutoff_primorial z,← cutoff_primorial y,hh,h']
    simp [keep,rho,roughCount,sifted,exceptionalMass,he,h',hh]
  have hl := (Depth.cutoff_le y).resolve_right hh
  have h := accumulated ha hA hK (cutoff_mono hz) (hl.trans hy) hu
  rw [sub_le_iff_le_add]
  simpa only [dens_cut,alive,roughCount,sifted,cutoff_primorial,exceptionalMass] using h

end
end TupleTransfer.Lower
