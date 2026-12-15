import TupleTransfer.FixedSurvival

/-!
# A fixed interval of sieving primes

The same bound C = K (x+1) ρ(u) applies to every step after u.
When u exceeds the width, the deletion fraction in a full period
is exactly k/p at each of these steps.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y i : ℕ} {K : ℝ}

def expectedStarts (H : Finset ℕ) (x u : ℕ) := ((x:ℝ)+1) * rho H u

def stages (u y : ℕ) := Ico (Depth.cutoff u) (Depth.cutoff y)

def deleted (H : Finset ℕ) (x i : ℕ) := alive H x i - alive H x (i+1)

structure Segment (H : Finset ℕ) (x u y : ℕ) (K : ℝ) : Prop where
  adm : Admissible H
  dim : 0 < H.card
  kp : 0 < K
  start : width H < u
  order : u ≤ y
  stop : y ≤ x.sqrt
  classes : ∀ i ≥ Depth.cutoff u, ClassUpperAt H K i

theorem alive_cut (H : Finset ℕ) (x z : ℕ) :
    alive H x (Depth.cutoff z) = roughCount H z x := by
  simp only [alive,roughCount,sifted,cutoff_primorial]

theorem alive_nn (H : Finset ℕ) (x i : ℕ) : 0 ≤ alive H x i := Nat.cast_nonneg _

theorem alive_anti (H : Finset ℕ) (x : ℕ) : Antitone (alive H x) := by
  intro i j hij
  exact Nat.cast_le.mpr (card_le_card (sifted_anti H x (prm_strictMono.monotone hij)))

theorem deleted_nn (H : Finset ℕ) (x i : ℕ) : 0 ≤ deleted H x i :=
  sub_nonneg.mpr (alive_anti H x (Nat.le_succ i))

theorem freq_nn (H : Finset ℕ) (i : ℕ) : 0 ≤ freq H i := by
  unfold freq
  positivity

theorem charge_nn (H : Finset ℕ) (x : ℕ) (A : ℝ) (i : ℕ) : 0 ≤ charge H x A i := by
  unfold charge
  split <;> positivity

theorem Segment.initial (s : Segment H x u y K) : 0 < expectedStarts H x u :=
  mul_pos (by positivity) (rho_pos s.adm _)

theorem Segment.primes (s : Segment H x u y K) (hi : i ∈ stages u y) :
    u < prm (i+1) ∧ prm (i+1) ≤ x.sqrt := by
  obtain ⟨hl,hh⟩ := mem_Ico.mp hi
  refine ⟨(Depth.cutoff_spec u).trans_le (prm_strictMono.monotone (by omega)),?_⟩
  rcases Depth.cutoff_le y with he | he
  · exact (prm_strictMono.monotone hh).trans (he.trans s.stop)
  omega

theorem Segment.frequency (s : Segment H x u y K) (hi : i ∈ stages u y) :
    freq H i = (H.card:ℝ) / prm (i+1) := by
  rw [freq,nu_eq_card_of_offsets_lt]
  exact fun _ hh => (le_width hh).trans_lt (s.start.trans (s.primes hi).1)

theorem Segment.freq_pos (s : Segment H x u y K) (hi : i ∈ stages u y) :
    0 < freq H i := by
  rw [s.frequency hi]
  exact div_pos (Nat.cast_pos.mpr s.dim) (Nat.cast_pos.mpr (prm_pos _))

theorem Segment.freq_le (s : Segment H x u y K) (hi : i ∈ stages u y) :
    freq H i ≤ (H.card:ℝ) / (u+1:ℝ) := by
  rw [s.frequency hi]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (by exact_mod_cast (show u+1 ≤ prm (i+1) from (s.primes hi).1))

theorem Segment.drop_le (s : Segment H x u y K) (hi : i ∈ stages u y) :
    deleted H x i ≤ K * expectedStarts H x u * freq H i := by
  have hl := (mem_Ico.mp hi).1
  refine (rough_step_with i (s.classes i hl) (s.primes hi).2).trans ?_
  rw [← Depth.dropAt,Depth.drop_formula]
  have hr : dens H i ≤ rho H u := by
    rw [← dens_cut H u]
    exact rho_antitone H (prm_strictMono.monotone hl)
  have hk := s.kp
  unfold expectedStarts
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (freq_nn _ _))
    (show 0 ≤ K * (x+1:ℝ) by positivity)).trans_eq ?_
  ring

theorem Segment.total_freq (s : Segment H x u y K) :
    (∑ i ∈ stages u y, freq H i) ≤ log (rho H u) - log (rho H y) := by
  have h (i : ℕ) (_ : i ∈ stages u y) : freq H i ≤ log (dens H i) - log (dens H (i+1)) := by
    have hp : 0 < dens H i := rho_pos s.adm _
    have hf : 0 < 1 - freq H i := factor_pos (prm_succ_prime i) s.adm
    rw [show dens H (i+1) = dens H i * (1-freq H i) from rho_prm_succ _ _,log_mul hp.ne' hf.ne']
    linarith [log_le_sub_one_of_pos hf]
  refine (sum_le_sum h).trans_eq ?_
  rw [stages,Depth.telescope (fun i => log (dens H i)) (cutoff_mono s.order),dens_cut,dens_cut]

end
end TupleTransfer.Lower
