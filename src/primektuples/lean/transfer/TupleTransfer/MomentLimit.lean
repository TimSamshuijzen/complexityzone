import TupleTransfer.CubicTest

/-!
# Limiting reference for any fixed pattern

The limiting first moment is the logarithmic density loss. For a
fixed moment order, omitting repeated primes has vanishing cost.
These statements concern the reference products only.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H : Finset ℕ} {x u y i n m h g p q : ℕ} {K B : ℝ}
variable {d α γ c : ℝ} {z Y : ℕ → ℕ} {b t : ℕ → ℝ}
variable {w a l : ℕ} {E T δ : ℝ}

theorem mesh_log (s : Segment H x u y K) :
    (1-mesh H u) * (log (rho H u) - log (rho H y)) ≤ ∑ i ∈ stages u y, freq H i := by
  have hh (i : ℕ) (hi : i ∈ stages u y) :
      (1-mesh H u) * (log (dens H i) - log (dens H (i+1))) ≤ freq H i := by
    have hp : 0 < dens H i := rho_pos s.adm _
    have hf : 0 < 1-freq H i := factor_pos (prm_succ_prime i) s.adm
    rw [show dens H (i+1) = dens H i * (1-freq H i) from rho_prm_succ _ _,
      log_mul hp.ne' hf.ne',sub_add_cancel_left]
    have hn := log_nonpos hf.le (sub_le_self _ (freq_nn _ _))
    refine (mul_le_mul_of_nonneg_right (sub_le_sub_left (s.freq_le hi) 1)
      (neg_nonneg.mpr hn)).trans ?_
    have he := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hf) hf.le
    rw [mul_sub,mul_one,mul_inv_cancel₀ hf.ne'] at he
    linarith only [he]
  have he := sum_le_sum hh
  rwa [← mul_sum,stages,Depth.telescope (fun i => log (dens H i)) (cutoff_mono s.order),
    dens_cut,dens_cut] at he

theorem freq_tendsto (s : Start H z α K d) (hy : LogDepth Y (1/2))
    (hs : ∀ᶠ x in atTop, Y x ≤ x.sqrt) :
    Tendsto (fun x => ∑ i ∈ stages (z x) (Y x), freq H i) atTop (𝓝 (logCost H α)) := by
  have ht := cost_limit s hy
  have hl := (s.mesh_zero.const_sub 1).mul ht
  rw [sub_zero,one_mul] at hl
  have he := segments_to s hy hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht
    (he.mono fun _ seg => mesh_log seg) (he.mono fun _ seg => seg.total_freq)

theorem mass_step {J : Finset ℕ} {f : ℕ → ℝ} {μ : ℝ} (hf : ∀ i, 0 ≤ f i)
    (hb : ∀ i ∈ J, f i ≤ μ) (r : ℕ) :
    ((∑ i ∈ J, f i) - r * μ) * distinctMass f r J ≤ distinctMass f (r+1) J := by
  have hn (r : ℕ) (A : Finset ℕ) : 0 ≤ distinctMass f r A := by
    induction r generalizing A with
    | zero => simp [distinctMass]
    | succ r ih =>
      rw [distinctMass]
      exact sum_nonneg fun i _ => mul_nonneg (hf i) (ih _)
  induction r generalizing J with
  | zero => simp [distinct_one,distinctMass]
  | succ r ih =>
    have expand (A : Finset ℕ) (k : ℕ) : distinctMass f (k+1) A =
        ∑ i ∈ A, f i * distinctMass f k (A.erase i) := by rw [distinctMass]
    rw [expand J (r+1),expand J r,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_
      (ih (J := J.erase i) fun j hj => hb j (mem_of_mem_erase hj))) (hf i)
    refine mul_le_mul_of_nonneg_right ?_ (hn _ _)
    rw [Nat.cast_succ]
    linarith only [sum_erase_add J f hi,hb i hi]

theorem reference_moment_limit (s : Start H z α K d) (hy : LogDepth Y (1/2))
    (hs : ∀ᶠ x in atTop, Y x ≤ x.sqrt) (r : ℕ) :
    Tendsto (fun x => distinctMass (freq H) r (stages (z x) (Y x)))
      atTop (𝓝 (logCost H α ^ r)) := by
  have ht := freq_tendsto s hy hs
  induction r with
  | zero => simp [distinctMass,tendsto_const_nhds]
  | succ r ih =>
    have hl := (ht.sub (s.mesh_zero.const_mul (r:ℝ))).mul ih
    rw [mul_zero,sub_zero,← pow_succ'] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (ht.pow (r+1))
      ((segments_to s hy hs).mono fun _ seg => mass_step (freq_nn H) (fun _ hi => seg.freq_le hi) r)
      (Eventually.of_forall fun _ => distinct_upper (freq_nn H) _ _)

def cubicLimit (H : Finset ℕ) (α : ℝ) :=
  let L := logCost H α
  cubicSum 1 L (L^2) (L^3) / 12

theorem reference_limit (s : Start H z α K d) (hy : LogDepth Y (1/2))
    (hs : ∀ᶠ x in atTop, Y x ≤ x.sqrt) :
    Tendsto (fun x => cubicReference H (z x) (Y x) / 12) atTop (𝓝 (cubicLimit H α)) := by
  have ht := reference_moment_limit s hy hs
  have h := ((((ht 1).const_mul 12).const_sub (12*1)).add ((ht 2).const_mul 5)).sub (ht 3)
  rw [pow_one] at h
  exact h.div_const 12

end
end TupleTransfer.Lower.Collision
