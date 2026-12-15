import TupleTransfer.PrimeTriangle
import TupleTransfer.SplitLimit

/-!
# Reference cost of the large-product region
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower.Collision

noncomputable section

variable {H S I J : Finset ℕ} {x u v w y i j k n m h p q Q : ℕ} {a b d α β : ℝ}
variable {U : ℕ → Finset ℕ}

variable {c : ℝ} {f : ℕ → ℝ}

theorem cost_lower (ha : Admissible H) (hk : H.card = 2) :
    183/100 < logCost H (1/5) := by
  have hm : mainTerm H (1/5) = (25/4) * prediction H := by
    rw [← half_main,mainTerm,mainTerm,hk]
    ring
  rw [logCost,hm,mul_div_cancel_right₀ _ (prediction_pos ha).ne']
  have he : (25/4:ℝ)^3 = (2^4 * (125/128))^2 := by norm_num
  have ht := congrArg log he
  rw [log_pow,log_pow,log_mul (by norm_num) (by norm_num),log_pow] at ht
  push_cast at ht
  linarith only [ht,log_two_gt_d9,one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 125/128)]

theorem benchmark_cap (hl : 183/100 ≤ ∑ i ∈ I, f i)
    (hm : ∀ i ∈ I, f i ≤ 1/10000) (hi : i ∈ I) (hj : j ∈ I.erase i) :
    benchmark I f i j ≤ 1057/4000 := by
  have hj' := mem_of_mem_erase hj
  rw [← sum_erase_add _ _ hi,← sum_erase_add _ _ hj] at hl
  norm_num [benchmark,baseIndex,conditionalMean,hj',lineValue]
  linarith only [hl,hm i hi,hm j hj']

theorem triangle_cost (ha : Admissible H) (hk : H.card = 2)
    (hb : 1/2 < β) (hc : -2 * log (2*β-1) ≤ c - 1/2000) :
    ∀ᶠ x in atTop, let I := stages (fifth x) x.sqrt
      (∑ i ∈ I, ∑ j ∈ tailRow β x I i, freq H i * freq H j * benchmark I (freq H) i j) ≤
        1057/4000 * (c^2/2) := by
  have s := pair_start ha hk
  have hd := density_rectangle ha hk hb (by norm_num : (0:ℝ) < 3/10000)
  filter_upwards [segments_to s sqrt_depth (Eventually.of_forall fun _ => le_rfl),
    s.mesh_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/10000),
    (freq_tendsto s sqrt_depth (Eventually.of_forall fun _ => le_rfl)).eventually_const_le
      (cost_lower ha hk),(s.depth.grows s.ap).eventually hd] with x seg hm hl hr
  intro I
  have hf (i : ℕ) (hi : i ∈ I) : freq H i ≤ 1/10000 := (seg.freq_le hi).trans hm
  have ht (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ tailRow β x I i) :
      (log (rho H (trial i)) - log (rho H x.sqrt)) +
      (log (rho H (trial j)) - log (rho H x.sqrt)) ≤ c - 2*(1/10000) := by
    obtain ⟨hl',hb'⟩ := mem_filter.mp hj
    obtain ⟨h₁,h₂⟩ := seg.primes hi
    obtain ⟨h₃,h₄⟩ := seg.primes (mem_of_mem_erase hl')
    exact le_trans (hr x x.sqrt _ _ h₁ h₃ h₂ h₄ (Nat.sqrt_le x) hb') (by linarith only [hc])
  have hg := product_mass seg ht hf
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 1057/4000))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_comm (1057/4000:ℝ)]
  exact mul_le_mul_of_nonneg_left (benchmark_cap hl hf hi (mem_filter.mp hj).1)
    (mul_nonneg (freq_nn _ _) (freq_nn _ _))

end
end TupleTransfer.Lower.Collision
