import TupleTransfer.WeightedTransfer

/-!
# A single weighted test at threshold two

Track the square of the survivor count divided by the current
prediction. This retains a factor of the density ratio when a
large loss occurs late in the sieve.
-/

open Filter Topology Finset BitstringSieve Real

namespace TupleTransfer.Lower

noncomputable section

variable {H : Finset ℕ} {x u y i : ℕ} {K d A B b : ℝ}

def localMean (H : Finset ℕ) (x i : ℕ) := ((x:ℝ)+1) * dens H i

def squareCount (H : Finset ℕ) (x i : ℕ) := alive H x i ^ 2 / localMean H x i

theorem mean_pos (ha : Admissible H) (x i : ℕ) : 0 < localMean H x i :=
  mul_pos (by positivity) (rho_pos ha _)

theorem Segment.local_drop (s : Segment H x u y K) (hi : i ∈ stages u y) :
    deleted H x i ≤ K * localMean H x i * freq H i := by
  refine (rough_step_with i (s.classes i (mem_Ico.mp hi).1) (s.primes hi).2).trans ?_
  rw [← Depth.dropAt,Depth.drop_formula]
  exact le_of_eq (by unfold localMean dens freq; ring)

theorem square_good {a r M f : ℝ} (hm : 0 < M) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hp : 0 < 1-f) (hg : a ≤ (1+2*f)*r) :
    (1-f)^3 * (a^2 / M) ≤ r^2 / (M*(1-f)) := by
  have hh : (1-f)^2 * (1+2*f) ≤ 1 := by
    nlinarith only [mul_nonneg (sq_nonneg f) (show 0 ≤ 3-2*f by linarith)]
  have he : (1-f)^2 * a ≤ r := by
    refine (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hr hh
  have hx := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) ha) he 2
  rw [← mul_div_assoc,div_le_div_iff₀ hm (mul_pos hm hp)]
  linarith only [mul_le_mul_of_nonneg_right hx hm.le]

theorem square_bad {a r M f : ℝ} (hm : 0 < M) (hr : 0 ≤ r)
    (hf : 0 ≤ f) (hp : 0 < 1-f) (ha : r ≤ a) (hd : a-r ≤ K*M*f) :
    (1-f)^3 * (a^2 / M) ≤ r^2 / (M*(1-f)) + (2*K*(f*r) + K*f*(a-r)) := by
  have he := mul_le_mul_of_nonneg_right hd (add_nonneg (hr.trans ha) hr)
  have hh : a^2 / M ≤ r^2 / M + (2*K*(f*r) + K*f*(a-r)) := by
    rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ hm]
    linarith only [he]
  refine (mul_le_of_le_one_left (div_nonneg (sq_nonneg a) hm.le)
    (pow_le_one₀ hp.le (sub_le_self _ hf))).trans (hh.trans ?_)
  exact add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hm hp)
    (mul_le_of_le_one_right hm.le (sub_le_self _ hf))) _

def squareError (H : Finset ℕ) (x u : ℕ) (K : ℝ) (i : ℕ) :=
  2*K*H.card*(charge H x 2 i * alive H x (i+1)) +
  K^2 * expectedStarts H x u * mesh H u * freq H i

theorem Segment.error_nn (s : Segment H x u y K) (i : ℕ) : 0 ≤ squareError H x u K i :=
  add_nonneg (mul_nonneg (by have := s.kp; positivity)
    (mul_nonneg (charge_nn _ _ _ _) (alive_nn _ _ _)))
    (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) s.initial.le)
      (mesh_nn _ _)) (freq_nn _ _))

theorem Segment.square_step (s : Segment H x u y K) (hi : i ∈ stages u y) :
    (1 - freq H i)^3 * squareCount H x i ≤
      squareCount H x (i+1) + squareError H x u K i := by
  have hm := mean_pos s.adm x i
  have hp : 0 < 1 - freq H i := factor_pos (prm_succ_prime i) s.adm
  have he : localMean H x (i+1) = localMean H x i * (1 - freq H i) := by
    rw [localMean,localMean,mul_assoc]
    exact congrArg _ (rho_prm_succ _ _)
  rw [squareCount,squareCount,he]
  by_cases hg : alive H x i ≤ (1+2*freq H i)*alive H x (i+1)
  · exact (square_good hm (alive_nn _ _ _) (alive_nn _ _ _) hp hg).trans
      (le_add_of_nonneg_right (s.error_nn _))
  refine (square_bad hm (alive_nn _ _ _) (freq_nn _ _) hp (alive_anti H x (Nat.le_succ i))
    (s.local_drop hi)).trans (add_le_add_left ?_ _)
  have hk := s.kp
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left (s.freq_le hi) hk.le)
    (s.drop_le hi) (deleted_nn _ _ _) (mul_nonneg hk.le (mesh_nn _ _))
  unfold deleted at ht
  change K * freq H i * _ ≤ K * mesh H u * _ at ht
  rw [squareError,charge,if_neg hg,s.frequency hi]
  rw [s.frequency hi] at ht
  simp only [div_eq_mul_inv,Nat.succ_eq_add_one] at ht ⊢
  linarith only [ht]

end
end TupleTransfer.Lower
