import ChenTheorem.Lemma9.BombieriVinogradov.FinalEstimate
import ChenTheorem.Lemma9.BombieriVinogradov.PrimeWeights

/-!
# Uniform theta estimates at small moduli

Use the nonnegative summand for the requested modulus, choosing residue
one at every other modulus. The cutoff is independent of both q and a.
-/

open Filter Topology Finset Real Chen.BombieriVinogradov

namespace TupleTransfer.Explicit

private theorem level (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 * log n ≤ √(n:ℝ) / (log n)^B := by
  have ht := (isLittleO_log_rpow_rpow_atTop (B+1)
    (show (0:ℝ) < 1/2 by norm_num)).def (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,eventually_gt_atTop 1]
    with n hn hn'
  have hl := log_pos (by exact_mod_cast hn' : (1:ℝ) < n)
  simp only [Real.norm_eq_abs,
    ← Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg _),Real.rpow_add_one hl.ne'] at hn
  rw [le_div_iff₀ (by positivity)]
  linarith only [(le_abs_self _).trans hn]

theorem theta_uniform :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ 2 * log n →
      ∀ a : ℕ, a.Coprime q →
        |progressionTheta n q a - n / (q.totient:ℝ)| ≤ n / log n := by
  obtain ⟨B,C,_,_,h⟩ :=
    thetaStatement_of_statement bombieriVinogradov 2 (by norm_num)
  have hg := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [level B,h,hg.eventually_ge_atTop C,eventually_gt_atTop 1]
    with n hn hv hc hp
  intro q hq hu a ha
  let f := fun j : ℕ => if j = q then a else 1
  have hf (j : ℕ) (_ : j ∈ Icc 1 q) : (f j).Coprime j := by
    unfold f
    split
    · subst j; exact ha
    exact Nat.coprime_one_left _
  have hs := hv q (hu.trans hn) f hf
  have ht := (single_le_sum (f := fun j => |progressionTheta n j (f j) -
    (n:ℝ) / j.totient|) (fun _ _ => abs_nonneg _) (mem_Icc.mpr ⟨hq,le_rfl⟩)).trans hs
  rw [show f q = a by simp [f],Real.rpow_two] at ht
  have hl := log_pos (by exact_mod_cast hp : (1:ℝ) < n)
  refine ht.trans ?_
  change C ≤ log n at hc
  rw [div_le_div_iff₀ (by positivity) hl]
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ (n:ℝ)*log n by positivity)]

end TupleTransfer.Explicit
