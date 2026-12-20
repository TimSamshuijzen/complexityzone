import MeanSquare.RootBound

/-! Replace the long-interval analytic input for the Lean 4.33 build.
The formula for progressionTheta agrees definitionally with PrimeWeights. -/

namespace Chen.BombieriVinogradov

noncomputable def progressionTheta (x q a : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x,
    if n.Prime ∧ n ≡ a [MOD q] then Real.log n else 0

theorem progressionTheta_nonneg (x q a : ℕ) : 0 ≤ progressionTheta x q a := by
  refine Finset.sum_nonneg fun n _ => ?_
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.1.one_le)
  exact le_rfl

end Chen.BombieriVinogradov

open Chen.BombieriVinogradov Finset Filter Real

namespace TupleTransfer.MeanSquare

theorem root_prefix (hroot : RootBound) (u v : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (2 * log n)^u →
      ∀ a : ℕ, a.Coprime q →
        |progressionTheta n q a - n / (q.totient:ℝ)| ≤ n / (2 * log n)^v := by
  obtain ⟨C,hC,hθ⟩ := hroot.theta
  have small (k : ℕ) (c : ℝ) (hc : 0 < c) :
      ∀ᶠ n : ℕ in atTop, c * (log n)^k ≤ √(n:ℝ) := by
    have ht := (isLittleO_log_rpow_rpow_atTop k
      (show (0:ℝ) < 1/2 by norm_num)).def (inv_pos.mpr hc)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually ht] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs,← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg _),Real.rpow_natCast] at hn
    exact (le_inv_mul_iff₀ hc).mp ((le_abs_self _).trans hn)
  filter_upwards [small (v+2) (C*2^v) (by positivity),small u (2^u) (by positivity),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1,
    eventually_ge_atTop 2] with n he hu hl hn
  intro q hq hqu a ha
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hg : 0 < log n := zero_lt_one.trans_le hl
  have hqn : q ≤ n := by
    rw [mul_pow] at hqu
    exact_mod_cast hqu.trans (hu.trans (Real.sqrt_le_self_iff.mpr (.inr h1)))
  refine (hθ n hl n q a hn le_rfl hq hqn ha).trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = √(n:ℝ) * (C*2^v * (log n)^(v+2)) := by rw [pow_add,mul_pow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (Nat.cast_nonneg _))

end TupleTransfer.MeanSquare
