import BitstringSieve.Border

/-!
# The constant of the Hardy–Littlewood conjecture exists

Equation (9) of the paper finds the twin prime constant as the limit of
`(1/2) · G_{p_n,1}² / G_{p_n,2}`.  For a pattern `H` with `k` offsets the same construction is
the limit of the ratio of densities

  `ρ_H(z) / ρ_1(z)^k = G_{z,1}^k / G_{z,k} = ∏_{p ≤ z} (1 - ν_p(H)/p) / (1 - 1/p)^k`.

This file proves that this limit exists for every pattern, and that it is positive for every
admissible pattern.  The limit is the *singular series* of Hardy and Littlewood.

* `singularPartial H z`: the ratio `ρ_H(z) / ρ_1(z)^k`.
* `tuple_factor_bounds`: for a prime `p > k²` that is larger than all offsets, the factor
  `(1 - k/p) / (1 - 1/p)^k` is between `1 - k²/p²` and `1`.
* `singularPartial_tendsto`: the ratio converges; `singularSeries H` is its limit.
* `singularSeries_pos`: the limit is positive for an admissible pattern.
* `singularSeries_single`, `singularSeries_twin`: the limit is `1` for single primes and
  `2 · C₂` for twin primes.

Everything in this file is proved.
-/

open scoped BigOperators Topology
open Filter

namespace BitstringSieve

/-- The paper's `G_{z,1}^k / G_{z,k}`: the density of candidate tuples with pattern `H`,
relative to the `k`-th power of the density of candidate primes. -/
noncomputable def singularPartial (H : Finset ℕ) (z : ℕ) : ℝ :=
  rho H z / rho {0} z ^ H.card

theorem single_admissible : Admissible {0} := by
  intro p hp
  rw [nu_singleton]
  exact hp.one_lt

theorem singularPartial_nonneg (H : Finset ℕ) (z : ℕ) : 0 ≤ singularPartial H z :=
  div_nonneg (rho_nonneg H z) (pow_nonneg (rho_nonneg {0} z) _)

theorem singularPartial_pos {H : Finset ℕ} (hadm : Admissible H) (z : ℕ) :
    0 < singularPartial H z :=
  div_pos (rho_pos hadm z) (pow_pos (rho_pos single_admissible z) _)

/-! ### One step of the product -/

theorem rho_succ_of_prime (H : Finset ℕ) {z : ℕ} (hp : (z + 1).Prime) :
    rho H (z + 1) = rho H z * (1 - (nu H (z + 1) : ℝ) / ((z + 1 : ℕ) : ℝ)) := by
  rw [rho_eq_prod, rho_eq_prod, Finset.range_add_one (n := z + 1), Finset.filter_insert, if_pos hp,
    Finset.prod_insert (by simp), mul_comm]

theorem rho_succ_of_not_prime (H : Finset ℕ) {z : ℕ} (hp : ¬(z + 1).Prime) :
    rho H (z + 1) = rho H z := by
  rw [rho_eq_prod, rho_eq_prod, Finset.range_add_one (n := z + 1), Finset.filter_insert, if_neg hp]

theorem singularPartial_succ_of_prime (H : Finset ℕ) {z : ℕ} (hp : (z + 1).Prime) :
    singularPartial H (z + 1) =
      singularPartial H z *
        ((1 - (nu H (z + 1) : ℝ) / ((z + 1 : ℕ) : ℝ)) /
          (1 - 1 / ((z + 1 : ℕ) : ℝ)) ^ H.card) := by
  rw [singularPartial, singularPartial, rho_succ_of_prime H hp, rho_succ_of_prime {0} hp,
    nu_singleton, Nat.cast_one, mul_pow, mul_div_mul_comm]

theorem singularPartial_succ_of_not_prime (H : Finset ℕ) {z : ℕ} (hp : ¬(z + 1).Prime) :
    singularPartial H (z + 1) = singularPartial H z := by
  rw [singularPartial, singularPartial, rho_succ_of_not_prime H hp,
    rho_succ_of_not_prime {0} hp]

/-- **The factor of a large prime.**  For `p > k²` the factor `(1 - k/p) / (1 - 1/p)^k` of
the product lies between `1 - k²/p²` and `1` (Bernoulli's inequality, twice). -/
theorem tuple_factor_bounds (k : ℕ) {p : ℝ} (hp1 : 1 < p) (hkp : (k : ℝ) ^ 2 < p) :
    1 - (k : ℝ) ^ 2 / p ^ 2 ≤ (1 - (k : ℝ) / p) / (1 - 1 / p) ^ k ∧
      (1 - (k : ℝ) / p) / (1 - 1 / p) ^ k ≤ 1 := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / p := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one hp0]; exact hp1
  have e1 : (k : ℝ) / p = k * x := by rw [hx, mul_one_div]
  have e2 : (k : ℝ) ^ 2 / p ^ 2 = (k * x) ^ 2 := by rw [hx, mul_one_div, div_pow]
  have ht0 : 0 ≤ (k : ℝ) * x := mul_nonneg hk0 hx0.le
  have ht1 : (k : ℝ) * x < 1 := by rw [← e1, div_lt_one hp0]; linarith
  rw [e1, e2, ← hx]
  have ha : 0 < (1 - x) ^ k := pow_pos (by linarith) k
  have bern1 : 1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x by linarith) k
    have e : (1 : ℝ) + -x = 1 - x := by ring
    have e' : (1 : ℝ) + (k : ℝ) * -x = 1 - k * x := by ring
    rw [e, e'] at h
    exact h
  have bern2 : 1 + (k : ℝ) * x ≤ (1 + x) ^ k := one_add_mul_le_pow (by linarith) k
  have hab : (1 + x) ^ k * (1 - x) ^ k ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀
    · exact mul_nonneg (by linarith) (by linarith)
    · nlinarith [sq_nonneg x]
  constructor
  · rw [le_div_iff₀ ha]
    calc (1 - ((k : ℝ) * x) ^ 2) * (1 - x) ^ k
        = (1 - (k : ℝ) * x) * ((1 + (k : ℝ) * x) * (1 - x) ^ k) := by ring
      _ ≤ (1 - (k : ℝ) * x) * ((1 + x) ^ k * (1 - x) ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bern2 ha.le) (by linarith)
      _ ≤ (1 - (k : ℝ) * x) * 1 := mul_le_mul_of_nonneg_left hab (by linarith)
      _ = 1 - (k : ℝ) * x := mul_one _
  · rw [div_le_one ha]
    exact bern1

/-- From this number on, every prime is larger than all offsets of the pattern and larger
than `k²`. -/
def cutoff (H : Finset ℕ) : ℕ := width H + H.card ^ 2 + 1

/-- Beyond the cutoff the ratio does not increase, and one step decreases it by at most the
factor `1 - k²/(z+1)²`. -/
theorem singularPartial_step (H : Finset ℕ) {z : ℕ} (hz : cutoff H ≤ z) :
    singularPartial H z * (1 - (H.card : ℝ) ^ 2 * (1 / ((z + 1 : ℕ) : ℝ)) ^ 2) ≤
        singularPartial H (z + 1) ∧
      singularPartial H (z + 1) ≤ singularPartial H z := by
  have hnn := singularPartial_nonneg H z
  have he : (H.card : ℝ) ^ 2 * (1 / ((z + 1 : ℕ) : ℝ)) ^ 2 =
      (H.card : ℝ) ^ 2 / ((z + 1 : ℕ) : ℝ) ^ 2 := by rw [one_div_pow, mul_one_div]
  by_cases hp : (z + 1).Prime
  · have hnu : nu H (z + 1) = H.card :=
      nu_eq_card_of_offsets_lt H (z + 1) (fun h hh => by
        have := le_width hh
        unfold cutoff at hz
        omega)
    have hw1 : (1 : ℝ) < ((z + 1 : ℕ) : ℝ) := by exact_mod_cast hp.one_lt
    have hw2 : (H.card : ℝ) ^ 2 < ((z + 1 : ℕ) : ℝ) := by
      have : H.card ^ 2 < z + 1 := by unfold cutoff at hz; omega
      exact_mod_cast this
    obtain ⟨hlo, hhi⟩ := tuple_factor_bounds H.card hw1 hw2
    rw [singularPartial_succ_of_prime H hp, hnu, he]
    exact ⟨mul_le_mul_of_nonneg_left hlo hnn, mul_le_of_le_one_right hnn hhi⟩
  · rw [singularPartial_succ_of_not_prime H hp]
    refine ⟨mul_le_of_le_one_right hnn ?_, le_refl _⟩
    have : (0 : ℝ) ≤ (H.card : ℝ) ^ 2 * (1 / ((z + 1 : ℕ) : ℝ)) ^ 2 := by positivity
    linarith

/-! ### The lower bound -/

/-- The telescoping inequality behind `∏ (1 - K/m²) ≥ 1 - K/m₀`: with `u = 1/z` and
`v = 1/(z+1)`. -/
theorem telescope_step {K u0 u v : ℝ} (hK : 0 ≤ K) (hv : 0 ≤ v) (hvu : v ≤ u) (hu0 : u ≤ u0)
    (huv : u - v = u * v) :
    1 - K * u0 + K * v ≤ (1 - K * u0 + K * u) * (1 - K * v ^ 2) := by
  have hA : 1 - K * u0 + K * u ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hu0 hK]
  have h1 : (1 - K * u0 + K * u) * v ≤ u := by nlinarith [mul_le_mul_of_nonneg_right hA hv]
  have h2 : K * (u - v) = K * (u * v) := by rw [huv]
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hK hv), h2]

theorem cutoff_pos (H : Finset ℕ) : (0 : ℝ) < (cutoff H : ℝ) := by
  have : 0 < cutoff H := by unfold cutoff; omega
  exact_mod_cast this

/-- Beyond the cutoff `m₀` the ratio stays above `(1 - k²/m₀ + k²/z)` times its value at the
cutoff. -/
theorem singularPartial_lower (H : Finset ℕ) :
    ∀ z, cutoff H ≤ z →
      singularPartial H (cutoff H) *
          (1 - (H.card : ℝ) ^ 2 * (1 / (cutoff H : ℝ)) + (H.card : ℝ) ^ 2 * (1 / (z : ℝ))) ≤
        singularPartial H z := by
  intro z hz
  induction z, hz using Nat.le_induction with
  | base => rw [sub_add_cancel, mul_one]
  | succ z hz ih =>
    have hc0 := singularPartial_nonneg H (cutoff H)
    have hK : (0 : ℝ) ≤ (H.card : ℝ) ^ 2 := by positivity
    have hcpos := cutoff_pos H
    have hzpos : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le hcpos (by exact_mod_cast hz)
    have hz0 : (z : ℝ) ≠ 0 := hzpos.ne'
    have hz1 : (z : ℝ) + 1 ≠ 0 := by positivity
    have hw : ((z + 1 : ℕ) : ℝ) = (z : ℝ) + 1 := Nat.cast_succ z
    have hv : (0 : ℝ) ≤ 1 / ((z + 1 : ℕ) : ℝ) := by positivity
    have hvu : 1 / ((z + 1 : ℕ) : ℝ) ≤ 1 / (z : ℝ) := by
      rw [hw]
      exact one_div_le_one_div_of_le hzpos (by linarith)
    have hu0 : 1 / (z : ℝ) ≤ 1 / (cutoff H : ℝ) :=
      one_div_le_one_div_of_le hcpos (by exact_mod_cast hz)
    have huv : 1 / (z : ℝ) - 1 / ((z + 1 : ℕ) : ℝ) =
        1 / (z : ℝ) * (1 / ((z + 1 : ℕ) : ℝ)) := by
      rw [hw, div_sub_div _ _ hz0 hz1, div_mul_div_comm]
      ring
    have hKw : (H.card : ℝ) ^ 2 * (1 / ((z + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 := by
      have hKle : (H.card : ℝ) ^ 2 ≤ ((z + 1 : ℕ) : ℝ) := by
        have : H.card ^ 2 ≤ z + 1 := by unfold cutoff at hz; omega
        exact_mod_cast this
      have hw1 : (1 : ℝ) ≤ ((z + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le z)
      rw [one_div_pow, mul_one_div, div_le_one (by positivity)]
      nlinarith
    obtain ⟨hstep, _⟩ := singularPartial_step H hz
    calc singularPartial H (cutoff H) *
          (1 - (H.card : ℝ) ^ 2 * (1 / (cutoff H : ℝ)) +
            (H.card : ℝ) ^ 2 * (1 / ((z + 1 : ℕ) : ℝ)))
        ≤ singularPartial H (cutoff H) *
            ((1 - (H.card : ℝ) ^ 2 * (1 / (cutoff H : ℝ)) + (H.card : ℝ) ^ 2 * (1 / (z : ℝ))) *
              (1 - (H.card : ℝ) ^ 2 * (1 / ((z + 1 : ℕ) : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (telescope_step hK hv hvu hu0 huv) hc0
      _ = singularPartial H (cutoff H) *
            (1 - (H.card : ℝ) ^ 2 * (1 / (cutoff H : ℝ)) + (H.card : ℝ) ^ 2 * (1 / (z : ℝ))) *
              (1 - (H.card : ℝ) ^ 2 * (1 / ((z + 1 : ℕ) : ℝ)) ^ 2) := by ring
      _ ≤ singularPartial H z * (1 - (H.card : ℝ) ^ 2 * (1 / ((z + 1 : ℕ) : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ ≤ singularPartial H (z + 1) := hstep

theorem singularPartial_bound (H : Finset ℕ) (n : ℕ) :
    singularPartial H (cutoff H) * (1 - (H.card : ℝ) ^ 2 * (1 / (cutoff H : ℝ))) ≤
      singularPartial H (cutoff H + n) := by
  have h := singularPartial_lower H (cutoff H + n) (Nat.le_add_right _ n)
  have hc0 := singularPartial_nonneg H (cutoff H)
  have hpos : (0 : ℝ) ≤ (H.card : ℝ) ^ 2 * (1 / ((cutoff H + n : ℕ) : ℝ)) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc0) h
  linarith

/-! ### The limit -/

theorem singularPartial_antitone (H : Finset ℕ) :
    Antitone fun n : ℕ => singularPartial H (cutoff H + n) :=
  antitone_nat_of_succ_le fun n => (singularPartial_step H (Nat.le_add_right _ n)).2

/-- **The singular series** of the pattern `H`: the limit of `ρ_H / ρ_1^k`.  For twin primes
it is `2 · C₂`. -/
noncomputable def singularSeries (H : Finset ℕ) : ℝ :=
  ⨅ n : ℕ, singularPartial H (cutoff H + n)

/-- **The constant exists**: `ρ_H(z) / ρ_1(z)^k` converges, for every pattern `H`. -/
theorem singularPartial_tendsto (H : Finset ℕ) :
    Tendsto (singularPartial H) atTop (𝓝 (singularSeries H)) := by
  have h : Tendsto (fun n : ℕ => singularPartial H (cutoff H + n)) atTop
      (𝓝 (singularSeries H)) :=
    tendsto_atTop_ciInf (singularPartial_antitone H)
      ⟨_, by rintro _ ⟨n, rfl⟩; exact singularPartial_bound H n⟩
  refine (tendsto_add_atTop_iff_nat (cutoff H)).mp (h.congr fun n => ?_)
  rw [Nat.add_comm]

/-- **The constant is positive** for every admissible pattern. -/
theorem singularSeries_pos {H : Finset ℕ} (hadm : Admissible H) : 0 < singularSeries H := by
  have hc0 := singularPartial_pos hadm (cutoff H)
  have hlt : (H.card : ℝ) ^ 2 * (1 / (cutoff H : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one (cutoff_pos H)]
    have : H.card ^ 2 < cutoff H := by unfold cutoff; omega
    exact_mod_cast this
  exact lt_of_lt_of_le (mul_pos hc0 (by linarith)) (le_ciInf (singularPartial_bound H))

/-! ### Two values -/

/-- For single primes the constant is `1`. -/
theorem singularSeries_single : singularSeries {0} = 1 := by
  refine tendsto_nhds_unique (singularPartial_tendsto {0})
    ((tendsto_const_nhds (x := (1 : ℝ))).congr fun z => ?_)
  rw [singularPartial, Finset.card_singleton, pow_one,
    div_self (rho_pos single_admissible z).ne']

/-- For twin primes the ratio converges to `2 · C₂` (equation (9) again). -/
theorem twin_singular_series :
    Tendsto (singularPartial {0, 2}) atTop (𝓝 (2 * twinConstant)) := by
  refine (twinPartial_tendsto.const_mul 2).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with z hz
  have h := twin_constant_partial hz
  rw [G_eq_inv_rho, G_eq_inv_rho, one_div_one_div] at h
  have hcard : ({0, 2} : Finset ℕ).card = 2 := by decide
  rw [singularPartial, hcard, ← h]
  ring

/-- For twin primes the constant is `2 · C₂`. -/
theorem singularSeries_twin : singularSeries {0, 2} = 2 * twinConstant :=
  tendsto_nhds_unique (singularPartial_tendsto {0, 2}) twin_singular_series

end BitstringSieve
