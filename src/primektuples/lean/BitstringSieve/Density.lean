import BitstringSieve.Counting

/-!
# Section 5: density of candidate prime k-tuples and the twin prime constant

* `rho H z` is the paper's `ρ_{p_n,k}`: the density of candidate tuples with pattern `H`
  in the bitstring of the primorial `z#`.  `G H z = 1 / rho H z` is the average distance.
* `rho_eq_prod`: equation (6), `ρ = ∏_{p ≤ z} (1 - ν_p(H)/p)`.
* `rho_tendsto_zero`: the density tends to zero (uses the divergence of `∑ 1/p`).
* `rho_pos`: but it is never zero for an admissible pattern.
* `hasSum_lpfDensity`: equation (8), the densities of "least prime factor is `p_n`" sum to 1.
* `twin_constant_partial`: equation (9) as an exact identity for every `n`;
  `twinPartial_tendsto` and `twinConstant_pos`: the limit `C₂` exists and is positive.

Everything in this file is proved.
-/

open scoped BigOperators Topology
open Filter

namespace BitstringSieve

/-- The paper's `ρ_{p_n,k}`: density of candidate tuples in one period of length `z#`. -/
noncomputable def rho (H : Finset ℕ) (z : ℕ) : ℝ :=
  (candidateCount (primorial z) H : ℝ) / (primorial z : ℝ)

/-- The paper's `G_{p_n,k}`: average distance between candidate tuples (equation (5)). -/
noncomputable def G (H : Finset ℕ) (z : ℕ) : ℝ :=
  (primorial z : ℝ) / (candidateCount (primorial z) H : ℝ)

theorem G_eq_inv_rho (H : Finset ℕ) (z : ℕ) : G H z = 1 / rho H z := by
  rw [G, rho, one_div_div]

/-- **Equation (6)** (corrected: `ν_p(H)` in place of `k`). -/
theorem rho_eq_prod (H : Finset ℕ) (z : ℕ) :
    rho H z = ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, (1 - (nu H p : ℝ) / p) := by
  unfold rho
  rw [candidateCount_primorial]
  unfold primorial
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp'.pos
  rw [Nat.cast_sub (nu_le hp'.pos H)]
  field_simp

theorem factor_nonneg {p : ℕ} (hp : 0 < p) (H : Finset ℕ) : 0 ≤ 1 - (nu H p : ℝ) / p := by
  have h1 : (nu H p : ℝ) ≤ p := by exact_mod_cast nu_le hp H
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp
  rw [sub_nonneg, div_le_one hpos]
  exact h1

theorem factor_pos {p : ℕ} (hp : p.Prime) {H : Finset ℕ} (hadm : Admissible H) :
    0 < 1 - (nu H p : ℝ) / p := by
  have h1 : (nu H p : ℝ) < p := by exact_mod_cast hadm p hp
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [sub_pos, div_lt_one hpos]
  exact h1

theorem rho_nonneg (H : Finset ℕ) (z : ℕ) : 0 ≤ rho H z := by
  rw [rho_eq_prod]
  exact Finset.prod_nonneg fun p hp => factor_nonneg (Finset.mem_filter.mp hp).2.pos H

/-- "`ρ_{p_n,k}` is never actually zero" (for an admissible pattern). -/
theorem rho_pos {H : Finset ℕ} (hadm : Admissible H) (z : ℕ) : 0 < rho H z := by
  rw [rho_eq_prod]
  exact Finset.prod_pos fun p hp => factor_pos (Finset.mem_filter.mp hp).2 hadm

/-- The partial sums of `∑ 1/p` over the primes tend to infinity (Euler; from Mathlib). -/
theorem tendsto_sum_inv_primes :
    Tendsto (fun z : ℕ => ∑ p ∈ (Finset.range (z + 1)).filter Nat.Prime, (1 / (p : ℝ)))
      atTop atTop := by
  have h := not_summable_one_div_on_primes
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg] at h
  · have h2 := h.comp (tendsto_add_atTop_nat 1)
    refine h2.congr ?_
    intro z
    simp only [Function.comp]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    simp [Set.indicator_apply]
  · intro n
    exact Set.indicator_nonneg (fun _ _ => by positivity) _

/-- The density of candidate primes tends to zero: `∏_{p ≤ z} (1 - 1/p) → 0`. -/
theorem rho_single_tendsto_zero : Tendsto (fun z => rho {0} z) atTop (𝓝 0) := by
  have hbound : ∀ z, rho {0} z ≤
      Real.exp (-(∑ p ∈ (Finset.range (z + 1)).filter Nat.Prime, (1 / (p : ℝ)))) := by
    intro z
    rw [rho_eq_prod, ← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      exact factor_nonneg (Finset.mem_filter.mp hp).2.pos _
    · intro p _
      rw [nu_singleton]
      have := Real.add_one_le_exp (-(1 / (p : ℝ)))
      simp only [Nat.cast_one]
      linarith
  have hexp : Tendsto (fun z : ℕ =>
      Real.exp (-(∑ p ∈ (Finset.range (z + 1)).filter Nat.Prime, (1 / (p : ℝ)))))
      atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_sum_inv_primes
  exact squeeze_zero (rho_nonneg {0}) hbound hexp

theorem rho_le_rho_single {H : Finset ℕ} (hH : H.Nonempty) (z : ℕ) : rho H z ≤ rho {0} z := by
  rw [rho_eq_prod, rho_eq_prod]
  apply Finset.prod_le_prod
  · intro p hp
    exact factor_nonneg (Finset.mem_filter.mp hp).2.pos H
  · intro p hp
    have hpos : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    rw [nu_singleton]
    have h1 : (1 : ℝ) ≤ nu H p := by exact_mod_cast nu_pos hH p
    have h2 : (1 : ℝ) / p ≤ (nu H p : ℝ) / p := div_le_div_of_nonneg_right h1 hpos.le
    push_cast
    linarith

/-- **"The density of candidate prime k-tuples tends to zero as `n` goes to infinity."** -/
theorem rho_tendsto_zero {H : Finset ℕ} (hH : H.Nonempty) :
    Tendsto (fun z => rho H z) atTop (𝓝 0) :=
  squeeze_zero (rho_nonneg H) (rho_le_rho_single hH) rho_single_tendsto_zero

/-! ### Equations (7) and (8): least prime factors -/

/-- The paper's `ρ_{lpf,p_{n+1}} = φ(p_n#) / p_{n+1}#`: the density of the positive integers
whose least prime factor is `p_{n+1}`. -/
noncomputable def lpfDensity (n : ℕ) : ℝ :=
  (Nat.totient (primorial (prm n)) : ℝ) / (primorial (prm (n + 1)) : ℝ)

theorem rho_single_eq (z : ℕ) :
    rho {0} z = (Nat.totient (primorial z) : ℝ) / (primorial z : ℝ) := by
  rw [rho, single_count_totient]

theorem lpfDensity_eq (n : ℕ) :
    lpfDensity n = rho {0} (prm n) - rho {0} (prm (n + 1)) := by
  rw [rho_single_eq, rho_single_eq, lpfDensity, primorial_prm_succ,
    Nat.totient_mul (coprime_prm_succ_primorial n).symm,
    Nat.totient_prime (prm_succ_prime n)]
  have hL : (0 : ℝ) < primorial (prm n) := by exact_mod_cast primorial_pos _
  have hq : (0 : ℝ) < prm (n + 1) := by exact_mod_cast prm_pos _
  have h1 : 1 ≤ prm (n + 1) := prm_pos _
  push_cast [Nat.cast_sub h1]
  field_simp
  ring

/-- **Equation (8)**: every positive integer has exactly one least prime factor, so the
densities `ρ_{lpf,p_n}` sum to `1`. -/
theorem hasSum_lpfDensity : HasSum lpfDensity 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by unfold lpfDensity; positivity)]
  have hsum : ∀ N, ∑ i ∈ Finset.range N, lpfDensity i = 1 - rho {0} (prm N) := by
    intro N
    simp_rw [lpfDensity_eq]
    rw [Finset.sum_range_sub' (fun i => rho {0} (prm i))]
    congr 1
    rw [rho_single_eq, primorial_prm_zero]
    simp
  simp_rw [hsum]
  have h := rho_single_tendsto_zero.comp prm_strictMono.tendsto_atTop
  have h2 : Tendsto (fun N => 1 - rho {0} (prm N)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h
  simpa using h2

/-! ### Equation (9): the twin prime constant -/

/-- The odd primes `≤ z`. -/
def oddPrimes (z : ℕ) : Finset ℕ := (Finset.range (z + 1)).filter fun p => p.Prime ∧ 2 < p

theorem prod_primes_split_two (f : ℕ → ℝ) {z : ℕ} (hz : 2 ≤ z) :
    ∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, f p = f 2 * ∏ p ∈ oddPrimes z, f p := by
  have hset : (Finset.range (z + 1)).filter Nat.Prime = insert 2 (oddPrimes z) := by
    ext r
    simp only [oddPrimes, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hr, hrp⟩
      by_cases h2 : r = 2
      · exact Or.inl h2
      · exact Or.inr ⟨hr, hrp, by have := hrp.two_le; omega⟩
    · rintro (rfl | ⟨hr, hrp, _⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨hr, hrp⟩
  have hnot : 2 ∉ oddPrimes z := by simp [oddPrimes]
  rw [hset, Finset.prod_insert hnot]

/-- The partial products `∏_{3 ≤ p ≤ z} (1 - 1/(p-1)²)` of the twin prime constant. -/
noncomputable def twinPartial (z : ℕ) : ℝ :=
  ∏ p ∈ oddPrimes z, (1 - 1 / ((p : ℝ) - 1) ^ 2)

/-- **Equation (9) for every finite `n`**:
`(1/2) · G_{p_n,1}² / G_{p_n,2} = ∏_{3 ≤ p ≤ p_n} (1 - 1/(p-1)²)`. -/
theorem twin_constant_partial {z : ℕ} (hz : 2 ≤ z) :
    (1 / 2) * G {0} z ^ 2 * (1 / G {0, 2} z) = twinPartial z := by
  rw [G_eq_inv_rho, G_eq_inv_rho, one_div_one_div, rho_eq_prod, rho_eq_prod,
    prod_primes_split_two _ hz, prod_primes_split_two _ hz]
  have h1 : nu {0} 2 = 1 := nu_singleton 0 2
  have h2 : nu {0, 2} 2 = 1 := by decide
  have hA : ∀ p ∈ oddPrimes z, (1 - (nu {0} p : ℝ) / p) = ((p : ℝ) - 1) / p := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp'.1.pos
    rw [nu_singleton, Nat.cast_one]
    field_simp
  have hB : ∀ p ∈ oddPrimes z, (1 - (nu {0, 2} p : ℝ) / p) = ((p : ℝ) - 2) / p := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp'.1.pos
    have hnu : nu {0, 2} p = 2 := by
      rw [nu_eq_card_of_offsets_lt]
      · decide
      · intro h hh
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        omega
    rw [hnu, Nat.cast_ofNat]
    field_simp
  rw [h1, h2, Finset.prod_congr rfl hA, Finset.prod_congr rfl hB]
  have hA0 : ∏ p ∈ oddPrimes z, ((p : ℝ) - 1) / p ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp'.2
    have : (0 : ℝ) < ((p : ℝ) - 1) / p := by apply div_pos <;> linarith
    exact this.ne'
  have hT : twinPartial z =
      (∏ p ∈ oddPrimes z, ((p : ℝ) - 2) / p) / (∏ p ∈ oddPrimes z, ((p : ℝ) - 1) / p) ^ 2 := by
    unfold twinPartial
    rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp'.2
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hT]
  push_cast
  field_simp
  ring

theorem twinPartial_succ (z : ℕ) (hz : 2 ≤ z) :
    twinPartial (z + 1) =
      twinPartial z * (if (z + 1).Prime then 1 - 1 / (z : ℝ) ^ 2 else 1) := by
  unfold twinPartial
  by_cases hp : (z + 1).Prime
  · have hset : oddPrimes (z + 1) = insert (z + 1) (oddPrimes z) := by
      ext r
      simp only [oddPrimes, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hr, hrp⟩
        by_cases h : r = z + 1
        · exact Or.inl h
        · exact Or.inr ⟨by omega, hrp⟩
      · rintro (rfl | ⟨hr, hrp⟩)
        · exact ⟨by omega, hp, by omega⟩
        · exact ⟨by omega, hrp⟩
    have hnot : z + 1 ∉ oddPrimes z := by simp [oddPrimes]
    rw [hset, Finset.prod_insert hnot, if_pos hp, mul_comm]
    congr 2
    push_cast
    ring
  · have hset : oddPrimes (z + 1) = oddPrimes z := by
      ext r
      simp only [oddPrimes, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hr, hrp⟩
        have : r ≠ z + 1 := fun h => hp (h ▸ hrp.1)
        exact ⟨by omega, hrp⟩
      · rintro ⟨hr, hrp⟩
        exact ⟨by omega, hrp⟩
    rw [hset, if_neg hp, mul_one]

theorem twinPartial_of_le_two {z : ℕ} (hz : z ≤ 2) : twinPartial z = 1 := by
  unfold twinPartial
  apply Finset.prod_eq_one
  intro p hp
  simp only [oddPrimes, Finset.mem_filter, Finset.mem_range] at hp
  omega

/-- The partial products stay above `1/2`: `∏_{3 ≤ p ≤ z} (1 - 1/(p-1)²) ≥ z / (2(z-1))`. -/
theorem twinPartial_lower (z : ℕ) (hz : 2 ≤ z) :
    (z : ℝ) / (2 * ((z : ℝ) - 1)) ≤ twinPartial z := by
  induction z, hz using Nat.le_induction with
  | base => rw [twinPartial_of_le_two le_rfl]; norm_num
  | succ z hz ih =>
    have hz' : (2 : ℝ) ≤ z := by exact_mod_cast hz
    have hfac : (1 : ℝ) - 1 / (z : ℝ) ^ 2 ≤ (if (z + 1).Prime then 1 - 1 / (z : ℝ) ^ 2 else 1) := by
      split_ifs
      · exact le_rfl
      · have : (0 : ℝ) ≤ 1 / (z : ℝ) ^ 2 := by positivity
        linarith
    have hfac0 : (0 : ℝ) ≤ 1 - 1 / (z : ℝ) ^ 2 := by
      have : 1 / (z : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      linarith
    have hlow0 : (0 : ℝ) ≤ (z : ℝ) / (2 * ((z : ℝ) - 1)) := by
      apply div_nonneg <;> linarith
    rw [twinPartial_succ z hz]
    calc ((z + 1 : ℕ) : ℝ) / (2 * (((z + 1 : ℕ) : ℝ) - 1))
        = (z : ℝ) / (2 * ((z : ℝ) - 1)) * (1 - 1 / (z : ℝ) ^ 2) := by
          have h0 : (z : ℝ) ≠ 0 := by linarith
          have h1 : (z : ℝ) - 1 ≠ 0 := by linarith
          push_cast
          rw [add_sub_cancel_right]
          field_simp
          ring
      _ ≤ twinPartial z * (1 - 1 / (z : ℝ) ^ 2) := mul_le_mul_of_nonneg_right ih hfac0
      _ ≤ twinPartial z * (if (z + 1).Prime then 1 - 1 / (z : ℝ) ^ 2 else 1) :=
          mul_le_mul_of_nonneg_left hfac (hlow0.trans ih)

theorem half_le_twinPartial (z : ℕ) : (1 : ℝ) / 2 ≤ twinPartial z := by
  by_cases hz : 2 ≤ z
  · refine le_trans ?_ (twinPartial_lower z hz)
    have hz' : (2 : ℝ) ≤ z := by exact_mod_cast hz
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  · rw [twinPartial_of_le_two (by omega)]
    norm_num

theorem twinPartial_antitone : Antitone twinPartial := by
  apply antitone_nat_of_succ_le
  intro z
  by_cases hz : 2 ≤ z
  · rw [twinPartial_succ z hz]
    have hpos : 0 ≤ twinPartial z := le_trans (by norm_num) (half_le_twinPartial z)
    have hz' : (2 : ℝ) ≤ z := by exact_mod_cast hz
    have hle : (if (z + 1).Prime then 1 - 1 / (z : ℝ) ^ 2 else 1) ≤ 1 := by
      split_ifs
      · have : (0 : ℝ) ≤ 1 / (z : ℝ) ^ 2 := by positivity
        linarith
      · exact le_rfl
    exact mul_le_of_le_one_right hpos hle
  · rw [twinPartial_of_le_two (by omega : z + 1 ≤ 2), twinPartial_of_le_two (by omega : z ≤ 2)]

/-- The Hardy-Littlewood twin prime constant `C₂ = ∏_{p ≥ 3} (1 - 1/(p-1)²)`, as the limit
(infimum) of its partial products. -/
noncomputable def twinConstant : ℝ := ⨅ z, twinPartial z

theorem twinPartial_bddBelow : BddBelow (Set.range twinPartial) :=
  ⟨1 / 2, by rintro _ ⟨z, rfl⟩; exact half_le_twinPartial z⟩

/-- **Equation (9)**: the limit defining `C₂` exists. -/
theorem twinPartial_tendsto : Tendsto twinPartial atTop (𝓝 twinConstant) :=
  tendsto_atTop_ciInf twinPartial_antitone twinPartial_bddBelow

/-- `C₂ ≥ 1/2`; in particular the twin prime constant is positive. -/
theorem twinConstant_pos : 0 < twinConstant :=
  lt_of_lt_of_le (by norm_num) (le_ciInf half_le_twinPartial)

/-- **Equation (9)**: `C₂ = lim (1/2) · G_{p_n,1}² / G_{p_n,2}`. -/
theorem twin_constant_limit :
    Tendsto (fun z => (1 / 2) * G {0} z ^ 2 * (1 / G {0, 2} z)) atTop (𝓝 twinConstant) := by
  refine twinPartial_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with z hz
  exact (twin_constant_partial hz).symm

end BitstringSieve
