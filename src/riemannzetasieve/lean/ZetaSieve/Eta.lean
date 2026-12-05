import ZetaSieve.Zeta

/-!
# Dirichlet eta

Paper: "By negating the signs of the even terms (when `n = 1`) we obtain Dirichlet eta
`η(s)`."  For `Re(s) > 1`:

  `η(s) = 1 + ∑_{m=0}^∞ (-1/(2 + 2·m)^s + ∑_{n=2}^∞ 1/p_n^s · S_{p_{n-1}}(0, m, s))`
  `     = 1 - ∑_{m=1}^∞ 1/(2·m)^s + ∑_{m=0}^∞ ∑_{n=2}^∞ 1/p_n^s · S_{p_{n-1}}(0, m, s)`
  `     = 1 - 1/2^s · ζ(s) + ∑_{m=0}^∞ ∑_{n=2}^∞ 1/p_n^s · S_{p_{n-1}}(0, m, s)`

(`dirichletEta_eq_sieve`, `dirichletEta_eq_sieve'`, `dirichletEta_eq_sieve''`; the inner
index is shifted by two in Lean).

The Dirichlet series of `η(s)` converges for `Re(s) > 0`, but the sieve form does not: for
real `s` with `0 < s ≤ 1` the inner sum for `m = 0` alone diverges, because it contains
`1/p^s` for every prime `p > 2` (`not_summable_eta_sieve_zero`).  So the sieve form holds for
`Re(s) > 1` only, as the revised paper says.
-/

namespace ZetaSieve

open Complex

/-- Dirichlet eta, as its Dirichlet series `∑_{k ≥ 1} (-1)^(k-1) / k^s`. -/
noncomputable def dirichletEta (s : ℂ) : ℂ := ∑' k : ℕ, (-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ) ^ s

/-- `1 / (2 · k)^s = 1/2^s · 1/k^s`. -/
theorem zetaTerm_two_mul (s : ℂ) (k : ℕ) :
    zetaTerm s (2 * k) = 1 / (2 : ℂ) ^ s * zetaTerm s k := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hx : ((2 * k : ℕ) : ℂ) = (((2 : ℝ) * k : ℝ) : ℂ) := by push_cast; ring
  rw [zetaTerm, zetaTerm, hx, ofReal_mul_cpow h2, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  ring

theorem hasSum_zetaTerm {s : ℂ} (hs : 1 < s.re) : HasSum (zetaTerm s) (riemannZeta s) := by
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  exact (Complex.summable_one_div_nat_cpow.mpr hs).hasSum

theorem hasSum_zetaTerm_succ {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ => zetaTerm s (k + 1)) (riemannZeta s) := by
  have := (hasSum_nat_add_iff' 1).mpr (hasSum_zetaTerm hs)
  rwa [Finset.sum_range_one, zetaTerm, Nat.cast_zero,
    Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs), div_zero, sub_zero] at this

/-- The even terms: `∑_{m=0}^∞ 1/(2 + 2·m)^s = 1/2^s · ζ(s)`. -/
theorem hasSum_even {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun m : ℕ => zetaTerm s (2 * m + 2)) (1 / (2 : ℂ) ^ s * riemannZeta s) := by
  convert (hasSum_zetaTerm_succ hs).mul_left (1 / (2 : ℂ) ^ s) using 2 with m
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, zetaTerm_two_mul]

/-- The odd terms: `∑_{j=0}^∞ 1/(2·j + 1)^s = ζ(s) - 1/2^s · ζ(s)`. -/
theorem hasSum_odd {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun j : ℕ => zetaTerm s (2 * j + 1)) (riemannZeta s - 1 / (2 : ℂ) ^ s * riemannZeta s) := by
  set f : ℕ → ℂ := fun k => zetaTerm s (k + 1) with hf
  have hfs : HasSum f (riemannZeta s) := hasSum_zetaTerm_succ hs
  have he : Summable fun j : ℕ => f (2 * j) :=
    hfs.summable.comp_injective (i := fun j : ℕ => 2 * j) (fun a b h => by simp only at h; omega)
  have ho : HasSum (fun j : ℕ => f (2 * j + 1)) (1 / (2 : ℂ) ^ s * riemannZeta s) :=
    hasSum_even hs
  have key := tsum_even_add_odd he ho.summable
  rw [hfs.tsum_eq, ho.tsum_eq] at key
  have h3 : ∑' j : ℕ, f (2 * j) = riemannZeta s - 1 / (2 : ℂ) ^ s * riemannZeta s :=
    eq_sub_of_add_eq key
  rw [← h3]
  exact he.hasSum

/-- `η(s) = ζ(s) - 2 · 1/2^s · ζ(s)` for `Re(s) > 1`, with the convergence of the series. -/
theorem hasSum_dirichletEta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ => (-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ) ^ s)
      (riemannZeta s - 1 / (2 : ℂ) ^ s * riemannZeta s - 1 / (2 : ℂ) ^ s * riemannZeta s) := by
  rw [sub_eq_add_neg _ (1 / (2 : ℂ) ^ s * riemannZeta s)]
  refine HasSum.even_add_odd ?_ ?_
  · convert hasSum_odd hs using 2 with j
    rw [pow_mul, neg_one_sq, one_pow, zetaTerm]
  · convert (hasSum_even hs).neg using 2 with j
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, zetaTerm,
      show 2 * j + 1 + 1 = 2 * j + 2 from rfl]
    ring

/-- The first term of the inner sum (`n = 1` in the paper) is the even number `2 + 2·m`. -/
theorem first_term (s : ℂ) (m : ℕ) :
    1 / (prm 1 : ℂ) ^ s * S 0 0 m s = zetaTerm s (2 * m + 2) := by
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, zetaTerm_two_mul, prm_one, S, zetaTerm]
  have h1 : (((1 + 0 + (m : ℝ)) : ℝ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by
    push_cast
    ring
  rw [h1, Nat.cast_ofNat]

/-- The sieve without its even part: for each `m` the sum over `n ≥ 2` converges, and the sum
over `m` is `ζ(s) - 1 - 1/2^s · ζ(s)`. -/
theorem odd_sieve_hasSum {s : ℂ} (hs : 1 < s.re) :
    (∀ m : ℕ, HasSum (fun n : ℕ => 1 / (prm (n + 2) : ℂ) ^ s * S (n + 1) 0 m s)
      (∑' n : ℕ, 1 / (prm (n + 1) : ℂ) ^ s * S n 0 m s - zetaTerm s (2 * m + 2))) ∧
    HasSum (fun m : ℕ => ∑' n : ℕ, 1 / (prm (n + 2) : ℂ) ^ s * S (n + 1) 0 m s)
      (riemannZeta s - 1 - 1 / (2 : ℂ) ^ s * riemannZeta s) := by
  obtain ⟨hin, hout⟩ := zeta_sieve_hasSum hs
  have hrow (m : ℕ) : HasSum (fun n : ℕ => 1 / (prm (n + 2) : ℂ) ^ s * S (n + 1) 0 m s)
      (∑' n : ℕ, 1 / (prm (n + 1) : ℂ) ^ s * S n 0 m s - zetaTerm s (2 * m + 2)) := by
    have := (hasSum_nat_add_iff' 1).mpr (hin m)
    simp only [Finset.sum_range_one, zero_add, first_term] at this
    exact this
  refine ⟨hrow, ?_⟩
  convert hout.sub (hasSum_even hs) using 2 with m
  exact (hrow m).tsum_eq

/-- **Dirichlet eta from the sieve**, first form of the paper: for `Re(s) > 1`,
`η(s) = 1 + ∑_{m=0}^∞ (-1/(2 + 2·m)^s + ∑_{n=2}^∞ 1/p_n^s · S_{p_{n-1}}(0, m, s))`. -/
theorem dirichletEta_eq_sieve {s : ℂ} (hs : 1 < s.re) :
    dirichletEta s = 1 + ∑' m : ℕ, (-(1 / ((2 + 2 * m : ℕ) : ℂ) ^ s)
      + ∑' n : ℕ, 1 / (prm (n + 2) : ℂ) ^ s * S (n + 1) 0 m s) := by
  obtain ⟨-, hB⟩ := odd_sieve_hasSum hs
  have h := ((hasSum_even hs).neg.add hB).tsum_eq
  rw [dirichletEta, (hasSum_dirichletEta hs).tsum_eq]
  have e : ∀ m : ℕ, -(1 / ((2 + 2 * m : ℕ) : ℂ) ^ s) = -zetaTerm s (2 * m + 2) := by
    intro m
    rw [zetaTerm, add_comm 2 (2 * m)]
  simp_rw [e]
  rw [h]
  ring

/-- **Dirichlet eta from the sieve**, second form of the paper: for `Re(s) > 1`,
`η(s) = 1 - ∑_{m=1}^∞ 1/(2·m)^s + ∑_{m=0}^∞ ∑_{n=2}^∞ 1/p_n^s · S_{p_{n-1}}(0, m, s)`. -/
theorem dirichletEta_eq_sieve' {s : ℂ} (hs : 1 < s.re) :
    dirichletEta s = 1 - ∑' m : ℕ, 1 / ((2 * (m + 1) : ℕ) : ℂ) ^ s
      + ∑' m : ℕ, ∑' n : ℕ, 1 / (prm (n + 2) : ℂ) ^ s * S (n + 1) 0 m s := by
  obtain ⟨-, hB⟩ := odd_sieve_hasSum hs
  have hE : ∑' m : ℕ, 1 / ((2 * (m + 1) : ℕ) : ℂ) ^ s = 1 / (2 : ℂ) ^ s * riemannZeta s :=
    (hasSum_even hs).tsum_eq
  rw [dirichletEta, (hasSum_dirichletEta hs).tsum_eq, hE, hB.tsum_eq]
  ring

/-- **Dirichlet eta from the sieve**, third form of the paper: for `Re(s) > 1`,
`η(s) = 1 - 1/2^s · ζ(s) + ∑_{m=0}^∞ ∑_{n=2}^∞ 1/p_n^s · S_{p_{n-1}}(0, m, s)`. -/
theorem dirichletEta_eq_sieve'' {s : ℂ} (hs : 1 < s.re) :
    dirichletEta s = 1 - 1 / (2 : ℂ) ^ s * riemannZeta s
      + ∑' m : ℕ, ∑' n : ℕ, 1 / (prm (n + 2) : ℂ) ^ s * S (n + 1) 0 m s := by
  obtain ⟨-, hB⟩ := odd_sieve_hasSum hs
  rw [dirichletEta, (hasSum_dirichletEta hs).tsum_eq, hB.tsum_eq]
  ring

/-! ## The sieve form does not converge for real `0 < s ≤ 1` -/

/-- For a real exponent, `1 / k^σ` is the real number `1 / k^σ`. -/
theorem zetaTerm_ofReal (σ : ℝ) (k : ℕ) :
    zetaTerm (σ : ℂ) k = ((1 / (k : ℝ) ^ σ : ℝ) : ℂ) := by
  rw [zetaTerm, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_cpow (Nat.cast_nonneg k), Complex.ofReal_natCast]

/-- The sum of the reciprocals of the primes `p_{n+2} = 3, 5, 7, 11, ...` diverges. -/
theorem not_summable_one_div_prm : ¬ Summable fun n : ℕ => 1 / (prm (n + 2) : ℝ) := by
  intro h
  have h1 : Summable fun n : ℕ => 1 / (prm (n + 1) : ℝ) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (prm (n + 1) : ℝ)) 1).mp h
  apply not_summable_one_div_on_primes
  have hf : ∀ x ∉ Set.range fun n => prm (n + 1),
      Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) x = 0 := by
    intro x hx
    apply Set.indicator_of_not_mem
    intro hxp
    obtain ⟨n, hn⟩ := exists_prm_eq (show x.Prime from hxp)
    exact hx ⟨n, hn⟩
  obtain ⟨a, ha⟩ := h1
  refine ⟨a, (prm_succ_injective.hasSum_iff hf).mp ?_⟩
  convert ha using 2 with n
  simp only [Function.comp_apply]
  rw [Set.indicator_of_mem (show prm (n + 1) ∈ {p | p.Prime} from prm_succ_prime n)]

/-- **The sieve form of `η(s)` does not converge for real `0 < s ≤ 1`.**  The inner sum for
`m = 0` alone diverges: it contains `1/p^s` for every prime `p > 2` (the terms with
`r = 1`). -/
theorem not_summable_eta_sieve_zero {σ : ℝ} (_h0 : 0 < σ) (h1 : σ ≤ 1) :
    ¬ Summable fun n : ℕ => 1 / (prm (n + 2) : ℂ) ^ (σ : ℂ) * S (n + 1) 0 0 (σ : ℂ) := by
  intro hsum
  have hre := Complex.reCLM.summable hsum
  simp only [Complex.reCLM_apply] at hre
  apply not_summable_one_div_prm
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hre
  · have : (0 : ℝ) < prm (n + 2) := by exact_mod_cast (prm_succ_prime (n + 1)).pos
    positivity
  · -- the real part of the `n`-th term is at least its term with `r = 1`
    rw [← sum_wheel_zetaTerm, Complex.re_sum]
    simp_rw [zetaTerm_ofReal, Complex.ofReal_re]
    have hcode : code (0, n + 1, 1) = prm (n + 2) := by simp [code]
    have hp1 : (1 : ℝ) ≤ prm (n + 2) := by exact_mod_cast (prm_succ_prime (n + 1)).one_lt.le
    calc 1 / (prm (n + 2) : ℝ)
        ≤ 1 / (prm (n + 2) : ℝ) ^ σ := by
          apply one_div_le_one_div_of_le (by positivity)
          calc (prm (n + 2) : ℝ) ^ σ ≤ (prm (n + 2) : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hp1 h1
            _ = prm (n + 2) := Real.rpow_one _
      _ = 1 / ((code (0, n + 1, 1) : ℕ) : ℝ) ^ σ := by rw [hcode]
      _ ≤ ∑ r ∈ wheel (n + 1), 1 / ((code (0, n + 1, r) : ℕ) : ℝ) ^ σ :=
          Finset.single_le_sum (f := fun r => 1 / ((code (0, n + 1, r) : ℕ) : ℝ) ^ σ)
            (fun r _ => by positivity) (one_mem_wheel (n + 1))

end ZetaSieve
