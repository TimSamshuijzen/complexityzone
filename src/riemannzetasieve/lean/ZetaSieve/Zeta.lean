import ZetaSieve.Recurrence

/-!
# The theorem: the sieve generates the Riemann zeta function

Paper, equation (1): for `Re(s) > 1`,

  `ζ(s) = 1 + ∑_{m=0}^∞ ∑_{n=1}^∞ 1/p_n^s · S_{p_{n-1}}(0, m, s)`.

In Lean the inner index is shifted by one (`n ↦ n + 1`), so the inner sum is
`∑' n, 1 / p_{n+1}^s · S n 0 m s`.

The proof is the one of the paper.  The terms of the double sum are `1 / k^s` with
`k = p_{n+1} · (r + p_n# · m)`, where `r` runs through the wheel of `p_n#` (`code`).  These `k`
are exactly the integers whose least prime factor is `p_{n+1}` (`minFac_code`), and every
integer `k ≥ 2` is such a `k` for exactly one triple `(m, n, r)` (`code_injective`,
`exists_code`).  Since the series of `ζ(s)` converges absolutely for `Re(s) > 1`, the order of
the terms does not matter (`zeta_sieve_hasSum`).
-/

namespace ZetaSieve

open Complex

/-- The number `p_{n+1} · (r + p_n# · m)` for the triple `x = (m, n, r)`. -/
noncomputable def code (x : ℕ × ℕ × ℕ) : ℕ :=
  prm (x.2.1 + 1) * (x.2.2 + primorialN x.2.1 * x.1)

/-- The triples `(m, n, r)` with `r` in the wheel of `p_n#`. -/
def triples : Set (ℕ × ℕ × ℕ) := {x | x.2.2 ∈ wheel x.2.1}

/-- If `q ≥ 1` is coprime with `p_n#`, the least prime factor of `p_{n+1} · q` is `p_{n+1}`. -/
theorem minFac_prm_mul {n q : ℕ} (hq : 0 < q) (hc : Nat.Coprime q (primorialN n)) :
    Nat.minFac (prm (n + 1) * q) = prm (n + 1) := by
  have hp := prm_succ_prime n
  have h2 : 2 ≤ prm (n + 1) * q := le_trans hp.two_le (Nat.le_mul_of_pos_right _ hq)
  have hmin : (Nat.minFac (prm (n + 1) * q)).Prime := Nat.minFac_prime (by omega)
  have hle : Nat.minFac (prm (n + 1) * q) ≤ prm (n + 1) :=
    Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ q)
  rcases hle.lt_or_eq with hlt | heq
  · exfalso
    have hdP := dvd_primorialN_of_prime_lt hmin hlt
    rcases (Nat.Prime.dvd_mul hmin).mp (Nat.minFac_dvd (prm (n + 1) * q)) with hdp | hdq
    · have := (Nat.prime_dvd_prime_iff_eq hmin hp).mp hdp
      omega
    · have h1 : Nat.minFac (prm (n + 1) * q) ∣ Nat.gcd q (primorialN n) := Nat.dvd_gcd hdq hdP
      rw [Nat.Coprime.gcd_eq_one hc] at h1
      exact hmin.one_lt.ne' (Nat.dvd_one.mp h1)
  · exact heq

/-- `r + p_n# · m` is at least `1` and coprime with `p_n#` when `r` is in the wheel. -/
theorem cofactor_spec {m n r : ℕ} (hr : r ∈ wheel n) :
    0 < r + primorialN n * m ∧ Nat.Coprime (r + primorialN n * m) (primorialN n) := by
  obtain ⟨hr1, -, hrc⟩ := mem_wheel.mp hr
  refine ⟨by omega, ?_⟩
  rw [mul_comm, Nat.coprime_add_mul_right_left]
  exact hrc

/-- **Least prime factor.**  The least prime factor of `p_{n+1} · (r + p_n# · m)` is
`p_{n+1}`: the terms for `n` are the integers whose least prime factor is `p_{n+1}`. -/
theorem minFac_code {x : ℕ × ℕ × ℕ} (hx : x ∈ triples) :
    Nat.minFac (code x) = prm (x.2.1 + 1) :=
  minFac_prm_mul (cofactor_spec hx).1 (cofactor_spec hx).2

theorem two_le_code {x : ℕ × ℕ × ℕ} (hx : x ∈ triples) : 2 ≤ code x :=
  le_trans (prm_succ_prime x.2.1).two_le
    (Nat.le_mul_of_pos_right _ (cofactor_spec (m := x.1) hx).1)

/-- **Each integer at most once.**  Different triples give different integers. -/
theorem code_injective {x y : ℕ × ℕ × ℕ} (hx : x ∈ triples) (hy : y ∈ triples)
    (h : code x = code y) : x = y := by
  obtain ⟨m, n, r⟩ := x
  obtain ⟨m', n', r'⟩ := y
  have hn : n = n' := by
    have h1 := minFac_code hx
    have h2 := minFac_code hy
    rw [h, h2] at h1
    exact prm_succ_injective h1.symm
  subst hn
  have h3 : r + primorialN n * m = r' + primorialN n * m' :=
    Nat.eq_of_mul_eq_mul_left (prm_succ_prime n).pos h
  obtain ⟨hr1, hrP, -⟩ := mem_wheel.mp (show r ∈ wheel n from hx)
  obtain ⟨hr1', hrP', -⟩ := mem_wheel.mp (show r' ∈ wheel n from hy)
  rw [mul_comm _ m, mul_comm _ m'] at h3
  obtain ⟨rfl, rfl⟩ := decomp_unique hr1 hrP hr1' hrP' h3
  rfl

/-- **Each integer at least once.**  Every integer `k ≥ 2` is `p_{n+1} · (r + p_n# · m)` for a
triple `(m, n, r)`: `p_{n+1}` is the least prime factor of `k`. -/
theorem exists_code {k : ℕ} (hk : 2 ≤ k) : ∃ x ∈ triples, code x = k := by
  have hp : (Nat.minFac k).Prime := Nat.minFac_prime (by omega)
  obtain ⟨n, hn⟩ := exists_prm_eq hp
  obtain ⟨q, hq⟩ := Nat.minFac_dvd k
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq
      omega
    · exact h
  have hc : Nat.Coprime q (primorialN n) := by
    apply Nat.coprime_of_dvd
    intro l hl hlq hlP
    have hlt : l < prm (n + 1) := lt_prm_of_prime_dvd hl hlP
    have hle : Nat.minFac k ≤ l :=
      Nat.minFac_le_of_dvd hl.two_le (hq ▸ Dvd.dvd.mul_left hlq _)
    omega
  obtain ⟨r, m, hr1, hrP, hrm⟩ := exists_decomp (primorialN_pos n) hq0
  have hrc : Nat.Coprime r (primorialN n) := by
    rw [← Nat.coprime_add_mul_right_left r (primorialN n) m, hrm]
    exact hc
  refine ⟨(m, n, r), mem_wheel.mpr ⟨hr1, hrP, hrc⟩, ?_⟩
  simp only [code]
  rw [hn, mul_comm (primorialN n) m, hrm, ← hq]

/-- The term `1 / k^s`. -/
noncomputable def zetaTerm (s : ℂ) (k : ℕ) : ℂ := 1 / (k : ℂ) ^ s

/-- The terms with a fixed `m` and `n` add up to `1 / p_{n+1}^s · S_{p_n}(0, m, s)`. -/
theorem sum_wheel_zetaTerm (s : ℂ) (m n : ℕ) :
    ∑ r ∈ wheel n, zetaTerm s (code (m, n, r)) = 1 / (prm (n + 1) : ℂ) ^ s * S n 0 m s := by
  have hp0 : (0 : ℝ) < prm (n + 1) := by exact_mod_cast (prm_succ_prime n).pos
  rw [S_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hx : ((code (m, n, r) : ℕ) : ℂ)
      = (((prm (n + 1) : ℝ) * (r + 0 + primorialN n * m) : ℝ) : ℂ) := by
    simp only [code]
    push_cast
    ring
  rw [zetaTerm, hx, ofReal_mul_cpow hp0, Complex.ofReal_natCast]
  ring

/-- **The theorem of the paper, with the convergence of every sum.**  For `Re(s) > 1`, each
inner sum over `n` converges, and the outer sum over `m` of the inner sums is `ζ(s) - 1`. -/
theorem zeta_sieve_hasSum {s : ℂ} (hs : 1 < s.re) :
    (∀ m : ℕ, HasSum (fun n : ℕ => 1 / (prm (n + 1) : ℂ) ^ s * S n 0 m s)
      (∑' n : ℕ, 1 / (prm (n + 1) : ℂ) ^ s * S n 0 m s)) ∧
    HasSum (fun m : ℕ => ∑' n : ℕ, 1 / (prm (n + 1) : ℂ) ^ s * S n 0 m s)
      (riemannZeta s - 1) := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_one_lt_re hs
  -- the series `∑ 1 / k^s` of `ζ(s)`, from `k = 2`
  have hz : HasSum (zetaTerm s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    exact (Complex.summable_one_div_nat_cpow.mpr hs).hasSum
  have h2 : HasSum (fun k : ℕ => zetaTerm s (k + 2)) (riemannZeta s - 1) := by
    have := (hasSum_nat_add_iff' 2).mpr hz
    convert this using 2
    simp [zetaTerm, Finset.sum_range_succ, Complex.zero_cpow hs0]
  -- reindex by the triples
  let G : triples → ℕ := fun x => code x.1 - 2
  have hG : Function.Injective G := by
    intro x y hxy
    have h := two_le_code x.2
    have h' := two_le_code y.2
    exact Subtype.ext (code_injective x.2 y.2 (by simp only [G] at hxy; omega))
  have hGsurj (k : ℕ) : k ∈ Set.range G := by
    obtain ⟨x, hx, hxk⟩ := exists_code (k := k + 2) (by omega)
    exact ⟨⟨x, hx⟩, by simp only [G, hxk]; omega⟩
  have hT : HasSum (fun x : triples => zetaTerm s (code x.1)) (riemannZeta s - 1) := by
    have := (hG.hasSum_iff fun k hk => (hk (hGsurj k)).elim).mpr h2
    convert this using 2 with x
    simp only [Function.comp_apply, G]
    rw [Nat.sub_add_cancel (two_le_code x.2)]
  -- the same sum over all triples, with zeros outside `triples`
  have hI : HasSum (triples.indicator fun x => zetaTerm s (code x)) (riemannZeta s - 1) :=
    hasSum_subtype_iff_indicator.mp hT
  set Φ := triples.indicator fun x => zetaTerm s (code x) with hΦ
  have hrow (m n : ℕ) : ∑' r : ℕ, Φ (m, n, r) = 1 / (prm (n + 1) : ℂ) ^ s * S n 0 m s := by
    rw [← sum_wheel_zetaTerm, tsum_eq_sum]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [hΦ, Set.indicator_of_mem (show (m, n, r) ∈ triples from hr)]
    · intro r hr
      rw [hΦ, Set.indicator_of_not_mem (show (m, n, r) ∉ triples from hr)]
  have hsum := hI.summable
  -- the sum over `(n, r)` for a fixed `m`
  have hinner (m : ℕ) : HasSum (fun n : ℕ => 1 / (prm (n + 1) : ℂ) ^ s * S n 0 m s)
      (∑' nr : ℕ × ℕ, Φ (m, nr)) := by
    have hm := hsum.prod_factor m
    have := hm.hasSum.prod_fiberwise fun n => (hm.prod_factor n).hasSum
    simpa only [hrow] using this
  refine ⟨fun m => ?_, ?_⟩
  · rw [(hinner m).tsum_eq]
    exact hinner m
  · have hm := hI.prod_fiberwise fun m => (hsum.prod_factor m).hasSum
    convert hm using 2 with m
    exact (hinner m).tsum_eq

/-- **The theorem of the paper** (equation (1)): for `Re(s) > 1`,
`ζ(s) = 1 + ∑_{m=0}^∞ ∑_{n=1}^∞ 1/p_n^s · S_{p_{n-1}}(0, m, s)`. -/
theorem riemannZeta_eq_sieve {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = 1 + ∑' m : ℕ, ∑' n : ℕ, 1 / (prm (n + 1) : ℂ) ^ s * S n 0 m s := by
  rw [(zeta_sieve_hasSum hs).2.tsum_eq]
  ring

end ZetaSieve
