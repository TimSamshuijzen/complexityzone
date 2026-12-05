import ZetaSieve.Recurrence

/-!
# Congruence relations and residue systems

Paper, last section.

* The number of terms in `S_{p_n}` is the number `R_{p_n}` of the numbers from `1` to `p_n#`
  coprime with `p_n#`, and `R_{p_n} = ∏_{i=1}^n (p_i - 1) = φ(p_n#)` (`card_wheel`,
  `totient_primorialN`).
* Every prime greater than `p_n` satisfies exactly one of the congruence relations
  `p ≡ r (mod p_n#)` with `r` in the wheel (`prime_modEq_wheel`).  At step `n` the congruence
  relations modulo `p_{n-1}#` are replaced by finer ones modulo `p_n#`.
* The paper's lists modulo `2`, `6` and `30` (`prime_mod_two`, `prime_mod_six`,
  `prime_mod_thirty`).
-/

namespace ZetaSieve

/-- `R_{p_n} = φ(p_n#)`: the number of terms in `S_{p_n}` (see `S_eq`) is the number of the
numbers from `1` to `p_n#` that are coprime with `p_n#`. -/
theorem card_wheel (n : ℕ) : (wheel n).card = Nat.totient (primorialN n) := by
  rw [← Nat.filter_coprime_Ico_eq_totient (primorialN n) 1, wheel, coprimesUpTo]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, hc⟩
    exact ⟨⟨h1, by omega⟩, hc.symm⟩
  · rintro ⟨⟨h1, h2⟩, hc⟩
    exact ⟨⟨h1, by omega⟩, hc.symm⟩

/-- `φ(p_n#) = ∏_{i=1}^n (p_i - 1)`. -/
theorem totient_primorialN (n : ℕ) :
    Nat.totient (primorialN n) = ∏ i ∈ Finset.range n, (prm (i + 1) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [primorialN_succ, Nat.totient_mul (coprime_prm_primorialN n).symm,
      Nat.totient_prime (prm_succ_prime n), ih, Finset.prod_range_succ]

/-- **The number of terms in `S_{p_n}`**: `R_{p_n} = ∏_{i=1}^n (p_i - 1) = φ(p_n#)`. -/
theorem card_wheel_eq_prod (n : ℕ) :
    (wheel n).card = ∏ i ∈ Finset.range n, (prm (i + 1) - 1) := by
  rw [card_wheel, totient_primorialN]

/-- A prime greater than `p_n` is coprime with `p_n#`. -/
theorem coprime_primorialN_of_prime {q n : ℕ} (hq : q.Prime) (h : prm n < q) :
    Nat.Coprime q (primorialN n) := by
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro hd
  have := le_prm_of_prime_dvd hq hd
  omega

/-- **Every prime greater than `p_n` satisfies exactly one of the congruence relations
`p ≡ r (mod p_n#)`**, where `r` runs through the numbers from `1` to `p_n#` coprime with
`p_n#`. -/
theorem prime_modEq_wheel {q n : ℕ} (hq : q.Prime) (h : prm n < q) :
    ∃! r, r ∈ wheel n ∧ q ≡ r [MOD primorialN n] := by
  have hc := coprime_primorialN_of_prime hq h
  obtain ⟨r, k, hr1, hrP, hrk⟩ := exists_decomp (primorialN_pos n) hq.one_lt.le
  have hrc : Nat.Coprime r (primorialN n) := by
    rw [← Nat.coprime_add_mul_right_left r (primorialN n) k, hrk]
    exact hc
  have hmod : q ≡ r [MOD primorialN n] := by
    rw [← hrk]
    exact Nat.add_mul_mod_self_right r k (primorialN n)
  refine ⟨r, ⟨mem_wheel.mpr ⟨hr1, hrP, hrc⟩, hmod⟩, ?_⟩
  rintro r' ⟨hr', hmod'⟩
  obtain ⟨hr1', hrP', -⟩ := mem_wheel.mp hr'
  exact eq_of_mod_eq hr1' hrP' hr1 hrP (hmod'.symm.trans hmod)

/-- The residue modulo `p_n#` of a prime greater than `p_n` is a number of the wheel, or `0`
for the wheel number `p_n#` itself (only when `p_n# = 1`). -/
theorem prime_mod_mem {q n : ℕ} (hq : q.Prime) (h : prm n < q) (hn : 1 ≤ n) :
    q % primorialN n ∈ wheel n := by
  obtain ⟨r, ⟨hr, hmod⟩, -⟩ := prime_modEq_wheel hq h
  obtain ⟨hr1, hrP, hrc⟩ := mem_wheel.mp hr
  have hP2 : 2 ≤ primorialN n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [primorialN_succ]
    exact le_trans (prm_succ_prime m).two_le (Nat.le_mul_of_pos_left _ (primorialN_pos m))
  have hrlt : r < primorialN n := by
    rcases hrP.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      rw [heq] at hrc
      have h1 := Nat.Coprime.gcd_eq_one hrc
      rw [Nat.gcd_self] at h1
      omega
  rw [hmod, Nat.mod_eq_of_lt hrlt]
  exact hr

/-- The paper's list modulo `2`: every prime greater than `2` is `1 (mod 2)`. -/
theorem prime_mod_two {q : ℕ} (hq : q.Prime) (h : 2 < q) : q % 2 = 1 := by
  have := prime_mod_mem hq (n := 1) (by rw [prm_one]; exact h) le_rfl
  rwa [primorialN_one, wheel_one, Finset.mem_singleton] at this

/-- The paper's list modulo `6`: every prime greater than `3` is `1` or `5 (mod 6)`. -/
theorem prime_mod_six {q : ℕ} (hq : q.Prime) (h : 3 < q) : q % 6 = 1 ∨ q % 6 = 5 := by
  have := prime_mod_mem hq (n := 2) (by rw [prm_two]; exact h) (by norm_num)
  rwa [primorialN_two, wheel_two, Finset.mem_insert, Finset.mem_singleton] at this

/-- The paper's list modulo `30`: every prime greater than `5` is `1, 7, 11, 13, 17, 19, 23`
or `29 (mod 30)`. -/
theorem prime_mod_thirty {q : ℕ} (hq : q.Prime) (h : 5 < q) :
    q % 30 = 1 ∨ q % 30 = 7 ∨ q % 30 = 11 ∨ q % 30 = 13 ∨ q % 30 = 17 ∨ q % 30 = 19 ∨
      q % 30 = 23 ∨ q % 30 = 29 := by
  have := prime_mod_mem hq (n := 3) (by rw [prm_three]; exact h) (by norm_num)
  simpa only [primorialN_three, wheel_three, Finset.mem_insert, Finset.mem_singleton] using this

end ZetaSieve
