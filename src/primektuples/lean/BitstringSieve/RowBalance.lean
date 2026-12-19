import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Topology.Algebra.Order.Floor
import BitstringSieve.Bitmatrix

/-!
# Section 8, equation (15): every row gets its fair share of eliminations

Up to its revision of July 2026 the paper stated this equation (then numbered (16)) as a
limit whose right-hand side still depends on `n`, and argued for it statistically.  The
statement that is meant is: the number of candidate primes
eliminated in a row of the bitmatrix is asymptotically `φ(p_{n-1}#) / p_n`, the same for
every row.  That statement is true, and it is proved here, with an explicit error bound and
without any statistical assumption.

* `resCount_bound`: among the numbers below `x`, the candidate primes of `S_{p_n}` in one
  residue class modulo a prime `q > p_n` number `(x / q) · φ(p_n#) / p_n#`, with an error of
  at most `2 ^ n` (Legendre's inclusion–exclusion, written as an induction on `n`).
* `rowElims_balance`: **equation (15) with an error bound**.  Every row of the bitmatrix
  `M_{p_{n+1}}` eliminates `φ(p_n#) / p_{n+1}` candidate primes, up to an error of at most
  `2 ^ n`.
* `rowElims_ratio_tendsto`: **equation (15) as a limit**.  The number of eliminations in a
  row, divided by `φ(p_n#) / p_{n+1}`, tends to `1`, whichever row is chosen for each `n`.

In particular the statement that the average of `J_p / p` tends to `1/2` is not needed for
it.  That statement was an equation of the paper until December 2026; it had no proof.

Everything in this file is proved.
-/

open scoped BigOperators Topology
open Filter

namespace BitstringSieve

/-- The number of `c < x` that are coprime with `p_n#` and have residue `a` modulo `q`. -/
noncomputable def resCount (n q : ℕ) (a : ZMod q) (x : ℝ) : ℕ :=
  ((Finset.range ⌈x⌉₊).filter fun c =>
    Nat.Coprime c (primorial (prm n)) ∧ (c : ZMod q) = a).card

/-- The density of candidate primes in `S_{p_n}`: `φ(p_n#) / p_n#`. -/
noncomputable def dens (n : ℕ) : ℝ :=
  (Nat.totient (primorial (prm n)) : ℝ) / primorial (prm n)

theorem dens_zero : dens 0 = 1 := by
  rw [dens, primorial_prm_zero]
  simp

theorem dens_succ (n : ℕ) : dens (n + 1) = dens n * (1 - 1 / (prm (n + 1) : ℝ)) := by
  have hp : 1 ≤ prm (n + 1) := (prm_succ_prime n).pos
  have hW : (primorial (prm n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (primorial_pos _).ne'
  have hp0 : (prm (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (prm_succ_prime n).pos.ne'
  unfold dens
  rw [primorial_prm_succ, Nat.totient_mul (coprime_prm_succ_primorial n).symm,
    Nat.totient_prime (prm_succ_prime n)]
  push_cast [Nat.cast_sub hp]
  field_simp

/-- A residue class modulo `q` has between `(b - q + 1) / q` and `(b + q - 1) / q` members
below `b`. -/
theorem count_residue_bounds {q : ℕ} (hq : 0 < q) (v b : ℕ) :
    q * Nat.count (· ≡ v [MOD q]) b + 1 ≤ b + q ∧
      b < q * Nat.count (· ≡ v [MOD q]) b + q := by
  rw [Nat.count_modEq_card b hq v]
  have h1 := Nat.div_add_mod b q
  have h2 := Nat.mod_lt b hq
  by_cases h : v % q < b % q
  · have e : q * (b / q + if v % q < b % q then 1 else 0) = q * (b / q) + q := by
      rw [if_pos h]
      ring
    rw [e]
    constructor <;> omega
  · have e : q * (b / q + if v % q < b % q then 1 else 0) = q * (b / q) := by
      rw [if_neg h]
      ring
    rw [e]
    constructor <;> omega

/-- Removing the multiples of `p_{n+1}`: the inclusion–exclusion step. -/
theorem resCount_succ {q : ℕ} [Fact q.Prime] (n : ℕ) (hpq : (prm (n + 1) : ZMod q) ≠ 0)
    (a : ZMod q) (x : ℝ) :
    resCount (n + 1) q a x +
        resCount n q (a * (prm (n + 1) : ZMod q)⁻¹) (x / prm (n + 1)) =
      resCount n q a x := by
  have hp := prm_succ_prime n
  have hppos : (0 : ℝ) < prm (n + 1) := Nat.cast_pos.mpr hp.pos
  have h1 : resCount (n + 1) q a x =
      (((Finset.range ⌈x⌉₊).filter fun c =>
        Nat.Coprime c (primorial (prm n)) ∧ (c : ZMod q) = a).filter
          fun c => ¬prm (n + 1) ∣ c).card := by
    rw [resCount, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro c _
    rw [primorial_prm_succ, sieve_step hp]
    tauto
  have h2 : resCount n q (a * (prm (n + 1) : ZMod q)⁻¹) (x / prm (n + 1)) =
      (((Finset.range ⌈x⌉₊).filter fun c =>
        Nat.Coprime c (primorial (prm n)) ∧ (c : ZMod q) = a).filter
          fun c => prm (n + 1) ∣ c).card := by
    rw [resCount, ← Finset.card_image_of_injective _
      (fun c d (h : prm (n + 1) * c = prm (n + 1) * d) => Nat.eq_of_mul_eq_mul_left hp.pos h)]
    congr 1
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨d, ⟨hdlt, hdcop, hdres⟩, rfl⟩
      refine ⟨⟨?_, ?_, ?_⟩, Dvd.intro _ rfl⟩
      · rw [Nat.lt_ceil] at hdlt ⊢
        rw [lt_div_iff₀ hppos] at hdlt
        push_cast
        linarith
      · exact Nat.coprime_mul_iff_left.mpr ⟨coprime_prm_succ_primorial n, hdcop⟩
      · push_cast
        rw [hdres, mul_comm, inv_mul_cancel_right₀ hpq]
    · rintro ⟨⟨hclt, hccop, hcres⟩, d, rfl⟩
      refine ⟨d, ⟨?_, ?_, ?_⟩, rfl⟩
      · rw [Nat.lt_ceil] at hclt ⊢
        rw [lt_div_iff₀ hppos]
        push_cast at hclt
        linarith
      · exact (Nat.coprime_mul_iff_left.mp hccop).2
      · rw [← hcres]
        push_cast
        rw [mul_comm (prm (n + 1) : ZMod q), mul_inv_cancel_right₀ hpq]
  rw [h1, h2, Nat.add_comm]
  simpa [resCount] using Finset.sum_filter_add_sum_filter_not
    ((Finset.range ⌈x⌉₊).filter fun c =>
      Nat.Coprime c (primorial (prm n)) ∧ (c : ZMod q) = a)
    (fun c => prm (n + 1) ∣ c) (fun _ => (1 : ℕ))

/-- **Legendre's count in a residue class.**  For a prime `q > p_n`, the candidate primes of
`S_{p_n}` below `x` with residue `a` modulo `q` number `(x / q) · φ(p_n#) / p_n#`, up to an
error of at most `2 ^ n`. -/
theorem resCount_bound {q : ℕ} (hq : q.Prime) :
    ∀ n, prm n < q → ∀ (a : ZMod q) (x : ℝ), 0 ≤ x →
      |(resCount n q a x : ℝ) - x / q * dens n| ≤ 2 ^ n := by
  haveI := Fact.mk hq
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  intro n
  induction n with
  | zero =>
    intro _ a x hx
    have hcount : resCount 0 q a x = Nat.count (· ≡ a.val [MOD q]) ⌈x⌉₊ := by
      rw [Nat.count_eq_card_filter_range, resCount]
      congr 1
      apply Finset.filter_congr
      intro c _
      rw [primorial_prm_zero, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      simp
    obtain ⟨h1, h2⟩ := count_residue_bounds hq.pos a.val ⌈x⌉₊
    rw [hcount, dens_zero, mul_one, pow_zero, abs_le]
    have hc1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have hc2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
    have h1' : (q : ℝ) * (Nat.count (· ≡ a.val [MOD q]) ⌈x⌉₊ : ℝ) + 1 ≤ (⌈x⌉₊ : ℝ) + q := by
      exact_mod_cast h1
    have h2' : (⌈x⌉₊ : ℝ) < (q : ℝ) * (Nat.count (· ≡ a.val [MOD q]) ⌈x⌉₊ : ℝ) + q := by
      exact_mod_cast h2
    have hxq : x / q * q = x := div_mul_cancel₀ x hqpos.ne'
    constructor
    · have h : x / q * q < ((Nat.count (· ≡ a.val [MOD q]) ⌈x⌉₊ : ℝ) + 1) * q := by
        rw [hxq]
        linarith
      have := lt_of_mul_lt_mul_right h hqpos.le
      linarith
    · have h : (Nat.count (· ≡ a.val [MOD q]) ⌈x⌉₊ : ℝ) * q < (x / q + 1) * q := by
        rw [add_mul, hxq]
        linarith
      have := lt_of_mul_lt_mul_right h hqpos.le
      linarith
  | succ n ih =>
    intro hlt a x hx
    have hp := prm_succ_prime n
    have hlt' : prm n < q := lt_trans (prm_lt_succ n) hlt
    have hpq : (prm (n + 1) : ZMod q) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (ZMod q) q]
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      omega
    have hp0 : (prm (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
    have hsplit := resCount_succ n hpq a x
    have ih1 := ih hlt' a x hx
    have ih2 := ih hlt' (a * (prm (n + 1) : ZMod q)⁻¹) (x / prm (n + 1))
      (div_nonneg hx (Nat.cast_nonneg _))
    have hcast : (resCount (n + 1) q a x : ℝ) =
        (resCount n q a x : ℝ) -
          (resCount n q (a * (prm (n + 1) : ZMod q)⁻¹) (x / prm (n + 1)) : ℝ) := by
      rw [← hsplit]
      push_cast
      ring
    have hid : x / q * (dens n * (1 - 1 / (prm (n + 1) : ℝ))) =
        x / q * dens n - x / prm (n + 1) / q * dens n := by
      ring
    rw [hcast, dens_succ, hid, pow_succ]
    rw [abs_le] at ih1 ih2 ⊢
    constructor <;> linarith [ih1.1, ih1.2, ih2.1, ih2.2]

/-- For `n ≥ 1`, a row of the bitmatrix is a residue class modulo `p_{n+1}`. -/
theorem rowElims_eq_resCount (n r' : ℕ) (hn : 1 ≤ n) :
    rowElims (prm (n + 1)) (primorial (prm n)) r' =
      resCount n (prm (n + 1)) (-((r' * primorial (prm n) : ℕ) : ZMod (prm (n + 1))))
        (primorial (prm n) : ℝ) := by
  have hW : 2 ≤ primorial (prm n) :=
    Nat.le_of_dvd (primorial_pos _)
      ((prime_dvd_primorial_iff Nat.prime_two).mpr (prm_prime hn).two_le)
  rw [rowElims, resCount, Nat.ceil_natCast]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  rw [← CharP.cast_eq_zero_iff (ZMod (prm (n + 1))) (prm (n + 1)), Nat.cast_add, add_eq_zero_iff_eq_neg,
    Nat.coprime_comm]
  constructor
  · rintro ⟨⟨hc1, hc2⟩, hcop, hres⟩
    refine ⟨?_, hcop, hres⟩
    by_contra hcon
    have hcW : c = primorial (prm n) := by omega
    rw [hcW, Nat.coprime_self] at hcop
    omega
  · rintro ⟨hc, hcop, hres⟩
    refine ⟨⟨?_, by omega⟩, hcop, hres⟩
    by_contra hcon
    have hc0 : c = 0 := by omega
    rw [hc0, Nat.coprime_zero_left] at hcop
    omega

/-- **Equation (15), with an explicit error bound.**  Every row of the bitmatrix
`M_{p_{n+1}}` eliminates `φ(p_n#) / p_{n+1}` candidate primes, up to an error of at most
`2 ^ n`. -/
theorem rowElims_balance (n r' : ℕ) :
    |(rowElims (prm (n + 1)) (primorial (prm n)) r' : ℝ) -
        (Nat.totient (primorial (prm n)) : ℝ) / prm (n + 1)| ≤ 2 ^ n := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have hW0 : primorial (prm 0) = 1 := primorial_prm_zero
    have hq1 : prm (0 + 1) = 2 := prm_one
    rw [hW0, hq1]
    have hle : rowElims 2 1 r' ≤ 1 := by
      rw [rowElims]
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    have hle' : (rowElims 2 1 r' : ℝ) ≤ 1 := by exact_mod_cast hle
    have hnn : (0 : ℝ) ≤ (rowElims 2 1 r' : ℝ) := Nat.cast_nonneg _
    rw [Nat.totient_one, abs_le]
    constructor <;> norm_num <;> linarith
  · have hW : (primorial (prm n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (primorial_pos _).ne'
    have h := resCount_bound (prm_succ_prime n) n (prm_lt_succ n)
      (-((r' * primorial (prm n) : ℕ) : ZMod (prm (n + 1)))) (primorial (prm n) : ℝ)
      (Nat.cast_nonneg _)
    rw [← rowElims_eq_resCount n r' hn] at h
    have hmain : (primorial (prm n) : ℝ) / prm (n + 1) * dens n =
        (Nat.totient (primorial (prm n)) : ℝ) / prm (n + 1) := by
      unfold dens
      rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hW]
    rw [hmain] at h
    exact h

/-! ### The limit form of equation (15) -/

theorem prm_succ_le_two_mul (n : ℕ) : prm (n + 1) ≤ 2 * prm n := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (prm n) (prm_pos n).ne'
  exact le_trans (prm_succ_le_of_prime hp hlt) hle

theorem prm_le_two_pow (n : ℕ) : prm n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc prm (n + 1) ≤ 2 * prm n := prm_succ_le_two_mul n
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by ring

theorem factorial_le_totient_primorial (n : ℕ) :
    n.factorial ≤ Nat.totient (primorial (prm n)) := by
  induction n with
  | zero =>
    rw [primorial_prm_zero]
    simp
  | succ n ih =>
    rw [primorial_prm_succ, Nat.totient_mul (coprime_prm_succ_primorial n).symm,
      Nat.totient_prime (prm_succ_prime n), Nat.factorial_succ, Nat.mul_comm]
    have := lt_prm (n + 1)
    exact Nat.mul_le_mul ih (by omega)

/-- **Equation (15) as a limit.**  The number of candidate primes eliminated in a row of the
bitmatrix `M_{p_{n+1}}`, divided by `φ(p_n#) / p_{n+1}`, tends to `1`; the row may be chosen
freely for each `n`. -/
theorem rowElims_ratio_tendsto (r : ℕ → ℕ) :
    Tendsto (fun n : ℕ =>
      (rowElims (prm (n + 1)) (primorial (prm n)) (r n) : ℝ) /
        ((Nat.totient (primorial (prm n)) : ℝ) / prm (n + 1))) atTop (𝓝 1) := by
  have hb : Tendsto (fun n : ℕ => 2 * ((4 : ℝ) ^ n / n.factorial)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (4 : ℝ)).const_mul 2
  have hlo : Tendsto (fun n : ℕ => 1 - 2 * ((4 : ℝ) ^ n / n.factorial)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hb
  have hhi : Tendsto (fun n : ℕ => 1 + 2 * ((4 : ℝ) ^ n / n.factorial)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hb
  have key : ∀ n : ℕ, (2 : ℝ) ^ n ≤
      (Nat.totient (primorial (prm n)) : ℝ) / prm (n + 1) *
        (2 * ((4 : ℝ) ^ n / n.factorial)) := by
    intro n
    have hq : (prm (n + 1) : ℝ) ≤ 2 ^ (n + 1) := by exact_mod_cast prm_le_two_pow (n + 1)
    have hf : (n.factorial : ℝ) ≤ Nat.totient (primorial (prm n)) := by
      exact_mod_cast factorial_le_totient_primorial n
    have hqpos : (0 : ℝ) < prm (n + 1) := Nat.cast_pos.mpr (prm_succ_prime n).pos
    have hfpos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
    have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
      rw [← mul_pow]
      norm_num
    have heq : (Nat.totient (primorial (prm n)) : ℝ) / prm (n + 1) *
        (2 * ((4 : ℝ) ^ n / n.factorial)) =
        (Nat.totient (primorial (prm n)) : ℝ) * (2 * 4 ^ n) /
          ((prm (n + 1) : ℝ) * n.factorial) := by
      field_simp
    rw [heq, le_div_iff₀ (mul_pos hqpos hfpos)]
    calc (2 : ℝ) ^ n * ((prm (n + 1) : ℝ) * n.factorial)
        ≤ 2 ^ n * (2 ^ (n + 1) * (Nat.totient (primorial (prm n)) : ℝ)) := by gcongr
      _ = (Nat.totient (primorial (prm n)) : ℝ) * (2 * 4 ^ n) := by
        rw [h4, pow_succ]
        ring
  have hm : ∀ n : ℕ, (0 : ℝ) < (Nat.totient (primorial (prm n)) : ℝ) / prm (n + 1) := by
    intro n
    exact div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (primorial_pos _)))
      (Nat.cast_pos.mpr (prm_succ_prime n).pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => ?_) (fun n => ?_)
  · have h := (abs_le.mp (rowElims_balance n (r n))).1
    have hk := key n
    show 1 - 2 * ((4 : ℝ) ^ n / n.factorial) ≤ _
    rw [le_div_iff₀ (hm n)]
    linarith
  · have h := (abs_le.mp (rowElims_balance n (r n))).2
    have hk := key n
    show _ ≤ 1 + 2 * ((4 : ℝ) ^ n / n.factorial)
    rw [div_le_iff₀ (hm n)]
    linarith

end BitstringSieve
