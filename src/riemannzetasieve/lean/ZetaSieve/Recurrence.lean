import ZetaSieve.Basic

/-!
# The recurrence relation `S_{p_n}(a, m, s)` and its closed form

Paper, equation (2):

  `S_{p_0}(a, m, s) = 1 / (1 + a + m)^s`
  `S_{p_n}(a, m, s) = (∑_{k=0}^{p_n - 1} S_{p_{n-1}}(a + k · p_{n-1}#, p_n · m, s))`
  `                    - 1/p_n^s · S_{p_{n-1}}(a / p_n, m, s)`

`S n a m s` is `S_{p_n}(a, m, s)`, for every real `a`, natural `m` and complex `s`; the powers
are Mathlib's complex powers.  The main result of this file is the closed form (`S_eq`):

  `S_{p_n}(a, m, s) = ∑_{1 ≤ r ≤ p_n#, gcd(r, p_n#) = 1} 1 / (r + a + p_n# · m)^s`,

proved by induction on `n` as in the paper.  `S_two`, `S_three` and `S_five` are the paper's
`S_2`, `S_3` and `S_5`.
-/

namespace ZetaSieve

open Complex

/-- The recurrence relation (2) of the paper, literally.  `S n a m s` is `S_{p_n}(a, m, s)`. -/
noncomputable def S : ℕ → ℝ → ℕ → ℂ → ℂ
  | 0, a, m, s => 1 / ((1 + a + m : ℝ) : ℂ) ^ s
  | n + 1, a, m, s =>
      (∑ k ∈ Finset.range (prm (n + 1)), S n (a + k * primorialN n) (prm (n + 1) * m) s)
        - 1 / (prm (n + 1) : ℂ) ^ s * S n (a / prm (n + 1)) m s

/-- `(p · x)^s = p^s · x^s` for a positive real `p` and any real `x`. -/
theorem ofReal_mul_cpow {p : ℝ} (hp : 0 < p) (x : ℝ) (s : ℂ) :
    ((p * x : ℝ) : ℂ) ^ s = (p : ℂ) ^ s * (x : ℂ) ^ s := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne s 0 with rfl | hs
    · simp
    · simp [Complex.zero_cpow hs]
  · have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have hp' : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    rw [Complex.ofReal_mul, Complex.cpow_def_of_ne_zero (mul_ne_zero hp' hx'),
      Complex.cpow_def_of_ne_zero hp', Complex.cpow_def_of_ne_zero hx',
      Complex.log_ofReal_mul hp hx', ← Complex.exp_add, Complex.ofReal_log hp.le]
    ring_nf

/-- The step of the recurrence relation, for any `P` and any prime `p` coprime with `P`.  The
`p` shifted copies of the numbers from `1` to `P` coprime with `P` are the numbers from `1` to
`P · p` coprime with `P · p`, together with `p` times the numbers from `1` to `P` coprime
with `P` (the candidate prime eliminator). -/
theorem coprimesUpTo_step_sum {M : Type*} [AddCommMonoid M] {P p : ℕ} (hP : 0 < P)
    (hp : p.Prime) (hcop : Nat.Coprime p P) (g : ℕ → M) :
    ∑ k ∈ Finset.range p, ∑ r ∈ coprimesUpTo P, g (r + k * P)
      = ∑ t ∈ coprimesUpTo (P * p), g t + ∑ r ∈ coprimesUpTo P, g (p * r) := by
  -- the numbers from `1` to `P · p` that are coprime with `P`
  set W := (Finset.Icc 1 (P * p)).filter fun t => Nat.Coprime t P with hW
  have memW {t : ℕ} : t ∈ W ↔ 1 ≤ t ∧ t ≤ P * p ∧ Nat.Coprime t P := by
    simp [hW, and_assoc]
  -- (1) the `p` shifted copies fill `W`
  have step1 : ∑ k ∈ Finset.range p, ∑ r ∈ coprimesUpTo P, g (r + k * P) = ∑ t ∈ W, g t := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun x => x.2 + x.1 * P)
      (fun t => ((t - 1) / P, (t - 1) % P + 1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, r⟩ hx
      simp only [Finset.mem_product, Finset.mem_range, mem_coprimesUpTo] at hx
      obtain ⟨hk, hr1, hrP, hrc⟩ := hx
      have h3 : (k + 1) * P ≤ p * P := Nat.mul_le_mul_right P hk
      rw [Nat.add_mul, one_mul, mul_comm p P] at h3
      show r + k * P ∈ W
      exact memW.mpr ⟨by omega, by omega, (Nat.coprime_add_mul_right_left r P k).mpr hrc⟩
    · intro t ht
      obtain ⟨ht1, htP, htc⟩ := memW.mp ht
      have h1 := Nat.mod_lt (t - 1) hP
      have h2 := Nat.mod_add_div' (t - 1) P
      simp only [Finset.mem_product, Finset.mem_range, mem_coprimesUpTo]
      refine ⟨?_, by omega, by omega, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hP, mul_comm p P]
        omega
      · have h3 : (t - 1) % P + 1 + (t - 1) / P * P = t := by omega
        rw [← Nat.coprime_add_mul_right_left _ P ((t - 1) / P), h3]
        exact htc
    · rintro ⟨k, r⟩ hx
      simp only [Finset.mem_product, Finset.mem_range, mem_coprimesUpTo] at hx
      obtain ⟨hk, hr1, hrP, hrc⟩ := hx
      have h1 := Nat.mod_lt (r + k * P - 1) hP
      have h2 := Nat.mod_add_div' (r + k * P - 1) P
      obtain ⟨e1, e2⟩ := decomp_unique (P := P) (r := (r + k * P - 1) % P + 1)
        (k := (r + k * P - 1) / P) (r' := r) (k' := k) (by omega) (by omega) hr1 hrP (by omega)
      simp only [e1, e2]
    · intro t ht
      obtain ⟨ht1, -, -⟩ := memW.mp ht
      have h2 := Nat.mod_add_div' (t - 1) P
      show (t - 1) % P + 1 + (t - 1) / P * P = t
      omega
    · intro x _
      rfl
  -- (2) `W` is made of the numbers coprime with `P · p` and the multiples of `p`
  have step2 : ∑ t ∈ W, g t
      = ∑ t ∈ coprimesUpTo (P * p), g t + ∑ r ∈ coprimesUpTo P, g (p * r) := by
    rw [← Finset.sum_filter_add_sum_filter_not W (fun t => p ∣ t), add_comm]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext t
      rw [Finset.mem_filter, memW, mem_coprimesUpTo, Nat.coprime_mul_iff_right,
        Nat.coprime_comm (m := p), Nat.Prime.coprime_iff_not_dvd hp]
      tauto
    · symm
      refine Finset.sum_nbij' (fun r => p * r) (fun t => t / p) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨hr1, hrP, hrc⟩ := mem_coprimesUpTo.mp hr
        have h3 : r ≤ p * r := Nat.le_mul_of_pos_left r hp.pos
        have h4 : p * r ≤ p * P := Nat.mul_le_mul_left p hrP
        rw [mul_comm p P] at h4
        show p * r ∈ W.filter (fun t => p ∣ t)
        exact Finset.mem_filter.mpr
          ⟨memW.mpr ⟨by omega, h4, Nat.coprime_mul_iff_left.mpr ⟨hcop, hrc⟩⟩,
            dvd_mul_right p r⟩
      · intro t ht
        obtain ⟨hW', hd⟩ := Finset.mem_filter.mp ht
        obtain ⟨ht1, htP, htc⟩ := memW.mp hW'
        obtain ⟨q, rfl⟩ := hd
        show p * q / p ∈ coprimesUpTo P
        rw [Nat.mul_div_cancel_left q hp.pos]
        refine mem_coprimesUpTo.mpr ⟨?_, ?_, Nat.Coprime.coprime_mul_left htc⟩
        · rcases Nat.eq_zero_or_pos q with h | h
          · rw [h, mul_zero] at ht1
            omega
          · exact h
        · rw [mul_comm P p] at htP
          exact Nat.le_of_mul_le_mul_left htP hp.pos
      · intro r _
        exact Nat.mul_div_cancel_left r hp.pos
      · intro t ht
        exact Nat.mul_div_cancel' (Finset.mem_filter.mp ht).2
      · intro r _
        rfl
  rw [step1, step2]

/-- The step of the recurrence relation on the wheel: the sum over `k` of the shifted copies
of the wheel of `p_n#` is the wheel of `p_{n+1}#` plus the multiples of `p_{n+1}` by the
wheel of `p_n#`. -/
theorem wheel_succ_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ k ∈ Finset.range (prm (n + 1)), ∑ r ∈ wheel n, g (r + k * primorialN n)
      = ∑ t ∈ wheel (n + 1), g t + ∑ r ∈ wheel n, g (prm (n + 1) * r) := by
  unfold wheel
  rw [primorialN_succ]
  exact coprimesUpTo_step_sum (primorialN_pos n) (prm_succ_prime n)
    (coprime_prm_primorialN n) g

/-- Rewriting the real number inside `1 / x^s`. -/
theorem one_div_cpow_congr {x y : ℝ} (h : x = y) (s : ℂ) :
    1 / (x : ℂ) ^ s = 1 / (y : ℂ) ^ s := by
  rw [h]

/-- **The closed form of the recurrence relation.**  `S_{p_n}(a, m, s)` is the sum of
`1 / (r + a + p_n# · m)^s` over the numbers `r` from `1` to `p_n#` that are coprime with
`p_n#`. -/
theorem S_eq (n : ℕ) (a : ℝ) (m : ℕ) (s : ℂ) :
    S n a m s = ∑ r ∈ wheel n, 1 / ((r + a + primorialN n * m : ℝ) : ℂ) ^ s := by
  induction n generalizing a m with
  | zero =>
    simp [S, wheel_zero]
  | succ n ih =>
    have hp0 : (0 : ℝ) < prm (n + 1) := by exact_mod_cast (prm_succ_prime n).pos
    have key := wheel_succ_sum n
      (fun t : ℕ => 1 / ((t + a + primorialN (n + 1) * m : ℝ) : ℂ) ^ s)
    rw [S]
    simp_rw [ih]
    rw [Finset.mul_sum, eq_sub_of_add_eq key.symm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
      apply one_div_cpow_congr
      rw [primorialN_succ]
      push_cast
      ring
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hx : ((prm (n + 1) * r : ℕ) + a + primorialN (n + 1) * m : ℝ)
          = (prm (n + 1) : ℝ) * (r + a / prm (n + 1) + primorialN n * m) := by
        rw [primorialN_succ]
        push_cast
        field_simp
        ring
      rw [hx, ofReal_mul_cpow hp0, Complex.ofReal_natCast]
      ring

/-! ## The paper's `S_2`, `S_3` and `S_5` -/

theorem wheel_one : wheel 1 = {1} := by
  ext r
  simp only [mem_wheel, primorialN_one, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, hc⟩
    interval_cases r <;> simp_all [Nat.coprime_iff_gcd_eq_one]
  · rintro rfl
    norm_num

theorem wheel_two : wheel 2 = {1, 5} := by
  ext r
  simp only [mem_wheel, primorialN_two, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, hc⟩
    interval_cases r <;> simp_all [Nat.coprime_iff_gcd_eq_one]
  · rintro (rfl | rfl) <;> norm_num [Nat.coprime_iff_gcd_eq_one]

theorem wheel_three : wheel 3 = {1, 7, 11, 13, 17, 19, 23, 29} := by
  ext r
  simp only [mem_wheel, primorialN_three, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, hc⟩
    interval_cases r <;> simp_all [Nat.coprime_iff_gcd_eq_one]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      norm_num [Nat.coprime_iff_gcd_eq_one]

/-- The paper's `S_2`. -/
theorem S_two (a : ℝ) (m : ℕ) (s : ℂ) : S 1 a m s = 1 / ((1 + a + 2 * m : ℝ) : ℂ) ^ s := by
  rw [S_eq, wheel_one, primorialN_one]
  simp

/-- The paper's `S_3`. -/
theorem S_three (a : ℝ) (m : ℕ) (s : ℂ) :
    S 2 a m s = 1 / ((1 + a + 6 * m : ℝ) : ℂ) ^ s + 1 / ((5 + a + 6 * m : ℝ) : ℂ) ^ s := by
  rw [S_eq, wheel_two, primorialN_two]
  simp

/-- The paper's `S_5`. -/
theorem S_five (a : ℝ) (m : ℕ) (s : ℂ) :
    S 3 a m s = 1 / ((1 + a + 30 * m : ℝ) : ℂ) ^ s + 1 / ((7 + a + 30 * m : ℝ) : ℂ) ^ s
      + 1 / ((11 + a + 30 * m : ℝ) : ℂ) ^ s + 1 / ((13 + a + 30 * m : ℝ) : ℂ) ^ s
      + 1 / ((17 + a + 30 * m : ℝ) : ℂ) ^ s + 1 / ((19 + a + 30 * m : ℝ) : ℂ) ^ s
      + 1 / ((23 + a + 30 * m : ℝ) : ℂ) ^ s + 1 / ((29 + a + 30 * m : ℝ) : ℂ) ^ s := by
  rw [S_eq, wheel_three, primorialN_three]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.ofNat_ne_one, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, Nat.cast_ofNat, Nat.cast_one]
  norm_num
  ring

end ZetaSieve
