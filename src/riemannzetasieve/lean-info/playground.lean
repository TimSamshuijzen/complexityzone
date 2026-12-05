/-
The Riemann Zeta Sieve: the Lean 4 proof, in one file.

Paper: Tim Samshuijzen, "The Riemann Zeta Sieve" (June 2026, revised December 2026),
https://complexity.zone/riemannzetasieve/

This is the Lean project src/riemannzetasieve/lean of
https://github.com/TimSamshuijzen/complexityzone in one file: the files Basic, Recurrence,
Zeta, Eta, Congruence and Audit, in this order. It was checked with Lean 4.37.0-rc2 and
Mathlib commit c2eaf80 (2026-12-05). The last part (Audit) stops with an error if
a proof uses `sorry` or an axiom other than Lean's three standard axioms, and prints the
number of theorems and the axioms.
-/

import Mathlib

/-!
# The primes `p_n`, the primorial `p_n#` and the numbers coprime with it

Paper: Tim Samshuijzen, *The Riemann Zeta Sieve* (June 2026, revised December 2026),
`../RiemannZetaSieve.tex`.

* `prm n` is the paper's `p_n`, with `p_0 = 1` ("the zeroth prime").
  So `prm 1 = 2`, `prm 2 = 3`, `prm 3 = 5`, ...
* `primorialN n` is the paper's `p_n#`, the product of the first `n` primes.
  So `primorialN 0 = 1`, `primorialN 1 = 2`, `primorialN 2 = 6`, `primorialN 3 = 30`.
* `wheel n` is the set of the numbers `r` with `1 ≤ r ≤ p_n#` that are coprime with `p_n#`:
  the "cyclic pattern of numbers coprime with the primorial".

The two facts about decompositions `t = r + k · P` with `1 ≤ r ≤ P` at the end of the file
are used for the recurrence relation and for the formula for `ζ(s)`.
-/

namespace ZetaSieve

/-- The paper's `p_n`, with `p_0 = 1`. -/
noncomputable def prm : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.nth Nat.Prime n

/-- The paper's `p_n#`: the product of the first `n` primes. -/
noncomputable def primorialN (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, prm (i + 1)

/-- The numbers `r` with `1 ≤ r ≤ P` that are coprime with `P`. -/
def coprimesUpTo (P : ℕ) : Finset ℕ :=
  (Finset.Icc 1 P).filter fun r => Nat.Coprime r P

/-- The numbers `r` with `1 ≤ r ≤ p_n#` that are coprime with `p_n#`. -/
noncomputable def wheel (n : ℕ) : Finset ℕ := coprimesUpTo (primorialN n)

/-! ## The primes `p_n` -/

@[simp] theorem prm_zero : prm 0 = 1 := rfl

theorem prm_succ (n : ℕ) : prm (n + 1) = Nat.nth Nat.Prime n := rfl

theorem prm_succ_prime (n : ℕ) : (prm (n + 1)).Prime := Nat.prime_nth_prime n

theorem prm_succ_strictMono : StrictMono fun n => prm (n + 1) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem prm_succ_injective : Function.Injective fun n => prm (n + 1) :=
  prm_succ_strictMono.injective

theorem prm_lt_succ (n : ℕ) : prm n < prm (n + 1) := by
  cases n with
  | zero => exact (prm_succ_prime 0).one_lt
  | succ m => exact prm_succ_strictMono (Nat.lt_succ_self m)

theorem prm_strictMono : StrictMono prm := strictMono_nat_of_lt_succ prm_lt_succ

theorem prm_one : prm 1 = 2 := Nat.nth_prime_zero_eq_two

theorem prm_two : prm 2 = 3 := Nat.nth_prime_one_eq_three

theorem prm_three : prm 3 = 5 := Nat.nth_prime_two_eq_five

/-- Every prime is `p_{n+1}` for some `n`. -/
theorem exists_prm_eq {q : ℕ} (hq : q.Prime) : ∃ n, prm (n + 1) = q :=
  ⟨Nat.count Nat.Prime q, Nat.nth_count hq⟩

/-! ## The primorial `p_n#` -/

@[simp] theorem primorialN_zero : primorialN 0 = 1 := by simp [primorialN]

theorem primorialN_succ (n : ℕ) : primorialN (n + 1) = primorialN n * prm (n + 1) :=
  Finset.prod_range_succ _ _

theorem primorialN_pos (n : ℕ) : 0 < primorialN n :=
  Finset.prod_pos fun i _ => (prm_succ_prime i).pos

theorem primorialN_one : primorialN 1 = 2 := by simp [primorialN_succ, prm_one]

theorem primorialN_two : primorialN 2 = 6 := by simp [primorialN_succ, prm_one, prm_two]

theorem primorialN_three : primorialN 3 = 30 := by
  simp [primorialN_succ, prm_one, prm_two, prm_three]

/-- The new prime `p_{n+1}` is coprime with `p_n#`. -/
theorem coprime_prm_primorialN (n : ℕ) : Nat.Coprime (prm (n + 1)) (primorialN n) := by
  unfold primorialN
  apply Nat.Coprime.prod_right
  intro i hi
  rw [Nat.coprime_primes (prm_succ_prime n) (prm_succ_prime i)]
  intro h
  have : n = i := prm_succ_injective h
  rw [Finset.mem_range] at hi
  omega

/-- Every prime below `p_{n+1}` divides `p_n#`. -/
theorem dvd_primorialN_of_prime_lt {q n : ℕ} (hq : q.Prime) (h : q < prm (n + 1)) :
    q ∣ primorialN n := by
  obtain ⟨j, rfl⟩ := exists_prm_eq hq
  have hjn : j < n := prm_succ_strictMono.lt_iff_lt.mp h
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hjn)

/-- Every prime factor of `p_n#` is one of `p_1, ..., p_n`: at most `p_n`. -/
theorem le_prm_of_prime_dvd {q n : ℕ} (hq : q.Prime) (h : q ∣ primorialN n) : q ≤ prm n := by
  unfold primorialN at h
  obtain ⟨i, hi, hdvd⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
  rw [(Nat.prime_dvd_prime_iff_eq hq (prm_succ_prime i)).mp hdvd]
  exact prm_strictMono.monotone (Finset.mem_range.mp hi)

/-- Every prime factor of `p_n#` is less than `p_{n+1}`. -/
theorem lt_prm_of_prime_dvd {q n : ℕ} (hq : q.Prime) (h : q ∣ primorialN n) :
    q < prm (n + 1) :=
  lt_of_le_of_lt (le_prm_of_prime_dvd hq h) (prm_lt_succ n)

/-! ## The wheel: the numbers from `1` to `p_n#` coprime with `p_n#` -/

theorem mem_coprimesUpTo {P r : ℕ} :
    r ∈ coprimesUpTo P ↔ 1 ≤ r ∧ r ≤ P ∧ Nat.Coprime r P := by
  simp [coprimesUpTo, and_assoc]

theorem mem_wheel {n r : ℕ} :
    r ∈ wheel n ↔ 1 ≤ r ∧ r ≤ primorialN n ∧ Nat.Coprime r (primorialN n) :=
  mem_coprimesUpTo

theorem wheel_zero : wheel 0 = {1} := by
  ext r
  simp only [mem_wheel, primorialN_zero, Nat.coprime_one_right_eq_true, and_true,
    Finset.mem_singleton]
  omega

theorem one_mem_wheel (n : ℕ) : 1 ∈ wheel n :=
  mem_wheel.mpr ⟨le_rfl, primorialN_pos n, Nat.coprime_one_left _⟩

/-! ## Decompositions `t = r + k · P` with `1 ≤ r ≤ P` -/

/-- Every `t ≥ 1` is `r + k · P` with `1 ≤ r ≤ P`. -/
theorem exists_decomp {P t : ℕ} (hP : 0 < P) (ht : 1 ≤ t) :
    ∃ r k, 1 ≤ r ∧ r ≤ P ∧ r + k * P = t := by
  have h1 := Nat.mod_lt (t - 1) hP
  have h2 := Nat.mod_add_div' (t - 1) P
  exact ⟨(t - 1) % P + 1, (t - 1) / P, by omega, by omega, by omega⟩

/-- The decomposition `t = r + k · P` with `1 ≤ r ≤ P` is unique. -/
theorem decomp_unique {P r r' k k' : ℕ} (hr : 1 ≤ r) (hrP : r ≤ P) (hr' : 1 ≤ r')
    (hrP' : r' ≤ P) (h : r + k * P = r' + k' * P) : r = r' ∧ k = k' := by
  have hk : k = k' := by
    rcases lt_trichotomy k k' with hlt | heq | hgt
    · have h3 : (k + 1) * P ≤ k' * P := Nat.mul_le_mul_right P hlt
      rw [Nat.add_mul, one_mul] at h3
      omega
    · exact heq
    · have h3 : (k' + 1) * P ≤ k * P := Nat.mul_le_mul_right P hgt
      rw [Nat.add_mul, one_mul] at h3
      omega
  subst hk
  exact ⟨by omega, rfl⟩

/-- Two numbers from `1` to `P` that are congruent modulo `P` are equal. -/
theorem eq_of_mod_eq {P r r' : ℕ} (hr : 1 ≤ r) (hrP : r ≤ P) (hr' : 1 ≤ r') (hrP' : r' ≤ P)
    (h : r % P = r' % P) : r = r' := by
  rcases hrP.lt_or_eq with hlt | rfl <;> rcases hrP'.lt_or_eq with hlt' | heq'
  · rwa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at h
  · rw [Nat.mod_eq_of_lt hlt, heq', Nat.mod_self] at h; omega
  · rw [Nat.mod_self, Nat.mod_eq_of_lt hlt'] at h; omega
  · omega

end ZetaSieve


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
  simp only [Nat.cast_ofNat]
  norm_num
  ring

end ZetaSieve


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
      rw [hΦ, Set.indicator_of_notMem (show (m, n, r) ∉ triples from hr)]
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
    apply Set.indicator_of_notMem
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


/-!
# Audit: no `sorry` and no extra axioms

This file proves nothing.  When it is compiled it inspects every declaration of the project
and stops the build with an error unless both of the following hold.

* No declaration contains a `sorry`, and no theorem depends on one.
* The project uses no axioms other than Lean's three standard ones (`propext`,
  `Classical.choice`, `Quot.sound`).  In particular there is no `native_decide`.

It then prints the numbers.
-/

open Lean Elab Command

namespace ZetaSieveAudit

def isProject (n : Name) : Bool := (`ZetaSieve).isPrefixOf n

def valueOf (ci : ConstantInfo) : Option Expr :=
  match ci with
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

def usedConstants (ci : ConstantInfo) : Array Name :=
  match valueOf ci with
  | some v => ci.type.getUsedConstants ++ v.getUsedConstants
  | none => ci.type.getUsedConstants

/-- Does the declaration depend on a `sorry`, directly or through other declarations of the
project?  (Mathlib contains no `sorry`, so only project declarations need to be followed.) -/
partial def reachesSorry (env : Environment) (n : Name) :
    StateM (Std.HashMap Name Bool) Bool := do
  if n == ``sorryAx then return true
  if !isProject n then return false
  if let some b := (← get)[n]? then return b
  modify fun m => m.insert n false
  let some ci := env.find? n | return false
  let mut res := false
  for c in usedConstants ci do
    if ← reachesSorry env c then res := true
  modify fun m => m.insert n res
  return res

structure AxState where
  visited : NameSet := {}
  axioms : Array Name := #[]

/-- Collect every axiom that the declaration depends on (through Mathlib as well). -/
partial def collectAx (env : Environment) (c : Name) : StateM AxState Unit := do
  if (← get).visited.contains c then return
  modify fun s => { s with visited := s.visited.insert c }
  let collectExpr (e : Expr) : StateM AxState Unit := e.getUsedConstants.forM (collectAx env)
  match env.find? c with
  | some (.axiomInfo _) => modify fun s => { s with axioms := s.axioms.push c }
  | some (.defnInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.thmInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.opaqueInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo v) => collectExpr v.type
  | some (.recInfo v) => collectExpr v.type
  | some (.inductInfo v) => collectExpr v.type *> v.ctors.forM (collectAx env)
  | none => pure ()

end ZetaSieveAudit

open ZetaSieveAudit in
run_cmd do
  let env ← getEnv
  let names : Array Name :=
    env.constants.fold (fun acc n _ => if isProject n then acc.push n else acc) #[]
  let isThm (n : Name) : Bool :=
    !n.isInternal && (match env.find? n with | some (.thmInfo _) => true | _ => false)
  -- equation lemmas that Lean generates for the definitions (`S.eq_1`, `prm.eq_def`,
  -- `S.match_1.congr_eq_1`, ...)
  let isEqn (n : Name) : Bool := match n with
    | .str _ s => s == "eq_def" || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit) ||
        (s.startsWith "congr_eq_" && (s.drop 9).all Char.isDigit)
    | _ => false
  let thms := names.filter fun n => isThm n && !isEqn n
  -- 1. no declaration depends on a `sorry`
  let (flags, _) := Id.run ((names.mapM (reachesSorry env)).run {})
  let withSorry := (((names.zip flags).filter (·.2)).map (·.1)).qsort Name.lt
  unless withSorry.isEmpty do
    throwError "declarations that contain or depend on a sorry: {withSorry}"
  -- 2. the axioms (starting from the declarations written in the source files; names that
  --    the compiler generates for executable code are not part of any proof)
  let roots := names.filter fun n => !n.isInternal
  let (_, st) := Id.run ((roots.forM (collectAx env)).run {})
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := st.axioms.filter fun a => !allowed.contains a
  unless bad.isEmpty do
    throwError "unexpected axioms: {bad}"
  logInfo m!"AUDIT: {thms.size} theorems, all proved without sorry. \
    Axioms used by the whole project: {st.axioms.qsort Name.lt}"

#print axioms ZetaSieve.S_eq
#print axioms ZetaSieve.riemannZeta_eq_sieve
#print axioms ZetaSieve.zeta_sieve_hasSum
#print axioms ZetaSieve.dirichletEta_eq_sieve''
#print axioms ZetaSieve.not_summable_eta_sieve_zero
#print axioms ZetaSieve.card_wheel_eq_prod
#print axioms ZetaSieve.prime_modEq_wheel
