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
