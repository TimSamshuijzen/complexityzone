import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic

/-!
# Conventions: the primes `p_n` and the primorial `p_n#`

Paper: Tim Samshuijzen, *The Hardy-Littlewood k-Tuple Conjecture in the Distribution of
Numbers Coprime with the Primorial* (January 2025, revision July 2026; until December 2026
the title began with "Proof of").

* `prm n` is the paper's `p_n`, with the paper's convention `p_0 = 1`
  ("We can regard 1 as the zeroth prime").  So `prm 1 = 2`, `prm 2 = 3`, `prm 3 = 5`, ...
* `primorial (prm n)` (Mathlib's `primorial`) is the paper's `p_n#`.

Everything in this file is proved.
-/

namespace BitstringSieve

/-- The paper's `p_n`, with `p_0 = 1`. -/
noncomputable def prm : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.nth Nat.Prime n

@[simp] theorem prm_zero : prm 0 = 1 := rfl

theorem prm_succ (n : ℕ) : prm (n + 1) = Nat.nth Nat.Prime n := rfl

theorem prm_succ_prime (n : ℕ) : (prm (n + 1)).Prime := Nat.prime_nth_prime n

theorem prm_prime {n : ℕ} (hn : 1 ≤ n) : (prm n).Prime := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact prm_succ_prime m

theorem prm_lt_succ (n : ℕ) : prm n < prm (n + 1) := by
  cases n with
  | zero => exact (prm_succ_prime 0).one_lt
  | succ m => exact Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self m)

theorem prm_strictMono : StrictMono prm := strictMono_nat_of_lt_succ prm_lt_succ

theorem prm_pos (n : ℕ) : 0 < prm n := by
  cases n with
  | zero => simp
  | succ m => exact (prm_succ_prime m).pos

/-- `p_n ≥ n + 1`. -/
theorem lt_prm (n : ℕ) : n < prm n := by
  induction n with
  | zero => simp
  | succ m ih => have := prm_lt_succ m; omega

/-- There is no prime strictly between `p_n` and `p_{n+1}`. -/
theorem prm_succ_le_of_prime {n r : ℕ} (hr : r.Prime) (h : prm n < r) : prm (n + 1) ≤ r := by
  have hr' : Nat.nth Nat.Prime (Nat.count Nat.Prime r) = r := Nat.nth_count hr
  have hstrict := Nat.nth_strictMono Nat.infinite_setOf_prime
  calc prm (n + 1) = Nat.nth Nat.Prime n := rfl
    _ ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime r) := by
        apply hstrict.monotone
        cases n with
        | zero => exact Nat.zero_le _
        | succ m =>
          have h' : Nat.nth Nat.Prime m < Nat.nth Nat.Prime (Nat.count Nat.Prime r) := by
            rw [hr']; exact h
          exact Nat.succ_le_of_lt (hstrict.lt_iff_lt.mp h')
    _ = r := hr'

/-- Every prime is some `p_n` with `n ≥ 1`. -/
theorem exists_prm_eq {r : ℕ} (hr : r.Prime) : ∃ n, prm (n + 1) = r :=
  ⟨Nat.count Nat.Prime r, Nat.nth_count hr⟩

theorem prm_one : prm 1 = 2 := by
  have h1 : prm 1 ≤ 2 := prm_succ_le_of_prime Nat.prime_two (by simp)
  have h2 : 2 ≤ prm 1 := (prm_succ_prime 0).two_le
  omega

theorem prm_two : prm 2 = 3 := by
  have h1 : prm 2 ≤ 3 := prm_succ_le_of_prime Nat.prime_three (by rw [prm_one]; norm_num)
  have h2 : prm 1 < prm 2 := prm_lt_succ 1
  rw [prm_one] at h2
  omega

theorem prm_three : prm 3 = 5 := by
  have h1 : prm 3 ≤ 5 := prm_succ_le_of_prime Nat.prime_five (by rw [prm_two]; norm_num)
  have h2 : prm 2 < prm 3 := prm_lt_succ 2
  rw [prm_two] at h2
  have h3 : (prm 3).Prime := prm_succ_prime 2
  have h4 : prm 3 ≠ 4 := fun h => by rw [h] at h3; exact absurd h3 (by norm_num)
  omega

/-! ### The primorial -/

/-- A prime divides `z#` exactly when it is at most `z`. -/
theorem prime_dvd_primorial_iff {r z : ℕ} (hr : r.Prime) : r ∣ primorial z ↔ r ≤ z := by
  constructor
  · intro h
    unfold primorial at h
    obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finset_prod_iff (Nat.prime_iff.mp hr) _).mp h
    rw [Finset.mem_filter, Finset.mem_range] at hq
    have := (Nat.prime_dvd_prime_iff_eq hr hq.2).mp hrq
    omega
  · intro h
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr⟩)

/-- Being coprime with `z#` means having no prime factor `≤ z`. -/
theorem coprime_primorial_iff {m z : ℕ} :
    Nat.Coprime m (primorial z) ↔ ∀ r, r.Prime → r ≤ z → ¬r ∣ m := by
  constructor
  · intro h r hr hrz hdvd
    have h1 : r ∣ Nat.gcd m (primorial z) :=
      Nat.dvd_gcd hdvd ((prime_dvd_primorial_iff hr).mpr hrz)
    rw [h.gcd_eq_one] at h1
    exact hr.one_lt.ne' (Nat.dvd_one.mp h1)
  · intro h
    by_contra hne
    have hp : (Nat.gcd m (primorial z)).minFac.Prime := Nat.minFac_prime hne
    have hdm : (Nat.gcd m (primorial z)).minFac ∣ m :=
      (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hdp : (Nat.gcd m (primorial z)).minFac ∣ primorial z :=
      (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    exact h _ hp ((prime_dvd_primorial_iff hp).mp hdp) hdm

theorem primorial_one : primorial 1 = 1 := by
  unfold primorial
  apply Finset.prod_eq_one
  intro p hp
  rw [Finset.mem_filter, Finset.mem_range] at hp
  have := hp.2.two_le
  omega

/-- `p_{n+1}# = p_n# · p_{n+1}`. -/
theorem primorial_prm_succ (n : ℕ) :
    primorial (prm (n + 1)) = primorial (prm n) * prm (n + 1) := by
  have hq := prm_succ_prime n
  have hlt := prm_lt_succ n
  have hset : (Finset.range (prm (n + 1) + 1)).filter Nat.Prime =
      insert (prm (n + 1)) ((Finset.range (prm n + 1)).filter Nat.Prime) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hr, hrp⟩
      by_cases hrq : r = prm (n + 1)
      · exact Or.inl hrq
      · right
        refine ⟨?_, hrp⟩
        by_contra hcon
        have := prm_succ_le_of_prime hrp (by omega : prm n < r)
        omega
    · rintro (rfl | ⟨hr, hrp⟩)
      · exact ⟨by omega, hq⟩
      · exact ⟨by omega, hrp⟩
  have hnotin : prm (n + 1) ∉ (Finset.range (prm n + 1)).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_range, not_and]
    intro h
    omega
  unfold primorial
  rw [hset, Finset.prod_insert hnotin, mul_comm]

theorem primorial_prm_zero : primorial (prm 0) = 1 := by rw [prm_zero, primorial_one]

theorem primorial_prm_one : primorial (prm 1) = 2 := by
  rw [primorial_prm_succ, primorial_prm_zero, prm_one]

theorem primorial_prm_two : primorial (prm 2) = 6 := by
  rw [primorial_prm_succ, primorial_prm_one, prm_two]

theorem primorial_prm_three : primorial (prm 3) = 30 := by
  rw [primorial_prm_succ, primorial_prm_two, prm_three]

/-- `p_{n+1}` does not divide `p_n#`. -/
theorem coprime_prm_succ_primorial (n : ℕ) :
    Nat.Coprime (prm (n + 1)) (primorial (prm n)) := by
  rw [(prm_succ_prime n).coprime_iff_not_dvd, prime_dvd_primorial_iff (prm_succ_prime n)]
  have := prm_lt_succ n
  omega

/-- Every `m` with `2 ≤ m < p_{n+1}` shares a prime factor with `p_n#`. -/
theorem not_coprime_primorial_of_lt {n m : ℕ} (h2 : 2 ≤ m) (hm : m < prm (n + 1)) :
    ¬Nat.Coprime m (primorial (prm n)) := by
  intro hc
  have hp : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
  have hle : Nat.minFac m ≤ m := Nat.minFac_le (by omega)
  have hpn : Nat.minFac m ≤ prm n := by
    by_contra hcon
    have := prm_succ_le_of_prime hp (by omega : prm n < Nat.minFac m)
    omega
  exact coprime_primorial_iff.mp hc _ hp hpn (Nat.minFac_dvd m)

/-- `p_{n+1} ≤ p_n# + 1` (with equality only for `n = 0, 1`); uses Bertrand's postulate. -/
theorem prm_succ_le_primorial_succ (n : ℕ) : prm (n + 1) ≤ primorial (prm n) + 1 := by
  match n with
  | 0 => rw [prm_one, primorial_prm_zero]
  | 1 => rw [prm_two, primorial_prm_one]
  | n + 2 =>
    show prm (n + 3) ≤ primorial (prm (n + 2)) + 1
    obtain ⟨r, hr, hlt, hle⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (prm (n + 2)) (prm_pos _).ne'
    have h1 : prm (n + 3) ≤ r := prm_succ_le_of_prime hr hlt
    have h2 : 2 * prm (n + 2) ≤ primorial (prm (n + 2)) := by
      rw [primorial_prm_succ]
      have hdvd : 2 ∣ primorial (prm (n + 1)) :=
        (prime_dvd_primorial_iff Nat.prime_two).mpr (prm_succ_prime n).two_le
      exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (primorial_pos _) hdvd)
    omega

end BitstringSieve
