import BitstringSieve.SieveBound

/-!
# Section 6: at the border of candidate prime elimination

* `prime_of_candidate_lt_sq`: a candidate prime of `S_{p_n}` after index 1 and before
  `p_{n+1}²` is a prime ("definite primes").
* `windowStarts H n`: the candidate tuples of `S_{p_n}` between `p_n²` and `p_{n+1}²`;
  `prime_of_windowStart` and `windowStarts_eq`: these are exactly the prime tuples there.
* `expectedCount H n`: the paper's `A_{k,p_n}` (equation (12)).
* `expectedCount_tendsto_atTop`: **equations (11) and (13)**, `A_{k,p_n} → ∞`.

Everything in this file is proved.  What is *not* here, because the paper does not prove
it, is any relation between the actual count `(windowStarts H n).card` and the expected
count `expectedCount H n`: see `Main.lean`.
-/

open scoped BigOperators Topology
open Filter

namespace BitstringSieve

/-- **Section 6**: in `S_{p_n}`, a candidate prime `a` with `1 < a < p_{n+1}²` is a prime. -/
theorem prime_of_candidate_lt_sq {n a : ℕ} (ha : 1 < a) (hlt : a < prm (n + 1) ^ 2)
    (hc : Nat.Coprime a (primorial (prm n))) : a.Prime := by
  by_contra hnot
  have hfac : (Nat.minFac a).Prime := Nat.minFac_prime (by omega)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < a) hnot
  have hlt' : Nat.minFac a < prm (n + 1) := by
    by_contra hcon
    push_neg at hcon
    have := Nat.pow_le_pow_left hcon 2
    omega
  have hle : Nat.minFac a ≤ prm n := by
    by_contra hcon
    have := prm_succ_le_of_prime hfac (by omega : prm n < Nat.minFac a)
    omega
  exact coprime_primorial_iff.mp hc _ hfac hle (Nat.minFac_dvd a)

/-- Conversely, every prime after `p_n` is a candidate prime of `S_{p_n}`. -/
theorem candidate_of_prime {n a : ℕ} (ha : a.Prime) (hlt : prm n < a) :
    Nat.Coprime a (primorial (prm n)) := by
  rw [ha.coprime_iff_not_dvd, prime_dvd_primorial_iff ha]
  omega

/-- The `1`s of `S_{p_n}` between `p_n` and `p_{n+1}²` are exactly the primes. -/
theorem bit_eq_true_iff_prime {n i : ℕ} (h1 : prm n < i) (h2 : i < prm (n + 1) ^ 2)
    (h3 : i ≤ primorial (prm n)) : bit n i = true ↔ i.Prime := by
  have hpos := prm_pos n
  rw [bit_eq_true_iff n i (by omega) h3]
  exact ⟨prime_of_candidate_lt_sq (by omega) h2, fun h => candidate_of_prime h h1⟩

/-! ### The window between `p_n²` and `p_{n+1}²` -/

/-- The largest offset of a pattern. -/
def width (H : Finset ℕ) : ℕ := H.sup id

theorem le_width {H : Finset ℕ} {h : ℕ} (hh : h ∈ H) : h ≤ width H :=
  Finset.le_sup (f := id) hh

/-- The tuple that starts at `a` lies in the `n`-th window: its last member `a + width H`
is in `[p_n², p_{n+1}²)`.  Every tuple lies in exactly one window. -/
def InWindow (H : Finset ℕ) (n a : ℕ) : Prop :=
  prm n ^ 2 ≤ a + width H ∧ a + width H < prm (n + 1) ^ 2

noncomputable instance (H : Finset ℕ) (n a : ℕ) : Decidable (InWindow H n a) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The candidate tuples of `S_{p_n}` in the window between `p_n²` and `p_{n+1}²`. -/
noncomputable def windowStarts (H : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range (prm (n + 1) ^ 2)).filter fun a =>
    2 ≤ a ∧ InWindow H n a ∧ Candidate (primorial (prm n)) H a

/-- The prime tuples in the window between `p_n²` and `p_{n+1}²`. -/
noncomputable def primeWindowStarts (H : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range (prm (n + 1) ^ 2)).filter fun a =>
    2 ≤ a ∧ InWindow H n a ∧ ∀ h ∈ H, (a + h).Prime

theorem mem_windowStarts {H : Finset ℕ} {n a : ℕ} :
    a ∈ windowStarts H n ↔ 2 ≤ a ∧ InWindow H n a ∧ Candidate (primorial (prm n)) H a := by
  unfold windowStarts
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨lt_of_le_of_lt (Nat.le_add_right _ _) h.2.1.2, h⟩

theorem mem_primeWindowStarts {H : Finset ℕ} {n a : ℕ} :
    a ∈ primeWindowStarts H n ↔ 2 ≤ a ∧ InWindow H n a ∧ ∀ h ∈ H, (a + h).Prime := by
  unfold primeWindowStarts
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨lt_of_le_of_lt (Nat.le_add_right _ _) h.2.1.2, h⟩

/-- **Candidate tuples before `p_{n+1}²` are prime tuples.** -/
theorem prime_of_windowStart {H : Finset ℕ} {n a : ℕ} (ha : a ∈ windowStarts H n) :
    ∀ h ∈ H, (a + h).Prime := by
  obtain ⟨h2, hw, hc⟩ := mem_windowStarts.mp ha
  intro h hh
  have := le_width hh
  exact prime_of_candidate_lt_sq (by omega) (by have := hw.2; omega) (hc h hh)

theorem windowStarts_subset (H : Finset ℕ) (n : ℕ) :
    windowStarts H n ⊆ primeWindowStarts H n := by
  intro a ha
  obtain ⟨h2, hw, _⟩ := mem_windowStarts.mp ha
  exact mem_primeWindowStarts.mpr ⟨h2, hw, prime_of_windowStart ha⟩

/-- A prime tuple whose last member is at least `p_n²` is a candidate tuple of `S_{p_n}`,
as soon as `p_n` exceeds the width of the pattern. -/
theorem candidate_of_prime_tuple {H : Finset ℕ} {n a : ℕ} (hn : width H + 2 ≤ prm n)
    (hlow : prm n ^ 2 ≤ a + width H) (hp : ∀ h ∈ H, (a + h).Prime) :
    Candidate (primorial (prm n)) H a := by
  intro h hh
  apply candidate_of_prime (hp h hh)
  have h1 : 2 * prm n ≤ prm n ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- For all large `n`, the candidate tuples in the window are exactly the prime tuples
there: the paper's `π_k(p_{n+1}²) - π_k(p_n²)`. -/
theorem windowStarts_eq {H : Finset ℕ} {n : ℕ} (hn : width H + 2 ≤ prm n) :
    windowStarts H n = primeWindowStarts H n := by
  apply Finset.Subset.antisymm (windowStarts_subset H n)
  intro a ha
  obtain ⟨h2, hw, hp⟩ := mem_primeWindowStarts.mp ha
  exact mem_windowStarts.mpr ⟨h2, hw, candidate_of_prime_tuple hn hw.1 hp⟩

/-! ### The expected number of candidate tuples in the window -/

/-- The paper's `A_{k,p_n}` (equation (12)): the window length times the density of
candidate tuples in the whole bitstring `S_{p_n}`. -/
noncomputable def expectedCount (H : Finset ℕ) (n : ℕ) : ℝ :=
  ((prm (n + 1) : ℝ) ^ 2 - (prm n : ℝ) ^ 2) * rho H (prm n)

/-- Equation (12): `A_{k,p_n} = (p_{n+1}² - p_n²) / G_{p_n,k}`. -/
theorem expectedCount_eq_div_G (H : Finset ℕ) (n : ℕ) :
    expectedCount H n = ((prm (n + 1) : ℝ) ^ 2 - (prm n : ℝ) ^ 2) / G H (prm n) := by
  rw [expectedCount, G_eq_inv_rho, div_div_eq_mul_div, div_one]

/-- **Equations (11) and (13)**: for every admissible pattern, the expected number of
candidate tuples between `p_n²` and `p_{n+1}²` tends to infinity. -/
theorem expectedCount_tendsto_atTop {H : Finset ℕ} (hadm : Admissible H) :
    Tendsto (expectedCount H) atTop atTop := by
  have h := (tendsto_mul_rho hadm).comp prm_strictMono.tendsto_atTop
  refine tendsto_atTop_mono (fun n => ?_) h
  simp only [Function.comp, expectedCount]
  have hlt : (prm n : ℝ) + 1 ≤ prm (n + 1) := by exact_mod_cast prm_lt_succ n
  have hp : (0 : ℝ) ≤ prm n := Nat.cast_nonneg _
  apply mul_le_mul_of_nonneg_right _ (rho_nonneg H (prm n))
  nlinarith

end BitstringSieve
