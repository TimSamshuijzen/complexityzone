import BitstringSieve.RowBalance
import BitstringSieve.SingularSeries

/-!
# Sections 6, 8 and 9: the final step of the paper

Everything up to here is proved: the bitstring sieve generates the primes, the candidate
tuples are counted exactly, the densities and their limits are as the paper says, the
expected number `A_{k,p_n}` of candidate tuples between `p_n²` and `p_{n+1}²` tends to
infinity, candidate tuples before `p_{n+1}²` are prime tuples, and every row of the
bitmatrix gets its fair share of eliminations.

What the paper needs in addition is that the *actual* number of candidate tuples between
`p_n²` and `p_{n+1}²` follows the *expected* number.  The paper argues for this in words
("statistically representative", "no mechanism"); it is not a consequence of the statements
above.  This file makes the missing step precise.

* `StatisticallyRepresentative H`: the paper's `≈` in equations (10) and (12), read as
  "actual / expected → 1".
* `WindowSupply H`: the weakest statement that is enough: infinitely many of the windows
  contain at least one candidate tuple.
* `windowSupply_of_representative`, `infinitelyMany_of_windowSupply`: the paper's argument
  from that point on is valid, and it is proved here.
* `windowSupply_iff`: `WindowSupply H` is *equivalent* to "there are infinitely many prime
  tuples with pattern `H`".  So the missing step is exactly as hard as the conjecture.

## The `sorry`s

There are three, and they are all in this file.

1. `eliminator_mean_half` – equation (15).  Stated in the paper without proof.  Not used by
   anything else: equation (16) is proved without it in `RowBalance.lean`.
2. `window_supply` – the missing step.  By `windowSupply_iff` it is equivalent to the
   infinitude of prime tuples for every admissible pattern.
3. `hardy_littlewood_asymptotic` – the conjecture of the title in its quantitative form.
   The constant in it is not part of the `sorry`: it exists and it is positive
   (`SingularSeries.lean`).

`infinitely_many_prime_tuples` and `twin_prime_conjecture` depend on the second `sorry`,
`twin_prime_asymptotic` on the third.  Nothing else in the project depends on a `sorry`;
`Audit.lean` checks this.
-/

open scoped BigOperators Topology
open Filter

namespace BitstringSieve

/-! ### The statements -/

/-- There are infinitely many prime tuples with pattern `H`: beyond every bound `B` there is
a start `a` such that `a + h` is prime for every offset `h` of the pattern. -/
def InfinitelyManyPrimeTuples (H : Finset ℕ) : Prop :=
  ∀ B : ℕ, ∃ a, B ≤ a ∧ ∀ h ∈ H, (a + h).Prime

/-- Infinitely many of the windows between `p_n²` and `p_{n+1}²` contain a candidate tuple
of the bitstring `S_{p_n}`. -/
def WindowSupply (H : Finset ℕ) : Prop :=
  ∀ N : ℕ, ∃ n, N ≤ n ∧ (windowStarts H n).Nonempty

/-- The paper's assumption, equations (10) and (12) read as an asymptotic equality: the
number of candidate tuples between `p_n²` and `p_{n+1}²` is asymptotically the expected
number `A_{k,p_n}`.

This is a definition, not a theorem, and it should not be made into one: for single primes
(`H = {0}`) the prime number theorem and Mertens' theorem show that, on average over `n`,
the ratio tends to `e^γ / 2 ≈ 0.89`, not to `1`.  See the README. -/
def StatisticallyRepresentative (H : Finset ℕ) : Prop :=
  Tendsto (fun n : ℕ => ((windowStarts H n).card : ℝ) / expectedCount H n) atTop (𝓝 1)

/-! ### The part of the final argument that is valid -/

/-- If the windows are statistically representative, then infinitely many of them contain a
candidate tuple. -/
theorem windowSupply_of_representative {H : Finset ℕ} (h : StatisticallyRepresentative H) :
    WindowSupply H := by
  intro N
  have hev : ∀ᶠ n : ℕ in atTop,
      (0 : ℝ) < ((windowStarts H n).card : ℝ) / expectedCount H n :=
    h.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨n, hpos, hn⟩ := (hev.and (eventually_ge_atTop N)).exists
  refine ⟨n, hn, Finset.card_pos.mp ?_⟩
  by_contra hcon
  have h0 : (windowStarts H n).card = 0 := by omega
  rw [h0] at hpos
  simp at hpos

/-- A candidate tuple before `p_{n+1}²` is a prime tuple, so a supply of candidate tuples in
the windows gives infinitely many prime tuples. -/
theorem infinitelyMany_of_windowSupply {H : Finset ℕ} (h : WindowSupply H) :
    InfinitelyManyPrimeTuples H := by
  intro B
  obtain ⟨n, hn, a, ha⟩ := h (B + width H)
  refine ⟨a, ?_, prime_of_windowStart ha⟩
  obtain ⟨_, hw, _⟩ := mem_windowStarts.mp ha
  have h1 := lt_prm n
  have h2 : prm n ≤ prm n ^ 2 := Nat.le_self_pow (by norm_num) _
  have h3 := hw.1
  omega

/-- Conversely: every prime tuple lies in one of the windows, where it is a candidate
tuple. -/
theorem windowSupply_of_infinitelyMany {H : Finset ℕ} (h : InfinitelyManyPrimeTuples H) :
    WindowSupply H := by
  classical
  intro N
  obtain ⟨a, haB, hp⟩ := h (prm (N + width H + 2) ^ 2)
  have hex : ∃ k, a + width H < prm (k + 1) ^ 2 := by
    refine ⟨a + width H, ?_⟩
    have h1 := lt_prm (a + width H + 1)
    have h2 : prm (a + width H + 1) ≤ prm (a + width H + 1) ^ 2 :=
      Nat.le_self_pow (by norm_num) _
    omega
  have hspec : a + width H < prm (Nat.find hex + 1) ^ 2 := Nat.find_spec hex
  have hmle : N + width H + 2 ≤ Nat.find hex := by
    by_contra hcon
    have h1 : prm (Nat.find hex + 1) ≤ prm (N + width H + 2) :=
      prm_strictMono.monotone (by omega)
    have h2 := Nat.pow_le_pow_left h1 2
    omega
  have hlow : prm (Nat.find hex) ^ 2 ≤ a + width H := by
    by_contra hcon
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin := Nat.find_min hex (m := j) (by omega)
    rw [hj] at hcon
    exact hmin (by omega)
  have h3 := lt_prm (N + width H + 2)
  have h4 : prm (N + width H + 2) ≤ prm (Nat.find hex) := prm_strictMono.monotone hmle
  have h5 : prm (N + width H + 2) ≤ prm (N + width H + 2) ^ 2 :=
    Nat.le_self_pow (by norm_num) _
  refine ⟨Nat.find hex, by omega, a, mem_windowStarts.mpr
    ⟨by omega, ⟨hlow, hspec⟩, candidate_of_prime_tuple (by omega) hlow hp⟩⟩

/-- **The missing step is equivalent to the conclusion.**  "Infinitely many windows contain
a candidate tuple" says the same as "there are infinitely many prime tuples". -/
theorem windowSupply_iff (H : Finset ℕ) : WindowSupply H ↔ InfinitelyManyPrimeTuples H :=
  ⟨infinitelyMany_of_windowSupply, windowSupply_of_infinitelyMany⟩

/-- For single primes the missing step is true, because there are infinitely many primes
(Euclid).  For patterns with two or more offsets no proof is known. -/
theorem window_supply_single : WindowSupply {0} := by
  apply windowSupply_of_infinitelyMany
  intro B
  obtain ⟨p, hB, hp⟩ := Nat.exists_infinite_primes B
  exact ⟨p, hB, by simpa using hp⟩

/-- **The paper's argument as a conditional theorem.**  If the region between `p_n²` and
`p_{n+1}²` is statistically representative of the whole bitstring, then there are infinitely
many prime tuples. -/
theorem infinitelyMany_of_representative {H : Finset ℕ} (h : StatisticallyRepresentative H) :
    InfinitelyManyPrimeTuples H :=
  infinitelyMany_of_windowSupply (windowSupply_of_representative h)

/-! ### Sorry 1: equation (15) -/

/-- **Equation (15)** (`sorry`): the average of `J_{p_q} / p_q` over the first `n` primes
tends to `1/2`.

The paper justifies this by a comparison with throwing dice.  It is an equidistribution
statement about the residues of `-(p_{n-1}#)⁻¹` modulo `p_n`, and no proof is known.
Nothing depends on it: equation (16) is proved without it (`rowElims_ratio_tendsto`). -/
theorem eliminator_mean_half :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.Icc 1 n, (J (prm i) (primorial (prm (i - 1))) : ℝ) / prm i) / n)
      atTop (𝓝 (1 / 2)) := by
  sorry

/-! ### Sorry 2: the missing step -/

/-- **The missing step** (`sorry`): for an admissible pattern, infinitely many of the
windows between `p_n²` and `p_{n+1}²` contain a candidate tuple of `S_{p_n}`.

This is where the paper says "statistically representative" and "there is no mechanism".
The proved facts do not give it: `expectedCount_tendsto_atTop` is about the average over the
whole period `p_n#`, and the window is a vanishing part of that period.  By
`windowSupply_iff` the statement is equivalent to the conclusion. -/
theorem window_supply (H : Finset ℕ) (hadm : Admissible H) : WindowSupply H := by
  sorry

/-- **Infinitely many prime tuples** for every admissible pattern.  Depends on the `sorry`
in `window_supply`. -/
theorem infinitely_many_prime_tuples (H : Finset ℕ) (hadm : Admissible H) :
    InfinitelyManyPrimeTuples H :=
  infinitelyMany_of_windowSupply (window_supply H hadm)

/-- **The twin prime conjecture.**  Depends on the `sorry` in `window_supply`. -/
theorem twin_prime_conjecture : ∀ B : ℕ, ∃ p, B ≤ p ∧ p.Prime ∧ (p + 2).Prime := by
  intro B
  obtain ⟨a, ha, hp⟩ := infinitely_many_prime_tuples {0, 2} twins_admissible B
  exact ⟨a, ha, by simpa using hp 0 (by simp), hp 2 (by simp)⟩

/-! ### Sorry 3: the asymptotic frequency -/

/-- The number of prime tuples with pattern `H` that start at or before `x`. -/
def tupleCount (H : Finset ℕ) (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter fun a => ∀ h ∈ H, (a + h).Prime).card

/-- **The Hardy–Littlewood k-tuple conjecture** (`sorry`): the number of prime tuples with
pattern `H` up to `x` is asymptotically `𝔖(H) · x / (log x)^k`.

The constant `𝔖(H) = singularSeries H` is the limit of the ratio of densities `ρ_H / ρ_1^k`
(the paper's `G_{p_n,1}^k / G_{p_n,k}`, equation (9)).  That this limit exists and is
positive is proved (`singularPartial_tendsto`, `singularSeries_pos`), so the `sorry` is only
about the count.  For single primes the constant is `1` (`singularSeries_single`) and the
statement is the prime number theorem. -/
theorem hardy_littlewood_asymptotic (H : Finset ℕ) (hne : H.Nonempty) (hadm : Admissible H) :
    Tendsto (fun x : ℕ =>
      (tupleCount H x : ℝ) / (singularSeries H * x / Real.log x ^ H.card)) atTop (𝓝 1) := by
  sorry

/-- **The twin prime asymptotic** `π₂(x) ~ 2 · C₂ · x / (log x)²`.  Depends on the `sorry`
in `hardy_littlewood_asymptotic`. -/
theorem twin_prime_asymptotic :
    Tendsto (fun x : ℕ =>
      (tupleCount {0, 2} x : ℝ) / (2 * twinConstant * x / Real.log x ^ 2)) atTop (𝓝 1) := by
  have h := hardy_littlewood_asymptotic {0, 2} ⟨0, by simp⟩ twins_admissible
  have hcard : ({0, 2} : Finset ℕ).card = 2 := by decide
  rw [singularSeries_twin, hcard] at h
  exact h

end BitstringSieve
