import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import BitstringSieve.Tests
import BitstringSieve.SingularSeries

/-!
# Sections 6, 8 and 9: the final step of the paper, as a hypothesis

Everything up to here is proved: the bitstring sieve generates the primes, the candidate
tuples are counted exactly, the densities and their limits are as the paper says, the
expected number `A_{k,p_n}` of candidate tuples between `p_n²` and `p_{n+1}²` tends to
infinity, candidate tuples before `p_{n+1}²` are prime tuples, and every row of the
bitmatrix gets its fair share of eliminations.

What the paper needs in addition is that the *actual* number of candidate tuples between
`p_n²` and `p_{n+1}²` follows the *expected* number.  That is not a consequence of the
statements above (see `Tests.lean`), and no proof of it is known.  So it is not a theorem of
this project and it is not a `sorry` either: it is a **hypothesis**, a definition of type
`Prop`.  This file states it in five strengths and proves what follows from each.

## The hypotheses (definitions, not proved)

From strong to weak:

* `StatisticallyRepresentative H`: the paper's `≈` in equations (10) and (12), read as
  "actual / expected → 1" for the single windows.  It is `WindowRatio H 1`.
* `WindowRatio H c`: "actual / expected → c" for the single windows.
* `AverageWindowRatio H c`: the same for the sums over the first `N` windows.  This is the
  form that can be true: for single primes it is a theorem of number theory with
  `c = e^γ / 2` (not formalized here), and for `c = (e^γ / 2)^k` it says the same as the
  Hardy–Littlewood conjecture.
* `WindowLowerBound H`: infinitely many windows contain at least a fixed positive fraction
  of the expected number.
* `WindowSupply H`: infinitely many windows contain at least one candidate tuple.

And the conjecture of the title: `HardyLittlewood H`.

## What is proved about them

* `averageWindowRatio_of_windowRatio`: the form for single windows implies the averaged
  form (for an admissible pattern).
* `windowSupply_of_windowRatio`, `windowSupply_of_averageWindowRatio`,
  `windowSupply_of_windowLowerBound`: each hypothesis with `c > 0` gives `WindowSupply H`.
* `infinitelyMany_of_windowSupply`: `WindowSupply H` gives infinitely many prime tuples.
  **This is the paper's argument from that point on, and it is valid.**
* `windowSupply_iff`: `WindowSupply H` is *equivalent* to "there are infinitely many prime
  tuples with pattern `H`".  So the weakest hypothesis is exactly as hard as the conjecture.
* `prime_between_squares_of_windowRatio`: for single primes, the form for single windows
  implies that there is a prime between `p_n²` and `p_{n+1}²` for all large `n`.  That is an
  open problem (it is weaker than Brocard's conjecture and stronger than what the Riemann
  hypothesis gives).  So the hypothesis for single windows is too strong, already for
  `k = 1`; the averaged form is the right one.
* `primes_between_squares_of_windowRatio`, `brocard_of_windowRatio`: it implies more: the
  number of primes between `p_n²` and `p_{n+1}²` tends to infinity, so Brocard's conjecture
  (at least four primes there) holds for all large `n`.
* `infinitelyMany_of_hardyLittlewood`: the asymptotic frequency gives infinitely many prime
  tuples.

## History

Until 4 December 2026 the weakest hypothesis and the conjecture were theorems with a
`sorry` (`window_supply`, `hardy_littlewood_asymptotic`), and three theorems depended on
them.  The project has no `sorry` now; `Audit.lean` checks this.  That does **not** mean that
the conjecture is proved: the statements that were `sorry`s are hypotheses now, and every
theorem about prime tuples in this file has one of them as an assumption.
-/

open scoped BigOperators Topology
open Filter Asymptotics

namespace BitstringSieve

/-! ### The conclusions -/

/-- There are infinitely many prime tuples with pattern `H`: beyond every bound `B` there is
a start `a` such that `a + h` is prime for every offset `h` of the pattern. -/
def InfinitelyManyPrimeTuples (H : Finset ℕ) : Prop :=
  ∀ B : ℕ, ∃ a, B ≤ a ∧ ∀ h ∈ H, (a + h).Prime

/-- The number of prime tuples with pattern `H` that start at or before `x`. -/
def tupleCount (H : Finset ℕ) (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter fun a => ∀ h ∈ H, (a + h).Prime).card

/-- **The Hardy–Littlewood k-tuple conjecture** for the pattern `H` (a definition, not a
theorem): the number of prime tuples up to `x` is asymptotically `𝔖(H) · x / (log x)^k`.

The constant `𝔖(H) = singularSeries H` is the limit of the ratio of densities `ρ_H / ρ_1^k`
(the paper's `G_{p_n,1}^k / G_{p_n,k}`, equation (9)).  That this limit exists and is
positive is proved (`singularPartial_tendsto`, `singularSeries_pos`).  For single primes the
constant is `1` (`singularSeries_single`) and the statement is the prime number theorem. -/
def HardyLittlewood (H : Finset ℕ) : Prop :=
  Tendsto (fun x : ℕ =>
    (tupleCount H x : ℝ) / (singularSeries H * x / Real.log x ^ H.card)) atTop (𝓝 1)

/-! ### The hypotheses about the window -/

/-- Infinitely many of the windows between `p_n²` and `p_{n+1}²` contain a candidate tuple
of the bitstring `S_{p_n}`.  (A definition, not a theorem.) -/
def WindowSupply (H : Finset ℕ) : Prop :=
  ∀ N : ℕ, ∃ n, N ≤ n ∧ (windowStarts H n).Nonempty

/-- Infinitely many of the windows contain at least a fixed positive fraction `c` of the
expected number `A_{k,p_n}` of candidate tuples.  (A definition, not a theorem.) -/
def WindowLowerBound (H : Finset ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop, c * expectedCount H n ≤ ((windowStarts H n).card : ℝ)

/-- For the single windows: the number of candidate tuples between `p_n²` and `p_{n+1}²`,
divided by the expected number `A_{k,p_n}`, tends to `c`.  (A definition, not a theorem.) -/
def WindowRatio (H : Finset ℕ) (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => ((windowStarts H n).card : ℝ) / expectedCount H n) atTop (𝓝 c)

/-- The paper's assumption, equations (10) and (12) read as an asymptotic equality: the
number of candidate tuples between `p_n²` and `p_{n+1}²` is asymptotically the expected
number `A_{k,p_n}`.

This is a definition, not a theorem, and it should not be made into one: for single primes
(`H = {0}`) the prime number theorem and Mertens' theorem show that, on average over `n`,
the ratio tends to `e^γ / 2 ≈ 0.89`, not to `1`.  See the README. -/
def StatisticallyRepresentative (H : Finset ℕ) : Prop :=
  Tendsto (fun n : ℕ => ((windowStarts H n).card : ℝ) / expectedCount H n) atTop (𝓝 1)

theorem statisticallyRepresentative_iff (H : Finset ℕ) :
    StatisticallyRepresentative H ↔ WindowRatio H 1 := Iff.rfl

/-- On average over the windows: the number of candidate tuples in the first `N` windows,
divided by the sum of the expected numbers `A_{k,p_n}` of those windows, tends to `c`.
(A definition, not a theorem.)

This is the **Hypothesis of Section 9 of the paper** (equation (16)): the paper's "on
average, statistically representative", with a constant.  The paper writes the numerator as
`π_k(p_{n+1}²)`, the number of prime tuples before `p_{n+1}²`.  That differs from the sum
here by a bounded number (the difference is not formalized), which does not change the
limit, because the denominator tends to infinity (`tendsto_sum_expectedCount`).  With
`c = (e^γ / 2)^k` the hypothesis says the same as the Hardy–Littlewood conjecture for the
pattern; see the README. -/
def AverageWindowRatio (H : Finset ℕ) (c : ℝ) : Prop :=
  Tendsto (fun N : ℕ =>
    (∑ n ∈ Finset.range N, ((windowStarts H n).card : ℝ)) /
      (∑ n ∈ Finset.range N, expectedCount H n)) atTop (𝓝 c)

/-! ### The expected numbers and their sum -/

theorem expectedCount_nonneg (H : Finset ℕ) (n : ℕ) : 0 ≤ expectedCount H n := by
  rw [expectedCount]
  refine mul_nonneg ?_ (rho_nonneg H (prm n))
  have h : (prm n : ℝ) ≤ prm (n + 1) := by exact_mod_cast (prm_lt_succ n).le
  have h0 : (0 : ℝ) ≤ prm n := Nat.cast_nonneg _
  nlinarith

/-- The sum of the expected numbers over the first `N` windows tends to infinity. -/
theorem tendsto_sum_expectedCount {H : Finset ℕ} (hadm : Admissible H) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, expectedCount H n) atTop atTop := by
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg (expectedCount_nonneg H)]
  intro hs
  exact not_tendsto_nhds_of_tendsto_atTop (expectedCount_tendsto_atTop hadm) 0
    hs.tendsto_atTop_zero

/-! ### From the stronger hypotheses to the weakest -/

/-- If the single windows have a positive limit ratio, then infinitely many of them contain
a candidate tuple. -/
theorem windowSupply_of_windowRatio {H : Finset ℕ} {c : ℝ} (hc : 0 < c)
    (h : WindowRatio H c) : WindowSupply H := by
  intro N
  have hev : ∀ᶠ n : ℕ in atTop,
      (0 : ℝ) < ((windowStarts H n).card : ℝ) / expectedCount H n :=
    h.eventually (lt_mem_nhds hc)
  obtain ⟨n, hpos, hn⟩ := (hev.and (eventually_ge_atTop N)).exists
  refine ⟨n, hn, Finset.card_pos.mp ?_⟩
  by_contra hcon
  have h0 : (windowStarts H n).card = 0 := by omega
  rw [h0] at hpos
  simp at hpos

/-- If the windows are statistically representative, then infinitely many of them contain a
candidate tuple. -/
theorem windowSupply_of_representative {H : Finset ℕ} (h : StatisticallyRepresentative H) :
    WindowSupply H :=
  windowSupply_of_windowRatio one_pos h

/-- A positive limit ratio for the single windows gives the lower bound for (all but
finitely many, so for) infinitely many windows. -/
theorem windowLowerBound_of_windowRatio {H : Finset ℕ} (hadm : Admissible H) {c : ℝ}
    (hc : 0 < c) (h : WindowRatio H c) : WindowLowerBound H := by
  refine ⟨c / 2, by linarith, Eventually.frequently ?_⟩
  have hpos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < expectedCount H n :=
    (expectedCount_tendsto_atTop hadm).eventually_gt_atTop 0
  have hev : ∀ᶠ n : ℕ in atTop,
      c / 2 < ((windowStarts H n).card : ℝ) / expectedCount H n :=
    h.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hpos, hev] with n hp he
  rw [lt_div_iff₀ hp] at he
  exact he.le

/-- A positive fraction of the expected number in infinitely many windows gives a candidate
tuple in infinitely many windows, because the expected number tends to infinity. -/
theorem windowSupply_of_windowLowerBound {H : Finset ℕ} (hadm : Admissible H)
    (h : WindowLowerBound H) : WindowSupply H := by
  obtain ⟨c, hc, hfr⟩ := h
  have hpos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < expectedCount H n :=
    (expectedCount_tendsto_atTop hadm).eventually_gt_atTop 0
  intro N
  obtain ⟨n, ⟨hle, hp⟩, hN⟩ :=
    ((hfr.and_eventually hpos).and_eventually (eventually_ge_atTop N)).exists
  refine ⟨n, hN, Finset.card_pos.mp ?_⟩
  have hlt : (0 : ℝ) < ((windowStarts H n).card : ℝ) := lt_of_lt_of_le (mul_pos hc hp) hle
  exact_mod_cast hlt

/-- **The hypothesis for single windows implies the averaged hypothesis** (a weighted form
of the Stolz–Cesàro theorem; the weights `A_{k,p_n}` are positive from some `n` on and their
sum tends to infinity). -/
theorem averageWindowRatio_of_windowRatio {H : Finset ℕ} (hadm : Admissible H) {c : ℝ}
    (h : WindowRatio H c) : AverageWindowRatio H c := by
  have hbpos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < expectedCount H n :=
    (expectedCount_tendsto_atTop hadm).eventually_gt_atTop 0
  have hsum := tendsto_sum_expectedCount hadm
  have hsumpos : ∀ᶠ N : ℕ in atTop, (0 : ℝ) < ∑ n ∈ Finset.range N, expectedCount H n :=
    hsum.eventually_gt_atTop 0
  have hf : (fun n : ℕ => ((windowStarts H n).card : ℝ) - c * expectedCount H n)
      =o[atTop] fun n : ℕ => expectedCount H n := by
    rw [isLittleO_iff_tendsto']
    · have h2 : Tendsto (fun n : ℕ =>
          ((windowStarts H n).card : ℝ) / expectedCount H n - c) atTop (𝓝 (c - c)) :=
        h.sub tendsto_const_nhds
      rw [sub_self] at h2
      refine h2.congr' ?_
      filter_upwards [hbpos] with n hn
      rw [sub_div, mul_div_assoc, div_self hn.ne', mul_one]
    · filter_upwards [hbpos] with n hn h0
      exact absurd h0 hn.ne'
  have hF := (hf.sum_range (fun n => expectedCount_nonneg H n) hsum).tendsto_div_nhds_zero
  have h3 : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, (((windowStarts H n).card : ℝ) - c * expectedCount H n)) /
        (∑ n ∈ Finset.range N, expectedCount H n) + c) atTop (𝓝 (0 + c)) :=
    hF.add tendsto_const_nhds
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [hsumpos] with N hN
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc, div_self hN.ne',
    mul_one, sub_add_cancel]

/-- **The averaged hypothesis with a positive constant gives a candidate tuple in infinitely
many windows.**  If only finitely many windows contained a candidate tuple, then the sum of
the actual numbers would stay bounded, while the sum of the expected numbers tends to
infinity. -/
theorem windowSupply_of_averageWindowRatio {H : Finset ℕ} (hadm : Admissible H) {c : ℝ}
    (hc : 0 < c) (h : AverageWindowRatio H c) : WindowSupply H := by
  by_contra hns
  have hex : ∃ N₀, ∀ n, N₀ ≤ n → (windowStarts H n).card = 0 := by
    by_contra hcon
    apply hns
    intro N
    by_contra hN
    apply hcon
    refine ⟨N, fun n hn => ?_⟩
    by_contra hcard
    exact hN ⟨n, hn, Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)⟩
  obtain ⟨N₀, hN₀⟩ := hex
  have hconst : ∀ N, N₀ ≤ N →
      ∑ n ∈ Finset.range N, ((windowStarts H n).card : ℝ) =
        ∑ n ∈ Finset.range N₀, ((windowStarts H n).card : ℝ) := by
    intro N hN
    rw [← Finset.sum_range_add_sum_Ico _ hN, add_eq_left]
    apply Finset.sum_eq_zero
    intro n hn
    rw [hN₀ n (Finset.mem_Ico.mp hn).1, Nat.cast_zero]
  have h0 : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, ((windowStarts H n).card : ℝ)) /
        (∑ n ∈ Finset.range N, expectedCount H n)) atTop (𝓝 0) := by
    have hc0 : Tendsto (fun _ : ℕ => ∑ n ∈ Finset.range N₀, ((windowStarts H n).card : ℝ))
        atTop (𝓝 (∑ n ∈ Finset.range N₀, ((windowStarts H n).card : ℝ))) :=
      tendsto_const_nhds
    refine (hc0.div_atTop (tendsto_sum_expectedCount hadm)).congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [hconst N hN]
  have := tendsto_nhds_unique h h0
  linarith

/-! ### The part of the final argument that is valid -/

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

/-- **The weakest hypothesis is equivalent to the conclusion.**  "Infinitely many windows
contain a candidate tuple" says the same as "there are infinitely many prime tuples". -/
theorem windowSupply_iff (H : Finset ℕ) : WindowSupply H ↔ InfinitelyManyPrimeTuples H :=
  ⟨infinitelyMany_of_windowSupply, windowSupply_of_infinitelyMany⟩

/-- For single primes the weakest hypothesis is true, because there are infinitely many
primes (Euclid).  For patterns with two or more offsets no proof is known. -/
theorem window_supply_single : WindowSupply {0} := by
  apply windowSupply_of_infinitelyMany
  intro B
  obtain ⟨p, hB, hp⟩ := Nat.exists_infinite_primes B
  exact ⟨p, hB, by simpa using hp⟩

/-! ### The conditional theorems of the paper -/

/-- **The paper's argument as a conditional theorem.**  If the region between `p_n²` and
`p_{n+1}²` is statistically representative of the whole bitstring, then there are infinitely
many prime tuples. -/
theorem infinitelyMany_of_representative {H : Finset ℕ} (h : StatisticallyRepresentative H) :
    InfinitelyManyPrimeTuples H :=
  infinitelyMany_of_windowSupply (windowSupply_of_representative h)

/-- **The same with the hypothesis that can be true.**  If, on average over the windows,
the actual number of candidate tuples is a positive fraction `c` of the expected number,
then there are infinitely many prime tuples with the pattern `H`. -/
theorem infinitelyMany_of_averageWindowRatio {H : Finset ℕ} (hadm : Admissible H) {c : ℝ}
    (hc : 0 < c) (h : AverageWindowRatio H c) : InfinitelyManyPrimeTuples H :=
  infinitelyMany_of_windowSupply (windowSupply_of_averageWindowRatio hadm hc h)

theorem infinitelyMany_of_windowLowerBound {H : Finset ℕ} (hadm : Admissible H)
    (h : WindowLowerBound H) : InfinitelyManyPrimeTuples H :=
  infinitelyMany_of_windowSupply (windowSupply_of_windowLowerBound hadm h)

/-- For the pattern `{0, 2}`, "infinitely many prime tuples" is the twin prime conjecture in
its usual form. -/
theorem infinitelyMany_twin_iff :
    InfinitelyManyPrimeTuples {0, 2} ↔ ∀ B : ℕ, ∃ p, B ≤ p ∧ p.Prime ∧ (p + 2).Prime := by
  constructor
  · intro h B
    obtain ⟨a, ha, hp⟩ := h B
    exact ⟨a, ha, by simpa using hp 0 (by simp), hp 2 (by simp)⟩
  · intro h B
    obtain ⟨p, hB, hp, hp2⟩ := h B
    refine ⟨p, hB, ?_⟩
    intro h' hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · simpa using hp
    · exact hp2

/-- **The twin prime conjecture, conditionally.**  The hypothesis `WindowSupply {0, 2}` is
*equivalent* to the twin prime conjecture: nothing is gained and nothing is lost. -/
theorem windowSupply_twin_iff :
    WindowSupply {0, 2} ↔ ∀ B : ℕ, ∃ p, B ≤ p ∧ p.Prime ∧ (p + 2).Prime :=
  (windowSupply_iff {0, 2}).trans infinitelyMany_twin_iff

/-- The twin prime conjecture follows from the averaged hypothesis for the pattern `{0, 2}`
with any positive constant. -/
theorem twin_primes_of_averageWindowRatio {c : ℝ} (hc : 0 < c)
    (h : AverageWindowRatio {0, 2} c) : ∀ B : ℕ, ∃ p, B ≤ p ∧ p.Prime ∧ (p + 2).Prime :=
  infinitelyMany_twin_iff.mp (infinitelyMany_of_averageWindowRatio twins_admissible hc h)

/-! ### The hypothesis for single windows is too strong -/

/-- **For single primes, the hypothesis for single windows implies an open problem.**  If
the number of primes between `p_n²` and `p_{n+1}²`, divided by the expected number, tends to
a positive limit, then there is a prime between `p_n²` and `p_{n+1}²` for all large `n`.

Brocard's conjecture (four primes between the squares of consecutive primes) implies that,
and Legendre's conjecture (a prime between consecutive squares) too.  Both are open.  The
Riemann hypothesis is not known to give it: it gives a prime in an interval of length about
`√x · log x` near `x`, and for consecutive primes that are close together the interval
between their squares is shorter, about `4 · √x`. -/
theorem prime_between_squares_of_windowRatio {c : ℝ} (hc : 0 < c) (h : WindowRatio {0} c) :
    ∀ᶠ n : ℕ in atTop, ∃ q, q.Prime ∧ prm n ^ 2 ≤ q ∧ q < prm (n + 1) ^ 2 := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (0 : ℝ) < ((windowStarts {0} n).card : ℝ) / expectedCount {0} n :=
    h.eventually (lt_mem_nhds hc)
  filter_upwards [hev] with n hpos
  have hcard : 0 < (windowStarts {0} n).card := by
    by_contra hcon
    have h0 : (windowStarts {0} n).card = 0 := by omega
    rw [h0] at hpos
    simp at hpos
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hcard
  obtain ⟨_, hw, _⟩ := mem_windowStarts.mp ha
  have hp := prime_of_windowStart ha 0 (by simp)
  have hwidth : width {0} = 0 := by simp [width]
  unfold InWindow at hw
  rw [hwidth] at hw
  exact ⟨a, by simpa using hp, by simpa using hw.1, by simpa using hw.2⟩

/-- If the single windows have a positive limit ratio, then the number of candidate tuples
in the window tends to infinity: it is the ratio times the expected number, and the expected
number tends to infinity (`expectedCount_tendsto_atTop`). -/
theorem windowStarts_card_tendsto_of_windowRatio {H : Finset ℕ} (hadm : Admissible H)
    {c : ℝ} (hc : 0 < c) (h : WindowRatio H c) :
    Tendsto (fun n : ℕ => ((windowStarts H n).card : ℝ)) atTop atTop := by
  have hE := expectedCount_tendsto_atTop hadm
  refine (h.pos_mul_atTop hc hE).congr' ?_
  filter_upwards [hE.eventually_gt_atTop 0] with n hn
  have hne : expectedCount H n ≠ 0 := hn.ne'
  field_simp

/-- **For single primes, the hypothesis for single windows implies much more than one
prime.**  The number of primes between `p_n²` and `p_{n+1}²` exceeds every bound `B`, for
all large `n`.  So `prime_between_squares_of_windowRatio` is an understatement. -/
theorem primes_between_squares_of_windowRatio {c : ℝ} (hc : 0 < c) (h : WindowRatio {0} c)
    (B : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      B ≤ ((Finset.Ico (prm n ^ 2) (prm (n + 1) ^ 2)).filter Nat.Prime).card := by
  have hT := windowStarts_card_tendsto_of_windowRatio single_admissible hc h
  filter_upwards [hT.eventually_ge_atTop (B : ℝ)] with n hn
  have hB : B ≤ (windowStarts {0} n).card := by exact_mod_cast hn
  refine hB.trans (Finset.card_le_card ?_)
  intro a ha
  obtain ⟨_, hw, _⟩ := mem_windowStarts.mp ha
  have hp := prime_of_windowStart ha 0 (by simp)
  have hwidth : width {0} = 0 := by simp [width]
  unfold InWindow at hw
  rw [hwidth] at hw
  rw [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨by simpa using hw.1, by simpa using hw.2⟩, by simpa using hp⟩

/-- **Brocard's conjecture for all large `n`**, from the hypothesis for single windows: at
least four primes between `p_n²` and `p_{n+1}²`.  Brocard's conjecture is open, and so is
the weaker statement with one prime in place of four. -/
theorem brocard_of_windowRatio {c : ℝ} (hc : 0 < c) (h : WindowRatio {0} c) :
    ∀ᶠ n : ℕ in atTop,
      4 ≤ ((Finset.Ico (prm n ^ 2) (prm (n + 1) ^ 2)).filter Nat.Prime).card :=
  primes_between_squares_of_windowRatio hc h 4

/-! ### The asymptotic frequency -/

/-- **The Hardy–Littlewood asymptotic gives infinitely many prime tuples**, for every
admissible pattern: the constant is positive and `x / (log x)^k` tends to infinity. -/
theorem infinitelyMany_of_hardyLittlewood {H : Finset ℕ} (hadm : Admissible H)
    (h : HardyLittlewood H) : InfinitelyManyPrimeTuples H := by
  by_contra hfin
  unfold InfinitelyManyPrimeTuples at hfin
  push_neg at hfin
  obtain ⟨B, hB⟩ := hfin
  have hS := singularSeries_pos hadm
  have hbound : ∀ x, tupleCount H x ≤ B := by
    intro x
    unfold tupleCount
    have hsub : ((Finset.range (x + 1)).filter fun a => ∀ h ∈ H, (a + h).Prime) ⊆
        Finset.range B := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rw [Finset.mem_range]
      by_contra hcon
      obtain ⟨h', hh', hnp⟩ := hB a (by omega)
      exact hnp (ha.2 h' hh')
    simpa using Finset.card_le_card hsub
  have hlog := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 H.card one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun x : ℕ =>
      (B : ℝ) / singularSeries H * (Real.log x ^ H.card / (x : ℝ))) atTop (𝓝 0) := by
    simpa using hlog.const_mul ((B : ℝ) / singularSeries H)
  have h0 : Tendsto (fun x : ℕ =>
      (tupleCount H x : ℝ) / (singularSeries H * x / Real.log x ^ H.card)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with x hx
      have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
      have hL : (0 : ℝ) ≤ Real.log x ^ H.card := pow_nonneg (Real.log_nonneg hx1) _
      exact div_nonneg (Nat.cast_nonneg _)
        (div_nonneg (mul_nonneg hS.le (Nat.cast_nonneg _)) hL)
    · filter_upwards [eventually_ge_atTop 1] with x hx
      have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
      have hL : (0 : ℝ) ≤ Real.log x ^ H.card := pow_nonneg (Real.log_nonneg hx1) _
      have hT : (tupleCount H x : ℝ) ≤ B := by exact_mod_cast hbound x
      rw [div_div_eq_mul_div, div_mul_div_comm]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hT hL)
        (mul_nonneg hS.le (Nat.cast_nonneg _))
  have := tendsto_nhds_unique h h0
  norm_num at this

/-- **The twin prime asymptotic** `π₂(x) ~ 2 · C₂ · x / (log x)²` is the Hardy–Littlewood
conjecture for the pattern `{0, 2}`: the constant of the paper is the right one. -/
theorem twin_prime_asymptotic_of_hardyLittlewood (h : HardyLittlewood {0, 2}) :
    Tendsto (fun x : ℕ =>
      (tupleCount {0, 2} x : ℝ) / (2 * twinConstant * x / Real.log x ^ 2)) atTop (𝓝 1) := by
  have hcard : ({0, 2} : Finset ℕ).card = 2 := by decide
  unfold HardyLittlewood at h
  rw [singularSeries_twin, hcard] at h
  exact h

/-- The twin prime conjecture follows from the Hardy–Littlewood asymptotic for `{0, 2}`. -/
theorem twin_primes_of_hardyLittlewood (h : HardyLittlewood {0, 2}) :
    ∀ B : ℕ, ∃ p, B ≤ p ∧ p.Prime ∧ (p + 2).Prime :=
  infinitelyMany_twin_iff.mp (infinitelyMany_of_hardyLittlewood twins_admissible h)

end BitstringSieve
