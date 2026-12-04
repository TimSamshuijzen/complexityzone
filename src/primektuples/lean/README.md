# Bitstring sieve: Lean 4 formalization

Lean 4 / Mathlib formalization of

> Tim Samshuijzen, *Proof of the Hardy-Littlewood k-Tuple Conjecture in the Distribution of
> Numbers Coprime with the Primorial* (January 2025),
> `../ProofOfTheHardyLittlewoodKTupleConjectureInTheDistributionOfNumbersCoprimeWithThePrimorial.tex`

The formalization follows the paper section by section. It was made from the revision of
July 2026. The [corrections](#corrections-to-the-paper) that it found are in the revision
of December 2026, and the equation numbers below are those of the paper. It compiles with
Lean 4.19.0 and Mathlib v4.19.0.

## Result

| | |
| --- | --- |
| Theorems in the project | 210 |
| Proved completely (no `sorry`) | 205 |
| Theorems that contain a `sorry` | **2** |
| Theorems that depend on one of those two | 3 |
| Axioms | Lean's three standard axioms only; no `native_decide` |

These numbers are not typed by hand: `BitstringSieve/Audit.lean` computes them during the
build and stops the build if they change.

**Sections 2 to 8 of the paper are proved**, some of them in a corrected form (see
[Corrections](#corrections-to-the-paper)). **The last step is not.** The two `sorry`s are:

| # | Lean name | Paper | What it says | Status |
| --- | --- | --- | --- | --- |
| 1 | `window_supply` | Sections 6, 8, 9: "statistically representative" | infinitely many windows `[p_n², p_{n+1}²)` contain a candidate tuple | **equivalent to the conjecture itself** (proved: `windowSupply_iff`) |
| 2 | `hardy_littlewood_asymptotic` | title and conclusion | `π_k(x) ~ 𝔖(H) · x / (ln x)^k` | open for `k ≥ 2`; for `k = 1` it is the prime number theorem. The constant `𝔖(H)` is proved to exist. |

A third `sorry` (`eliminator_mean_half`: the mean of `J_p / p` tends to 1/2) was removed on
4 December 2026, from this project and from the paper: nothing needs it (see
[The eliminator mean was removed](#the-eliminator-mean-was-removed)).

So the honest summary is: the formalization verifies the sieve, the counting, the constants
and the limits of the paper, and it shows precisely that the remaining step is not a detail
but the whole difficulty of the conjecture.

## Files

| File | Paper | Content | `sorry` |
| --- | --- | --- | --- |
| `BitstringSieve/Basic.lean` | §2 | `prm n` = `p_n` (with `p_0 = 1`), primorials | 0 |
| `BitstringSieve/Sieve.lean` | §2, §3 | `CONCAT`, `STRETCH`, `AND`, `NOT`, `NEXT1` on lists of bits; the recurrence; it generates the primes; symmetry | 0 |
| `BitstringSieve/Counting.lean` | §4 | exact number of candidate tuples (Chinese remainder theorem) | 0 |
| `BitstringSieve/Density.lean` | §5 | `G`, densities, eq. (5) to (9) | 0 |
| `BitstringSieve/SieveBound.lean` | §6 | `p_n · ρ(p_n) → ∞` by an elementary argument | 0 |
| `BitstringSieve/Border.lean` | §6 | border of candidate elimination; `A_{k,p_n} → ∞` | 0 |
| `BitstringSieve/Bitmatrix.lean` | §7, §8 | bitmatrix, `J`, eq. (14), row index of elimination | 0 |
| `BitstringSieve/RowBalance.lean` | §8 | eq. (15) with an error bound and as a limit | 0 |
| `BitstringSieve/SingularSeries.lean` | §5 | the constant of the conjecture exists, for every pattern | 0 |
| `BitstringSieve/Main.lean` | §6, §8, §9 | the final step; the two `sorry`s | 2 |
| `BitstringSieve/Audit.lean` | | counts the `sorry`s, checks the axioms | 0 |
| `checks/*.py` | | the numerical checks quoted below | |

## What is proved

| Paper | Statement | Lean |
| --- | --- | --- |
| eq. (1) | The recurrence `S_{p_{n+1}} = AND(CONCAT(S_{p_n}, p_{n+1}), NOT(STRETCH(S_{p_n}, p_{n+1})))`, `p_{n+1} = NEXT1(S_{p_n})`, started with `S_1 = (1)`, is implemented literally on lists of bits. Bit `i` of `S_{p_n}` is 1 exactly when `i` is coprime with `p_n#`, and `NEXT1(S_{p_n})` is the next prime. | `sieve_correct`, `bit_eq_true_iff`, `NEXT1_S_eq_nth` |
| eq. (2) | `S_{p_n}` has length `p_n#`. | `length_S` |
| §3 | The bitstring is a palindrome (without its last bit). | `bit_symm` |
| eq. (3) | The number of 1s is `∏ (p_i − 1)`. | `count_ones_S`, `count_ones_formula` |
| eq. (4), corrected | The number of candidate tuples with offsets `H` in one period is `∏_{p ≤ p_n} (p − ν_p(H))`, where `ν_p(H)` is the number of different residues of the offsets modulo `p`. | `candidateCount_primorial` |
| eq. (4), as in the paper | `∏ (p_i − k)` for twin primes, prime quadruplets `{0,2,6,8}` and sextuplets `{0,4,6,10,12,16}`. | `twin_count`, `quadruplet_count`, `sextuplet_count` |
| eq. (5), (6) | `G` and the density as a product. | `G_eq_inv_rho`, `rho_eq_prod` |
| §5 | The density of candidate tuples tends to 0. | `rho_tendsto_zero` |
| eq. (7), (8) | The densities of "least prime factor is `p_n`" add up to 1. | `hasSum_lpfDensity` |
| eq. (9) | `(1/2) · G_{p_n,1}² / G_{p_n,2}` converges to `C₂ = ∏_{p ≥ 3} (1 − 1/(p−1)²)`, and `C₂ ≥ 1/2`. | `twin_constant_partial`, `twin_constant_limit`, `twinConstant_pos` |
| eq. (9), every pattern | `G_{p_n,1}^k / G_{p_n,k}` converges for every pattern with `k` offsets. The limit is positive for every admissible pattern. It is 1 for single primes and `2·C₂` for twin primes. | `singularPartial_tendsto`, `singularSeries_pos`, `singularSeries_single`, `singularSeries_twin` |
| §6 | A candidate prime of `S_{p_n}` before `p_{n+1}²` is a prime; the candidate tuples between `p_n²` and `p_{n+1}²` are exactly the prime tuples there. | `prime_of_candidate_lt_sq`, `windowStarts_eq` |
| eq. (11), (13) | `A_{k,p_n} → ∞` for every admissible pattern. | `expectedCount_tendsto_atTop` |
| §7 | Bitmatrix; every black column has exactly one white square; centrosymmetry. | `matEntry_eq_true_iff`, `black_column_unique_zero`, `bitmatrix_centrosymmetric` |
| eq. (14) | `1 + J_{p_n} · p_{n−1}# ≡ 0 (mod p_n)`; `J = 1, 1, 4, 3, 10, 10` for the first six primes. | `J_spec`, `J_values` |
| §8 | Row index of elimination `R(c) = 1 + ((J·c) mod p_n)`. | `eliminated_row_iff` |
| §8 | A manipulated `J` does not change the first row. | `first_row_independent_of_J` |
| §8 | All rows together eliminate `φ(p_{n−1}#)` candidates. | `sum_rowElims` |
| eq. (15), corrected | Every row eliminates `φ(p_{n−1}#) / p_n` candidates up to an error of at most `2^{n−1}`; the ratio tends to 1, for every choice of rows. | `rowElims_balance`, `rowElims_ratio_tendsto` |
| §9 | If the windows are statistically representative, there are infinitely many prime tuples. | `infinitelyMany_of_representative` |
| §9 | "Infinitely many windows contain a candidate tuple" ⇔ "infinitely many prime tuples". | `windowSupply_iff` |

Three of these proofs are not in the paper. `A_{k,p_n} → ∞` is stated in the paper without
proof; the proof here (`SieveBound.lean`) needs neither Mertens' theorem nor the prime
number theorem. Equation (15) was argued statistically in the paper; here it is a theorem
(Legendre's inclusion–exclusion, `resCount_bound`), and it does not use the mean of
`J_p / p`. The
paper computes the constant for twin primes; `SingularSeries.lean` proves that the same
limit exists for every pattern (each prime `p > k²` gives a factor between `1 − k²/p²` and
1, `tuple_factor_bounds`).

## The two `sorry`s, and how to tackle them

### 1. `window_supply` — the missing step

```lean
theorem window_supply (H : Finset ℕ) (hadm : Admissible H) : WindowSupply H
-- WindowSupply H := ∀ N, ∃ n, N ≤ n ∧ (windowStarts H n).Nonempty
```

This is the weakest statement that makes the paper's conclusion follow: for infinitely many
`n`, at least one candidate tuple of `S_{p_n}` lies between `p_n²` and `p_{n+1}²`.

**It is equivalent to the conclusion** (`windowSupply_iff`, proved). For `H = {0, 2}` this
`sorry` *is* the twin prime conjecture. For single primes it is true and proved
(`window_supply_single`, from Euclid's theorem). So no further work on Sections 2 to 8 can
close it. A new mathematical idea is necessary.

Why the argument of the paper does not prove it:

1. **Scale.** Everything that is proved is about a whole period (length `p_n# ≈ e^{p_n}`)
   or a whole row (length `p_{n−1}#`). The window has a length of about `4·p_n`. "Uniform at
   the primorial scale" is true, but it says nothing about one window that is an
   `e^{−p_n}`-th part of the period. The average over *all* positions of the window is
   `A_{k,p_n}`; the question is about *one* position. A periodic and symmetric pattern can
   have a large average and an empty window: with period `4L` and 1s exactly at the
   positions `L` to `3L`, the window `[0, L)` is empty, but the average number of 1s in a
   window of that length is more than `L/2`. (This countermodel is
   `arbitrarily_large_mean_with_empty_window` of the [earlier audit](#earlier-lean-work).)
2. **The error term.** The exact tool to count candidates in an interval is the
   inclusion–exclusion of `resCount_bound`. Its error is `2^n` (one unit for each of the
   `2^n` divisors of `p_n#`). In the window the main term `A_{1,p_n}` is about `1.1 · p_n`
   on average. From `n = 5` the bound on the error is larger than the main term; near
   `p_n = 100` it is `2^25` against about 100. Sieve theory (Brun, Selberg) exists to
   reduce this error, and it succeeds when the sieving primes are below `x^{1/u}` for a
   large fixed `u`. It does not reach `x^{1/2}`, which is where the border of candidate
   elimination is. Selberg's *parity problem* explains why: there are sets of numbers (for
   example the numbers with an even number of prime factors) that give the same counts in
   residue classes as the primes, within the available error, but contain no primes. The
   bitmatrix analysis uses only counts in residue classes, so it cannot tell these sets
   apart.
3. **The assumption is measurably not true as stated.** By the prime number theorem the
   density of primes near `x = p_n²` is `1 / ln x = 1 / (2 ln p_n)`. By Mertens' theorem the
   density of candidate primes in `S_{p_n}` is `∏ (1 − 1/p) ≈ e^{−γ} / ln p_n`. The ratio
   is `e^γ / 2 ≈ 0.8905`, not 1. So about 11 % of the expected candidates are missing in the
   windows, for ever. For twin primes it is about 21 %, `(e^γ/2)² ≈ 0.7931`. This is a
   permanent, systematic deviation exactly at the border, which is the thing that Section 8
   says cannot exist. (For `k = 1` this is a theorem; for `k = 2` it is what Hardy and
   Littlewood predict and what the numbers show.)

   | up to `x` | primes / `Σ A_1` | twin primes / `Σ A_2` |
   | --- | --- | --- |
   | 10⁵ | 0.9005 | 0.8031 |
   | 10⁶ | 0.8953 | 0.7986 |
   | 10⁷ | 0.8930 | 0.8016 |
   | 10⁸ | 0.8918 | 0.7954 |
   | limit | 0.8905 | 0.7931 |

   (`checks/windows.py`. Up to 10⁸ every window contains a twin prime, so the *conclusion*
   is in good health; it is the *reason* that fails.)
4. **The argument proves too much.** It uses the length of the window only through
   "the expected number tends to infinity". Rankin (1938) proved that there are infinitely
   many gaps between consecutive primes that are longer than `ln x · f(x)` with
   `f(x) → ∞`. At least half of such a gap lies between some `p_n²` and `p_{n+1}²`. That
   half contains no candidate of `S_{p_n}`, and its expected number of candidates, about
   `e^{−γ} · f(x)`, tends to infinity. So "large expected number and no mechanism against
   it" does not imply "not empty". A correct proof must use the length `4·p_n` in a
   quantitative way.

What can be done:

* **Make the paper conditional.** State the missing step as a hypothesis. Then
  `infinitelyMany_of_windowSupply` and `infinitelyMany_of_representative` are complete,
  machine-checked theorems, and the paper is a correct derivation of the constants plus one
  clearly named hypothesis. In Lean this means: change the `sorry` into a `def … : Prop`
  (as the [earlier audit](#earlier-lean-work) did with `LocalTupleSupply`).
* **Use a hypothesis that can be true.** Replace "statistically representative" (ratio → 1)
  by "ratio → `(e^γ/2)^k`", or by "at least `c · A_{k,p_n}` for some `c > 0`".
* **Prove what is within reach.** These are real theorems in the same framework:
  * *Longer windows.* For a window of length `p_n^u` with a large fixed `u`, the number of
    candidate tuples is `(1 + O(e^{−u}))` times the expected number, at every position (the
    "fundamental lemma" of sieve theory). This is the true form of "statistically
    representative". It gives tuples of *almost-primes* (Brun 1919: infinitely many `n` such
    that `n` and `n + 2` have at most 9 prime factors each).
  * *Upper bounds.* The number of candidate tuples in the window is at most a constant times
    `A_{k,p_n}` (Selberg). So `π_2(x) = O(x / ln² x)`, and the sum of the reciprocals of the
    twin primes converges. Mathlib has the start of the Selberg sieve
    (`Mathlib/NumberTheory/SelbergSieve.lean`).
  * *State of the art.* Zhang (2013), Maynard and Tao (2013), Polymath8b (2014): for every
    admissible pattern with 50 members, at least *two* members are prime at the same time,
    infinitely often. Chen (1973): infinitely many primes `p` such that `p + 2` has at most
    two prime factors. Nobody can do "all `k` members prime" for any `k ≥ 2`.
* **A test for any new argument.** Before you trust it, check that it (a) fails for the
  symmetric countermodel of point 1, (b) does not predict "actual ≈ expected"
  with ratio 1, and (c) does not also apply to the short windows of point 4.

### 2. `hardy_littlewood_asymptotic` — the asymptotic frequency

```lean
theorem hardy_littlewood_asymptotic (H : Finset ℕ) (hne : H.Nonempty) (hadm : Admissible H) :
    Tendsto (fun x : ℕ =>
      (tupleCount H x : ℝ) / (singularSeries H * x / Real.log x ^ H.card)) atTop (𝓝 1)
```

`singularSeries H` is the limit of `ρ_H / ρ_1^k`, the paper's `G_{p_n,1}^k / G_{p_n,k}`.

* **The constant exists and is positive.** This was part of the `sorry`; it is now proved
  for every admissible pattern (`singularPartial_tendsto`, `singularSeries_pos`). So the
  `sorry` is only about the count of prime tuples.
* **`k = 1`**: the constant is 1 (`singularSeries_single`) and the statement is the prime
  number theorem. It is not in Mathlib v4.19, but it has been formalized in Lean (the
  PrimeNumberTheoremAnd project). With that project as a dependency this case can be
  proved.
* **`k ≥ 2`** is open, and it implies `sorry` 1.

Note that the paper derives the right *constants* but not the right *frequency*. If the
estimates (10) and (12) are added up over all windows, the result is `(2e^{−γ})^k` times the
Hardy–Littlewood prediction (1.123 for primes, 1.261 for twin primes; see the table above).
The constants are right because in the ratio `G_{p_n,1}^k / G_{p_n,k}` of equation (9) the
factors `e^{−γ}` cancel. The frequency is wrong because the sieve heuristic at the level
`√x` is not exact (Pólya, *Heuristic reasoning in the theory of numbers*, 1959).

## The eliminator mean was removed

Until December 2026 the paper had an equation (15) that said: the mean of `J_{p_n} / p_n`
over the first `n` primes tends to 1/2. The project had this statement as a third `sorry`:

```lean
theorem eliminator_mean_half :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.Icc 1 n, (J (prm i) (primorial (prm (i - 1))) : ℝ) / prm i) / n)
      atTop (𝓝 (1 / 2))
```

On 4 December 2026 it was removed from the project and from the paper, because the proof
does not need it. The equation that is now (15) in the paper was (16) until then.

* The paper used it to argue that the rows of the bitmatrix get equal numbers of
  eliminations. That is proved for *every* residue class and therefore for every possible
  value of `J` (`resCount_bound`, `rowElims_balance`). The "demon" paragraph of the paper
  is a theorem.
* As a statement of its own it is believable: the mean over the first 20 000 primes is
  0.5008 (`checks/eliminator_mean.py`). But it is an equidistribution statement about one
  number per prime (`−(p_{n−1}#)⁻¹ mod p_n`), with no family to average over. Problems of
  this kind (for example the distribution of `((p−1)/2)!` or of the Wilson quotients modulo
  `p`) are open, and "primes do not divide each other" does not give it.

## Corrections to the paper

Found while formalizing the revision of July 2026. All of them are checked in Lean or by
the scripts in `checks/`. All six are applied in the revision of December 2026 (`.tex` and
PDF); each item says how.

1. **Equation (4)**, which was `p_n#_k = ∏_{i=π(k+1)}^{n} (p_i − k)`.
   * It holds only when the `k` offsets have `k` different residues modulo every prime in
     the product. In general the factor is `p − ν_p(H)`. Example: sexy primes `{0, 6}` in
     `S_5` have 6 candidate pairs, the formula gives 3 (`sexy_count_ne_paper`); with the
     pattern read literally as `1000001` there are 2 (`literal_sexy_count_ne_paper`).
   * The lower limit `π(k+1)` is wrong when `k` is prime: for `k = 3` the product starts
     with `p_2 − 3 = 0` (`paper_formula_three_eq_zero`), but `{0, 2, 6}` has 2 candidate
     triplets in `S_5` (`triplet_count`). The product must run over the primes larger
     than `k`, and the primes up to `k` must be counted separately.
   * *In the paper now:* the rule before the equation counts the different residues of
     the positions of the 1s; the general count `∏ (p_i − ν_i)` is given; the lower limit
     is `π(k)+1` in equations (4), (5), (6), (12), (13) and in the limits of Sections 5
     and 9; the candidate sexy primes are no longer counted by `p_n#_2` (their number is
     `2 · p_n#_2`).
2. **Equation (9)**: in the third line the factor `· 2` had to be `· 1/2`
   (`p_n#_2 / p_n# = (1/2) · ∏_{i=2}^{n} (p_i − 2)/p_i`). The next lines and the final
   product were right. *In the paper now:* `· 1/2`.
3. **Table 1** did not agree with the formula `R(c) = 1 + ((J·c) mod p_n)` of the same
   section. It agreed with `1 + ((J·(c − 2)) mod 11)` and one column missing (its entries
   added up to 47, not to `φ(210) = 48`). With the formula of the paper, the actual
   eliminations per row of `M_11` are `5, 4, 4, 5, 3, 6, 3, 5, 4, 4, 5` (`table_M11`), and
   the first row has 5 eliminations for every `J`, not 4. *In the paper now:* the table
   has the values of the formula (`checks/table1.py`); every column adds up to 48.
4. **Equation (15)** (it was equation (16)) had `n` on the right of a limit over `n`. The correct statement is
   "the ratio tends to 1" (`rowElims_ratio_tendsto`). *In the paper now:* the limit of the
   ratio, and the bound `2^{n−1}` on the difference (`rowElims_balance`).
5. **The mean of `J_p / p`** (it was equation (15)) was stated without proof and is not
   needed (see [above](#the-eliminator-mean-was-removed)). *In the paper now:* the equation
   and the comparison with dice are removed; the paragraph that followed says that it
   holds for every possible value of `J`.
6. **Equations (10) and (12)**: the sign `≈` hides a factor `(e^γ/2)^k` (see `sorry` 1,
   point 3). *In the paper now:* a paragraph after equation (10) and a sentence after
   equation (12) give this factor.

Not changed in the paper: the sentences of Sections 6, 8 and 9 and of the conclusion that
call the region ahead of `p_n²` statistically representative and the conjecture proved.
That step is `sorry` 1 (`window_supply`), and what to do with it is for the author to
decide.

Two misprints in the paragraph about prime quadruplets of Section 4 are corrected in the
same revision: "`2#_3 = 1` and `3#_3 = 1`" is now `#_4`, and "These 21 candidate prime
sextuplets" is now "quadruplets".

## Earlier Lean work

Two earlier Lean folders were removed from the repository on 4 December 2026. They are in
the git history: commit `64f4f61` is the last one that has them, in `src/primektuples/lean/`.

* `2026-08-08-gpt`: a sketch with 8 `sorry`s; it was not compiled.
* `2026-09-05-gpt6-astra-primorial-lean` (`PrimorialAudit.lean`): an audit with 0 `sorry`s;
  the open claims are definitions. It models the sieve arithmetically and has the corrected
  count and the countermodel. Its Chinese-remainder proof is reused in `Counting.lean`.
* This project: the bitstring operations of the paper themselves, all limits of Sections 5
  to 8, the bitmatrix, and the equivalence that locates the gap.

## Build

The build output with Mathlib is about 6 GB, so build in a folder that is not synchronized
or deployed (not inside `src/`). Copy this folder there, then:

```
lake exe cache get
lake build
```

`lake build` prints two `declaration uses 'sorry'` warnings (all in `Main.lean`) and one
line that starts with `AUDIT:`. On this computer the toolchain is in WSL (Ubuntu): the build
folder is `~/primektuples-lean` and `~/sync-build.sh` copies the sources and builds.
