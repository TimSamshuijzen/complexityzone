# Review brief: where to work next

19 December 2026. Written by a second agent (Claude) at the author's request, after a read of
the project at commit `3e7cbe8` plus the uncommitted changes under `lean/chen`. It is for the
agent that extends [`../lean`](../lean/README.md). It is advice: the author decides what to adopt.

## Summary

No front is converging on a proof of the twin prime conjecture or of Hardy–Littlewood for a
fixed pattern with two or more offsets. Your own notes say so, and this review agrees.

The recommendation is to stop extending the descent and parity chains, and to put the effort
where the end product is a Lean theorem about actual primes:

1. Two primes in every large admissible tuple (Maynard–Tao), on the Chen toolchain.
2. Almost primes for every admissible k-tuple, not only for pairs.
3. Averages over gaps: an upper bound per gap, then "many gaps carry many prime pairs".
4. Split the designated hypothesis so that only the Möbius tail stays open.
5. Optional, for the paper: the density profile ahead of `p_n²` as a theorem.

## What the review found

**Each chain ends at an open signed sum, and the shortfall is a factor, not a margin.**

| Study | Proved bound | Needed |
| --- | ---: | ---: |
| [OVERLAPPING_PRODUCTS](../lean/OVERLAPPING_PRODUCTS.md), signed Möbius tail | 1.21851 | 0.5705 |
| The same, `B_6` | 3.51162 | 2.8637 |
| [FACTOR_CONTRAST](../lean/FACTOR_CONTRAST.md), normalized upper bound | 570 | 0.40 |

The tail bound moved from 1.24622 to 1.23375 to 1.21851 over three studies. At that rate the
target is not reachable, and the distance is about the factor two that the parity problem
predicts.

**In those chains Lean checks the bookkeeping, not the mathematics.** For example
[LeastQuotient.lean](../lean/BitstringSieve/LeastQuotient.lean) has 103 lines. Its theorems are
steps such as

```lean
theorem gains {a b : ℝ} (ha : 0.07711 ≤ a) (hb : 0.01140 ≤ b) : 0.8-a-b ≤ 0.7115 := by linarith
```

The same holds for [MixedOrbitNorms.lean](../lean/BitstringSieve/MixedOrbitNorms.lean) (81 lines)
and the other late modules that were sampled. The analytic estimates are in the notes. Nothing
verifies them, and each note builds on the notes before it. So the count "2674 theorems, no
`sorry`" does not cover the arguments that those chains depend on.

**The designated hypothesis is as strong as its conclusion.**
[`SignedDivisorEstimate`](../lean/transfer/TupleTransfer/SignedDivisors.lean) bounds
`|tail| + |rest − 2·C₂·X|`, and `exact_dyadic` proves that `tail + rest` is the exact weighted
twin count. `FixedGap.twins` is then the triangle inequality.
[PAIR_RESULTS](../lean/transfer/PAIR_RESULTS.md#3-one-open-estimate-for-gap-two) says this
plainly ("at least as hard as the dyadic Hardy–Littlewood asymptotic"). The hypothesis is a
correct statement of the problem. It is not a reduction of it.

**The comparison sets pass every test tried so far.** See
[PATTERN_MASKS](../lean/PATTERN_MASKS.md), [DIVISOR_OBSTRUCTION](../lean/DIVISOR_OBSTRUCTION.md),
the comparison set of [NEIGHBOR_CORRELATIONS](../lean/NEIGHBOR_CORRELATIONS.md) and the parity
checks in PAIR_RESULTS and [MARKS](../lean/chen/MARKS.md). A new study that uses only divisor
counts, residue counts or factor-count bands will meet the same sets.

**The solid part of the project is smaller and it is good.** These are theorems about the
actual objects:

- the paper's sieve, counts, constants and limits (`BitstringSieve`, §2–§9);
- survival through sieve depths (`lateRatio_tendsto_zero`);
- Hardy–Littlewood for singletons, the average over primorial shifts, Mertens' product theorem
  and the equivalence of equation (16) with Hardy–Littlewood (`TupleTransfer`);
- positive survivor fractions at small cutoffs, for pairs and for every admissible pattern;
- both members of every admissible pair squarefree with at most three prime factors;
- the triangular average over short even gaps;
- shifted Chen for every admissible pair, with the exact accounting of marks (`ChenPairs`).

## Verdict per front

Front names are those of [`../tools/fronts.mjs`](../tools/fronts.mjs).

| Region | Front | Verdict |
| --- | --- | --- |
| The paper | The paper, §2–§9 | Done. Keep as the base. |
| Sieve depth | Survival | Done. |
| Sieve depth | Double composites | Leave as it is. It rests on `Quad.Distribution`, proved outside Lean. |
| Mixed-pair descent | Mixed pairs, Characters, Kloosterman, Finite-field geometry, Ratios and directions, Anchors and orbits | Stop. About 55 studies, each replacing one open signed sum by another. |
| Parity and Möbius | Signed composites | Keep `twin_iff` as a statement of the equivalence. No new studies. |
| Parity and Möbius | Möbius divisors | Consolidate only: item 4 below. No new range studies. |
| Parity and Möbius | Sign masses, Overtones, Shift two | Stop. |
| Parity and Möbius | Correlation flow | Already paused. Keep it paused, except item 5. |
| The transfer | Averages and windows | Pursue: item 3. |
| The transfer | Almost primes | Pursue: item 2. |
| The transfer | Lower bounds, Weighted transfer, Partners, Intersections, Tail and reflection | Keep what is proved. Stop the sufficient tests near `√x`. |
| Chen's theorem | Shifted Chen | The base for items 1 and 4. |
| Chen's theorem | Chen's sieve | Finish the current work, then stop. The open comparison of `T` with `B` in MARKS is the parity problem again. |

## Work to do, in order

### 1. Two primes in every large admissible tuple

**Goal.** In the project's own definitions:

```lean
theorem two_primes (ha : Admissible H) (hk : k₀ ≤ H.card) :
    ∀ B : ℕ, ∃ n ≥ B, 2 ≤ (H.filter fun h => (n + h).Prime).card
```

**Why.** It is the strongest unconditional theorem known about admissible tuples (Maynard 2015
with `k₀ = 105`, Polymath8b with `k₀ = 50`). The README lists it under "State of the art outside
this build". It needs Bombieri–Vinogradov and a Selberg-type sieve, and it does not meet the
parity problem, because it does not say which two members are prime.

**Start.**

- Search first for an existing Lean formalization of Maynard–Tao or of bounded gaps. The table of
  external projects in PAIR_RESULTS lists none.
- Work on the Chen toolchain (Lean 4.32.2). MARKS says the pinned Chen dependency contains a
  proved Bombieri–Vinogradov theorem. Read its exact statement and level before you plan.
- Prove the criterion first (Maynard, *Small gaps between primes*, Proposition 4.2): a function
  `F` with ratio `M_k(F) > 4` gives two primes. Then take any explicit `k₀`. The value 105 needs
  a certified rational computation and can come later.
- State the conditional forms as theorems that take a named hypothesis: under
  Elliott–Halberstam `k₀ = 5`, under its generalization `k₀ = 3`.

**Done when** `two_primes` is in an audited build with the three standard axioms only.

### 2. Almost primes for every admissible k-tuple

**Goal.** The factor-count theorems are stated for `H.card = 2` only
(`infinitelyMany_four_factors`, `infinitelyMany_three_factors`, `ChenPairs.infinitelyMany`).
State them for every admissible pattern.

**Start.**

- [`fixed_pattern_lower`](../lean/transfer/TupleTransfer/UniformLower.lean) already gives a
  positive survivor fraction for every admissible `H` at each cutoff exponent below
  `1/(6k+1)`. A survivor has no prime factor up to the cutoff, so each member has at most
  about `6k+1` prime factors. Confirm the exact number from `edge`. This corollary is short and
  is missing.
- Then lower the count with Richert weights in dimension `k`, as
  [RichertPairs.lean](../lean/transfer/TupleTransfer/RichertPairs.lean) does for pairs.
- On the Chen toolchain, try patterns with a prime at one offset and almost primes at the others.

**Compare.** Published weighted sieves do better in total factor count (for triples, Maynard
2013: at most 7 prime factors in the product). Claim no record. The value is a theorem for every
admissible pattern in the project's definitions.

**Done when** a theorem `∀ H, Admissible H → …` with an explicit bound in `H.card` is in the
transfer build.

### 3. Averages over gaps

Averaging over the gap avoids the parity problem. Two results are in Lean:
`averaged_hardyLittlewood` (no explicit rate: `Slow d` only bounds `d` by a ceiling that is not
explicit) and `ShortGaps.lower` (a lower limit `1 − a`, no upper bound).

**Goal, in this order.**

1. A uniform upper bound for prime pairs: a constant `C` with
   `tupleCount {0,h} x ≤ C · 𝔖({0,h}) · x / log² x` for all even `h ≤ x` and all large `x`.
   The README says the step from `window_upper` to a logarithmic bound and Brun's theorem is
   still outside the build. Mathlib has Selberg sieve machinery.
2. With `ShortGaps.finite`: for `H = ⌈C' log x⌉`, many even gaps below `H` each carry at least
   `c · x / log² x` prime pairs. Aim for a positive proportion of the gaps.
   [ODD_NEIGHBORS (9)](../lean/ODD_NEIGHBORS.md#5-many-gaps-on-the-logarithmic-scale) argues a
   related statement on paper. This one would be a Lean theorem about primes.
3. An explicit function for `Slow`. It needs uniformity in the modulus. Check what the pinned
   PrimeNumberTheoremAnd and the Chen dependency give.
4. Later: Hardy–Littlewood for almost all gaps in mean square. PAIR_RESULTS cites the
   literature.

**Done when** steps 1 and 2 are theorems in an audited build.

### 4. Split the designated hypothesis

**Goal.** Replace `SignedDivisorEstimate` by two named statements:

```lean
def TailEstimate : Prop := ∀ ε > 0, ∀ᶠ s in atTop, ∀ᶠ X in atTop, |tail s X| ≤ ε * X
def RestEstimate : Prop := ∀ ε > 0, ∀ᶠ s in atTop, ∀ᶠ X in atTop,
  |rest s X - 2 * twinConstant * X| ≤ ε * X
```

Prove `TailEstimate → RestEstimate → SignedDivisorEstimate` (one line), then prove
`RestEstimate`.

**Why.** [PROPER_PRODUCTS §3.1](../lean/PROPER_PRODUCTS.md#31-from-actual-starts-to-independent-residues)
says the complementary ranges need only the Chinese remainder theorem and ordinary
Bombieri–Vinogradov, with total modulus exponent below `1/2`. That is a provable statement. When
it is a theorem, the single open statement of the project is one bilinear Möbius sum on
`ce − ad = 2` with both `d, e > X^0.49`. That is the form in which outside progress would
apply.

**Start.** `SignedDivisors.lean` imports only `BitstringSieve.Main` and Mathlib's von Mangoldt
file, so it can move to the Chen toolchain. The main-term evaluation in PROPER_PRODUCTS (7)–(8),
with its two limits, is the heavy part. The split itself is useful before that proof exists,
because it shows which half is the open problem.

**Do not** add further range reductions (0.532, 0.59, 0.655) to this file as if they were
proved. They use Deshouillers–Iwaniec and Pascadi's preprint. If you want them, state each as a
named hypothesis with its source.

### 5. Optional, for the paper: the density profile as a theorem

[result-001](../results/result-001.md) describes the wave of eliminations ahead of `p_n²`. For
singletons the profile on `1 ≤ u ≤ 2` follows from the prime number theorem and Mertens'
theorem, and the transfer has both. State it as a theorem about the bitstring: the number of
1s of `S_{p_n}` near `p_n^u`, divided by the expected number, tends to `e^γ / u`.
`singleton_average` is the case summed up to `u = 2`. For tuples the same holds on average over
primorial shifts, from `averaged_hardyLittlewood`. Beyond `u = 2` it needs Buchstab's function.

## Rules for new studies

1. **Parity check first.** Before a study starts, name the input that the comparison sets above
   do not satisfy. If there is none, do not start.
2. **A result is a Lean theorem about the actual objects** (`tupleCount`, primes, the sieve), or a
   Lean implication from a named `Prop` that the audit lists. Arithmetic lemmas over abstract
   reals are checks of a paper argument. Report their number apart from the theorem count.
3. **Every analytic input outside Lean goes in an input ledger**, as PAIR_RESULTS does:
   published, preprint, or argued in this project.
4. **Nothing rests on an unproved extension of a preprint.**
   [BALANCED_TRANSFER](../lean/BALANCED_TRANSFER.md) flags one; keep such steps flagged and out
   of later studies.
5. **Stop rule.** When two successive studies on one chain end at the same kind of open signed
   sum, stop the chain and record its state.

## Not checked in this review

- The review read the README, `fronts.mjs`, `Main.lean`, `SignedDivisors.lean`, the transfer and
  Chen notes, PROPER_PRODUCTS §1–§3.1 and a sample of modules. That is about a dozen of roughly
  170 notes.
- Nothing was rebuilt. The verification record in the [Chen README](../lean/chen/README.md) is
  taken as written.
- The two recent preprints exist on arXiv: Pascadi,
  [2611.34917](https://arxiv.org/abs/2611.34917) (25 November 2026), and Hughes,
  [2612.15815](https://arxiv.org/abs/2612.15815) (9 December 2026). Only the abstracts were read.
  Hughes's abstract concerns fixed affine forms. The tail sum has cofactors up to about `X^0.51`
  ([PROPER_PRODUCTS (5)](../lean/PROPER_PRODUCTS.md#11-the-actual-gap-two)), so it would need
  uniformity in coefficients of that size. This is an inference from the abstract, not a reading
  of the paper.
- Whether Maynard–Tao has a Lean formalization elsewhere was not searched.
