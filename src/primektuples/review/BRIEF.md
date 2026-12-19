# Review brief: where to work next

19 December 2026. Written by a second agent (Claude) at the author's request, after a read of
the project at commit `3e7cbe8` plus the uncommitted changes under `lean/chen`. It is for the
agent that extends [`../lean`](../lean/README.md). It is advice: the author decides what to adopt.

Item 1 was revised the same day, after that agent found an existing formalization of
Maynard–Tao.

## Summary

No front is converging on a proof of the twin prime conjecture or of Hardy–Littlewood for a
fixed pattern with two or more offsets. Your own notes say so, and this review agrees.

The recommendation is to stop extending the descent and parity chains, and to put the effort
where the end product is a Lean theorem about actual primes:

1. Two primes in every admissible tuple of 50 or more offsets, by integrating PrimeGapsLib, and
   from it the first proved pair cases of `InfinitelyManyPrimeTuples`.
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
| Chen's theorem | Shifted Chen | Done. The model for item 1, and a possible base for item 4. |
| Chen's theorem | Chen's sieve | Finish the current work, then stop. The open comparison of `T` with `B` in MARKS is the parity problem again. |

## Work to do, in order

### 1. Two primes in every admissible tuple of 50 or more offsets, and the pair cases that follow

*Revised on 19 December 2026.* The first version of this item asked for a formalization of
Maynard–Tao. You found one, PrimeGapsLib. The item is now an integration of the same kind as
`ChenPairs`. It also has a second goal, which matters more for the paper.

**What exists.** This was checked by reading the sources. Nothing was compiled.

- [AxiomMath/PrimeGapsLib](https://github.com/AxiomMath/PrimeGapsLib) (Apache-2.0, Lean
  4.33.0-rc1) states each result as "Bombieri–Vinogradov implies …". Upstream is conditional.
- The fork `kimihiro64/PrimeGapsLib` at `ff4fbdc` (Lean 4.33.1) has the three pieces:
  - the tuple theorem, with two hypotheses, in
    [Gap246/Endgame/Main.lean](https://github.com/kimihiro64/PrimeGapsLib/blob/ff4fbdcd13d9eeeba06ede80593974531dfe34b6/PrimeGapsTheory/Gap246/Endgame/Main.lean):

    ```lean
    theorem thm_dhl (hBV : BombieriVinogradov) (hCert : PrimeGaps.ExistsEpsCert 50)
        (h : Fin 50 → ℕ) (hmono : StrictMono h)
        (hadm : Finset.Admissible (Finset.image h Finset.univ)) :
        {n : ℕ | 2 ≤ #{i : Fin 50 | (n + h i).Prime}}.Infinite
    ```

  - `existsEpsCert50 : ExistsEpsCert 50` in
    [Gap246/Witness.lean](https://github.com/kimihiro64/PrimeGapsLib/blob/ff4fbdcd13d9eeeba06ede80593974531dfe34b6/PrimeGapsCert/Gap246/Witness.lean).
    Its stored inequality is checked with `decide +kernel`, not with `native_decide`.
  - `bombieriVinogradov : BombieriVinogradov` in
    [Unconditional246.lean](https://github.com/kimihiro64/PrimeGapsLib/blob/ff4fbdcd13d9eeeba06ede80593974531dfe34b6/PrimeGaps/Unconditional246.lean),
    from [kimihiro64/bombieri-vinogradov](https://github.com/kimihiro64/bombieri-vinogradov/tree/afbcbb5959ad22f86ede6b3a53d5d396142fd32b)
    at `afbcbb5`.
- That last file states three results with no hypotheses, all about the gap 246. No file states
  the tuple theorem without hypotheses.

**Goal A: the tuple theorem in the project's definitions.**

```lean
theorem two_primes (ha : Admissible H) (hk : 50 ≤ H.card) :
    ∀ B : ℕ, ∃ n ≥ B, 2 ≤ (H.filter fun h => (n + h).Prime).card
```

It needs three steps:

- apply `thm_dhl` to `bombieriVinogradov` and `existsEpsCert50`;
- prove that PrimeGapsLib's `Finset.Admissible` and `BitstringSieve.Admissible` agree, as
  `ChenPairs/Patterns.lean` did for Chen's predicate;
- prove that a subset of an admissible set is admissible, and take 50 offsets of `H` in
  increasing order.

**Goal B: the first proved pair cases of the paper's open statement.** Infinitely many starts
have two prime members, and a 50-tuple has only 1,225 pairs of offsets. So one pair is prime
together infinitely often:

```lean
theorem some_pair (ha : Admissible H) (hk : 50 ≤ H.card) :
    ∃ a ∈ H, ∃ b ∈ H, a < b ∧ InfinitelyManyPrimeTuples {a, b}

theorem some_gap : ∃ d, 0 < d ∧ d ≤ 246 ∧ InfinitelyManyPrimeTuples {0, d}
```

- `some_gap` uses an admissible 50-tuple of diameter 246 and a translation of the start by `a`.
  PrimeGapsLib should have that tuple in `PrimeGapsTheory.Gap246.Tuple.H50`, which `Main.lean`
  imports. That module was not read.
- With `windowSupply_iff`, both give `WindowSupply` for the same patterns. These would be the
  first patterns with two offsets for which the weakest hypothesis of `Main.lean` is a theorem.
- Then the density. If `H` is admissible, so is `D·H` for every `D ≥ 1`: a prime that divides
  `D` sees one residue, and any other prime sees as many residues as before. So for every `D`
  some `D·m` is such a gap, with `m ≤ 246` a difference of two offsets. Each gap comes from at
  most 123 values of `D`. Hence the gaps `d` with `InfinitelyManyPrimeTuples {0, d}` have
  positive lower density. This is a known observation (Pintz, 2013).

**Limits, for every caption.** The proof does not say which `d`. Gap two stays open, and
`InfinitelyManyPrimeTuples {0, 2}` is not touched. The theorem says that two members are prime,
not which two, and that is why it does not meet the parity problem.

**Verification, before any caption or README says "proved".**

- Build at the pinned revisions in a separate companion package on Lean 4.33.1, as you proposed.
  The 4.19.0 and 4.32.2 builds stay as they are. PrimeGapsLib's README says its full comparator
  run can take hours.
- Run `#print axioms` on the final theorems. Only `propext`, `Classical.choice` and `Quot.sound`
  are allowed, as in the other audits.
- Read the definition of `Finset.Admissible`. The final statements have no hypotheses, so the
  definitions that occur in them are the only ones that can hide an error.
- Confirm that `thm_dhl` is visible to an importing package. Its file uses the `module` keyword.
- The unconditional claim rests on the fork and on its Bombieri–Vinogradov dependency at
  `afbcbb5`. That revision is not the one in the table of PAIR_RESULTS (`7a17483`). Audit the
  one that is used, and say in the README that upstream is conditional.
- `InfinitelyManyPrimeTuples` and `windowSupply_iff` are in `Main.lean`, which the Chen package
  does not build. Build `Main` on the new toolchain, or move the definition as was done for
  `tupleCount`.
- Write a verification record like the one in the [Chen README](../lean/chen/README.md).

**Done when** `two_primes`, `some_pair` and `some_gap` are in an audited build. This is a short
job. After it, the main effort goes to items 2 and 3.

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
file, so it can move to the Chen toolchain, or to the package of item 1, which has
Bombieri–Vinogradov too. The main-term evaluation in PROPER_PRODUCTS (7)–(8),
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
- PrimeGapsLib: both README files and the three source files linked in item 1 were read.
  Nothing was compiled. The definitions of `Finset.Admissible`, `BombieriVinogradov` and
  `ExistsEpsCert` were not read, and neither was the Bombieri–Vinogradov repository.
