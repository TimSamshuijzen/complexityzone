# The sum of the first two entries in the multiset grid

This Lean 4.19.0 / Mathlib v4.19.0 project proves the exact position of the
sum in the [Multisets visualization](../index.html). The theorem concerns the
full grid. The slider can hide the sum until the cutoff reaches it.

## Result

Suppose a cell in row `r`, column `k` contains at least three numbers.
Let `a` and `b` be the first two in increasing order. **Their sum always
stays in column `k`.** Its row and position are as follows.

| Starting cell | Position of the sum | Example |
| --- | --- | --- |
| Row 2 | Second in row 3 | In column 3, 12 + 18 = 30 |
| Row 3 or later, column 2 | Third in the same cell | 10 + 15 = 25 |
| Row 3 or later, column 3 or later | Fourth in the same cell | 20 + 30 = 50, with 45 in third place |

[Multisets/Main.lean](Multisets/Main.lean) proves `Multisets.first_two_exist`
and `Multisets.first_two_sum`. All 27 theorems, including the three examples,
pass the axiom audit.

## How the proof works

[Basic.lean](Multisets/Basic.lean) defines `InCell r k n` using
`Nat.primeFactorsList`. The list has length `k`, counting repetitions,
and its largest member is the `r`th prime `p`. The predicate
`AtRank r k i n` requires membership and counts the smaller entries in
that cell. Positions start at 1.

Set aside one copy of `p`. Each remaining prime is at least 2. Compared
with filling all the remaining places with twos, replacing a 2 by a 3
multiplies the product by 3/2. Doing this twice gives 9/4. A third
replacement gives 27/8, already greater than 5/2. A prime of at least
5 also gives a ratio of at least 5/2. [Products.lean](Multisets/Products.lean)
proves by induction that the only possible ratios below 5/2 are
1, 3/2 and 9/4.

Write `u = p · 2^(k − 2)`. The first two entries are `2u` and `3u`,
so their sum is `5u`. For `p ≥ 5` this product belongs to the same cell.
Only `9u/2` can lie strictly between `3u` and `5u`, and it occurs exactly
when two places are available after setting aside `p`. For `p = 3`,
the product `5u` has largest prime 5 and is the second entry of row 3.
Row 1 and column 1 each have at most one entry per cell.

## Build

Copy this directory outside the synced or deployed source tree to keep
Mathlib and build artifacts out of `src/`. With Lean managed by Elan, run
the following commands in the copy.

```sh
lake exe cache get
lake build
```

The default target includes [Tests.lean](Multisets/Tests.lean) and
[Audit.lean](Multisets/Audit.lean). The audit fails the build if a project
declaration depends on an axiom outside `propext`, `Classical.choice` and
`Quot.sound`. This also catches unfinished proofs. It prints the axiom
dependencies of both main theorems.
