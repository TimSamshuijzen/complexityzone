# Prime multiset grid

This Lean 4.19.0 / Mathlib v4.19.0 project formalizes the
[Multisets visualization](../index.html). It covers the first-sum theorem,
[six further properties](#six-further-properties) and
[five properties related to twin primes](#five-properties-related-to-twin-primes).
All statements concern the full grid. The slider can hide entries above the
selected cutoff.

## The sum of the first two entries

Suppose a cell in row `r`, column `k` contains at least three numbers.
Let `a` and `b` be the first two in increasing order. **Their sum always
stays in column `k`.** Its row and position are as follows.

| Starting cell | Position of the sum | Example |
| --- | --- | --- |
| Row 2 | Second in row 3 | In column 3, 12 + 18 = 30 |
| Row 3 or later, column 2 | Third in the same cell | 10 + 15 = 25 |
| Row 3 or later, column 3 or later | Fourth in the same cell | 20 + 30 = 50, with 45 in third place |

[Multisets/Main.lean](Multisets/Main.lean) proves `Multisets.first_two_exist`
and `Multisets.first_two_sum`.

### How the proof works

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

## Six further properties

For these results, an additive relation is a pair `a < b` such that `a`, `b`
and `a + b` lie in one cell. The pair is counted once. Equal addends are
impossible because doubling moves an entry one column to the right.
[Relations.lean](Multisets/Relations.lean) defines `SumPair`, `DoubleSum`
and the finite set `relations`.

### 1. The first entry with two representations

Fix a row `r ≥ 4` and a column `k ≥ 3`. Let `p` be the row prime and write
`k = m + 3`, so `u = p · 2^m`. The least entry with two representations
is **25u**. Its only pairs are **4u + 21u** and **10u + 15u**.

[FirstDouble.lean](Multisets/FirstDouble.lean) proves `first_double_sum`.
For every entry `n ≤ 25u`, induction on the factor list shows that `4n/u`
is in the following list.

```text
16  24  36  40  54  56  60  81  84  88  90  100
```

Among these possible indices, only 100 occurs as the sum of two different
pairs. All four required addends are present since their prime factors
after removing `u` are at most 7. For example, in row 4, column 3,
`28 + 147 = 70 + 105 = 175`.

### 2. Position of the first double sum

[DoubleRank.lean](Multisets/DoubleRank.lean) proves `first_double_rank`.
It counts the entries strictly below `25u` using the same scaled indices.

| Row | Column 3 | Column 4 | Columns 5 and later |
| --- | ---: | ---: | ---: |
| 4 | 8 | 10 | 11 |
| 5 and later | 9 | 11 | 12 |

Index 88 requires the prime 11. Indices 54 and 90 need three places
after removing the row prime, and index 81 needs four.

### 3. Uniqueness in row three

[RowThree.lean](Multisets/RowThree.lean) proves that rows one and two
have no such relations (`no_sum_first_rows`). In row three, every relation
is a multiple of `2 + 3 = 5` (`row_three_sum`). An entry is representable
exactly when it is divisible by 25 (`row_three_iff`), and the ordered
pair is unique (`row_three_unique`).

The proof cancels common prime factors. The three remaining products have
disjoint prime supports, equal factor counts and only three primes to choose
from. Hence the reduced equation is `2^d + 3^d = 5^d`, forcing `d = 1`.

### 4. Twin primes in column two

[TwinPrimes.lean](Multisets/TwinPrimes.lean) proves `column_two_relation`
and `column_two_count`. Dividing by the row prime `p` leaves a sum of two
primes that is itself prime. The smaller addend is 2. Thus the number of
relations equals the number of twin-prime pairs whose larger member is at
most `p`. The theorem `infinite_twins_iff` proves that unbounded counts are
equivalent to infinitely many twin primes. The conjecture itself remains open.

### 5. Cell populations

[Population.lean](Multisets/Population.lean) defines the full finite
set `cell r k` and proves that membership is equivalent to `InCell r k`.
For positive row and column indices, `cell_card` gives

$$
|C(r,k)| = \binom{r+k-2}{k-1}.
$$

After removing the mandatory copy of the largest prime, split the remaining
products according to whether that prime occurs again. This gives Pascal's
recurrence (`cell_card_pascal`). Exchanging the row and column preserves the count
(`cell_card_symm`).

### 6. Limiting proportion of double sums

[Density.lean](Multisets/Density.lean) proves `double_of_entry` and
`double_of_dvd_twentyfive`. For every fixed `r ≥ 4`, multiplication by 25
sends every entry to a double sum two columns later. Every multiple of 25
in the cell arises this way. For `k ≥ 3`, the proportion of double sums
therefore satisfies

$$
\frac{(k-1)(k-2)}{(r+k-2)(r+k-3)}
\leq \frac{|\mathrm{doubleEntries}(r,k)|}{|C(r,k)|} \leq 1.
$$

The lower bound (`double_fraction_lower`) is stated as a product of two
ratios with `k = m + 3`. Both approach 1 as the column grows.
The theorem `double_fraction_tendsto` proves the limit of the actual
proportion is 1.

## Five properties related to twin primes

Write $p_r$ for the row prime and $T_r$ for the number of twin-prime pairs
whose larger member is at most $p_r$. The equivalences below are unconditional.
Whether there are infinitely many twin primes remains open.

### 1. The largest entry

For $r\ge 3$ and $k\ge 2$, write $p=p_r$, $q=p_{r-1}$ and $u=p^{k-1}$.
The largest entry is $pu$, the second largest is $qu$, and the largest
even entry is $2u$. Since $pu$ is odd, any pair adding to it must have an
even member. Its sum is at most $(q+2)u\le pu$, so equality forces both
addends and the prime gap.

[Largest.lean](Multisets/Largest.lean) proves the three extrema,
the unique pair criterion (`largest_pair_iff`) and `max_is_sum_iff`.
For every fixed column from column two on, infinitely many rows have
a representable maximum exactly when there are infinitely many twin
primes (`infinite_twins_iff_largest`).

### 2. The exact mean in every cell

For $n\in C(r,k)$, let $X(n)$ count pairs $a<b$ in the cell with $a+b=n$
and $\gcd(a,b)\in C(r,k-1)$. In row 4, column 3, for instance,
$X(175)=1$ and $X(245)=2$. Both entries have two representations if the
gcd condition is dropped.

[GcdSums.lean](Multisets/GcdSums.lean) defines `gcdPairs` and `gcdCount`
from the grid. Dividing by the gcd leaves two primes adding to a third.
The theorem `gcdCount_eq_hits` identifies $X(n)$ with the number of distinct
upper members of twin pairs dividing $n/p_r$.

[TwinCounts.lean](Multisets/TwinCounts.lean) counts each upper prime's
contribution once per entry in the preceding column. For $r\ge 1$ and
$k\ge 2$, `gcdCount_total` and `gcdMean_eq` give

$$
\sum_{n\in C(r,k)} X(n)=T_r |C(r,k-1)|,\qquad
\operatorname{mean}(X)=T_r\frac{k-1}{r+k-2}.
$$

### 3. Symmetric diagonal frequencies

For $0\le j\le k-1$, `frequency_choose` in
[TwinCounts.lean](Multisets/TwinCounts.lean) proves

$$
N_j=\#\{n\in C(r,k): X(n)=j\}
=\binom{T_r}{j}\binom{r+k-2-T_r}{k-1-j}.
$$

The proof adds the upper primes one at a time. Dividing out a newly counted
prime moves an entry one column left and preserves every other counted prime.
The complementary binomial index in `frequency_eq` also handles $j>k-1$.

When $k=r\ge2$, complementary subsets give $N_j=N_{T_r-j}$ for
$0\le j\le T_r$ (`diagonal_symmetry`). The mean is $T_r/2$
(`diagonal_mean`), so unbounded diagonal means are equivalent to infinitely
many twins (`infinite_twins_iff_mean`).

### 4. The fraction with zero qualifying pairs

[Diagonal.lean](Multisets/Diagonal.lean) defines `zeroFraction r` as the
fraction of entries in $C(r,r)$ with $X=0$. For $m=r-1$ and $r\ge2$,
`zeroFraction_eq`, `binomialRatio_prod` and `binomialRatio_le_half_pow` give

$$
F_r=\frac{\binom{2m-T_r}{m}}{\binom{2m}{m}}
=\prod_{i=0}^{T_r-1}\frac{m-i}{2m-i}\le 2^{-T_r}.
$$

If there are finitely many twin pairs, say $T$, the fraction tends to
$2^{-T}$ (`zeroFraction_finite_limit`). The theorem
`infinite_twins_iff_zeroFraction` proves that $F_r\to0$ exactly when there
are infinitely many twins.

### 5. Changes between successive diagonal cells

[DiagonalSteps.lean](Multisets/DiagonalSteps.lean) proves the exact quotient
when $p_{r+1}$ completes a twin pair (`zeroFraction_ratio`).

$$
\frac{F_{r+1}}{F_r}=\frac{2r-1-T_r}{2(2r-1)}.
$$

From row 3 onward the new fraction is then less than half the previous one
(`zeroFraction_drop`). Without a new pair the fraction strictly increases
from row 4 onward (`zeroFraction_rise`). For $r\ge4$, a drop detects a
twin pair (`diagonal_drop_iff`) and a representable maximum in row $r+1$
in any fixed column $k\ge2$ (`drop_iff_largest`). The theorem
`infinite_twins_iff_drops` proves that infinitely many drops are equivalent
to infinitely many twin primes.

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
dependencies of the main results. The count includes private lemmas,
examples and equations generated by Lean.
