# Prime multiset grid

This Lean 4.19.0 / Mathlib v4.19.0 project formalizes the
[Multisets visualization](../index.html). It covers the first-sum theorem,
[six further properties](#six-further-properties),
[five properties related to twin primes](#five-properties-related-to-twin-primes),
the [distance-two study](#one-and-two-columns-from-the-sum) and the
[structure of the grid](#the-structure-of-the-grid).
The statements concern the full grid, except for the
[towers below the slider](#10-the-towers-below-the-slider). The slider can
hide entries above the selected cutoff.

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

## One and two columns from the sum

The [research note](One-and-two-columns.md) studies sums for which
the gcd lies **exactly two columns** to the left. Lean proves the
fixed-modulus prime counts, sparseness of upper twin primes and several
Fourier estimates unconditionally. The two prime-product estimates
needed for the distance-two rates and the nearby shifts remain open in
this formalization. See [§9](One-and-two-columns.md#9-lean-formalization)
for the precise bounds.

### Results checked without analytic hypotheses

[TwoColumns.lean](Multisets/TwoColumns.lean) proves `twoColumns_iff`.
Canceling the gcd leaves a coprime sum $u+v=w$ with exactly two prime
factors in each number. This characterization includes even sums and
squares. For $st=2a+bc$ with all five variables prime, `center_iff`
proves that imposing $a=s$ is possible exactly when $t-2$ is prime.
For odd $s,t$ and $a$ different from both, `offCenter_twoColumns`
constructs a distance-two representation whenever $st\mid n/p_r$.

[SupportBound.lean](Multisets/SupportBound.lean) counts missing ordered
prime pairs, including the diagonal. If there are $B$ such pairs, set
$m=r-1$ and $d=\min(m,\lfloor\sqrt B\rfloor)$. The number of entries
in $C(r,r)$ with no distance-two representation satisfies

$$
|\mathrm{missTwo}(r)|\le \sum_{j=0}^{d}\binom mj^2.
$$

Indeed every pair of distinct odd free factors of a failing entry
is missing. The square of the number of such distinct factors is at
most $B$. Marking every odd prime in the generalized counting argument
in [TwinCounts.lean](Multisets/TwinCounts.lean) gives exactly
$\binom mj^2$ entries with $j$ marks. The theorem `missTwo_weighted`
bounds the sum using the binomial theorem.

[PrimeWeights.lean](Multisets/PrimeWeights.lean) and
[PrimeProgressions.lean](Multisets/PrimeProgressions.lean) prove the
prime number theorem in every **fixed** reduced residue class.
`primeScaling` supplies the limit $\pi(yp_r)\log(p_r)/p_r\to y$ for
each fixed $y>0$. [PrimeIntervals.lean](Multisets/PrimeIntervals.lean)
also proves uniform convergence for log-weighted prime counts over
all reduced classes up to a common unbounded cutoff. Its growth rate
is unspecified.

[FixedResidues.lean](Multisets/FixedResidues.lean)
proves `fixedResidues` by successively excluding the class 2 at each
of finitely many odd primes. This discharges the input of
[Residues.lean](Multisets/Residues.lean) and gives two limits

$$
\frac{T_r}{r}\longrightarrow0,\qquad
\frac{\log F_r}{r}\longrightarrow0,
$$

where $T_r$ counts upper twin primes in the row and $F_r$ is the
fraction of diagonal entries missing distance one. These are
`sparseTwins` and `zeroFraction_log_limit`. The second limit allows
both a positive limiting fraction and decay to zero.

[AnalyticResults.lean](Multisets/AnalyticResults.lean) proves
`mem_noCenters` and `noCenters_limit`. Among all $r^2$ ordered prime
pairs the fraction for which **neither** $a=s$ nor $a=t$ works is
$(1-T_r/r)^2\to1$. This conclusion needs no estimate for nearby shifts.

[PrimeProfile.lean](Multisets/PrimeProfile.lean) proves convergence and a
positive lower bound for the Euler product and gives an explicit smooth
weight with $W(y)\ge\eta/2$ on the whole interior.
[PrimeFourier.lean](Multisets/PrimeFourier.lean) and
[MovingCounts.lean](Multisets/MovingCounts.lean) identify the weighted
counts with Fourier coefficients. Lean also verifies the product
second moment and the two-to-one multiplicity used to control shared
errors in [MovingArcs.lean](Multisets/MovingArcs.lean).

### Progress on the fixed interval

The [fixed-arc analysis](Fixed-arcs.md) gives the proofs and the precise
remaining inequality. [FixedCutoff.lean](Multisets/FixedCutoff.lean) and
[FixedInterpolation.lean](Multisets/FixedInterpolation.lean) prove the
cutoff bound and exact coefficient interpolation simultaneously on the
full rough set. The theorem `optimal_model` characterizes the minimum
$L^2$ error at a specified cutoff and coefficient tolerance.

[FixedSparse.lean](Multisets/FixedSparse.lean) proves all three bounds
simultaneously for any separated set of at most
$\eta x/(400\log^9 x)$ indices, for large $x$. The required interval
between distinct indices can be taken to be $\eta x/2$.

[LocalTests.lean](Multisets/LocalTests.lean) removes the separation
condition for the scalar test on the rough set. Any support of size
at most $x/(18\log^9 x)$ works. So does any support in an interval
of length at most $x^2/(18\log^{10}x)$. [LowEnergyTests.lean](Multisets/LowEnergyTests.lean)
and [SievedTests.lean](Multisets/SievedTests.lean) handle two energy
ranges without restricting the support. [MiddleTests.lean](Multisets/MiddleTests.lean)
proves that `RemainingTests` is equivalent to checking normalized
signed real tests in the [remaining range](Fixed-arcs.md#exact-remaining-condition).

[PeakTests.lean](Multisets/PeakTests.lean) covers a further part of
that range by measuring energy only near the peaks of the shift sum.
The [arithmetic analysis](Middle-tests.md) gives an explicit model
whose predicted coefficients have unconditional error $o_\eta(x)$
for a slowly growing cutoff. It proves concentration at rational
frequencies and gives a sufficient [finite variance bound](Middle-tests.md#the-remaining-estimates)
for the product estimate. The full `MiddleTests` theorem and the
unconditional distance-two rates remain open in Lean.

### Results that still need prime-product estimates

[DiagonalRates.lean](Multisets/DiagonalRates.lean) and
[DistanceLimits.lean](Multisets/DistanceLimits.lean) prove the
implications from `PairDensity`, meaning $B/r^2\to0$. With the
unconditional proof of `SparseTwins`, `rates_of_density` gives all
three fractions at once. Failure at distance two, simultaneous failure
at both distances and failure at distance two conditional on failure
at distance one all have size $4^{-r+o(r)}$. The predicate `QuarterRate`
states eventual positivity and $\log(f_r)/r\to-\log 4$.
Under `PairDensity` the limiting fraction whose minimum distance is
two is $2^{-T}$ if there are finitely many twins, and zero exactly
when there are infinitely many.

Either route below suffices for the three rates. Each row lists **all**
remaining analytic hypotheses for the indicated implications.

| Lean conclusions | Input | Reduction |
| --- | --- | --- |
| `density_of_fixed`, `rates_of_fixed` | `FixedIntervalEstimate` | [FixedInterval](Multisets/FixedInterval.lean) |
| `fixedInterval_of_arcs`, `rates_of_fixed_arcs` | `PrimeFourier.FixedArcBounds` | [FixedArcs](Multisets/FixedArcs.lean) |
| `fixedArcBounds_of_remaining`, `rates_of_remaining` | `PrimeFourier.RemainingTests` | [FixedScalar](Multisets/FixedScalar.lean), [FixedSparse](Multisets/FixedSparse.lean) |
| `density_of_circle`, `rates_of_circle`, `manyTriples`, `closeShift_bound` | `CircleEstimates` | [PrimeEstimates](Multisets/PrimeEstimates.lean), [PrimeCoverage](Multisets/PrimeCoverage.lean) |
| `rates_of_middle` | `PrimeFourier.MiddleTests ε` for any fixed `ε > 0` | [MiddleTests](Multisets/MiddleTests.lean) |
| `middleTests_of_windows` | [Three quantitative prime estimates](Middle-tests.md#the-remaining-estimates) | [ProductWindows](Multisets/ProductWindows.lean) |
| `circle_of_arcs` | `PrimeFourier.MovingArcBounds` | [MovingTransfer](Multisets/MovingTransfer.lean) |
| `obstruction_of_circle`, `near_noCenters_limit` | `CircleEstimates` | [Obstruction](Multisets/Obstruction.lean), [AnalyticResults](Multisets/AnalyticResults.lean) |

For every $\varepsilon>0$, `closeShift_bound` gives
$0<a-s\le x^{32/33+\varepsilon}$ for all but at most
$x^2/(\log x)^D$ ordered prime pairs in the specified interior
interval for every fixed natural $D$ and sufficiently large $x$.
If `CircleEstimates` holds, the fraction of all ordered prime pairs
in a row admitting such a shift while both centers fail tends to one.
The subfamily with both primes above 5 and congruent to 2 modulo 3
has limiting density $1/4$. Neither implication settles twin primes.

[Tests.lean](Multisets/Tests.lean) checks the row 9 example
$26g+161g=187g$ with $g=23\cdot 2^6$, including the absence of a
distance-one representation. Run `python3 check_grid.py` to reproduce
the larger finite counts in the note. The Python check is independent
of the Lean build.

## The structure of the grid

The populations of the cells are the entries of Pascal's triangle
([cell populations](#5-cell-populations)). The ten files of this section
prove 132 theorems about the structure behind that fact. Write $p_r$ for
the prime of row $r$ and $C(r,k)$ for the cell in row $r$, column $k$.
Run `python3 check_structure.py` to check the statements on small cases.

### 1. The rows up to a given row

[Smooth.lean](Multisets/Smooth.lean) defines `smooth r k`, the products of
`k` primes from the first `r` rows. For `k ≥ 1` these are the numbers of
column `k` in the rows up to `r` (`smooth_eq_biUnion`). Every cell is a
copy of such a set, multiplied by the row prime (`cell_eq_image`):

$$
C(r,k+1) = p_r \cdot \mathrm{smooth}(r,k).
$$

One more row adds one cell: `smooth (r + 1) (k + 1)` is the disjoint union
of `smooth r (k + 1)` and `C(r + 1, k + 1)` (`smooth_succ`,
`smooth_disjoint`). This is Pascal's rule as a statement about sets. The
count is the number of multisets of size `k` from `r` rows (`smooth_card`).
Every number from 2 on lies in exactly one cell (`exists_cell`,
`InCell.unique`, `cell_disjoint`). Row one holds the powers of two
(`cell_row_one`) and column one holds the primes (`cell_col_one`).

### 2. Products, divisors, gcd and lcm

[Arithmetic.lean](Multisets/Arithmetic.lean) gives the position of a
product. If `a` lies in cell $(r,k)$ and `b` in cell $(s,l)$, then `a * b`
lies in cell $(\max(r,s),\ k+l)$ (`InCell.mul`). The converse holds for
every way to write a number as a product (`InCell.split`). A power `a ^ j`
stays in the row, in column `k * j` (`InCell.pow`). Every divisor other
than 1 lies in the rectangle of the rows up to `r` and the columns up to
`k` (`InCell.of_dvd`). For two numbers of one row, the gcd and the lcm stay
in that row and their columns add up to `k + l` (`InCell.gcd_lcm`).

### 3. Numbers as multisets of rows

[Rows.lean](Multisets/Rows.lean) makes the name of the page exact. The
multiset `rows n` holds the row of each prime factor of `n`, as often as
the prime divides `n`. The map `ofRows` takes a multiset of positive
integers back to its number, and the two maps undo each other
(`ofRows_rows`, `rows_ofRows`, `ofRows_inj`). The column of a number
is the size of its multiset and the row is the largest element
(`inCell_iff_rows`, `inCell_iff_ofRows`). Numbers multiply as their
multisets add (`rows_mul`, `ofRows_add`).

The map `shift` adds one to every element: it replaces each prime factor by
the next prime. It respects products (`shift_mul`) and moves each number
one row back in the same column (`InCell.shift`). The odd numbers of a cell
are exactly the shifted numbers of the cell in the row before it
(`odd_eq_image_shift`). The odd numbers of the grid are therefore a copy of
the whole grid.

### 4. Multiples of a prime, even and odd numbers

[Parity.lean](Multisets/Parity.lean) proves that for a prime `q` below
$p_r$, the multiples of `q` in $C(r,k+1)$ are `q` times the numbers of
$C(r,k)$ (`filter_dvd_eq_image`). Each such prime therefore divides equally
many numbers of the cell (`card_filter_dvd`), a share of

$$
\frac{k}{r+k-1}
$$

of the cell (`card_filter_dvd_mul`). The multiples of $p_r^2$ have the same
count (`card_filter_sq_dvd`). With `q = 2`, Pascal's rule becomes a split
of the cell: the even numbers are as many as the cell to the left holds
(`card_even`) and the odd numbers are as many as the cell in the row before
holds (`card_odd`).

### 5. Squarefree numbers

[Squarefree.lean](Multisets/Squarefree.lean) proves `squarefree_card`:

$$
|\{n \in C(r,k) : n \text{ squarefree}\}| = \binom{r-1}{k-1}.
$$

The squarefree numbers form Pascal's triangle in its usual orientation. A
cell with $k > r$ holds no squarefree number (`not_squarefree`). On the
diagonal, cell $(r,r)$ holds exactly one squarefree number, the primorial
$p_1 p_2 \cdots p_r$ (`squarefree_diagonal`, `rowPrimorial_eq`). The Möbius
function adds up to $(-1)^k \binom{r-1}{k-1}$ over a cell
(`sum_moebius_cell`). Over the columns 1 to $r$ of row $r$, which hold all
its squarefree numbers, it adds up to 0 from the second row on
(`sum_moebius_row`).

### 6. Lines through the triangle

[Patterns.lean](Multisets/Patterns.lean) counts the numbers on lines of
cells.

| Cells | Numbers | Theorem |
| --- | --- | --- |
| The line $r + k = d + 2$ | $2^d$ | `antidiagonal_card` |
| Column $k$, rows 1 to $r$ | $\lvert C(r,k+1)\rvert$ | `column_card_sum` |
| Row $r$, columns 1 to $k$ | $\lvert C(r+1,k)\rvert$ | `row_card_sum` |
| Rows 1 to $r$, columns 1 to $k$ | $\binom{r+k}{k} - 1$ | `rectangle_card` |
| The line $r + 2k = m + 3$ | The Fibonacci number $F_{m+1}$ | `knight_card` |
| The diagonal cell $(r+1,r+1)$ | $(r+1)$ times the Catalan number $\mathrm{Cat}_r$ | `diagonal_card` |

The diagonal cell $(r+1,r+1)$ holds $\mathrm{Cat}_r$ numbers more than cell
$(r+2,r)$ (`diagonal_card_sub`).

### 7. The product of a cell

[CellProduct.lean](Multisets/CellProduct.lean) proves `prod_cell`: the
numbers of a cell multiply to

$$
\prod_{n \in C(r,k+1)} n
= p_r^{\binom{r+k-1}{k}} \cdot (p_1 p_2 \cdots p_r)^{\binom{r+k-1}{r}}.
$$

Every prime up to $p_r$ occurs equally often in the second factor. The
geometric mean of the cell is $p_r \cdot (p_1 p_2 \cdots p_r)^{k/r}$. The
theorem `prod_cell_pow` states this without roots.

### 8. Weighted sums and the Euler product

[Weights.lean](Multisets/Weights.lean) gives every number a weight `f n`
with `f (a * b) = f a * f b`, in any commutative ring. The sums of the
weights obey Pascal's rule with the weights of the row primes as
coefficients (`sum_smooth_mul`, `sum_cell_mul`, `sum_cell_pascal`). Let
$S_k$ be the sum of the weights over `smooth r k`. As formal power series
(`columnSeries_mul_prod`),

$$
\Bigl(\sum_{k \ge 0} S_k X^k\Bigr) \prod_{i=1}^{r} \bigl(1 - f(p_i)\,X\bigr) = 1.
$$

This is a finite Euler product. With `f n = n` it gives the sums of the
numbers of row two (`sum_cell_two`):

$$
\sum_{n \in C(2,k+1)} n = 3^{k+2} - 3 \cdot 2^{k+1}.
$$

### 9. The reciprocals of a row

[Reciprocals.lean](Multisets/Reciprocals.lean) adds the reciprocals of all
numbers of a row, over all columns (`hasSum_row_succ`):

$$
\sum_{n \text{ in row } r+1} \frac{1}{n}
= \frac{1}{p_{r+1} - 1} \prod_{i=1}^{r} \frac{1}{1 - 1/p_i}.
$$

The proof uses Mathlib's Euler product for the numbers without large prime
factors. The reciprocals of row one add up to 1, those of row two also to
1 and those of row three to 3/4 (`hasSum_row_one`, `hasSum_row_two`,
`hasSum_row_three`).

### 10. The towers below the slider

[Towers.lean](Multisets/Towers.lean) takes the cutoff `n` of the slider
into account. The set `tower n r k` holds the numbers of cell $(r,k)$ up to
`n`, and $H_n(r,k)$ is its size.

- `tower_card_sum`: $H_n(r,k+2) = \sum_{s \le r} H_{\lfloor n/p_r \rfloor}(s,k+1)$.
  The tower is a copy of the rows up to its own in a smaller grid.
- `tower_card_tail`: if $n < p_r^2$, then $H_n(r,k+1)$ is the number of
  $m \le n/p_r$ with exactly `k` prime factors. Past the square root of `n`,
  a row shows the column totals of the grid with cutoff $n/p_r$.
- `tower_card_two`: $H_n(r,2) = \min(r,\ \pi(n/p_r))$.
- `tower_eq_cell_iff`: the tower is complete exactly from $n = p_r^k$ on.
- `tower_eq_empty_iff`: the tower is empty exactly while $n < 2^{k-1} p_r$.
- `tower_succ_of_mem`, `tower_succ_of_not_mem`: one step of the slider adds
  one number to one tower.
- `tower_card_total`: the towers hold $n - 1$ numbers together.

## Build

Copy this directory outside the synced or deployed source tree to keep
Mathlib and build artifacts out of `src/`. With Lean managed by Elan, run
the following commands in the copy.

```sh
lake exe cache get
lake build
```

The pinned [PNT+ revision](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/426b540a86d5b4a103cec5528e68168ea172da66/PrimeNumberTheoremAnd/Wiener.lean#L2157)
supplies `WienerIkeharaTheorem'` and `vonMangoldt_cheby`. Its
`Wiener.lean` emits three warnings for unfinished declarations elsewhere
in the file. The project uses neither those declarations nor an assumed
prime number theorem.

The default target includes [Tests.lean](Multisets/Tests.lean) and
[Audit.lean](Multisets/Audit.lean). The audit checks transitive
dependencies, including imported proofs, and fails on any axiom outside
`propext`, `Classical.choice` and `Quot.sound`. This also catches
`sorryAx`. It prints the axiom dependencies of the main results.
The current audit covers 737 theorem declarations, including private
lemmas, examples and equations generated by Lean. The check verifies
conditional theorems as implications.
