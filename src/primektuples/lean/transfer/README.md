# From the multiset grid to the prime k-tuple sieve

The [main sieve](../README.md) defines $\pi_H(x)$ as the number of starts
$0\le n\le x$ for which every $n+h$, $h\in H$, is prime. Write
$k=|H|$, $S_H=$ `singularSeries H` and $N_H(x)=\pi_H(x)(\log x)^k/x$.

**Proved in Lean.** The Hardy–Littlewood prediction holds for every
singleton. For general $H$ it holds after averaging independent shifts of
all but one offset, while preserving the original residues at every small
prime. The cutoff is common to all fixed patterns. The separate
[explicit cutoff proof](SLOW_CUTOFF.md) permits
$z=\lfloor(\log\log x)^{1/3}\rfloor$ unconditionally.

For [every fixed admissible pattern](ALMOST_TUPLES.md), arbitrarily
large starts have a squarefree product and at most
$\lfloor(9k+7)/4\rfloor$ prime factors in each member. This uses
the uniform sieve and Richert weights. The two-offset calculation
below retains its stronger bound.

The [almost-prime and short-average theorems](PAIR_RESULTS.md) are
unconditional. For **every admissible pair** both members are
simultaneously squarefree products of at most three primes for
arbitrarily large starts. The proof first gives four factors at
the strict fifth root, then uses Richert weights at the eighth root.
For actual primes a triangular mean over positive even gaps below
$H=o(x)$ has lower limit at least $1-a$ when $\log x/H\to a$,
in units of $x/\log^2 x$.

The [short-gap theorems](GAPS.md) give the simultaneous bound
$N_{\{0,d\}}(x)\le17 S_{\{0,d\}}$ for every positive even $d$ and
all sufficiently large $x$. For $C>1$ and $0<c<2(1-1/C)$, a positive
proportion of the gaps below $\lceil C\log x\rceil$ each carry at
least $c\,x/\log^2 x$ prime pairs. For consecutive primes up to $x$
this holds for $0<c<2(C-1)/C^2$. The set of gaps can change with $x$.

The separate [Chen package](../chen/README.md) uses Lean 4.32.2 and
the same sieve definitions. It strengthens the fixed pair result to a
prime at the smaller offset and a squarefree product of at most two
primes at the larger. Its [mean-square theorem](../chen/MEAN_SQUARE.md)
also proves the asymptotic for actual prime pairs for almost all even
gaps through $H$ if $x/(\log x)^A\le H\le x$ for every fixed
nonnegative integer $A$. The [band estimates](../chen/SHORT_WINDOWS.md)
keep the model cutoff independent of $A$. The mean squared
relative error is $O((\log\log x/\log x)^2)$ uniformly in this range.
This 4.19 transfer keeps its original dependencies.

**Open.** For a fixed admissible pattern with $k\ge2$ the desired limit is
$N_H(x)\to S_H$. The mean below does not control its all-zero term. The
pair result makes that limitation particularly clear.

The single designated fixed-gap hypothesis
[`FixedGap.SignedDivisorEstimate`](TupleTransfer/SignedDivisors.lean)
includes the unformalized complementary range estimate. Its implication
for twins is proved in Lean. The hypothesis itself remains open.
The [input ledger](PAIR_RESULTS.md#input-ledger-and-finite-checks)
distinguishes the formal results from the arguments on paper.

The follow-up [fixed-pattern results](WINDOWS.md) prove the exact equivalence
with the cumulative window hypothesis and give a quantitative bound on
survivors of an incomplete sieve. They yield a sufficient lower bound for
infinitude at scale $x/(\log x)^{k+1/2}$ when sieving through
$\sqrt{x}\exp(-\sqrt{\log x})$. That lower bound remains to be proved.

The [lower bounds for fixed patterns](LOWER.md) give an unconditional
positive fraction for every sufficiently small fixed power of $x$.
For any admissible pair at the fifth root the fraction is at least 12%.
At the cutoff near the square root, there is a lower bound with an
explicit error from primes removing unusually many survivors. Proving
that this error is small enough remains open.

The [exceptional-prime estimates](THRESHOLDS.md) bound the starts lost
at unusually heavy deletion steps and the sum weighted by the surviving
starts. They also characterize a positive lower bound of order
$x/(\log x)^k$ using only fixed thresholds and fixed cutoff exponents.
The required unweighted estimate remains open.

The [weighted estimates](WEIGHTED.md) give a direct lower bound from
the sum weighted by the surviving population. For pairs a single
threshold now has an explicit sufficient tolerance. A separate series
test identifies the exact limit of a model using real-valued counts
with the same prime frequencies.

The [comparison of deleted and surviving starts](COLLISIONS.md) counts
two kinds of partners of a start first deleted at a prime. It bounds
the loss of survivors in terms of these counts. One favorable comparison
can control a whole residue class. For each admissible pair, finiteness
would force a quantitative lower bound on the number of starts in classes
where every comparison fails.

The [bounds for these exceptional classes](PARTNERS.md) extend the
positive survivor fraction for pairs through $x^{41/200}$. At the
incomplete cutoff they show that a threshold-two charge of at most
one thousandth of the initial prediction suffices for a positive
normalized prime count. Proving this at arbitrarily large cutoffs
remains open.

The [residue and intersection estimates](CONCENTRATION.md) rule
out crowding above twice the current mean through $x^{0.1617}$ for
every admissible pair. They also give a cubic lower bound from
single, double and triple intersections on one fixed sifted set.
For the local frequency products this cubic is optimal and every
quadratic gives a nonpositive bound. A signed discrepancy of at
most 4% of the starting count would suffice for prime pairs.

The [conditional intersection bounds](CONDITIONING.md) choose the
coefficients separately for each pair of primes. This recovers the
cubic with a nonnegative correction. A second bound uses only double
and triple intersections with at most one prime above $x^{2/5}$.
Its remaining signed estimate is open.

The [adaptive gain bounds](GAINS.md) give an unconditional interval
for the gain at the fifth root by partially factoring each member.
At the earlier cutoff $\lfloor x^{2/25}\rfloor$, short products of
two and three primes give a gain of at least $R/1400$ eventually
for every admissible pair, where $R$ counts starts at that cutoff.

The [signed product estimates](SIGNED.md) prove that the part from
$pq>x^{9/10}$ is eventually at most $0.0264R$ at the fifth root.
The signed estimate for the other terms remains open. Deleting the
credits from forced products on a single member costs $o(R)$, even
when the second prime ranges all the way up to the square root.

For twins, [reflection of mixed intersections](REFLECTION.md) gives
an exact count, a maximum over phases with a finite stopping rule,
and a uniform $O(L/\log^2 L)$ bound in windows of length $L$ through
depth at least $L$. If $M$ counts ordered mixed occurrences above
$x^{9/10}$, the signed tail is eventually at most $0.0264R-M/12$.

The [six-hit analysis](SHARING.md) sharpens that ceiling to
$0.0264R-(2M-N_6)/12$, where $N_6$ counts ordered mixed occurrences
with exactly six hits. A separate recovery inequality retains
the same short sum and increases its allowance to
$0.0136R+M/4+11N_6/12$. The unbounded short-sum estimate remains open.

The [weighted least-factor recurrence](MARGINALS.md) gives upper and
lower bounds for both $N_6$ and the full shared credit for every
$x\ge243$. It counts one and three trial divisors separately on
each member. With $N_6$ known, the same counts give a nonnegative
addition to the preceding allowance.

## What the average counts

Fix any $a\in H$. There is a nondecreasing function $D(x)\to\infty$.
Take $z=D(x)$, or any integer function tending to infinity and eventually
bounded above by $D(x)$. Put

$$
 b=z+1,\qquad W=\prod_{p\le z}p,\qquad L=\left\lfloor\frac{x}{bW}\right\rfloor.
$$

The product runs over primes. For each $h\ne a$ choose $t_h$ independently
from $\{0,\ldots,L\}$, and set $H_t=\{a\}\cup\{h+Wt_h:h\in H,\ h\ne a\}$.
Then [`averaged_hardyLittlewood`](TupleTransfer/ShiftLimits.lean) gives

$$
 \frac{1}{(L+1)^{k-1}}\sum_t N_{H_t}(x)\ \longrightarrow\ S_H.
$$

The sum uses the original `BitstringSieve.tupleCount` for each pattern.
The shifts are at most $x/b=o(x)$ and $L\to\infty$. Eventually $W$ exceeds
every offset, so distinct offsets remain distinct. All residues modulo
every prime $p\le z$ are unchanged. For $p>z\ge k$, there are too few
offsets to cover every residue. Thus every pattern in the average is
eventually admissible whenever $H$ is admissible. See
[`residues` and `pattern_admissible`](TupleTransfer/Patterns.lean).

For $H=\{0,2\}$, [`shifted_twins`](TupleTransfer/Pairs.lean) proves even

$$
 \frac1L\sum_{j=1}^L N_{\{0,2+Wj\}}(x)\ \longrightarrow\ 2C_2.
$$

Here $C_2$ is `BitstringSieve.twinConstant`. **Every gap in this last
average is strictly greater than two.** Removing $j=0$ costs $o(1)$ by
the trivial count bound $\pi_H(x)\le x+1$ and the slow choice of $z$.
For a singleton there are no free offsets.
[`hardyLittlewood_singleton`](TupleTransfer/Reduction.lean) proves the
original conjecture for $\{a\}$ directly.

## Why the singular series appears

1. [Progressions](TupleTransfer/Progressions.lean) uses
   [`Multisets.progression_count`](../../../multisets/lean/Multisets/PrimeProgressions.lean).
   At a fixed modulus $W$ the normalized frequency of $n+h$ being prime
   among $n\equiv r\bmod W$ tends to $W/\varphi(W)$ if $r+h$ is a unit
   and to zero otherwise. The normalization multiplies frequency by $\log x$.
   The proof includes the endpoint errors from translating by $h$.
2. [Windows](TupleTransfer/Windows.lean) and [Box](TupleTransfer/Box.lean)
   keep the prime condition at $a$ and average the others independently.
   At start $n$, each moved start lies in $[n,n+x/b]$ in the same residue
   class as $n$. Divide the starts into $bm$ intervals. Fixed inner and
   outer intervals bound each sliding interval. For fixed $z,b,m$, the
   limiting lower and upper bounds are
   $(1-1/m)^{k-1}S_H(z)$ and $(1+1/m)^{k-1}S_H(z)$.
   Here $S_H(z)$ is the existing `singularPartial H z`. The surviving
   residue classes are counted exactly by `candidateCount W H`.
   Letting $m\to\infty$ proves the fixed-cutoff limit.
3. [Patterns](TupleTransfer/Patterns.lean) expands the product of sums into
   the arithmetic mean over all $t$. [Diagonal](TupleTransfer/Diagonal.lean)
   selects $D$ using eventual bounds for the finitely many patterns
   $H\subseteq\{0,\ldots,z-1\}$ and all their anchors at each cutoff.
   The error relative to the partial series is bounded in absolute value
   by $1/(z+1)$. The sieve's `singularPartial_tendsto` finishes the proof.
   This construction gives no explicit growth rate for $D$.

The [Lean 4.32.2 proof](SLOW_CUTOFF.md) establishes the eventual bound
$\lfloor(\log\log x)^{1/3}\rfloor\le D(x)$ using Chen’s uniform
estimate for weighted progression counts. The two toolchains compile
the same [definitions](TupleTransfer/ShiftCore.lean) and
[cutoff predicate and limits](TupleTransfer/ShiftLimits.lean).
[`Explicit.averaged`](../chen/ExplicitCutoff/Calibration.lean)
specializes the average to this formula.

The [Dirichlet GRH argument](../DIRICHLET_BOUNDS.md#3-short-averages-for-every-fixed-pattern)
gives explicit choices on paper, including $z=\lfloor c\log x\rfloor$
for any fixed $0<c<1$. It also allows shorter lists with just
$\lceil(\log x)^{2+\epsilon}\rceil$ choices per moving offset.

The [mean-square refinement](../NEIGHBOR_CORRELATIONS.md#1-statements)
under Dirichlet GRH controls individual errors outside a
vanishing fraction of shifts for a longer polylogarithmic
average. The [comparison set](../NEIGHBOR_CORRELATIONS.md#7-a-test-of-what-the-neighboring-data-can-force)
has all the correct neighboring and proper subpattern counts
to arbitrary logarithmic accuracy while avoiding the original
pattern.

For twins, [factoring the two empty positions](../ROUGH_CHANGES.md#1-two-tests-excluding-every-twin-start)
gives an additional test under Dirichlet GRH. A shortage of
twins forces an excess on a specified class of opposite changes
that can be counted without any twin starts. The same note gives
an unconditional alternative using the variance at neighboring gaps.

## The remaining fixed-pattern estimate

[Cells](TupleTransfer/Cells.lean) divides $[0,x]$ into $b$ intervals and
splits each interval by residue modulo $W$. Write $s$ for one such cell,
$P_h(n)$ for the prime indicator of $n+h$, and $f_{s,h}$ for its average
on $s$ (zero on an empty cell). The comparison count is

$$
 B_H(x)=\frac{(\log x)^k}{x}\sum_s |s|\prod_{h\in H} f_{s,h}.
$$

[Baseline](TupleTransfer/Baseline.lean) and [ShiftLimits](TupleTransfer/ShiftLimits.lean)
prove $B_H(x)\to S_H$. Expanding the product of
$f_{s,h}+(P_h(n)-f_{s,h})$ yields the exact identity
$N_H(x)=B_H(x)+R_H(x)$. Every term with just one centered indicator sums
to zero on its cell. [Interaction](TupleTransfer/Interaction.lean)
retains all terms of order at least two with their signs. For two offsets
the entire correction is

$$
 R_{\{a,c\}}(x)=\frac{(\log x)^2}{x}
 \sum_s\sum_{n\in s}(P_a(n)-f_{s,a})(P_c(n)-f_{s,c}).
$$

[Reduction](TupleTransfer/Reduction.lean) proves the following statements.

* `hardyLittlewood_iff_correction` gives the equivalence with $R_H(x)\to0$
  for admissible $H$. This requires cancellation only in the signed total.
* `hardyLittlewood_iff_average` gives the equivalence with the difference
  between $N_H(x)$ and the shifted mean tending to zero.
* `windowSupply_of_correction` gives a weaker sufficient condition for
  infinitely many fixed tuples. It suffices that $R_H(x)\ge -S_H+\varepsilon$
  for some $\varepsilon>0$ at arbitrarily large $x$. If the tuples run out,
  the correction must tend to $-S_H$.

## A sharper measurement on the multiset diagonal

Let $r=\pi(x+2)$ and let $Z_r$ be the fraction of entries in grid cell
$(r,r)$ with zero qualifying pairs, as in
[`Multisets.zeroFraction`](../../../multisets/lean/Multisets/Diagonal.lean).
There are exactly $t=\pi_{\{0,2\}}(x)$ twin ends through the prime of row $r$.
[Grid](TupleTransfer/Grid.lean) combines the grid product formula with
[`Multisets.sparseTwins`](../../../multisets/lean/Multisets/FixedResidues.lean).

$$
 Z_r=\prod_{i=0}^{t-1}\frac{r-1-i}{2(r-1)-i},
 \qquad
 \frac{-\log Z_r}{t}\ \longrightarrow\ \log 2.
$$

Indeed $t/r\to0$, so the factors lie uniformly between
$(1-1/r-t/r)/2$ and $1/2$ for all large $r$. This conclusion also holds
if there are only finitely many twins. The stronger fixed-gap asymptotic
is equivalent, by `twins_iff_grid`, to

$$
 \frac{-\log Z_{\pi(x+2)}\,(\log x)^2}{x}\ \longrightarrow\ 2C_2\log 2.
$$

The constant agrees exactly with `Multisets.singularConstant` by
`twin_constant_eq`. Proving this last limit independently remains open.

## Build and verification

Use Lean 4.19.0. In an unsynchronized build folder preserve the relative
paths `primektuples/lean` and `multisets/lean`, including this `transfer`
subdirectory. From `primektuples/lean/transfer` run

```sh
lake exe cache get
lake build
```

The transfer is a separate Lake package. The main sieve keeps its original
dependencies. Its shared modules import the required Mathlib files
individually because the full Mathlib import overlaps a declaration in
the pinned PrimeNumberTheoremAnd dependency. The later sieve modules
still have the full import.

The build can replay three `sorry` warnings from unrelated declarations
in `PrimeNumberTheoremAnd.Wiener`. [The audit](TupleTransfer.lean) checks
transitive dependencies for the transfer, including private proofs,
and fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`.
The verified build reports **1,477 theorem declarations**, including
equation lemmas. This count is separate from the main sieve audit.
The [independent replay of the almost-prime proofs](ALMOST_TUPLES.md#verification-19-december-2026)
also checked the dependencies of 36 selected theorems.
The [short-gap replay](GAPS.md#verification-19-december-2026) checked
40 selected theorems and their dependencies.
