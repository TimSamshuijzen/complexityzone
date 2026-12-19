# Almost-prime pairs, short averages and the remaining fixed-gap hypothesis

The transfer results use the local Lean 4.19.0 build and namespace
`TupleTransfer`. The [Chen integration](../chen/README.md) has its own
Lean 4.32.2 build. The unconditional results concern different objects.
The factor bound keeps both offsets fixed. The average counts actual
prime pairs while varying the gap.

## Parity check

* **Almost primes.** Use the starting count, upper bounds on two weighted
  sums, the exceptional square counts and the size of each member.
  Measure mass in units of `E=(x+1)ρ` at the eighth root. In the relaxation
  with just these inequalities an adversary can spend both budgets on
  disjoint failures at the minimum price. Outside the first two starts
  this removes at most $2(0.01)+2(0.23)/0.49$ units out of $0.99$.
  The remaining mass exceeds $0.031$, enough for the $0.01$ claimed
  below. It may consist entirely of pairs of semiprimes with factors
  near the square root, paying zero. These inputs alone allow zero twins.
* **Averages.** Given the number of translates, their total occupancy
  and the size of their union's ambient interval, the real relaxation
  minimizes the sum of squares at constant occupancy. Subtract the
  diagonal exactly. This gives the bound in section 2. The second moment
  for individual distances prevents a positive mean from concentrating
  on a vanishing fraction of the gaps. The inequalities still permit
  zero mass at a prescribed gap in this relaxation.
* **Fixed gap.** With only the main term of the complementary divisor
  ranges and nonnegativity of the full correlation, the smallest full
  mass is zero. In the notation of section 3 set $U=2C_2X$ and $T=-2C_2X$.
  This saturates the lower constraint and misses the target by $2C_2X$.
  This is a relaxation of the available estimates. It is not a model of
  the integers. We stop at an explicit open hypothesis here.

## 1. Two fixed offsets

[Chen's theorem in the shifted form](https://www.numdam.org/item/AST_1975__24-25__281_0.pdf#page=2)
(Halberstam, displayed theorem (1), $a=1$) already gives a prime
and a product of at most two primes for every fixed positive even
difference. Admissibility of two distinct offsets forces such a
difference by reduction modulo 2. Thus the factor counts below are
weaker classical consequences. The squarefree restriction and sieve
depth are stated separately. There is no claim to a new record.

### The strict fifth root

[AlmostPairs](TupleTransfer/AlmostPairs.lean) takes the least integer
$z$ with $x+\max H<z^5$. Eventually $x<z^5\le64x$ since
$(z-1)^5\le x+\max H\le2x$ and $z\le2(z-1)$. Thus `LogDepth`
is $1/5$. At any positive log depth $\alpha$ the prediction multiplied
by $(\log x)^{|H|}/x$ tends to the positive `mainTerm H α`. The
multiplier tends to zero, proving `prediction_grows`.

By `pair_fifth`, at least $3(x+1)\rho_H(z)/25$ starts survive.
Discard starts 0 and 1. Five factors, with repetitions, would have
product above $x+\max H$. This proves `Lower.infinitelyMany_four_factors`.

### Richert weights give three factors on each side

Write $u=\lfloor x^{1/8}\rfloor$, $E=(x+1)\rho_H(u)$ and let
$S$ be the starts through $x$ surviving at $u$. For every sufficiently
large integer $x$, [RichertPairs](TupleTransfer/RichertPairs.lean)
proves
$$
 \#\{n\in S:n\ge2,\ \forall h\in H,\ n+h\ \text{squarefree},
                  \ \Omega(n+h)\le3\}+2\ \ge\ E/100.
$$
Here $\Omega$ counts with multiplicity. In particular
`Lower.Richert.infinitelyMany_three_factors` supplies such starts
beyond every bound. For twins this includes both $n$ and $n+2$.

1. [RichertRows](TupleTransfer/RichertRows.lean) counts every
   $p\mid n+h$ on $S$, including hits after an earlier prime would
   have removed $n$. The progression has length $(x+1)/p$ in the
   normalization of the sieve. For band endpoint $b$ use row $j$
   with $(j/60)/8<1-b$.
2. [RichertCost](TupleTransfer/RichertCost.lean) uses row 479 for
   $|S|\ge0.99E$. Charge each distinct prime $u<p\le x^{3/8}$ the
   nonnegative weight $3/8-\log p/\log x$. For one offset the bounds are

   | Exponents $(a,b]$ | Row | Count per prime at most | Eventual price bound |
   |---|---:|---:|---:|
   | $(1/8,1/4]$ | 359 | $1.24E/p$ | 0.136 |
   | $(1/4,3/8]$ | 299 | $1.79E/p$ | 0.032 |

   For the price replace $1/p$ by $-\log(1-1/p)$ and sum the weighted
   differences. The limit is $(3/8)\log(b/a)-(b-a)$ by the two Mertens
   estimates in the transfer. Hence the charge per member summed over
   $S$ is at most $(1.24\cdot0.136+1.79\cdot0.032)E<0.23E$.
3. [RichertSquares](TupleTransfer/RichertSquares.lean) bounds starts
   $n\ge2$ with a repeated factor at one offset by
   $\sum_{i\ge u}2x/(i+1)^2\le2x/u=o(E)$. For large $x$ this is
   at most $0.01E$ per offset.
4. For a squarefree $m=n+h$ with at least four factors the untruncated
   charge is $3\Omega(m)/8-\log m/\log x\ge0.49$ eventually.
   Truncating the negative terms increases it. Summing over both
   offsets gives the inequality in the parity check.

### Shifted Chen in the companion build

For $H=\{a,b\}$ with $a<b$, admissibility is equivalent to even
$d=b-a$. At [11dcca8](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Main.lean),
`Chen.chen_twin` and `Chen.chenCountShift_lower` treat $p,p+d$.
The [source predicate](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Defs.lean)
allows equal prime factors. [ChenPairs](../chen/README.md) translates
$p$ to $n=p-a$, removes the prime squares, and proves that the project's
$S_H$ equals $2C_d$ in Chen's notation. For every $c<0.335$, eventually
at least $c S_H x/\log^2 x$ starts through $x$ have a prime lower member
and a prime or squarefree semiprime upper member.

**Parity check.** [The intermediate counts](../chen/MARKS.md) sharpen
the coefficient to $0.3353$ for $H=\{0,d\}$ and keep the half weight
on regular semiprimes with one middle divisor. Regular prime pairs and
regular semiprimes with both factors above $x^{1/3}$ still have exactly
the same middle divisibility tests and empty switched witness sets.
Shifting all guaranteed prime mass to that semiprime class respects
the weighted inequalities. The next distinguishing test uses a prime
$q>x^{1/3}$ with $q\mid p+d$ and $q^2\le p+d$.

| Source | Lean | Scope |
|---|---|---|
| [Mathlib at this pin](https://github.com/leanprover-community/mathlib4/blob/v4.19.0/Mathlib/NumberTheory/SelbergSieve.lean) | 4.19.0 | Selberg upper sieve machinery |
| [PrimeNumberTheoremAnd at this pin](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/426b540a86d5b4a103cec5528e68168ea172da66/PrimeNumberTheoremAnd) | 4.19.0 | PNT, progressions, Brun–Titchmarsh and Selberg files. No Bombieri–Vinogradov theorem located in either pinned tree |
| [Chen](https://github.com/lixiang90/chen_theorem/tree/11dcca8fc3ab340358503278c46d72aef072a6e7/formal) | 4.32.2 | Both shifts and Goldbach, with a distribution theorem |
| [Goldbach](https://github.com/subfish-zhou/goldbach-lean/tree/9d4c3a4010d42aedd9e7231bf94386019cfffccc) | 4.33.0-rc1 | Additive $1+2$, including switching and linear sieve estimates |
| [Bombieri–Vinogradov](https://github.com/kimihiro64/bombieri-vinogradov/tree/7a1748306e026825ed6a5555516cc2f28989b2ac) | 4.33.1 | Levels strictly below $1/2$ |
| [Mellendijk blueprint](https://amellendijk.github.io/lean-bombieri-vinogradov/blueprint/sect0001.html) | 4.35.0 at [b1b0904](https://github.com/amellendijk/lean-bombieri-vinogradov/tree/b1b0904cdaf0ddf03e410c86ae4bebdb0eace131) | Blueprint specifies Siegel–Walfisz and the large sieve as assumptions |

The [verification instructions](../chen/README.md#verification) apply
to the pinned Chen source and the shared sieve modules. The other
external projects in the table are comparisons only. The dependencies
of this 4.19.0 package are unchanged.

## 2. A triangular average on the logarithmic scale

The closest precedent is [Merikoski, Main Theorem 2](https://arxiv.org/pdf/1605.04757#page=4).
For $C>1/2$ and $C\log x\le E=o(x/\log^2 x)$ it gives the lower
coefficient $1-1/(2C)$ with weights $(\lfloor E\rfloor-k)$
at gaps $2k$, divided by $\lfloor E\rfloor^2$. The Lean result
recovers this coefficient at $E\sim C\log x$ and allows sublinear
windows with a limiting diagonal cost. This is a formalization of
the elementary second moment argument.

Let $\pi_d(x)$ count primes $p\le x$ with $p+d$ prime.
[ShortGaps](TupleTransfer/ShortGaps.lean) uses ordered translates
$i,j=0,\ldots,H-1$ and counts $\pi_{|i-j|}(x)$ for positive even
differences only. Call their sum $P$. Equivalently, by counting the two
orders of each difference,
$$
 M(x,H)=\frac{(\log x)^2 P}{xH^2}
 =\frac{2(\log x)^2}{xH^2}\sum_{0<2k<H}(H-2k)\pi_{2k}(x).
$$
For $H=2m$ this is exactly the normalization above with $m=\lfloor E\rfloor$.

Write $A$ for the odd primes through $x$. Superpose $A+i$ on
$[0,x+H)$. The total occupancy is $H|A|$. Each cross term in the
second moment injects into a pair count and the diagonal is $H|A|$.
Thus `ShortGaps.finite` gives
$$
 (H|A|)^2\le(x+H)(H|A|+P).
$$
The named proposition `ShortGaps.Window H a` requires eventually
positive integer lengths, $H/x\to0$ and $(\log x)/H\to a$.
By PNT the lower bound on $M$ tends to $1-a$.
`ShortGaps.lower` proves the eventual strict inequality for every
$b<1-a$. For example $H\sim2\log x$ gives a lower limit of at least
$1/2$.

The [uniform bound and second moment](GAPS.md) turn this average into
a count of **distinct** distances. For every $C>1$ and
$0<c<2(1-1/C)$, a positive proportion of the gaps below
$\lceil C\log x\rceil$ each carry at least $c\,x/\log^2 x$ pairs.
For consecutive primes with both endpoints up to $x$ the corresponding
range is $0<c<2(C-1)/C^2$. Both statements hold for every sufficiently
large $x$. Neither singles out a prescribed gap.

### Mean square for actual prime pairs

The [Lean 4.32.2 proof](../chen/MEAN_SQUARE.md) uses the smaller
prime cutoff $p\le x$ for both the absolute and relative results.
Let $E_H$ be the positive even gaps through $H$ and $P_x(h)$ the number
of primes $p\le x$ with $p+h$ prime. For any fixed nonnegative
integer $A$, uniformly for $x/(\log x)^A\le H\le x$,

$$
\frac{1}{|E_H|}\sum_{h\in E_H}
\left(\frac{P_x(h)\log^2 x}{x\mathfrak S(\{0,h\})}-1\right)^2
\ll\left(\frac{\log\log x}{\log x}\right)^2.
$$

The [shorter-window proof](../chen/SHORT_WINDOWS.md) also bounds
the fraction of exceptions by $(\log x)^{-B}$ for every fixed
positive integer $B$ at a relative tolerance of order
$\log\log x/\log x$. The eventual threshold can depend on $A,B$.

This uses Chen's distribution theorem, a
[ported Vaughan–Vinogradov estimate](../chen/MeanSquare/Vaughan/SOURCES.md)
and finite Fourier orthogonality in the gap. A persistent zero count
at one even gap would cost only $1/|E_H|$ in this average.

### Comparison with the other averages

[Matomäki, Radziwiłł and Tao, Theorem 1.3(i)](https://arxiv.org/pdf/1707.01315#page=8)
give $\sum_{X<n\le2X}\Lambda(n)\Lambda(n+h)=\mathfrak S(h)X+
O_{A,\epsilon}(X/\log^A X)$ outside $O_{A,\epsilon}(H/\log^A X)$
exceptions in $|h-h_0|\le H$, for every fixed $A>0$,
$0<\epsilon<1/2$, $X^{8/33+\epsilon}\le H\le X^{1-\epsilon}$,
$0\le h_0\le X^{1-\epsilon}$. Their
[historical comparison](https://arxiv.org/pdf/1707.01315#page=5)
credits Mikawa and Perelli–Pintz with the centered $1/3+\epsilon$
range. Neither statement identifies gap two.

| Project result | What the comparison covers |
|---|---|
| [Averaged Hardy–Littlewood](README.md) | An unconditional signed mean for any fixed tuple with all but one offset independently shifted by multiples of a slowly growing primorial. The [explicit cutoff](SLOW_CUTOFF.md) permits $\lfloor(\log\log x)^{1/3}\rfloor$. The two-point theorem above gives individual asymptotics outside an exceptional set in a long interval. Passing to a thinning progression needs an exceptional-set comparison, and general tuples have more free offsets. |
| [Odd neighbors, (9)](../ODD_NEIGHBORS.md#5-many-gaps-on-the-logarithmic-scale) | A positive fraction of distinct even gaps with a restricted three-factor pair at $H\asymp\log X$. [Goldston, Pintz and Yıldırım, Theorem 1](https://arxiv.org/pdf/1103.3986#page=1) count occurrences of small consecutive prime gaps for every fixed positive multiple of $\log X$. Their statement counts occurrences, while (9) counts gap values and imposes factor bands. |
| [Rough changes, (21)](../ROUGH_CHANGES.md#6-an-unconditional-alternative-using-only-neighboring-counts) | For each fixed even gap a shortage there forces either a marked excess or an excess in a weighted average at multiples of $W$. The lower bound proved here concerns all even gaps and supplies no upper error on that sparse progression. |
| [Neighbor correlations, (1)–(2)](../NEIGHBOR_CORRELATIONS.md#1-statements) | Under Dirichlet GRH the paper argument concerns mean squares on primorial boxes with $\lceil(\log X)^\beta\rceil$ choices per moving offset, $\beta>2k+2$. That length is outside the stated polynomial range. This conditional argument is not used in the Lean theorem. |

## 3. One open estimate for gap two

[SignedDivisors](TupleTransfer/SignedDivisors.lean) uses the
proper-divisor sum in [CENTRAL_DIVISORS (1)](../CENTRAL_DIVISORS.md#1-the-reduced-sum).
For integers $X<n\le2X$ retain squarefree $n,n+2$ with both least
prime factors greater than $X^{1/s}$. Eventually at fixed positive
$s$ both members are odd, hence coprime. For each divisor pair
$d\mid n,e\mid n+2$ use
$$
 \mu(d)\mu(e)\log(n/d)\log((n+2)/e).
$$
The cofactors $a=n/d,c=(n+2)/e$ obey $ce-ad=2$ exactly.
Let $T$ be the sum for $d^{100},e^{100}>X^{49}$, and $U$ the
sum in the three complementary regions. Full divisors have zero
weight. The only designated open estimate for the fixed gap is
`FixedGap.SignedDivisorEstimate`, with $S=2C_2$,
$$
 \forall\epsilon>0,\quad\text{for all sufficiently large integers }s,
 \quad\text{for all sufficiently large integers }X\text{ depending on }s,
 \qquad |T|+|U-SX|\le\epsilon X.
$$

The second error records the part treated on paper in
[PROPER_PRODUCTS (2)](../PROPER_PRODUCTS.md#1-statement) at
$r=0.49,q=0.98,b=0.005$. Removing it from the definition now
would silently require another analytic premise. The later
$0.532$ and asymmetric range reductions are also outside this proof.

Lean proves $T+U=\sum_{X<p\le2X,\ p,p+2\ {\rm prime}}\log p\log(p+2)$
for every $s\ge1$. Indeed $\mu*\log=\Lambda$ and squarefreeness
removes higher prime powers. Actual prime pairs pass the sieve.
The triangle inequality gives `FixedGap.dyadic_estimate` and
`FixedGap.twins` gives `InfinitelyManyPrimeTuples {0,2}`.

**Strength.** This hypothesis is at least as hard as the dyadic
Hardy–Littlewood asymptotic for twins. On this interval the log
product is uniformly $(1+o(1))\log^2 X$, so the weighted and
unweighted asymptotics are equivalent. Dyadic summation gives the
cumulative form (bound the part below $\sqrt X$ trivially, then
dominate the normalized dyadic pieces by a geometric series).
Conversely subtract the cumulative counts at $X,2X$. Given the
paper estimate $U=SX+o(X)$ in the stated two-limit sense, the
asymptotic also implies the hypothesis by subtraction. Infinitude
alone gives no such quantitative bound.

### Which cancellation would suffice

* [Tao, Theorem 1.2](https://arxiv.org/pdf/1509.05422#page=2) gives
  $\sum_{x/\omega(x)<n\le x}\lambda(n)\lambda(n+2)/n=o(\log\omega(x))$
  for $1\le\omega(x)\le x$ tending to infinity. Even the ordinary
  unweighted two-point statement controls a different statistic.
  [Hughes, Theorem 1](https://arxiv.org/html/2612.15815v1)
  reports ordinary cancellation in a December 2026 preprint. The signs
  here are on selected divisors of the two integers, with roughness,
  logarithmic weights and two moving lower bounds. No implication in
  either direction with ordinary Chowla is established here.
* Elliott–Halberstam averages errors in prime progressions.
  Its generalization also treats suitable convolutions. Neither
  supplies an implication used here for the signed two-divisor
  estimate. [Polymath8b, Theorem 1.4(xii) and Section 8](https://arxiv.org/pdf/1407.4897)
  give $\liminf(p_{n+1}-p_n)\le6$ under GEH at every level below
  one and explain the parity obstruction for their sieve framework.
  This is no logical separation of conjectures.
* A fixed-shift bilinear estimate controlling these actual weights
  on every dyadic divisor box by $o_s(X/\log^2 X)$ at each sufficiently
  large fixed $s$ would suffice for $T$ by summing $O(\log^2 X)$ boxes.
  That is a stronger sufficient input. Cancellation may instead occur
  across boxes. A Type II estimate with different support or an average
  over the shift cannot be substituted without a transfer proof.
* [Heath-Brown's Theorem 1 as recorded by Tao and Teräväinen, Theorem 1.5(i)](https://arxiv.org/pdf/2109.06291#page=3)
  gives a separate conditional route to infinitely many twins on
  scales associated to exceptional zeros of unbounded quality.
  Those scales alone would not give the all-large-$X$ estimate here.

## Input ledger and finite checks

| Status | Inputs and conclusions |
|---|---|
| Proved in Lean | The transfer's PNT and Mertens limits, the two-dimensional certificate, both factor bounds, the averaged inequality, the divisor identity and the two implications from the named estimate. |
| Separate Lean 4.32.2 build | Shifted Chen at the pinned revision, the singular series conversion and the squarefree prime–P₂ bound in `ChenPairs`. `ExplicitCutoff` proves the shared `Slow` estimate. `MeanSquare` proves the almost-all and quantitative pair theorems. |
| Published comparisons | Chen as given by Halberstam (1), Goldston–Pintz–Yıldırım Theorem 1, Matomäki–Radziwiłł–Tao Theorem 1.3(i), Tao Theorem 1.2, Polymath8b Theorem 1.4(xii) and Heath-Brown Theorem 1. Merikoski Main Theorem 2 is cited by its arXiv version. None is needed as an axiom. |
| Argued on paper | The comparison with cumulative Hardy–Littlewood, the complementary range estimate from PROPER_PRODUCTS, and the three legacy paper arguments on restricted neighbors, marked changes and GRH. Hughes is cited as a preprint only. |
| Proposed and unproved | `SignedDivisorEstimate`. Its main missing input is cancellation for the large proper divisors at the actual shift two. No separate conjecture is added for a particular decomposition. |

Run `python -B checks/pair_results.py` from the parent directory.
At $x=100000$, gap two, the two charges divided by $E$ are
0.133371 and 0.133349. The squarefree three-factor count divided by $E$
is 0.801112. The short average with $H=\lfloor2\log x\rfloor$ is
0.990944. For $s=3,10,30$ the values of $T/X$ are 0.141125,
−0.017869 and −0.029347. Each time the script checks $T+U$ against
an independent prime count with both log weights. It also checks
the fifth-root bound and both moment inequalities. These finite
tests check signs, factors and endpoints only.
