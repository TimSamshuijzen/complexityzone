# Conditioning on two obstructing primes

The [cubic sieve](CONCENTRATION.md) uses three intersection totals.
The new bound retains the identity of the two conditioning primes.
It can use different coefficients for different pairs, even if the
total number of single, double and triple hits is unchanged.

**Proved in Lean.** With all primes allowed, the improvement over the
cubic is an explicit sum of nonnegative terms. There is also a restricted
test that needs **no intersection with two primes above $x^{2/5}$**.
It uses double products at most $x^{9/10}$ and triple products at most
$x^{13/10}$. A one-sided bound on the remaining error would imply
infinitely many prime pairs. This last estimate is open.

## The exact cancellation

Let $S$ be the starts $0\le n\le x$ that survive through $u$, and
$R=|S|$. Let $P$ be the primes in $(u,y]$. For $p\in P$, put
$A_p=\{n\in S:p\mid n+h\text{ for some }h\in H\}$ and
$f_p=\nu_H(p)/p$. For distinct $p,q$ put

$$
 C_{pq}=A_p\cap A_q,\quad A=|C_{pq}|,\quad
 d_{pq}=A-Rf_pf_q,\quad
 J_{pq}=\sum_{r\in P\setminus\{p,q\}}
       \bigl(|C_{pq}\cap A_r|-f_r A\bigr).
$$

All pair sums below are ordered. With $L=\sum_{p\in P} f_p$ and
$\Delta_1=\sum |A_p|-RL$, the previous cubic error satisfies

$$
 12G=12\Delta_1+\sum_{p\ne q}
   \bigl[J_{pq}-(5-L+f_p+f_q)d_{pq}\bigr].
$$

For the fifth-root to square-root sieve on an admissible pair,
$L\le11/6$ eventually. Thus a positive double discrepancy offsets
at least $19/6$ times its size in extra third hits in the same cell.
A negative discrepancy has the opposite effect. This sign matters
when taking an upper bound.

## How to get more from the same counts

For $u\le v\le y$ let $I$ be the early primes $(u,v]$. Write
$a(n)$ for the number of early hits, $t(n)$ for the total number,
and $F_1=\sum_{n\in S}t(n)$. Use only ordered pairs $p\in I$,
$q\in P\setminus\{p\}$. A start with $a>0$ appears in exactly
$a(t-1)$ cells. Crediting it $1/a$ each time restores $t-1$ after
subtracting all $t$ hits. With $a=0$ the ordinary union bound remains
valid. Hence

$$
 R(y)\ge R-F_1+\sum_{p,q}\sum_{n\in C_{pq}}\frac1{a(n)}.
$$

[`anchored_sum` and `recovery_from_sum`](TupleTransfer/PairRecovery.lean)
prove the counting argument. [`conditional_thirds`](TupleTransfer/ConditionedSieve.lean)
expresses the only additional statistic required in a cell,

$$
 M=\sum_{n\in C_{pq}}a(n)
  =(1+\mathbf1_{q\in I})A+
      \sum_{r\in I\setminus\{p,q\}}|C_{pq}\cap A_r|.
$$

### The optimal local coefficients

For positive integers $k,a$,

$$
 \frac1a-\frac{2k+1-a}{k(k+1)}
   =\frac{(a-k)(a-k-1)}{ak(k+1)}\ge0.
$$

Define $W_k(A,M)=((2k+1)A-M)/(k(k+1))$. Choose
$k=\lfloor M/A\rfloor$ in a nonempty cell and write $W$ for the
resulting value. Empty cells contribute zero. This choice is optimal
among all affine lower bounds on $1/a$ at positive integers. A
matching measure has masses $(k+1)A-M$ and $M-kA$ at $k,k+1$.
Both masses are nonnegative and have the required sum and first
moment. See [`bestLine_optimal`](TupleTransfer/ConditionalLines.lean).

Take $v=y$. The fixed line $k=3$ gives exactly the old cubic. For
example, if $M<3A$, switching to $k=2$ gains $(3A-M)/12$.
If $M>4A$, switching to $k=4$ gains $(M-4A)/30$. The optimal line
does at least as well. [`full_gap`](TupleTransfer/AdaptiveCubic.lean)
gives the exact new error

$$
 \boxed{G_{\rm adaptive}=G-\sum_{p\ne q}(W-W_3).}
$$

The [4% allowance](CONCENTRATION.md) increases by the entire gain.
The earlier optimality theorem concerned a single polynomial in $t$.
Here the coefficients depend on the pair of primes.

### Local cancellation with a shorter list of triples

Use $k_0=3$ if $q\in I$ and $k_0=2$ otherwise. Define

$$
 \mu=1+\mathbf1_{q\in I}+\sum_{r\in I\setminus\{p,q\}}f_r,\quad
 w=W_{k_0}(1,\mu),\quad J^I_{pq}=M-\mu A.
$$

[`pair_balance`](TupleTransfer/PairBalance.lean) proves

$$
 Rf_pf_q w-W =
 \frac{J^I_{pq}}{k_0(k_0+1)}
 -w d_{pq}-(W-W_{k_0}).
$$

The conditional error $J^I_{pq}$ compares the remaining hits with
their predicted count on the **observed** intersection. Summing this
identity and adding $\Delta_1$ gives the restricted signed error.
All primes still occur in $F_1$. Only one prime of a double or triple
can be above $v$.

## A concrete restriction for pairs

Take $u=\lfloor x^{1/5}\rfloor$, $v=\lfloor x^{2/5}\rfloor$ and
$y=\lfloor\sqrt{x}\rfloor$. Write $l=\sum_{p\in I} f_p$ and
$b=\sum_{p\in P\setminus I}f_p$. Let $D_2,D_3$ be the ordered
distinct product sums on $I$ alone. The reference fraction is

$$
 B=1-l-b+\sum_{p,q}f_pf_qw
  =1-l-b+\frac{5D_2-D_3}{12}+b\frac{4l-D_2}{6}.
$$

With $m=|H|/(u+1)$, [`split_reference`](TupleTransfer/SplitReference.lean)
bounds this from below, for $l\le5$, by

$$
 1-l-b+\frac{5-l}{12}l(l-m)+\frac{4-l}{6}lb.
$$

For admissible pairs $l\to\log 4$, and eventually $b\le0.4465$.
[`split_pair_reference`](TupleTransfer/SplitLimit.lean) proves
$B\ge3/200$ for all sufficiently large $x$.

### Using the member hit

Fix one offset $h$. Split each intersection according to whether
$p$ divides $n+h$ and whether $q$ divides $n+h$. The four parts can
use separate optimal lines. [`offset_ge`](TupleTransfer/OffsetCredits.lean)
proves that this refinement cannot lower the credit. More generally
[`credit_split`](TupleTransfer/PairCredits.lean) allows any binary split.

There is also a way to remove some cells completely. If both primes
divide $n+g$ for a common $g\in H$ and

$$
 pq(u+1)>x+\max H,
$$

then $n+g=pq$. Indeed any larger cofactor has a prime divisor at
most $u$, which the initial sieve forbids. There is at most one such
start per offset. [`forced_product`](TupleTransfer/LargeProducts.lean)
and [`retained_cost`](TupleTransfer/RestrictedCells.lean) bound the
loss from omitting these starts, relative to the pooled bound, by
$|H|vy\le |H|x^{9/10}$. By [`retained_slack`](TupleTransfer/ProductCost.lean)
this is negligible compared with $R$ for admissible pairs. It can
still be significant at finite cutoffs.

Write $Z$ for $R-F_1$ plus the sum of the four optimized credits
after these omissions. The [restricted test](TupleTransfer/ConditionedTest.lean)
proves the following for every sufficiently large $x$,

$$
 R(y)\ge Z,\quad G_{\rm retained}=RB-Z,\qquad
 \boxed{G_{\rm retained}\le R/100\ \Longrightarrow\
 R(y)\ge R/200,\quad
 \frac{\pi_H(x)(\log x)^2}{x}\ge P_H/300.}
$$

Here $P_H=S_H(2e^{-\gamma})^2$ is the limiting sieve prediction at
the square root. A second, direct sufficient condition is $Z\ge cR$
for **any fixed $c>0$** on an unbounded sequence. By `retained_sieve`
and `fifth_to_pairs`, every constant below $3c/4$ times $P_H$ then
bounds the normalized count from below along that sequence eventually.
The 1% test is sufficient even with only the proved lower bound on $B$.
It is stronger than necessary when the actual reference is higher.

## Twin data and what to try next

The [integer calculation](../checks/conditioned_twins.cpp) uses 19
individual endpoints from $10^4$ to $10^{10}$, taking 1, 2 and 5
times powers of ten. These are samples. The previous
[exhaustive scan](CONCENTRATION.md#finite-twin-check) concerns only
the original cubic.

Here are lower bounds as percentages of $R$. The first two columns
after $x$ use all primes. The last four use the $2/5$ split. In the
restricted calculation, "fixed" uses $k_0$, "pooled" optimizes in
each prime pair, "by offset" splits each pair into four, and
"retained" also drops the forced products.

| $x$ | Cubic | Adaptive | Fixed | Pooled | By offset | Retained |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $10^4$ | 13.9473 | 14.8315 | 5.9560 | 9.5012 | 12.1505 | 9.6063 |
| $10^5$ | 10.5465 | 11.4443 | 2.9259 | 4.8003 | 7.3065 | 4.5917 |
| $10^6$ | 9.5351 | 10.4876 | 2.1444 | 3.6532 | 5.8250 | 3.6425 |
| $10^7$ | 9.3563 | 10.3495 | 2.1105 | 3.4486 | 5.1802 | 3.3743 |
| $10^8$ | 6.9437 | 7.8627 | 0.3778 | 1.3320 | 2.6288 | 1.2369 |
| $10^9$ | 6.8750 | 7.7501 | 0.4229 | 1.2533 | 2.2826 | 1.1766 |
| $10^{10}$ | 5.7866 | 6.5955 | −0.2338 | 0.4124 | 1.1910 | 0.3413 |

* The full adaptive error was **negative at all 19 endpoints**.
  At $10^{10}$ the original signed error was $+0.48485\%$ of $R$.
  Local optimization gained $0.80889\%$ of $R$, leaving
  $-0.32404\%$. A negative value means the lower bound exceeds
  the cubic reference. The test needs only an upper bound on the signed error.
* The restricted $1\%$ test passed at 8 endpoints. It failed at
  the other 11, including $10^{10}$, where $B=2.24193\%$ and
  $G_{\rm retained}/R=1.90068\%$. Even there the retained lower
  bound was positive. It exceeded $0.3\%$ of $R$ at every sample.
  The size of this lower bound decreased substantially at the
  largest cutoffs.
* At $10^{10}$, taking absolute values separately in the full
  double and conditional triple terms gives $18.0280\%$ of $R$.
  Combining the two terms in each cell before taking absolute
  values gives $14.9216\%$. Both figures omit the single term and
  the optimization gain. Substantial cancellation **between**
  cells still matters.

The full adaptive test looks more promising empirically. One way to
approach it is to bound the signed excess after subtracting just

$$
 \sum_{p\ne q}\max\left(0,\frac{3A-M}{12},\frac{M-4A}{30}\right)
$$

from $G$, with $v=y$. This uses only the lines at 2, 3 and 4.
The [adaptive gain bounds](GAINS.md) prove that the displayed sum
is a lower bound for the gain. They also give a bound from partial
factorization at the fifth root and prove a positive proportion at
a smaller starting exponent.
The signed estimate at the fifth root remains open.

### Reproducing the checks

From `primektuples/lean/checks`, using a C++17 compiler with 128-bit
integers and Python's standard library,

```sh
g++ -O3 -std=c++17 conditioned_twins.cpp -o /tmp/conditioned_twins
/tmp/conditioned_twins 10 > /tmp/conditioned_twins.csv
diff conditioned_twins.csv /tmp/conditioned_twins.csv
python3 -B test_conditioned_twins.py --table --witnesses
```

The [CSV](../checks/conditioned_twins.csv) records the cubic and
fixed scores multiplied by 12, and optimized scores multiplied by
2520. At these endpoints the program checks that each start has at
most eight hits. All $k(k+1)$ for $1\le k\le8$ divide 2520.
Only the two absolute error diagnostics are floating-point, rounded
to ten decimal places. They do not enter any score or threshold check.

The [tests](../checks/test_conditioned_twins.py) compute the references
with rational arithmetic. Through $10^6$ they independently enumerate
ordered pairs and try all eight lines. The optional large checks
re-sieve $10^9$ and $10^{10}$ for the starting population, the first
three factorial moments and the square-root survivor count. They do
not independently recompute every cell at those two endpoints.
The [Lean audit](TupleTransfer.lean) covers the mathematical proofs
separately from these calculations.
