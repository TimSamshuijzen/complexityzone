# How many short gaps carry many prime pairs?

For every sufficiently large integer $x$, put $H=\lceil 2\log x\rceil$.
Write $S_2=\mathfrak S(\{0,2\})=2C_2$ and $K=(17 S_2)^2 e^2$.
Lean proves both of the following bounds.

| What counts as a pair at distance $d$ | Pairs required per gap | Number of distinct even gaps $0<d<H$ meeting that requirement |
|---|---:|---:|
| $p$ and $p+d$ prime, $p\le x$ | $x/(2\log^2 x)$ | $\ge H/(256K)$ |
| Consecutive primes $p<p+d\le x$ | $x/(4\log^2 x)$ | $\ge H/(256K)$ |

Each row holds separately. The proportion is measured against the full
length $H$. The qualifying gaps can change with $x$. Neither bound
identifies a fixed gap that qualifies infinitely often.

The Lean namespace is `TupleTransfer.ShortGaps`. Import
`TupleTransfer.ConsecutiveGaps` for both rows. The concrete theorems
are [`many_two_log`](TupleTransfer/ManyGaps.lean) and
[`many_next_two_log`](TupleTransfer/ConsecutiveGaps.lean).

## General statements

Write $P_d(x)=$ `tupleCount {0,d} x`. This counts starts, so the second
prime may exceed $x$. Let $P_d^*(x)$ count consecutive pairs with
both endpoints at most $x$. For positive even $d$ the smaller prime
is necessarily odd.

1. [`uniform_upper`](TupleTransfer/GapUpper.lean) proves that for all
   sufficiently large $x$, **simultaneously for all positive even $d$**,
   $$
   P_d(x)\le 17\,\mathfrak S(\{0,d\})\,x/\log^2 x.
   $$
   The theorem also covers $d>x$. At $d=0$ the offset set collapses
   to a singleton, so the two-offset statement excludes zero.
2. [`many_log`](TupleTransfer/ManyGaps.lean) takes any $C>1$ and
   $0<c<2(1-1/C)$. There is a $\delta>0$ such that for every sufficiently
   large $x$ at least $\delta H$ distinct even $0<d<H=\lceil C\log x\rceil$
   satisfy $P_d(x)\ge c\,x/\log^2 x$.
3. [`many_next_log`](TupleTransfer/ConsecutiveGaps.lean) gives the same
   conclusion for $P_d^*(x)$ whenever $0<c<2(C-1)/C^2$.

For example, $C=3$ permits $c=1$ in the second statement. The constants
in the proof are explicit, while the first $x$ from which each result
holds is unspecified.

## Why the upper bound is uniform

[GapFactors](TupleTransfer/GapFactors.lean) compares each positive even
gap to gap two. An odd prime dividing $d$ forbids one residue in place of
two. Define

$$
F(d)=\prod_{\substack{p\mid d\\p>2}}\frac{p-1}{p-2}.
$$

The ratio of the two sieve densities at each cutoff $z\ge2$ is the
product restricted to $p\le z$. It is nondecreasing from one to $F(d)$.
Passing to the limit gives $\mathfrak S(\{0,d\})=S_2 F(d)$.

The order of quantifiers matters. [GapSetup](TupleTransfer/GapSetup.lean)
chooses the initial prime index $N$ and the length parameter $B$ **before**
choosing $d$. At $N$ the finite counting error is at most $3^N$. The
density is at least the one for gap two. Multiplying the depth
normalization by $F(d)$ controls the other direction, and monotonicity
of the partial product controls each successive density ratio.

[GapCeiling](TupleTransfer/GapCeiling.lean) uses row 120 of the existing
[checked two-offset table](TupleTransfer/PairTable.lean) when the squared
depth parameter is at least four. The relative error is then at most
$10.060457434$, rounded up to $10.07$. When a step falls below four, the
sifted count can only decrease. The one-step comparison bounds the density
at the preceding step, so the same induction works up to the square root.

[GapUpper](TupleTransfer/GapUpper.lean) uses the fixed gap-two density
limit and $e^{-2\gamma}<3/8$ to allow $1.51 S_2 F(d)$ for the normalized
density bound, including the preceding step. The small starts up to
$\lfloor\sqrt{x}\rfloor$ cost at most $0.1 S_2$ after normalization for
large $x$. Since $F(d)\ge1$ and $11.07\cdot1.51+0.1<17$, this gives the
stated constant.

## Why a few gaps cannot account for the average

Put $s_d=P_d(x)\log^2 x/x$ at positive even $d$ and zero otherwise.
[GapMoment](TupleTransfer/GapMoment.lean) proves for all $H$ that

$$
\sum_{d=1}^H F(d)^2\le H e^2.
$$

To see the finite recurrence, let $A_S(H)$ be the sum of squares with the
product restricted to the odd primes in $S$. For $p\notin S$ an odd prime
and $u_p=((p-1)/(p-2))^2-1$,

$$
A_{S\cup\{p\}}(H)=A_S(H)+u_p A_S(\lfloor H/p\rfloor).
$$

Removing the multiplier $p$ preserves divisibility by every prime in $S$.
Each step costs a factor at most $\exp(u_p/p)$ in the bound for $A_S(H)/H$.
The costs telescope after majorization by
$u_p/p\le 2/(p-2)-2/(p-1)$ and summation over all integers from three.
Thus [`score_second`](TupleTransfer/GapMass.lean) gives
$\sum_{d=1}^H s_d^2\le K H$ for every $H$ once $x$ is sufficiently large.
By Cauchy–Schwarz, any subset of these gaps supplying at least $tH$ of
normalized mass, $t\ge0$, has size at least $t^2 H/K$.

### All pairs

Suppose $H=o(x)$ is eventually positive and $\log x/H\to a$.
[`ShortGaps.finite` and `lower`](TupleTransfer/ShortGaps.lean) give, for
any $b<1-a$ and every sufficiently large $x$,

$$
 bH^2 < \sum_{0\le i,j<H} s_{|i-j|}.
$$

In a fixed row $i$, at most $H/2$ columns have a positive even distance.
Each distance occurs at most twice. For $R$ the set of positive even gaps
below $H$ with $s_d\ge c$, the double sum is therefore at most
$cH^2/2+2H\sum_{d\in R}s_d$. With $0\le c/2<b$, use $t=(b-c/2)/2$
in the preceding size bound. At $C=2$, $c=1/2$, $b=3/8$ this gives
$t=1/16$.

### Consecutive pairs

[NextPrime](TupleTransfer/NextPrime.lean) uses the odd primes $A$ up to
$x$. If $p\in A$ has no successor in $A$ at distance less than $H$, mark
the $H$ integers starting at $p$. These intervals are disjoint and lie
in $[0,x+H)$. Every other start has a least successor, so

$$
 |A|H\le x+H+H\sum_{\substack{0<d<H\\2\mid d}} P_d^*(x).
$$

The prime number theorem now gives an eventual lower bound $bH$ on the
normalized sum for each $b<a-a^2$. Gaps below threshold contribute at
most $cH/2$. Apply the same size bound with $t=b-c/2$, since all pairs
majorize consecutive pairs. At $C=2$, $c=1/4$, $b=3/16$ we again have
$t=1/16$.

## Inputs and limits

Both arguments are unconditional in Lean. The distribution input is the
ordinary prime number theorem, together with the existing Mertens and
sieve results. They use no hypothesis about the parity of the number of
prime factors, no fixed-gap lower bound, and no uniform estimate in
arithmetic progressions. They do not prove the Twin Prime Conjecture
or a Hardy–Littlewood asymptotic for almost all gaps.

## A separate question about `Slow`

These gap theorems use [`Window`](TupleTransfer/ShortGaps.lean).
The cutoff [`Slow`](TupleTransfer/Diagonal.lean) belongs to a different
average, over independently shifted offsets. See the
[calculation for a candidate cutoff](SLOW_CUTOFF.md). The calculation
uses a uniform progression estimate from the separate Chen dependency.
The passage to `Slow` remains outside the Lean build.

## Verification, 19 December 2026

The [transfer audit](TupleTransfer.lean) covers the nine new modules
and their imported proofs. Run `lake build TupleTransfer` in the
[Lean 4.19.0 transfer package](README.md#build-and-verification).
Separate Lean checks specialized the uniform bound to $d\le x$ and
to $d=2$, instantiated the two logarithmic theorems, and unpacked
`nextStarts` to check both endpoints and the absence of an intervening
prime.

[lean4export v4.19.0](https://github.com/leanprover/lean4export/tree/bae5a4a9c1cddec1fd97a82907cb5be9da884b2d)
exported `ShortGaps.finite`, `ShortGaps.lower` and all 38 public
theorems declared by the nine new modules, through the import
`TupleTransfer.ConsecutiveGaps`. Nanoda 0.4.31 checked **67,115
declarations with no errors**, including transitive dependencies.
All 40 requested theorems appeared in its output. The only permitted
axioms were `propext`, `Classical.choice` and `Quot.sound`.
